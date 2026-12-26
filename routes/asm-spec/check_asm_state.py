# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Check that every asm!/global_asm! template in OSTD restores assembler state.

Rust Reference rules checked (rust-lang/reference e88e8314):
  asm.ts-args.llvm-syntax  "any assembler state (e.g. the current section which
                            can be changed with `.section`) must be restored to
                            its original value at the end of the asm string"
  asm.directives.stateful  stateful directives must be undone before the end
  asm.target-specific-directives.x86  .code16/32/64 must be reset to default

Usage: python3 check_asm_state.py ASTERINAS_ROOT
Output: one JSON object per template on stdout, then a summary object.

Data definition of each output line:
  {"kind": "template", "file", "line", "macro": "asm"|"global_asm",
   "source": "inline"|<included path>, "arch",
   "end": {"section", "code", "syntax", "option_depth", "option_dirty"},
   "violations": [{"rule", "what", "at"}]}
  {"kind": "summary", "asterinas", "dirty", "templates", "violating"}
"""

import json
import os
import re
import subprocess
import sys

EXPECTED_COMMIT = "2912c5390"


def git(root, *args):
    return subprocess.run(["git", "-C", root, *args], check=True,
                          capture_output=True, text=True).stdout.strip()


# ---- Rust tokenizing at the boundary: find macro invocations and their
# ---- string-literal / include_str! arguments.

MACRO_RE = re.compile(r"\b(global_asm|asm)!\s*\(")


def read_string(src, i):
    """Read a Rust string literal (normal or raw) starting at src[i]."""
    if src[i] == "r":
        j = i + 1
        hashes = 0
        while src[j] == "#":
            hashes += 1
            j += 1
        assert src[j] == '"', (i, src[i:i + 20])
        end = src.index('"' + "#" * hashes, j + 1)
        return src[j + 1:end], end + 1 + hashes
    assert src[i] == '"'
    out = []
    j = i + 1
    while src[j] != '"':
        if src[j] == "\\":
            nxt = src[j + 1]
            if nxt == "n":
                out.append("\n")
            elif nxt == "t":
                out.append("\t")
            elif nxt == "\n":
                j += 2
                while src[j] in " \t\n":
                    j += 1
                continue
            else:
                out.append(nxt)
            j += 2
            continue
        out.append(src[j])
        j += 1
    return "".join(out), j + 1


def macro_args(src, start):
    """Return (pieces, end) for the macro whose '(' is at src[start].

    pieces is a list of ("str", text) or ("include", path) in order; other
    arguments (operands, options) are skipped.
    """
    depth = 0
    i = start
    pieces = []
    while True:
        c = src[i]
        if c == "(" or c == "[" or c == "{":
            depth += 1
            i += 1
        elif c == ")" or c == "]" or c == "}":
            depth -= 1
            i += 1
            if depth == 0:
                return pieces, i
        elif c == '"' or (c == "r" and re.match(r'r#*"', src[i:i + 8])
                          and not src[i - 1].isalnum() and src[i - 1] != "_"):
            text, i = read_string(src, i)
            pieces.append(("str", text))
        elif src.startswith("include_str!", i):
            j = src.index("(", i)
            k = j + 1
            while src[k] in " \n":
                k += 1
            path, k = read_string(src, k)
            pieces.append(("include", path))
            i = src.index(")", k) + 1
        elif src.startswith("//", i):
            i = src.index("\n", i)
        elif c == "'" and re.match(r"'(\\.|[^\\'])'", src[i:i + 4]):
            i = src.index("'", i + 1) + 1
        else:
            i += 1


# ---- Assembler-state simulation.

SECTION_SHORT = {".text": ".text", ".data": ".data", ".bss": ".bss",
                 ".rodata": ".rodata"}


def strip_comments(line, arch):
    line = re.sub(r"/\*.*?\*/", "", line)
    line = line.split("//")[0]
    if arch == "x86":
        # GAS on x86: '#' starts a comment.
        line = line.split("#")[0]
    else:
        # '#' comments only at line start (after whitespace) elsewhere.
        if line.lstrip().startswith("#"):
            line = ""
    return line


def simulate(text, arch, default_code):
    state = {"section": ".text", "previous": ".text", "stack": [],
             "code": default_code, "syntax": "intel" if arch == "x86" else None,
             "option_depth": 0, "option_dirty": False}
    events = []
    # Remove block comments first, keeping line numbers.
    text = re.sub(r"/\*.*?\*/", lambda m: "\n" * m.group(0).count("\n"),
                  text, flags=re.S)
    in_macro = False
    for n, raw in enumerate(text.split("\n"), 1):
        for stmt in strip_comments(raw, arch).split(";"):
            word0 = stmt.strip().split()[0] if stmt.strip() else ""
            if word0 == ".macro":
                in_macro = True
                continue
            if word0 == ".endm":
                in_macro = False
                continue
            if in_macro:
                # Directives in a macro body run only where the macro is
                # invoked; this checker does not expand macros.
                if re.match(r"\.(section|pushsection|popsection|previous|"
                            r"text|data|bss|code16|code32|code64|option)\b",
                            word0):
                    events.append({"rule": "unchecked",
                                   "what": "stateful directive " + word0
                                   + " inside .macro", "at": n})
                continue
            s = stmt.strip()
            if not s.startswith("."):
                # A label followed by a directive, e.g. "foo: .text".
                m = re.match(r"^[\w.$]+:\s*(\..*)$", s)
                if not m:
                    continue
                s = m.group(1)
            word = s.split()[0].rstrip(",")
            rest = s[len(word):].strip()
            if word in SECTION_SHORT:
                state["previous"] = state["section"]
                state["section"] = SECTION_SHORT[word]
            elif word == ".section":
                state["previous"] = state["section"]
                state["section"] = rest.split(",")[0].strip()
            elif word == ".pushsection":
                state["stack"].append((state["section"], state["previous"]))
                state["previous"] = state["section"]
                state["section"] = rest.split(",")[0].strip()
            elif word == ".popsection":
                if not state["stack"]:
                    events.append({"rule": "asm.directives.stateful",
                                   "what": ".popsection with empty stack",
                                   "at": n})
                else:
                    state["section"], state["previous"] = state["stack"].pop()
            elif word == ".previous":
                state["section"], state["previous"] = (state["previous"],
                                                       state["section"])
            elif word in (".code16", ".code32", ".code64"):
                state["code"] = word
            elif word in (".att_syntax", ".intel_syntax"):
                state["syntax"] = word[1:].split("_")[0]
            elif word == ".option":
                opt = rest.split()[0] if rest else ""
                if opt == "push":
                    state["option_depth"] += 1
                elif opt == "pop":
                    state["option_depth"] -= 1
                elif state["option_depth"] == 0:
                    state["option_dirty"] = True
                    events.append({"rule": "asm.directives.stateful",
                                   "what": ".option " + opt + " outside push/pop",
                                   "at": n})
    return state, events


def arch_of(path):
    for a in ("x86", "riscv", "loongarch", "arm"):
        if "/arch/" + a + "/" in path or "/src/" + a + "/" in path \
                or "/x86/" in path and a == "x86":
            return a
    if "linux-bzimage" in path:
        return "x86"
    raise ValueError("unknown arch for " + path)


def main():
    root = sys.argv[1]
    head = git(root, "rev-parse", "--short=9", "HEAD")
    if not head.startswith(EXPECTED_COMMIT):
        sys.exit("expected asterinas %s, found %s" % (EXPECTED_COMMIT, head))
    dirty = bool(git(root, "status", "--porcelain", "--", "ostd"))
    ostd = os.path.join(root, "ostd")
    files = git(root, "ls-files", "ostd").split("\n")
    count = 0
    violating = 0
    for rel in files:
        if not rel.endswith(".rs"):
            continue
        path = os.path.join(root, rel)
        src = open(path, encoding="utf-8").read()
        for m in MACRO_RE.finditer(src):
            line = src.count("\n", 0, m.start()) + 1
            prefix = src[src.rfind("\n", 0, m.start()) + 1:m.start()]
            if prefix.lstrip().startswith("//"):
                continue
            pieces, _ = macro_args(src, m.end() - 1)
            arch = arch_of(rel)
            default_code = ".code64"
            if "legacy_i386" in rel:
                default_code = ".code32"
            texts = []
            source = "inline"
            for kind, val in pieces:
                if kind == "str":
                    texts.append(val)
                else:
                    inc = os.path.join(os.path.dirname(path), val)
                    texts.append(open(inc, encoding="utf-8").read())
                    source = os.path.relpath(inc, ostd)
            if not texts:
                continue
            # asm!/global_asm! join string arguments with newlines.
            text = "\n".join(texts)
            state, events = simulate(text, arch, default_code)
            viol = list(events)
            if state["section"] != ".text":
                viol.append({"rule": "asm.ts-args.llvm-syntax",
                             "what": "ends in section " + state["section"],
                             "at": "end"})
            if state["stack"]:
                viol.append({"rule": "asm.directives.stateful",
                             "what": "unpopped .pushsection", "at": "end"})
            if arch == "x86" and state["code"] != default_code:
                viol.append({"rule": "asm.target-specific-directives.x86",
                             "what": "ends in " + state["code"],
                             "at": "end"})
            if arch == "x86" and state["syntax"] != "intel":
                viol.append({"rule": "asm.ts-args.llvm-syntax",
                             "what": "ends in AT&T syntax", "at": "end"})
            if state["option_depth"] != 0:
                viol.append({"rule": "asm.directives.stateful",
                             "what": "unbalanced .option push/pop",
                             "at": "end"})
            count += 1
            violating += bool(viol)
            print(json.dumps({
                "kind": "template", "file": os.path.relpath(path, ostd),
                "line": line, "macro": m.group(1), "source": source,
                "arch": arch,
                "end": {"section": state["section"], "code": state["code"],
                        "syntax": state["syntax"],
                        "option_depth": state["option_depth"],
                        "option_dirty": state["option_dirty"]},
                "violations": viol}, ensure_ascii=False))
    print(json.dumps({"kind": "summary", "asterinas": head, "dirty": dirty,
                      "templates": count, "violating": violating}))


if __name__ == "__main__":
    main()
