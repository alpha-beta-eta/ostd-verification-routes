#!/usr/bin/env python3
# usage: annotate.py CORE ANNOT [REWRITES] OUT
# Builds the Flux input from ../range_lock_core.rs. ANNOT only inserts attributes, so the
# executable code is unchanged by construction. REWRITES lists the edits to executable code,
# one "old ==> new" per line. Every anchor must occur exactly once.
import sys
rd = lambda p: open(p, encoding="utf-8", newline="").read().replace("\r\n", "\n")
core, annot, *rw, out = sys.argv[1:]
src = rd(core)
for line in (rd(rw[0]).split("\n") if rw else []):
    if " ==> " in line and not line.startswith("//"):
        old, new = (x.replace("\\n", "\n") for x in line.split(" ==> "))
        assert src.count(old) == 1, (src.count(old), old)
        src = src.replace(old, new)
head, *blocks = rd(annot).split("\n@@ ")
for b in blocks:
    anchor, _, body = b.partition("\n")
    where, anchor = anchor.split(" ", 1)
    anchor = anchor.replace("\\n", "\n")
    assert src.count(anchor) == 1, (src.count(anchor), anchor)
    i = src.index(anchor)
    if where == "before":
        i = src.rfind("\n", 0, i) + 1
        ind = src[i:][: len(src[i:]) - len(src[i:].lstrip(" "))]
        src = src[:i] + "".join(ind + l + "\n" for l in body.rstrip("\n").split("\n")) + src[i:]
    else:  # field: annotation inside the line, just before the anchor
        src = src[:i] + body.strip() + " " + src[i:]
open(out, "w", encoding="utf-8", newline="\n").write(head + "\n" + src)
