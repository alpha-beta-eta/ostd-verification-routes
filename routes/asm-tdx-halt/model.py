#!/usr/bin/env python3
"""Explicit-state model of "check a condition, sti; hlt" on bare metal and in a TDX guest.

The waiter is a straight-line loop of <op>s, chosen per variant. Interrupts arrive at any time.
  <op>  ::= cli | sti | nop | check | hlt | ve | veinfo | rdif | clr_r12 | tdcall | setrip | iret
  State ::= pc       index into the loop, or DONE once a check saw the condition
            if_      RFLAGS.IF
            shadow   the next instruction boundary is still protected by STI
            halt     no | cpu (HLT) | vmm (parked by TDG.VP.VMCALL<Instruction.HLT>)
            r12      "interrupt blocked" flag passed to the VMM
            cond     the condition the waiter looks at
            dirty    a handler has run since the last check
            pend     (wake, noise): vectors that arrived and are not delivered yet; as in the
                     APIC, a vector that is already pending absorbs a second arrival
            stack    phases of the running (possibly nested) interrupt handlers
            left     interrupts that may still arrive
            tick     recurring-timer mode only: the next tick may arrive
With prompt=True a deliverable interrupt is taken before the next instruction; with prompt=False
the CPU may also run on for any number of instructions.
Properties, for every maximal run:
  handled   if a handler has run since the last check, the waiter checks again
  delivered if an interrupt is pending, some handler is entered (checked with prompt=True only)
A maximal run ends only where the CPU has no step left; interrupts are never obliged to arrive,
except in timer mode, where a tick is due after each step of the waiter.
stdout: one JSON object per line.
"""
import json
import sys
from collections import deque, namedtuple

VERSIONS = {"asterinas": "2912c53908ad0e910fa7659f3b4ba1cc6b1a2d0e", "tdx-guest": "0.5.0"}
LIMIT = 2_000_000
DONE = -1
OPS = {"cli", "sti", "nop", "check", "hlt", "ve", "veinfo", "rdif", "clr_r12", "tdcall", "setrip", "iret"}

PROGRAMS = {
    # ops.rs:36
    "bare": "cli check sti hlt",
    # trap/mod.rs:166-173 and tdx-guest tdvmcall.rs:80-88; "sti nop" is enable_local
    "tdx": "cli check sti ve veinfo sti nop rdif tdcall setrip cli iret",
    # candidate repairs: the VMM sees a pending interrupt before the guest can handle it
    "tdx_sti_tdcall": "cli check sti ve veinfo clr_r12 sti tdcall setrip cli iret",
    "tdx_masked": "cli check sti ve veinfo clr_r12 tdcall setrip iret",
    "tdx_direct": "cli check clr_r12 tdcall sti nop",
    # the same without the nop: the cli of the next round falls into the STI shadow
    "tdx_direct_tight": "cli check clr_r12 tdcall sti",
    # a repair that looks right but is not: only drop enable_local_if, so R12 becomes 1
    "tdx_no_enable": "cli check sti ve veinfo rdif tdcall setrip iret",
    # broken bare-metal waiters, to show the bare-metal result is not vacuous
    "bare_no_cli": "check sti hlt",
    "bare_nop": "cli check sti nop hlt",
}
PROGRAMS = {k: v.split() for k, v in PROGRAMS.items()}
assert all(op in OPS for p in PROGRAMS.values() for op in p)

# (handled, delivered, handled in timer mode)
EXPECT = {
    "bare": (True, True, True), "tdx": (False, True, True),
    "tdx_sti_tdcall": (True, True, True), "tdx_masked": (True, True, True),
    "tdx_direct": (True, True, True), "tdx_direct_tight": (True, False, True),
    "tdx_no_enable": (True, False, True),
    "bare_no_cli": (False, True, True), "bare_nop": (False, True, True),
}

State = namedtuple("State", "pc if_ shadow halt r12 cond dirty pend stack left tick")


def deliverable(s):
    return s.if_ and not s.shadow and any(s.pend) and s.halt != "vmm"


def waiter_step(prog, s):
    """One instruction of the waiter; returns (label, state)."""
    op = prog[s.pc]
    n = s._replace(pc=(s.pc + 1) % len(prog), shadow=False, tick=True)
    if op == "cli":
        n = n._replace(if_=False)
    elif op == "sti":
        n = n._replace(if_=True, shadow=not s.if_)
    elif op == "check":
        n = n._replace(dirty=False, pc=DONE if s.cond else n.pc)
    elif op == "hlt":
        n = n._replace(halt="cpu")
    elif op == "ve":  # HLT raises #VE; the interrupt gate clears IF, the saved IF is 1
        assert s.if_
        n = n._replace(if_=False)
    elif op == "rdif":
        n = n._replace(r12=not s.if_)
    elif op == "clr_r12":
        n = n._replace(r12=False)
    elif op == "tdcall":
        n = n._replace(halt="vmm")
    elif op == "iret":
        n = n._replace(if_=True)
    elif op not in ("nop", "veinfo", "setrip"):
        raise ValueError(op)
    return f"waiter:{op}", n


def cpu_steps(prog, s, prompt):
    """Steps the machine is obliged to take."""
    out = []
    can = deliverable(s)
    if can:
        for k, name in enumerate(("wake", "noise")):
            if s.pend[k]:
                pend = tuple(c and i != k for i, c in enumerate(s.pend))
                out.append((f"irq:enter({name})", s._replace(
                    pend=pend, if_=False, halt="no", stack=s.stack + (f"top_{name}",))))
    if s.halt == "vmm":
        # The VMM resumes the vCPU if an interrupt is pending and the guest said it is not blocked.
        if any(s.pend) and not s.r12:
            out.append(("vmm:resume", s._replace(halt="no")))
    elif s.halt == "no" and not (prompt and can):
        if s.stack:
            top, rest = s.stack[-1], s.stack[:-1]
            if top.startswith("top_"):  # top half
                out.append(("irq:top_half", s._replace(
                    stack=rest + ("bottom",), dirty=True, cond=s.cond or top == "top_wake")))
            elif top == "bottom":  # bottom half runs with interrupts on
                out.append(("irq:bottom_sti", s._replace(stack=rest + ("exit",), if_=True)))
            elif top == "exit":
                out.append(("irq:cli", s._replace(stack=rest + ("iret",), if_=False)))
            elif top == "iret":
                out.append(("irq:iret", s._replace(stack=rest, if_=True)))
            else:
                raise ValueError(top)
        elif s.pc != DONE:
            out.append(waiter_step(prog, s))
    return out


def arrivals(s, timer):
    if s.pc == DONE:
        return []
    out = []
    if s.left:
        out += [("arrive:wake", s._replace(left=s.left - 1, pend=(True, s.pend[1]))),
                ("arrive:noise", s._replace(left=s.left - 1, pend=(s.pend[0], True)))]
    if timer and s.tick:
        out.append(("arrive:tick", s._replace(tick=False, pend=(s.pend[0], True))))
    return out


def explore(variant, irqs, prompt=False, timer=False):
    prog = PROGRAMS[variant]
    init = State(0, True, False, "no", False, False, False, (False, False), (), irqs, True)
    parent, edges, queue = {init: None}, {}, deque([init])
    while queue:
        s = queue.popleft()
        cpu, env = cpu_steps(prog, s, prompt), arrivals(s, timer)
        edges[s] = (cpu, env)
        for label, n in cpu + env:
            if n not in parent:
                parent[n] = (s, label)
                queue.append(n)
        if len(parent) > LIMIT:
            raise SystemExit(json.dumps({"timeout": {"variant": variant, "states": len(parent)}}))
    return parent, edges


def stuck(edges, timer, owed, goal):
    """First state (in BFS order) where a <goal> step is owed and some maximal run never takes one.

    Such a run stops where nothing is obliged to happen, or loops without a <goal> step.
    """
    region = [s for s in edges if s.pc != DONE and owed(s)]
    for s in region:
        cpu, env = edges[s]
        if not cpu and not (timer and any(l == "arrive:tick" for l, _ in env)):
            return s, "stops"
    # No stop: a run can only avoid the goal by looping. Peel states whose successors all leave.
    inside = set(region)
    succ = {s: [n for l, n in edges[s][0] + edges[s][1] if not l.startswith(goal) and n in inside]
            for s in region}
    indeg = dict.fromkeys(region, 0)
    for ns in succ.values():
        for n in ns:
            indeg[n] += 1
    todo = [s for s in region if not indeg[s]]
    seen = 0
    while todo:
        s = todo.pop()
        seen += 1
        for n in succ[s]:
            indeg[n] -= 1
            if not indeg[n]:
                todo.append(n)
    if seen != len(region):
        return next(s for s in region if indeg[s]), "loops"
    return None


def trace(parent, s):
    out = []
    while parent[s]:
        s, label = parent[s]
        out.append(label)
    return out[::-1]


# property -> (when something is owed, the step that pays it)
PROPS = {"handled": (lambda s: s.dirty, "waiter:check"),
         "delivered": (lambda s: any(s.pend), "irq:enter")}


def check(variant, irqs, prop, prompt=False, timer=False):
    parent, edges = explore(variant, irqs, prompt, timer)
    bad = stuck(edges, timer, *PROPS[prop])
    r = {"variant": variant, "irqs": irqs, "property": prop, "prompt": prompt, "timer": timer,
         "states": len(parent), "holds": bad is None}
    if bad:
        r["how"], r["trace"] = bad[1], trace(parent, bad[0])
    return r


def arrival_table(variant):
    """One interrupt, delivered as soon as it can be: before which instruction is it lost?"""
    prog, rows = PROGRAMS[variant], []
    for at in range(len(prog)):
        s = State(0, True, False, "no", False, False, False, (False, False), (), 0, True)
        while s.pc != at:
            s = waiter_step(prog, s)[1]
        s = s._replace(pend=(True, False))
        for _ in range(1000):
            steps = cpu_steps(prog, s, True)
            if not steps:
                break
            assert len(steps) == 1
            s = steps[0][1]
        else:
            raise RuntimeError("no end")
        rows.append({"before": prog[at], "index": at, "lost": s.pc != DONE})
    return rows


def main():
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    ok = True
    print(json.dumps({"versions": VERSIONS, "max_irqs": top}))
    for v, (handled, delivered, timed) in EXPECT.items():
        for prompt in (False, True):
            props = [("handled", False, handled), ("handled", True, timed)]
            if prompt:  # otherwise a deliverable interrupt may be put off for ever
                props.append(("delivered", False, delivered))
            for prop, timer, want in props:
                for n in range(1, top + 1):
                    r = check(v, n, prop, prompt, timer)
                    r["expected"] = want
                    ok &= r["holds"] == want
                    if n > 1:
                        r.pop("trace", None)
                    print(json.dumps(r), flush=True)
    for v in ("bare", "tdx", "tdx_sti_tdcall", "tdx_masked", "tdx_direct"):
        print(json.dumps({"arrival_table": v, "rows": arrival_table(v)}))
    print(json.dumps({"all_as_expected": ok}))
    sys.exit(not ok)


if __name__ == "__main__":
    main()
