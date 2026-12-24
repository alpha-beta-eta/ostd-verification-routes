#!/usr/bin/env python3
# SPDX-License-Identifier: MPL-2.0
"""Emulate OSTD's RISC-V assembly with Unicorn. Usage: run.py <harness ELF>

Exit 0 only if every observation recorded in README.md is reproduced.
"""
import struct
import sys

from unicorn import UC_ARCH_RISCV, UC_MODE_RISCV64, Uc
from unicorn import riscv_const as rv

ELF = open(sys.argv[1], "rb").read()
STOP, STACK, DATA = 0x3FF000, 0x808000, 0x801000


def symbols():
    shoff, shnum = struct.unpack_from("<Q", ELF, 40)[0], struct.unpack_from("<H", ELF, 60)[0]
    sections = [struct.unpack_from("<IIQQQQIIQQ", ELF, shoff + 64 * i) for i in range(shnum)]
    found = {}
    for section in sections:
        if section[1] == 2:  # SHT_SYMTAB
            names = sections[section[6]][4]
            for off in range(section[4], section[4] + section[5], 24):
                name, value = struct.unpack_from("<I4xQ", ELF, off)
                end = ELF.index(b"\0", names + name)
                found[ELF[names + name:end].decode()] = value
    return found


def machine():
    uc = Uc(UC_ARCH_RISCV, UC_MODE_RISCV64)
    uc.mem_map(0, 0x400000)
    uc.mem_map(0x800000, 0x10000)
    phoff, phnum = struct.unpack_from("<Q", ELF, 32)[0], struct.unpack_from("<H", ELF, 56)[0]
    for i in range(phnum):
        kind, _, off, vaddr, _, size = struct.unpack_from("<IIQQQQ", ELF, phoff + 56 * i)
        if kind == 1:  # PT_LOAD
            uc.mem_write(vaddr, ELF[off:off + size])
    uc.reg_write(rv.UC_RISCV_REG_SP, STACK)
    uc.reg_write(rv.UC_RISCV_REG_RA, STOP)
    return uc


def run(uc, start):
    uc.emu_start(start, STOP, count=1000)
    assert uc.reg_read(rv.UC_RISCV_REG_PC) == STOP, "did not return"


def call(function, args, value):
    """Return (result, word at DATA) with `value` stored at DATA and DATA + 16."""
    uc = machine()
    for address in (DATA, DATA + 16):
        uc.mem_write(address, struct.pack("<I", value))
    for register, arg in zip((rv.UC_RISCV_REG_A0, rv.UC_RISCV_REG_A1, rv.UC_RISCV_REG_A2), args):
        uc.reg_write(register, arg)
    run(uc, SYM[function])
    return uc.reg_read(rv.UC_RISCV_REG_A0), struct.unpack("<I", uc.mem_read(DATA, 4))[0]


def kernel_trap(gp):
    uc = machine()
    uc.reg_write(rv.UC_RISCV_REG_GP, gp)
    uc.reg_write(rv.UC_RISCV_REG_SSCRATCH, 0)
    uc.reg_write(rv.UC_RISCV_REG_SSTATUS, 1 << 8)  # SPP: from the kernel
    uc.reg_write(rv.UC_RISCV_REG_SEPC, STOP)
    values = set()
    uc.hook_add(4, lambda u, *_: values.add(u.reg_read(rv.UC_RISCV_REG_GP)))  # UC_HOOK_CODE
    run(uc, SYM["trap_entry"])
    assert 0x2222 in values, "the handler did not run"
    return uc.reg_read(rv.UC_RISCV_REG_GP)


def check(what, expected, actual):
    global bad
    shown = " ".join(hex(x) for x in actual)
    print("ok  " if expected == actual else "DIFF", what + ":", shown)
    bad |= expected != actual


SYM, bad = symbols(), False
PAGE_FAULT = 2**64 - 1
check("load of 0xffffffff", (0xFFFFFFFF,), call("do_load", (DATA,), 0xFFFFFFFF)[:1])
for old, result in ((5, 5), (0x80000000, 0xFFFFFFFF80000000), (0xFFFFFFFF, PAGE_FAULT)):
    check(f"cmpxchg {old:#x} -> 7, result and memory", (result, 7),
          call("do_cas", (DATA, DATA + 16, 7), old))
check("gp after a kernel trap whose handler set it to 0x2222", (0x1111,), (kernel_trap(0x1111),))
sys.exit(bad)
