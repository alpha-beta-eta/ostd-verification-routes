#!/usr/bin/env python3
# usage: jhash.py <verbatim jhash lib.rs> <out>. Adds one inference hint and nothing else.
import sys
s = open(sys.argv[1], encoding="utf-8").read()
q = """#![cfg_attr(flux, flux::defs {
    qualifier Rest(index: int, length: int, n: int) { index + length <= n }
})]
"""
assert s.count("#![no_std]\n") == 1
open(sys.argv[2], "w", encoding="utf-8", newline="\n").write(s.replace("#![no_std]\n", "#![no_std]\n" + q))
