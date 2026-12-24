// SPDX-License-Identifier: MPL-2.0
// Probe derived from Asterinas OSTD 12374d133; see probes/cases.json.
#![no_std]
// Structs flattened to raw pointers; volatile copy replaced.
pub struct Rd { cursor: *const u8, end: *const u8 }
pub fn remain_ref(r: &Rd) -> usize { r.end.addr() - r.cursor.addr() }
pub fn remain_val(r: Rd) -> usize { r.end.addr() - r.cursor.addr() }
pub fn wrapping(p: *const u8, n: usize) -> *const u8 { p.wrapping_add(n) }
pub unsafe fn volatile_ld(p: *const u8) -> u8 { unsafe { p.read_volatile() } }
pub unsafe fn copy_overlap(d: *mut u8, s: *const u8, n: usize) { unsafe { core::ptr::copy(s, d, n) } }
pub unsafe fn read_flat(d: *mut u8, avail: usize, s: *const u8, remain: usize) -> usize {
    let copy_len = remain.min(avail);
    if copy_len == 0 { return 0; }
    unsafe { core::ptr::copy_nonoverlapping(s, d, copy_len) };
    copy_len
}
