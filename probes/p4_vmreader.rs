// SPDX-License-Identifier: MPL-2.0
// Probe derived from Asterinas OSTD 12374d133; see probes/cases.json.
#![no_std]
#![feature(core_intrinsics)]
#![allow(internal_features)]
use core::marker::PhantomData;
pub enum Fallible {} pub enum Infallible {}
pub struct VmReader<'a, Fallibility = Fallible> { cursor: *const u8, end: *const u8, phantom: PhantomData<(&'a [u8], Fallibility)> }
pub struct VmWriter<'a, Fallibility = Fallible> { cursor: *mut u8, end: *mut u8, phantom: PhantomData<(&'a mut [u8], Fallibility)> }
pub unsafe trait Memcpy<Src> { type Result; unsafe fn memcpy(dst: *mut u8, src: *const u8, len: usize) -> Self::Result; }
unsafe impl Memcpy<Infallible> for Infallible { type Result = ();
    unsafe fn memcpy(dst: *mut u8, src: *const u8, len: usize) { unsafe { core::intrinsics::volatile_copy_memory(dst, src, len) }; } }
pub unsafe fn memcpy<Dst: Memcpy<Src>, Src>(dst: *mut u8, src: *const u8, len: usize) -> Dst::Result { unsafe { Dst::memcpy(dst, src, len) } }
impl<F> VmReader<'_, F> { pub fn remain(&self) -> usize { self.end.addr() - self.cursor.addr() } }
impl<F> VmWriter<'_, F> { pub fn avail(&self) -> usize { self.end.addr() - self.cursor.addr() } }
impl<'a> VmReader<'a, Infallible> {
    pub fn read(&mut self, writer: &mut VmWriter<'_, Infallible>) -> usize {
        let copy_len = self.remain().min(writer.avail());
        if copy_len == 0 { return 0; }
        unsafe { memcpy::<Infallible, Infallible>(writer.cursor, self.cursor, copy_len) };
        self.cursor = self.cursor.wrapping_add(copy_len);
        writer.cursor = writer.cursor.wrapping_add(copy_len);
        copy_len
    }
}
