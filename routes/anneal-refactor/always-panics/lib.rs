// SPDX-License-Identifier: MPL-2.0
#![no_std]
#![allow(unconditional_panic)]
// Panics on every call (index out of bounds). Used to see what "verified" says
// about panics under the default `panic=unwind`.
pub fn always_panics() -> u8 {
    let a = [0u8];
    a[1]
}
