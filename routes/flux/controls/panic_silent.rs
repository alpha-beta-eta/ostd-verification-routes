// No annotation: which panics does Flux report without -Fno-panic?
pub fn p(x: u32) -> u32 { if x > 3 { panic!("boom {x}") } x }
pub fn a(x: u32) -> u32 { assert!(x < 3); x }
pub fn a2(x: u32) -> u32 { assert!(x < 3, "x = {x}"); x }
pub fn u(x: u32) -> u32 { if x > 3 { unreachable!() } x }
pub fn ins(v: &mut Vec<u8>) { v.insert(7, 1) }
