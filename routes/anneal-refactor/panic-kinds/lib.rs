#![no_std]
pub fn f_assert(x: usize) -> usize { assert!(x < 4); x }
pub fn f_assert_msg(x: usize) -> usize { assert!(x < 4, "bad"); x }
pub fn f_panic() -> usize { panic!("no") }
pub fn f_unwrap(x: Option<usize>) -> usize { x.unwrap() }
pub fn f_div(a: usize, b: usize) -> usize { a / b }
