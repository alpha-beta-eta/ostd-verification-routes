// Partial correctness only: a diverging function satisfies any postcondition.
#[flux_rs::sig(fn() -> usize{v: false})]
pub fn f() -> usize { loop {} }
