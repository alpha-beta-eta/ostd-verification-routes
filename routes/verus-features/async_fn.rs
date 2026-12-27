use vstd::prelude::*;
verus! { pub async fn g() -> (r: u8) ensures r == 1 { 1 } }
