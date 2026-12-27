# `range_lock` 公共基准的规约

被测代码是 [`range_lock_core.rs`](range_lock_core.rs), 各工具都从它出发.

抽象: 对列表 `L`, 拥有者 `o` 和偏移 `x`, `at(L, o, x)` 是 `L` 中属于 `o` 且覆盖 `x`
(`start <= x < end`) 的锁的类型, 没有则为 `None`.

不变量 `inv(L)`:

- I1: 每个区间满足 `start < end`.
- I2: 同一拥有者的锁在列表中连续排列.
- I3: 同一拥有者相邻的两把锁 `a`, `b` 满足 `a.end <= b.start`; 类型相同时 `a.end < b.start`.
- I4: 列表中没有类型为 `Unlock` 的锁.

要证明的性质, 前提是 `inv(L)`, `lock.start < lock.end`, `lock.type_ != Unlock`
(`unlock` 不要求最后一条), 且 `L.len() + 2` 不超过 `usize::MAX` (`Vec` 的容量限制):

- P1 (panic-free): `insert_lock_into_list` 与 `unlock` 终止, 不 panic, 不溢出.
- P2: 调用之后 `inv` 仍成立.
- P3 (功能): `insert` 之后, `at(L', o, x)` 在 `o == lock.owner && lock.start <= x < lock.end`
  时为 `Some(lock.type_)`, 其余与 `at(L, o, x)` 相同. `unlock` 同理, 区间内为 `None`.
