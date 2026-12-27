// SPDX-License-Identifier: MPL-2.0
//! Shared model: byte memory, register save/restore lists, and the linear
//! token through which exec stubs see a CPU's state.
use vstd::prelude::*;

verus! {

/// Memory this CPU may access, by virtual address. The domain is what the
/// caller owns (as in separation logic), not everything that is mapped.
pub type Mem = IMap<int, u8>;

/// The linear token for a CPU whose abstract state is `S`. Trusted: whoever
/// holds it is the only one describing this CPU.
#[verifier::external_body]
#[verifier::reject_recursive_types(S)]
pub tracked struct Token<S> {
    _p: core::marker::PhantomData<S>,
}

impl<S> View for Token<S> {
    type V = S;

    uninterp spec fn view(&self) -> S;
}

/// Little-endian read of `n` bytes at `a`.
pub open spec fn rd(m: Mem, a: int, n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { m[a] as nat + 256 * rd(m, a + 1, (n - 1) as nat) }
}

/// Little-endian write of the low `n` bytes of `v` at `a`.
pub open spec fn wr(m: Mem, a: int, n: nat, v: nat) -> Mem
    decreases n,
{
    if n == 0 { m } else { wr(m.insert(a, (v % 256) as u8), a + 1, (n - 1) as nat, v / 256) }
}

pub open spec fn pow256(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 256 * pow256((n - 1) as nat) }
}

/// The caller owns `[a, a + n)`.
pub open spec fn owns(m: Mem, a: int, n: int) -> bool {
    forall|i: int| a <= i < a + n ==> #[trigger] m.dom().contains(i)
}

/// `m2` differs from `m` only inside `[a, a + n)`, and owns the same bytes.
pub open spec fn mem_frame(m: Mem, m2: Mem, a: int, n: int) -> bool {
    &&& m2.dom() == m.dom()
    &&& forall|i: int| !(a <= i < a + n) ==> #[trigger] m2[i] == m[i]
}

pub proof fn wr_at(m: Mem, a: int, n: nat, v: nat)
    ensures
        forall|i: int| !(a <= i < a + n) ==> #[trigger] wr(m, a, n, v)[i] == m[i],
        owns(m, a, n as int) ==> wr(m, a, n, v).dom() =~= m.dom(),
    decreases n,
{
    if n > 0 {
        let m1 = m.insert(a, (v % 256) as u8);
        wr_at(m1, a + 1, (n - 1) as nat, v / 256);
        assert forall|i: int| !(a <= i < a + n) implies #[trigger] wr(m, a, n, v)[i] == m[i] by {
            assert(wr(m1, a + 1, (n - 1) as nat, v / 256)[i] == m1[i]);
        }
        if owns(m, a, n as int) {
            assert(m.dom().contains(a));
            assert(m1.dom() =~= m.dom());
            assert(owns(m1, a + 1, n - 1));
        }
    }
}

pub proof fn rd_eq(m: Mem, m2: Mem, a: int, n: nat)
    requires
        forall|i: int| a <= i < a + n ==> #[trigger] m2[i] == m[i],
    ensures
        rd(m2, a, n) == rd(m, a, n),
    decreases n,
{
    if n > 0 {
        assert(m2[a] == m[a]);
        rd_eq(m, m2, a + 1, (n - 1) as nat);
    }
}

pub proof fn rd_bound(m: Mem, a: int, n: nat)
    ensures
        rd(m, a, n) < pow256(n),
    decreases n,
{
    if n > 0 {
        rd_bound(m, a + 1, (n - 1) as nat);
    }
}

pub proof fn rd_wr_same(m: Mem, a: int, n: nat, v: nat)
    requires
        v < pow256(n),
    ensures
        rd(wr(m, a, n, v), a, n) == v,
    decreases n,
{
    if n > 0 {
        let m1 = m.insert(a, (v % 256) as u8);
        assert(v / 256 < pow256((n - 1) as nat)) by (nonlinear_arith)
            requires v < 256 * pow256((n - 1) as nat);
        rd_wr_same(m1, a + 1, (n - 1) as nat, v / 256);
        wr_at(m1, a + 1, (n - 1) as nat, v / 256);
        assert(wr(m, a, n, v)[a] == m1[a]);
    }
}

pub proof fn rd_wr_other(m: Mem, a: int, n: nat, v: nat, b: int, k: nat)
    requires
        b + k <= a || a + n <= b,
    ensures
        rd(wr(m, a, n, v), b, k) == rd(m, b, k),
{
    wr_at(m, a, n, v);
    rd_eq(m, wr(m, a, n, v), b, k);
}

pub proof fn pow256_values()
    ensures
        pow256(1) == 0x100,
        pow256(2) == 0x1_0000,
        pow256(4) == 0x1_0000_0000,
        pow256(8) == 0x1_0000_0000_0000_0000,
{
    reveal_with_fuel(pow256, 9);
}

pub open spec fn rd64(m: Mem, a: int) -> u64 {
    rd(m, a, 8) as u64
}

pub open spec fn wr64(m: Mem, a: int, v: u64) -> Mem {
    wr(m, a, 8, v as nat)
}

pub proof fn rd64_wr64(m: Mem, a: int, v: u64, b: int)
    ensures
        rd64(wr64(m, a, v), a) == v,
        b + 8 <= a || a + 8 <= b ==> rd64(wr64(m, a, v), b) == rd64(m, b),
{
    pow256_values();
    rd_wr_same(m, a, 8, v as nat);
    if b + 8 <= a || a + 8 <= b {
        rd_wr_other(m, a, 8, v as nat, b, 8);
    }
}

/// `[a, a + n)` and `[b, b + k)` do not overlap.
pub open spec fn apart(a: int, n: int, b: int, k: int) -> bool {
    a + n <= b || b + k <= a
}

/// `wr64` inside a range we own: value, frame and domain in one step.
pub proof fn wr64_ok(m: Mem, a: int, v: u64)
    requires
        owns(m, a, 8),
    ensures
        rd64(wr64(m, a, v), a) == v,
        mem_frame(m, wr64(m, a, v), a, 8),
{
    rd64_wr64(m, a, v, a);
    wr_at(m, a, 8, v as nat);
}

pub proof fn rd64_frame(m: Mem, m2: Mem, a: int, n: int, b: int)
    requires
        forall|i: int| !(a <= i < a + n) ==> #[trigger] m2[i] == m[i],
        apart(a, n, b, 8),
    ensures
        rd64(m2, b) == rd64(m, b),
{
    rd_eq(m, m2, b, 8);
}

pub proof fn owns_sub(m: Mem, m2: Mem, a: int, n: int, b: int, k: int)
    requires
        owns(m, a, n),
        m2.dom() == m.dom(),
        a <= b && b + k <= a + n,
    ensures
        owns(m2, b, k),
{
    assert forall|i: int| b <= i < b + k implies #[trigger] m2.dom().contains(i) by {
        assert(m.dom().contains(i));
    }
}

// ---- runs of 64-bit register saves and restores ----

/// One `(register, byte offset)` per store or load instruction, in order.
pub type Slots = Seq<(int, int)>;

/// Stores `x[r]` at `base + off` for each slot, in order.
pub open spec fn save_regs(m: Mem, base: int, x: IMap<int, u64>, l: Slots) -> Mem
    decreases l.len(),
{
    if l.len() == 0 {
        m
    } else {
        wr64(save_regs(m, base, x, l.drop_last()), base + l.last().1, x[l.last().0])
    }
}

/// Loads each slot's register from `base + off`, in order.
pub open spec fn load_regs(x: IMap<int, u64>, m: Mem, base: int, l: Slots) -> IMap<int, u64>
    decreases l.len(),
{
    if l.len() == 0 {
        x
    } else {
        load_regs(x, m, base, l.drop_last()).insert(l.last().0, rd64(m, base + l.last().1))
    }
}

/// Slots do not overlap, name distinct registers, and lie in `[0, size)`.
pub open spec fn slots_ok(l: Slots, size: int) -> bool {
    &&& forall|i: int| 0 <= i < l.len() ==> 0 <= #[trigger] l[i].1 && l[i].1 + 8 <= size
    &&& forall|i: int, j: int|
        0 <= i < j < l.len() ==> (#[trigger] l[i]).0 != (#[trigger] l[j]).0 && (l[i].1 + 8 <= l[j].1
            || l[j].1 + 8 <= l[i].1)
}

pub open spec fn holds_regs(m: Mem, base: int, x: IMap<int, u64>, l: Slots) -> bool {
    forall|i: int| 0 <= i < l.len() ==> rd64(m, base + (#[trigger] l[i]).1) == x[l[i].0]
}

pub open spec fn in_slots(l: Slots, r: int) -> bool {
    exists|i: int| 0 <= i < l.len() && (#[trigger] l[i]).0 == r
}

pub proof fn save_ok(m: Mem, base: int, x: IMap<int, u64>, l: Slots, size: int)
    requires
        slots_ok(l, size),
    ensures
        holds_regs(save_regs(m, base, x, l), base, x, l),
        forall|i: int|
            !(base <= i < base + size) ==> #[trigger] save_regs(m, base, x, l)[i] == m[i],
        owns(m, base, size) ==> save_regs(m, base, x, l).dom() =~= m.dom(),
    decreases l.len(),
{
    if l.len() > 0 {
        let p = l.drop_last();
        let m1 = save_regs(m, base, x, p);
        assert forall|i: int, j: int| 0 <= i < j < p.len() implies (#[trigger] p[i]).0
            != (#[trigger] p[j]).0 && (p[i].1 + 8 <= p[j].1 || p[j].1 + 8 <= p[i].1) by {
            assert(p[i] == l[i] && p[j] == l[j]);
        }
        assert forall|i: int| 0 <= i < p.len() implies 0 <= #[trigger] p[i].1 && p[i].1 + 8
            <= size by {
            assert(p[i] == l[i]);
        }
        save_ok(m, base, x, p, size);
        let last = l[l.len() - 1];
        let m2 = save_regs(m, base, x, l);
        assert(m2 == wr64(m1, base + last.1, x[last.0]));
        wr_at(m1, base + last.1, 8, x[last.0] as nat);
        assert forall|i: int| 0 <= i < l.len() implies rd64(m2, base + (#[trigger] l[i]).1)
            == x[l[i].0] by {
            rd64_wr64(m1, base + last.1, x[last.0], base + l[i].1);
            if i < p.len() {
                assert(p[i] == l[i]);
                assert(l[i].1 + 8 <= last.1 || last.1 + 8 <= l[i].1);
            }
        }
        assert forall|i: int| !(base <= i < base + size) implies #[trigger] m2[i] == m[i] by {
            assert(m1[i] == m[i]);
        }
        if owns(m, base, size) {
            assert(owns(m1, base + last.1, 8)) by {
                assert forall|i: int| base + last.1 <= i < base + last.1 + 8 implies
                    #[trigger] m1.dom().contains(i) by {
                    assert(m.dom().contains(i));
                }
            }
        }
    }
}

pub proof fn load_ok(x: IMap<int, u64>, m: Mem, base: int, l: Slots, size: int)
    requires
        slots_ok(l, size),
    ensures
        forall|i: int|
            0 <= i < l.len() ==> load_regs(x, m, base, l)[(#[trigger] l[i]).0] == rd64(
                m,
                base + l[i].1,
            ),
        forall|r: int| !in_slots(l, r) ==> #[trigger] load_regs(x, m, base, l)[r] == x[r],
    decreases l.len(),
{
    if l.len() > 0 {
        let p = l.drop_last();
        assert forall|i: int, j: int| 0 <= i < j < p.len() implies (#[trigger] p[i]).0
            != (#[trigger] p[j]).0 && (p[i].1 + 8 <= p[j].1 || p[j].1 + 8 <= p[i].1) by {
            assert(p[i] == l[i] && p[j] == l[j]);
        }
        assert forall|i: int| 0 <= i < p.len() implies 0 <= #[trigger] p[i].1 && p[i].1 + 8
            <= size by {
            assert(p[i] == l[i]);
        }
        load_ok(x, m, base, p, size);
        let last = l[l.len() - 1];
        assert forall|i: int| 0 <= i < l.len() implies load_regs(x, m, base, l)[(#[trigger] l[i]).0]
            == rd64(m, base + l[i].1) by {
            if i < p.len() {
                assert(p[i] == l[i]);
                assert(l[i].0 != last.0);
            }
        }
        assert forall|r: int| !in_slots(l, r) implies #[trigger] load_regs(x, m, base, l)[r]
            == x[r] by {
            if last.0 == r {
                assert(l[l.len() - 1].0 == r);
                assert(in_slots(l, r));
            }
            if in_slots(p, r) {
                let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).0 == r;
                assert(p[i] == l[i]);
                assert(in_slots(l, r));
            }
            assert(load_regs(x, m, base, p)[r] == x[r]);
        }
    }
}

/// Only the listed registers may differ. This is the compiler's contract: the
/// set must be covered by the operands and clobbers of the `asm!`.
pub open spec fn only_regs(x: IMap<int, u64>, x2: IMap<int, u64>, allowed: ISet<int>) -> bool {
    forall|r: int| !allowed.contains(r) ==> #[trigger] x2[r] == x[r]
}

// ---- faulting accesses to kernel or user memory ----

/// The end of the user half of the address space.
pub uninterp spec fn max_user() -> int;

/// Every supported architecture keeps user addresses in the lower half.
#[verifier::external_body]
pub proof fn axiom_max_user()
    ensures
        0 < max_user() <= 0x8000_0000_0000_0000,
{
}

pub open spec fn is_user(a: int, n: int) -> bool {
    0 <= a && a + n <= max_user()
}

/// Kernel-half memory that is mapped but not exclusively ours: MMIO, or frames
/// also mapped by users or devices. Accesses never fault, but the contents may
/// change at any time.
pub uninterp spec fn mapped_shared(a: int, n: int) -> bool;

pub open spec fn is_shared(a: int, n: int) -> bool {
    a >= max_user() && mapped_shared(a, n)
}

/// A range the `*_fallible` functions may touch: kernel memory we own (never
/// faults, contents known), shared kernel memory (never faults, contents
/// unknown), or user memory (may fault, contents unknown).
pub open spec fn accessible(m: Mem, a: int, n: int) -> bool {
    owns(m, a, n) || is_shared(a, n) || is_user(a, n)
}

/// Only an access to such an address can end in the exception-table fixup.
pub open spec fn may_fault(a: int) -> bool {
    0 <= a < max_user()
}

/// We own no user memory, so the two cases above are disjoint.
pub open spec fn no_user_owned(m: Mem) -> bool {
    forall|i: int| #[trigger] m.dom().contains(i) ==> i >= max_user()
}

/// Memory after `k` bytes were copied. `obs(j)` is the byte the j-th load saw.
pub open spec fn copied(m: Mem, dst: int, k: nat, obs: spec_fn(int) -> u8) -> Mem
    decreases k,
{
    if k == 0 {
        m
    } else {
        store_byte(copied(m, dst, (k - 1) as nat, obs), dst + k - 1, obs(k - 1))
    }
}

/// A store to memory we do not own (user memory) has no effect we can describe.
pub open spec fn store_byte(m: Mem, a: int, v: u8) -> Mem {
    if m.dom().contains(a) { m.insert(a, v) } else { m }
}

/// The observed bytes agree with memory wherever we own the source.
pub open spec fn obs_ok(m: Mem, dst: int, src: int, n: nat, obs: spec_fn(int) -> u8) -> bool {
    forall|j: int| 0 <= j < n && #[trigger] m.dom().contains(src + j) ==> obs(j) == copied(
        m,
        dst,
        j as nat,
        obs,
    )[src + j]
}

pub proof fn copied_ok(m: Mem, dst: int, k: nat, obs: spec_fn(int) -> u8)
    ensures
        copied(m, dst, k, obs).dom() =~= m.dom(),
        forall|i: int| !(dst <= i < dst + k) ==> #[trigger] copied(m, dst, k, obs)[i] == m[i],
        forall|i: int|
            dst <= i < dst + k && m.dom().contains(i) ==> #[trigger] copied(m, dst, k, obs)[i]
                == obs(i - dst),
    decreases k,
{
    if k > 0 {
        copied_ok(m, dst, (k - 1) as nat, obs);
        if m.dom().contains(dst + k - 1) {
            assert(copied(m, dst, (k - 1) as nat, obs).dom().contains(dst + k - 1));
        }
    }
}

pub open spec fn disjoint(a: int, b: int, n: int) -> bool {
    a + n <= b || b + n <= a
}

// ---- arrays of equal-width cells (FPU registers, page table entries) ----

/// Stores `f[0..k]` as `w`-byte cells at `base`, in order.
pub open spec fn save_arr(m: Mem, base: int, w: nat, f: IMap<int, nat>, k: nat) -> Mem
    decreases k,
{
    if k == 0 {
        m
    } else {
        wr(save_arr(m, base, w, f, (k - 1) as nat), base + (k - 1) * w, w, f[k - 1])
    }
}

pub open spec fn holds_arr(m: Mem, base: int, w: nat, f: IMap<int, nat>, k: nat) -> bool {
    forall|i: int| #![trigger f[i]] 0 <= i < k ==> rd(m, base + i * w, w) == f[i]
}

pub open spec fn cells_fit(w: nat, f: IMap<int, nat>, k: nat) -> bool {
    forall|i: int| 0 <= i < k ==> #[trigger] f[i] < pow256(w)
}

pub proof fn save_arr_ok(m: Mem, base: int, w: nat, f: IMap<int, nat>, k: nat)
    requires
        cells_fit(w, f, k),
    ensures
        holds_arr(save_arr(m, base, w, f, k), base, w, f, k),
        forall|i: int|
            !(base <= i < base + k * w) ==> #[trigger] save_arr(m, base, w, f, k)[i] == m[i],
        owns(m, base, (k * w) as int) ==> save_arr(m, base, w, f, k).dom() =~= m.dom(),
    decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        save_arr_ok(m, base, w, f, j);
        let m1 = save_arr(m, base, w, f, j);
        let a = base + j * w;
        assert(k * w == j * w + w) by (nonlinear_arith)
            requires k == j + 1;
        assert(j * w >= 0) by (nonlinear_arith);
        assert(f[j as int] < pow256(w));
        rd_wr_same(m1, a, w, f[j as int]);
        wr_at(m1, a, w, f[j as int]);
        let m2 = save_arr(m, base, w, f, k);
        assert(m2 == wr(m1, a, w, f[j as int]));
        assert forall|i: int| #![trigger f[i]] 0 <= i < k implies rd(m2, base + i * w, w)
            == f[i] by {
            if i < j {
                assert(i * w + w <= j * w) by (nonlinear_arith)
                    requires i + 1 <= j;
                rd_wr_other(m1, a, w, f[j as int], base + i * w, w);
            }
        }
        assert forall|i: int| !(base <= i < base + k * w) implies #[trigger] m2[i] == m[i] by {
            assert(m1[i] == m[i]);
        }
        if owns(m, base, (k * w) as int) {
            assert(owns(m, base, (j * w) as int));
            assert forall|i: int| a <= i < a + w implies #[trigger] m1.dom().contains(i) by {
                assert(m.dom().contains(i));
            }
        }
    }
}

/// `f[0..k]` after loading them from `w`-byte cells at `base`.
pub open spec fn load_arr(f: IMap<int, nat>, m: Mem, base: int, w: nat, k: nat) -> IMap<int, nat> {
    IMap::new(
        |i: int| f.dom().contains(i) || 0 <= i < k,
        |i: int| if 0 <= i < k { rd(m, base + i * w, w) } else { f[i] },
    )
}

// ---- byte runs ----

/// Bytes `[a, a + n)` set to `v`.
pub open spec fn fill(m: Mem, a: int, n: nat, v: u8) -> Mem
    decreases n,
{
    if n == 0 { m } else { fill(m, a, (n - 1) as nat, v).insert(a + n - 1, v) }
}

pub proof fn fill_ok(m: Mem, a: int, n: nat, v: u8)
    ensures
        forall|i: int| a <= i < a + n ==> #[trigger] fill(m, a, n, v)[i] == v,
        forall|i: int| !(a <= i < a + n) ==> #[trigger] fill(m, a, n, v)[i] == m[i],
        owns(m, a, n as int) ==> fill(m, a, n, v).dom() =~= m.dom(),
    decreases n,
{
    if n > 0 {
        fill_ok(m, a, (n - 1) as nat, v);
        if owns(m, a, n as int) {
            assert(m.dom().contains(a + n - 1));
        }
    }
}

} // verus!
