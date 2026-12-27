#!/usr/bin/env python3
# Writes mutants of range_lock_flux_rw.rs into mutants/. R = should be rejected (P1, I1, I4 or a
# range spec is broken); A = only I2/I3/P3 is broken, so Flux is expected to accept it.
s = open("range_lock_flux_rw.rs", encoding="utf-8").read()
M = {
 "R1_overlap_boundary": ("if self.start >= other.end ||", "if self.start > other.end ||", 1),
 "R2_loop_guard": ("if next_idx >= list.len()", "if next_idx > list.len()", 1),
 "R3_swap_arms": ("next_lock.set_start(pre_lock.end());\n                        right", "next_lock.set_end(pre_lock.start());\n                        right", 1),
 "R4_remove_next": ("list.remove(idx);", "list.remove(idx + 1);", 1),
 "R5_push_unlock": ("list.push(lock.clone());", "list.push(RangeLock::new(lock.owner(), RangeLockType::Unlock, lock.range()));", 1),
 "R6_wrong_order": ("else if next_lock.end() < pre_lock.start()", "else if next_lock.end() < pre_lock.end()", 1),
 "R7_disjoint_test": ("else if next_lock.end() <= pre_lock.start()", "else if next_lock.end() < pre_lock.start()", 1),
 "A1_no_adjacent_merge": ("if pre_lock.end() < next_lock.start()", "if pre_lock.end() <= next_lock.start()", 1),
 "A2_skip_after_remove": ("skipped = idx;", "skipped = idx + 1;", 1),
 "A3_wrong_cut": ("existing_lock.set_end(lock.start());\n                list[idx] = existing_lock.clone();\n                skipped", "existing_lock.set_end(lock.end());\n                list[idx] = existing_lock.clone();\n                skipped", 1),
}
for k, (a, b, n) in M.items():
    assert s.count(a) == n, (k, s.count(a))
    open(f"mutants/{k}.rs", "w", encoding="utf-8", newline="\n").write(s.replace(a, b))
