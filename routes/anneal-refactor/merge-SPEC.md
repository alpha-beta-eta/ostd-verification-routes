# Task specification: FileRange::merge
Write s1,e1 for the fields of `self` on entry, s2,e2 for the fields of `other`. For EVERY valid
argument pair (no precondition, `start < end` is NOT assumed):
1. No UB and no panic; the function terminates.
2. If e1 < s2 or e2 < s1: returns Err(()), and `*self` is unchanged.
3. Otherwise: returns Ok(c); afterwards self.start = min(s1,s2), self.end = max(e1,e2);
   c = Expanded if s2 < s1 or e2 > e1, and c = Same otherwise.
4. Nothing else changes: `*other` (and, where the tool can say so, all other caller memory) is unchanged.
