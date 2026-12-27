#!/bin/bash
# The model must verify; each mutant must be rejected.
cd "$(dirname "$0")"; V="$HOME/routes/verus-7c69201/verus-x86-linux/verus --crate-type=lib"; t=$(mktemp -d)
$V sched.rs 2>&1 | grep -vE "^$" | tail -30
sed 's/if self.on_cpu\[next\] { return false; }//' sched.rs > $t/no_flag_check.rs
sed 's/        self.on_cpu.set(next, true);$//' sched.rs > $t/flag_not_taken.rs
sed 's/let r = self.q.remove(0); self.q.push(r);/let r = self.q[0];/' sched.rs > $t/fifo_starves.rs
sed 's/ensures r == old(self).queue()\[0\], final/ensures final/; s/== old(self).queue().drop_first().push(r)/.len() == old(self).queue().len()/' sched.rs > $t/weak_contract.rs
for f in $t/*.rs; do (cd $t; $V $f 2>&1 | grep "verification results" | sed "s/^/$(basename $f .rs): /") & done; wait; rm -r $t
