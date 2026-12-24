#!/usr/bin/env bash
# Show how optimization interacts with inline asm. Exit 0 only if every
# observation recorded in README.md is reproduced.
W=${ANNEAL_EVAL:-$HOME/anneal-eval}; R=$(cd "$(dirname "$0")/.." && pwd)
export PATH=$HOME/.cargo/bin:$PATH RUSTUP_HOME=$W/rustup
T=$(mktemp -d "$W/asm-XXXX"); bad=0
rc() { rustup run nightly-2026-05-31 rustc -Awarnings "$@" || exit 2; }
check() { # description expected actual
  if [ "$2" = "$3" ]; then echo "ok   $1: $3"; else echo "DIFF $1: $3, expected $2"; bad=1; fi
}
for o in 0:false 3:true; do
  rc -Copt-level="${o%%:*}" "$R/asm/shared_ref.rs" -o "$T/ref${o%%:*}"
  check "shared_ref at -O${o%%:*}, x == 1" "${o#*:}" "$("$T/ref${o%%:*}")"
done
rc -Copt-level=3 --emit asm "$R/asm/nomem.rs" -o "$T/nomem.s"
for f in with_nomem:0 without_nomem:1 atomic_with_nomem:1; do
  body=$(sed -n "/^${f%%:*}:/,/retq/p" "$T/nomem.s")
  grep -q hlt <<<"$body" || { echo "no body for ${f%%:*}"; exit 2; }
  # shellcheck disable=SC2016
  check "${f%%:*}, stores of 1 before sti" "${f#*:}" "$(sed '/sti/q' <<<"$body" | grep -c 'movl[[:space:]]*\$1,')"
done
rc -Copt-level=3 --emit asm "$R/asm/boot_jump.rs" -o "$T/jump.s"
for f in const_entry:0 entry_in_rsi:1 fixed:0; do
  body=$(sed -n "/^${f%%:*}:/,/cfi_endproc/p" "$T/jump.s")
  grep -q jmp <<<"$body" || { echo "no body for ${f%%:*}"; exit 2; }
  # 1 if the jump target is read from rsi after rsi was overwritten
  check "${f%%:*}, entry point overwritten" "${f#*:}" \
    "$(sed -n '/,[[:space:]]*%rsi/,$p' <<<"$body" | grep -c '%rsi,[[:space:]]*%rax')"
done
rc -Copt-level=3 --emit asm "$R/asm/readonly.rs" -o "$T/readonly.s"
for f in with_readonly:0 without_readonly:2 volatile_with_readonly:2; do
  body=$(sed -n "/^${f%%:*}:/,/retq/p" "$T/readonly.s")
  grep -q '(%rdi)' <<<"$body" || { echo "no body for ${f%%:*}"; exit 2; }
  check "${f%%:*}, reads of buf kept" "${f#*:}" "$(grep -c '(%rsi)' <<<"$body")"
done
exit $bad
