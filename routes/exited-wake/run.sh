#!/bin/bash
# run.sh <asterinas checkout> <work dir> <log dir>: build the client kernel in the work dir
# (release and dev) and boot each scenario once. cargo-osdk must be the one of that checkout,
# installed with OSDK_LOCAL_DEV=1.
set -e
here=$(cd "$(dirname "$0")" && pwd); a=$(realpath "$1"); w=$2; out=$(realpath -m "$3")
rev=$(git -C "$a" rev-parse HEAD)
[ "$rev" = 2912c53908ad0e910fa7659f3b4ba1cc6b1a2d0e ] || { echo "unknown asterinas revision $rev"; exit 1; }
[ -z "$(git -C "$a" status --porcelain)" ] || { echo "$a has local changes"; exit 1; }
mkdir -p "$w/src" "$out"; cd "$w"
cp "$here/kernel/src/lib.rs" src/; sed "s#@ASTERINAS@#$a#" "$here/kernel/Cargo.toml" > Cargo.toml
cp "$a/rust-toolchain.toml" .
printf 'project_type = "kernel"\n[boot]\nmethod = "vmm-direct"\n[qemu]\nargs = ""\n' > OSDK.toml
for p in release dev; do
  cargo osdk build $([ $p = release ] && echo --release) > "build-$p.log" 2>&1 || { tail -20 "build-$p.log"; exit 1; }
  cp target/osdk/exited-wake-osdk-bin.elf "$p.elf"
done
boot() { # <profile> <scenario>
  local l="$out/$1-$2.log" rc=0
  timeout 20 qemu-system-x86_64 -accel kvm -cpu host -m 1G -smp 1 -machine q35,kernel-irqchip=split \
    -nodefaults -no-reboot -display none -serial stdio -device isa-debug-exit,iobase=0xf4,iosize=0x04 \
    -kernel "$1.elf" -append "earlycon wake=$2" < /dev/null > "$l.raw" 2>&1 || rc=$?
  { sed 's/\x1b\[[0-9;?]*[a-zA-Z]//g; s/\r//g' "$l.raw"; printf "\nR qemu-exit %s\n" "$rc"; } > "$l"; rm "$l.raw"
}
for p in release dev; do for s in drop forget cycle; do boot $p $s & done; done; wait
for p in release dev; do for s in drop forget cycle; do
  echo "== $p $s"; grep -E '^T |panicked|panic!|unreachable|^R ' "$out/$p-$s.log" || true
done; done
