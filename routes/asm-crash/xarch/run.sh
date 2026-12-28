#!/bin/bash
# run.sh <kernel dir> [out dir]: (ONLY=<regex> boots only the matching cases) build xinit.rs for each target, pack one initramfs per arch and boot
# every case once. <kernel dir> holds riscv64.elf, aarch64.elf and loongarch64.elf.
# Needs rustc (nightly-2026-11-16 with the three bare-metal targets), cpio and the three qemu-system-*.
set -e
kd=$(realpath "$1"); out=$(realpath -m "${2:-out}"); here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"; cd "$out"
declare -A T=([riscv64]=riscv64imac-unknown-none-elf [aarch64]=aarch64-unknown-none-softfloat
              [loongarch64]=loongarch64-unknown-none-softfloat)
for a in riscv64 aarch64 loongarch64; do
  mkdir -p "root-$a"
  rustc +nightly-2026-11-16 --edition 2021 --target "${T[$a]}" -O -C panic=abort \
    -C relocation-model=static -C link-arg=--image-base=0x400000 -o "root-$a/init" "$here/xinit.rs"
  (cd "root-$a" && echo init | cpio -o -H newc --quiet) > "rd-$a.cpio"
done

# boot <name> <arch> <scenario> <extra qemu args...>
boot() {
  local n=$1 a=$2 s=$3; shift 3
  [[ $n =~ ${ONLY:-.} ]] || return 0
  local common=(-m 1G -smp 1 -no-reboot -display none -monitor none -chardev stdio,id=mux,signal=off
                -device virtconsole,chardev=mux -serial "file:$n.serial"
                -kernel "$kd/$a.elf" -initrd "rd-$a.cpio"
                -append "console=hvc0 earlycon loglevel=error init=/init -- $s")
  case $a in
    riscv64) timeout ${TO:-60} qemu-system-riscv64 -machine virt -device virtio-serial-device "${common[@]}" "$@" ;;
    aarch64) timeout ${TO:-60} qemu-system-aarch64 -machine virt,gic-version=3 -device virtio-serial-device "${common[@]}" "$@" ;;
    loongarch64) timeout ${TO:-60} qemu-system-loongarch64 -machine virt -device virtio-serial "${common[@]}" "$@" ;;
  esac > "$n.log" 2>&1 < /dev/null && rc=0 || rc=$?
  echo "R qemu-exit $rc" >> "$n.log"
  sed -i 's/\x1b\[[0-9;]*m//g' "$n.log" "$n.serial" 2>/dev/null || true
  printf '%-22s %s\n' "$n" "$(grep -a -E '^T |panic|exit' "$n.log" | tr '\n' '|' | cut -c1-300)"
}

# RISC-V: the default CPU, then one that supports only Sv39.
boot rv-hello      riscv64 hello  -cpu rv64,svpbmt=true,zkr=true
boot rv-futex      riscv64 futex  -cpu rv64,svpbmt=true,zkr=true
TO=30 boot rv-futexor riscv64 futexor -cpu rv64,svpbmt=true,zkr=true
boot rv-sv39       riscv64 hello  -cpu rv64,svpbmt=true,zkr=true,sv48=false,sv57=false
# Arm: the default CPU (no PAN), then one with PAN; the upper-half alias.
boot arm-hello     aarch64 hello  -cpu cortex-a72
boot arm-pan       aarch64 hello  -cpu max
boot arm-alias     aarch64 alias  -cpu cortex-a72
# LoongArch: the saved zero register.
boot la-hello      loongarch64 hello
boot la-sigctx     loongarch64 sigctx
