#!/bin/bash
# run.sh <kernel elf> [out dir]: build the initramfs from init.c and boot the kernel once per scenario.
# Needs gcc, cpio, qemu-system-x86_64 with KVM. The disk image is only there because the
# kernel expects a virtio-blk device; its content does not matter.
set -e
k=$(realpath "$1"); out=$(realpath -m "${2:-out}"); here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out/root"; cd "$out"
gcc -static -O2 -o root/init "$here/init.c"
(cd root && echo init | cpio -o -H newc --quiet) > rd.cpio
for s in ok tls mxcsr xbv; do
  truncate -s 4M d.img
  RD=$out/rd.cpio bash "$here/vm.sh" "$k" "$s" d.img "$s.log" || true
  sed -i 's/\x1b\[[0-9;]*m//g' "$s.log"
  printf '%-6s %s\n' "$s" "$(grep -a -m1 -E 'T survived|Uncaught panic' "$s.log" || echo '(no result)')"
done
