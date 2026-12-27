#!/bin/bash
# vm.sh <kernel elf> <scenario> <image> <log>: boot Asterinas once. Modifies <image>.
timeout ${T:-40} qemu-system-x86_64 -accel kvm -cpu host -m 1G -smp 1 -machine q35,kernel-irqchip=split \
  -nodefaults -nographic -no-reboot -display none \
  -chardev stdio,id=mux,signal=off -device virtio-serial-pci,disable-legacy=on,disable-modern=off \
  -device virtconsole,chardev=mux -serial file:"$4.serial" \
  -device isa-debug-exit,iobase=0xf4,iosize=0x04 \
  -kernel "$1" -initrd ${RD:-~/routes/night/q/w/initramfs.cpio} \
  -append "console=hvc0 earlycon loglevel=error init=/init -- $2" \
  -drive if=none,format=raw,id=d0,file="$3" \
  -device virtio-blk-pci,drive=d0,serial=vexfat,disable-legacy=on,disable-modern=off \
  > "$4" 2>&1 < /dev/null
echo "R qemu-exit $?" >> "$4"
