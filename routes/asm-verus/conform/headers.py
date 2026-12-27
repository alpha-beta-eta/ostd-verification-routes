"""headers.py: the four data-only sites. The .S file is assembled, linked at made-up symbol addresses, and its
bytes are compared with the (size, value) list of the spec."""
import re, sys
from harness import *

ROOT = OSTD.parent.parent
SYM = {'__multiboot_boot': 0x8001234, '__pvh_boot': 0x8005678, '__executable_size': 0x7654321, 'entry_efi_handover_offset32': 0x345678}
Y = f"HdrSyms {{ init_size: {SYM['__executable_size']}u32, handover: {SYM['entry_efi_handover_offset32']}u32 }}"
SITES = [('multiboot_header', 'src/arch/x86/boot/multiboot/header.S', '.multiboot_header', 0, 1, 'multiboot_items()'),
         ('multiboot2_header', 'src/arch/x86/boot/multiboot2/header.S', '.multiboot2_header', 0, 1, f"multiboot2_items({SYM['__multiboot_boot']}u32, PADu32)"),
         ('pvh_note', 'src/arch/x86/boot/pvh/note.S', '.note.Xen', 0, 1, f"pvh_items({SYM['__pvh_boot']}u32)"),
         ('linux_header, 64-bit target', 'libs/linux-bzimage/setup/src/x86/header.S', '.header', 0x1f1, 1, f'linux_items(true, {Y})'),
         ('linux_header, 32-bit target', 'libs/linux-bzimage/setup/src/x86/header.S', '.header', 0x1f1, 0, f'linux_items(false, {Y})')]

def data(path, sec, x64):
    WORK.mkdir(parents=True, exist_ok=True); s, o, e, b = (WORK / f'hdr.{x}' for x in ('s', 'o', 'e', 'b'))
    s.write_text('.intel_syntax noprefix\n' + re.sub(r'//.*', '', (ROOT / path).read_text()).replace('{CFG_TARGET_ARCH_X86_64}', str(x64)))
    sh('as', '--64', '-o', str(o), str(s))
    sh('ld', '--noinhibit-exec', '-e', '0', *(f'--defsym={k}={v}' for k, v in SYM.items()), '-o', str(e), str(o))
    sh('objcopy', '-O', 'binary', '-j', sec, str(e), str(b)); return b.read_bytes()

def main(text=None):
    M = Module('x86_state', 'x86', 'x86_sys', text=text); rows = []
    for name, path, sec, at, x64, expr in SITES:
        b = data(path, sec, x64)[at:]
        l = M.run(expr.replace('PAD', str(int.from_bytes(b[28:32], 'little'))), {})
        want = b''.join(v.n.to_bytes(n.n, 'little') for n, v in l); ok = b[:len(want)] == want and not b[len(want):].strip(b'\0')
        diff = '' if ok else next((f'byte {i:#x}: {x:#x}, spec {y:#x}' for i, (x, y) in enumerate(zip(b, want)) if x != y), f'{len(b)} bytes, spec {len(want)}')
        rows.append({'arch': 'data', 'case': name, 'helpers': [expr.split('(')[0]], 'expr': expr, 'code': path, 'runs': 1, 'ok': int(ok), 'clipped': 0, 'status': 'same' if ok else 'DIFF', 'diff': diff, 'items': len(l), 'bytes': len(b)})
        print(f"{'same' if ok else 'DIFF'}  {name}: {len(l)} items, {len(b)} bytes {diff}")
    return rows

if __name__ == '__main__': sys.exit(any(r['status'] != 'same' for r in main()))
