# Replace hardware primitives of a patched OSTD tree by a single-CPU sequential model (for Kani only).
#   python3 model.py <asterinas-worktree> <x86_64-crate-copy>
# Models: per-CPU single instructions act on the static itself; `gs`-relative statics likewise; `cli/sti/pushfq`
# act on one global flag; `cpuid`, `rdmsr`, `in` return arbitrary values, `wrmsr`/`out` do nothing;
# the global frame allocator always reports exhaustion.
# Not modelled: other CPUs, interrupts arriving, MMU, device memory. Every substitution must match exactly once
# (or the stated number of times), otherwise the script stops.
import re, sys, pathlib as P
T, X = P.Path(sys.argv[1]) / "ostd/src", P.Path(sys.argv[2])
def sub(f, pat, rep, n=1, flags=re.S):
    s = f.read_text(); s, k = re.subn(pat, rep, s, flags=flags)
    if k != n: sys.exit(f"{f}: {pat[:60]!r} matched {k}, expected {n}")
    f.write_text(s)
OFF = r"let offset = self as \*const _ as usize - __cpu_local_start as \*const \(\) as usize;"
cell = T / "cpu/local/cell.rs"
sub(cell, OFF, "let offset = self.0.get();", 7)
sub(cell, r"let offset = \{\s*let bsp_va.*?bsp_va - bsp_base\s*\};.*?\n    \}\n", "self.0.get()\n    }\n")
sub(cell, r"unsafe fn (load|store)\(offset: usize", r"unsafe fn \1(offset: *mut Self", 2)
sub(cell, r">::(load|store)\(offset", r">::\1(offset.cast()", 2)
si = T / "cpu/local/single_instr.rs"
sub(si, r"offset: usize", "offset: *mut Self", 14)
sub(si, r"let _guard = crate::irq::disable_local\(\);\s*let base = [^;]*;\s*let (addr|ptr) = \(base \+ offset\) as \*(mut|const) Self;", r"let \1 = offset;", 7)
loc = T / "arch/x86/cpu/local.rs"
s = loc.read_text(); head, rest = s.split("macro_rules! impl_numeric_single_instruction_for", 1)
# The blanket `default` implementations above are the model, so drop the specialised assembly.
head = re.sub(r"use crate::cpu::local::single_instr::\{.*?\};\n", "", head, flags=re.S)
head = head.replace("GS::read_base().as_u64()", "0")
loc.write_text(head)
st = T / "cpu/local/static_cpu_local.rs"
sub(st, r"let offset = self\.get_offset\(\);\s*let local_base.*?local_va as \*const T", "&self.0 as *const T")
al = T / "mm/frame/allocator.rs"
sub(al, r"unsafe \{ __GLOBAL_FRAME_ALLOCATOR_REF \}", """struct Exhausted;
    impl GlobalFrameAllocator for Exhausted {
        fn alloc(&self, _layout: Layout) -> Option<Paddr> { None }
        fn dealloc(&self, _addr: Paddr, _size: usize) {}
        fn add_free_memory(&self, _addr: Paddr, _size: usize) {}
    }
    &Exhausted""")
sub(T / "arch/x86/cpu/cpuid.rs", r"core::arch::x86_64::__cpuid_count\(leaf, subleaf\)", "{ let _ = (leaf, subleaf); CpuidResult { eax: kani::any(), ebx: kani::any(), ecx: kani::any(), edx: kani::any() } }")
sub(X / "src/registers/rflags.rs", r"let r: u64;\s*unsafe \{\s*asm!\(\"pushfq; pop \{\}\"[^;]*;\s*\}\s*r\n", "crate::instructions::interrupts::MODEL_IF.load(core::sync::atomic::Ordering::Relaxed)\n")
it = X / "src/instructions/interrupts.rs"
sub(it, r"unsafe \{\s*asm!\(\"sti\", \"nop\"[^;]*;\s*\}", "MODEL_IF.store(0x200, core::sync::atomic::Ordering::Relaxed);")
sub(it, r"unsafe \{\s*asm!\(\"cli\"[^;]*;\s*\}", "MODEL_IF.store(0, core::sync::atomic::Ordering::Relaxed);")
it.write_text(it.read_text() + "\n/// Model of RFLAGS; only the interrupt flag is meaningful.\npub static MODEL_IF: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0x200);\n")
pt = X / "src/instructions/port.rs"
print("ok; port asm left:", pt.read_text().count("asm!("))
sub(pt, r"let value: u(8|16|32);\s*unsafe \{\s*asm!\([^;]*;\s*\}\s*value", r"let _ = port; kani::any::<u\1>()", 3)
sub(pt, r"unsafe \{\s*asm!\(\"out [^;]*;\s*\}", "let _ = (port, value);", 3)
print("port model applied")
