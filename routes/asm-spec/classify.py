"""Classify OSTD inline assembly by what its specification must talk about.

Usage: classify.py results/asm-inv-ostd.jsonl [results/asm-sites.jsonl]
asm-inv parses Rust with syn and does not look inside macro_rules! bodies;
the second file lists every site, and the ones asm-inv missed are added.
Output (stdout): one JSON object per asm site / dependency path:
  {"kind":K,"file":F,"line":L,"fn":P,"what":S,"class":C,"concept":X}
Classes (data definition):
  data    not code: boot headers, notes, embedded payloads
  value   result is a value; no lasting effect on the abstract machine
  device  first-order state outside Rust memory (system registers,
          devices, MMIO, VMCS, FPU); a ghost token can stand for it
  memmodel  translation caches, data caches, barriers: needs a memory
          model with TLB or cache state
  higher  changes an assumption the Rust abstract machine treats as
          fixed (address space, control flow, CPU, foreign code);
          the spec talks about code or resources owned elsewhere
Every site must match exactly one rule; an unmatched site is an error.
"""
import json, re, sys

# (class, concept, kind, regex on "file::fn::what")
RULES = [
    ("data", "boot-header", "asm", r"(header\.S|note\.S|PAYLOAD_FILE)"),
    ("higher", "boot", "asm", r"(bsp_boot\.S|ap_boot\.S|setup\.S|call_aster_entrypoint)"),
    ("higher", "task-switch", "asm", r"::switch\.S"),
    ("higher", "user-or-vm-entry", "asm", r"(trap\.S|syscall\.S|context_switch\.S|run_user_mode)"),
    ("higher", "fallible-user-access", "asm", r"_fallible\.S"),
    ("higher", "address-space", "asm", r"activate_page_table"),
    ("higher", "trap-vector", "asm", r"::init_on_cpu::"),
    ("higher", "interrupt-enable", "asm", r"/irq/ops\.rs::(enable|disable)_local"),
    ("value", "interrupt-state-read", "asm", r"/irq/ops\.rs::is_local_enabled"),
    ("higher", "cpu-local", "asm", r"/cpu/local\.rs::"),
    ("memmodel", "tlb", "asm", r"::tlb_flush"),
    ("memmodel", "dma-cache", "asm", r"::sync_dma_range::(dc|cbo)"),
    ("value", "cache-geometry", "asm", r"::sync_dma_range::mrs"),
    ("device", "fpu", "asm", r"(fpu\.S|fninit|movfcsr2gr|movgr2fcsr)"),
    ("device", "mmio", "asm", r"io_mem\.rs::((read|write)_once|do_(copy|memset)_mmio_impl)"),
    ("device", "hypervisor-csr", "asm", r"/riscv/vm/csr\.rs"),
    ("device", "firmware-call", "asm", r"::psci_call::"),
    ("device", "vmx", "asm", r"/vm/"),
    ("device", "interrupt-controller", "asm", r"gicv3\.rs::(init_cpu_interfaces|claim_interrupt|complete_interrupt)"),
    ("device", "timer", "asm", r"(timer/mod\.rs::|enable_cpu_features)"),
    ("value", "id-or-counter", "asm", r"(read_affinity|tsc_freq|read_tsc|read_random|current_page_table_paddr)"),
    ("value", "trap-info", "asm", r"context\.rs::new"),
    ("value", "halt", "asm", r"::panic::hlt"),
    # dependency paths (x86_64, x86, riscv, loongArch64, tdx_guest, core::arch)
    ("ignore", "macro-import", "dep", r"core::arch::(global_)?asm$"),
    ("ignore", "type-or-const", "dep", r"(Result|Error|Frame|Info|Mode::|::Trap$|::Exception$|::Interrupt$|Controls$|::Prmd$|::LineBasedInterrupt$|EfiUnaccepted|Access$|::self$|::RIP$|::IA32_|::segmentation$|::apic::xapic$|::msr$|::tcfg$|::ticlr$|::vmcs::(guest|host|ro|control)$|::metadata$|::Cr[0-9]$|::Cr[0-9]Flags$|Efer(Flags)?$|Rflags(Flags)?$|::PageTableFlags$|::PhysFrame$|::Port$|::PortGeneric$|::DescriptorTablePointer$|::SegmentSelector$|::VirtAddr$|::PhysAddr$|::Size4KiB$|::Page$|::PrivilegeLevel$|structures::)"),
    ("ignore", "type-or-const", "dep", r"(Cr3Flags::|Cr4Flags::|Cr4Flags$|Cr0Flags$|XCr0Flags$|::RFlags::INTERRUPT_FLAG$|::Segment$|::Segment64$|rflags::self$)"),
    ("value", "id-or-counter", "dep", r"(Cr3::read_raw|segmentation::CS$|rflags::RFlags$)"),
    ("higher", "trap-vector", "dep", r"(LStar|SFMask|::Star$)"),
    ("higher", "cpu-local", "dep", r"segmentation::(GS|FS)$"),
    ("device", "memory-attrs-or-mode", "dep", r"(Cr4::update|XCr0)"),
    ("higher", "address-space", "dep", r"(satp::set|pgd[hl]::set_base|Cr3::write|Cr3$)"),
    ("memmodel", "tlb", "dep", r"(sfence_vma|instructions::tlb)"),
    ("higher", "interrupt-enable", "dep", r"(interrupt::(enable|disable)|interrupts::(enable|disable)|crmd::set_ie|sie::set_|ecfg::set_lie|interrupts$)"),
    ("higher", "trap-vector", "dep", r"(eentry::set_eentry|ecfg::set_vs|tables::(lidt|lgdt|load_tss)|IA32_LSTAR|wrmsr|IA32_STAR|IA32_FMASK)"),
    ("higher", "cpu-local", "dep", r"(wr[fg]sbase|rd[fg]sbase|swapgs)"),
    ("higher", "vm-entry-tdx", "dep", r"tdx_guest::(tdcall|tdvmcall|handle_virtual_exception|init_tdx|disable_sept_ve|reduce_unnecessary_ve)"),
    ("value", "id-or-counter", "dep", r"(_rdtsc|__cpuid|_rdrand|CPUCFG|get_palen|get_valen|get_support_iocsr|time::read64|Time::read|get_timer_freq|satp::read|pgd[hl]::read|is_tdx_guest_early|shared_mask|rdmsr|Cr[034]::read$|Cr4::read_raw)"),
    ("value", "trap-info", "dep", r"(scause::read|stval::read|badi::read|badv::read|era::read|estat::read|crmd::read|sstatus::read|Cr2::read)"),
    ("value", "halt", "dep", r"(wfi|asm::idle|instructions::hlt|instructions::nop)"),
    ("device", "fpu", "dep", r"(_xsave|_xrstor|_fxsave|_fxrstor)"),
    ("device", "port-io", "dep", r"port::"),
    ("device", "interrupt-controller", "dep", r"(iocsr|clear_ssoft|clear_timer_interrupt)"),
    ("device", "memory-attrs-or-mode", "dep", r"(Cr[04]::write|Efer::|Cr0$|Cr4$)"),
    ("device", "tdx-memory", "dep", r"tdx_guest::(tdcall::accept_page|tdcall::write_td_metadata|tdvmcall::map_gpa|tdvmcall::report_fatal|unaccepted)"),
]

# asm-sites.jsonl names the nearest `fn` above the macro; these two bodies are
# outside any function, so name the macro instead.
MACRO_FN = {("src/arch/x86/io/io_mem.rs", 114): "do_copy_mmio_impl",
            ("src/arch/x86/io/io_mem.rs", 131): "do_memset_mmio_impl"}

def template(text):
    """First argument of an asm! in a macro body, with metavariables kept as $x."""
    arg = re.match(r"asm!\(\s*(concat!\((?:[^()]|\([^()]*\))*\)|\"[^\"]*\"|\$\w+)", text).group(1)
    if not arg.startswith("concat!"):
        return arg.strip('"')
    return "".join(s or v or m for s, v, m in
                   re.findall(r'"([^"]*)"|stringify!\((\$\w+)\)|(\$\w+)', arg))

def macro_sites(inv, sites_path):
    """The sites of asm-sites.jsonl that asm-inv did not see, as asm-inv rows."""
    known = {(r["file"], r["line"]) for r in inv if r["kind"] == "asm"}
    out = []
    for s in map(json.loads, open(sites_path, encoding="utf-8")):
        k = (s["file"], s["line"])
        if k not in known:
            out.append({"kind": "asm", "file": k[0], "line": k[1], "fn": MACRO_FN.get(k, s["fn"]),
                        "template": [template(s["text"])], "includes": s["include"]})
    return out

def key(r):
    if r["kind"] == "asm":
        t = "\n".join(r["template"])
        what = ",".join(r["includes"]) or t.split("\n")[0][:60]
        if "PAYLOAD_FILE" in t: what = "PAYLOAD_FILE"
        return f'{r["file"]}::{r["fn"]}::{what}', what, "asm"
    return r["path"], r["path"], "dep"

def main(path, sites_path=None):
    unmatched = []
    rows = [json.loads(line) for line in open(path, encoding="utf-8")]
    if sites_path:
        rows += macro_sites(rows, sites_path)
    for r in rows:
        k, what, kind = key(r)
        hits = [x for x in RULES if x[2] == kind and re.search(x[3], k)]
        if not hits:
            unmatched.append(k); continue
        cls, concept = hits[0][0], hits[0][1]
        if cls == "ignore": continue
        print(json.dumps({"kind": r["kind"], "file": r["file"], "line": r["line"],
                          "fn": r["fn"], "what": what, "class": cls, "concept": concept}))
    if unmatched:
        sys.stderr.write("unmatched:\n" + "\n".join(sorted(set(unmatched))) + "\n")
        sys.exit(1)

if __name__ == "__main__":
    main(*sys.argv[1:])
