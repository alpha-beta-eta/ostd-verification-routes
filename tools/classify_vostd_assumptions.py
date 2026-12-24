#!/usr/bin/env python3
"""Attach a hand-assigned cause to every unproved executable or ghost assumption.

usage: classify_vostd_assumptions.py <raw.json> <out.json>

The causes below were assigned by reading each item at vostd bc8c9561f. The
script stops if an item has no cause, or if a rule matches nothing, so the
table cannot silently drift from the inventory. Specifications of external
crates and types (assume_specification, external_*_specification), plain
`uninterp` declarations and `external` items are only counted.
"""
import collections
import json
import re
import sys

# cause -> [(file suffix, names or None for the whole file)]
FN = {
    "hardware": [
        ("arch/arm/cpu/context.rs", "exception_syndrome fault_address"),
        ("arch/arm/mm/mod.rs", "tlb_flush_all_excluding_global current_page_table_paddr"),
        ("arch/loongarch/mm/mod.rs", "tlb_flush_all_excluding_global current_page_table_paddr"),
        ("arch/riscv/mm/mod.rs", "tlb_flush_all_excluding_global current_page_table_paddr"),
        ("arch/x86/mm/mod.rs", "tlb_flush_addr tlb_flush_addr_range tlb_flush_all_excluding_global "
         "tlb_flush_all_including_global activate_page_table current_page_table_paddr"),
        ("arch/x86/cpu/extension.rs", "has_extensions"),
        ("arch/x86/kernel/acpi/dmar.rs", "new"),
        ("arch/x86/kernel/apic/xapic.rs", "new"),
        ("mm/tlb.rs", "dispatch_tlb_flush sync_tlb_flush perform_on_current do_remote_flush"),
        ("mm/page_table/mod.rs", "first_activate_unchecked"),
        ("mm/vm_space.rs", "activate"),
        ("mm/io.rs", "memcpy_fallible memset_fallible"),
        ("mm/fault/ex_table.rs", "read_table"),
        ("irq/guard.rs", "new"),
        ("io/io_mem/mod.rs", "acquire_with_cache_policy new read write read_once write_once"),
        ("mm/dma/dma_coherent.rs", "read_inner read_once write_once"),
        ("mm/dma/dma_stream.rs", "sync daddr read_inner"),
        ("mm/dma/mod.rs", "dma_type"),
    ],
    "concurrency": [
        ("mm/page_table/mod.rs", "load_pte store_pte"),
        ("mm/page_table/node/mod.rs", "lock"),
        ("mm/page_table/cursor/locking.rs", "unlock_range try_traverse_and_lock_subtree_root "
         "dfs_acquire_lock dfs_release_lock dfs_mark_stray_and_unlock"),
        ("mm/frame/mod.rs", "acquire_fence"),
        ("sync/wait.rs", "wake_up do_wait"),
        ("task/preempt/guard.rs", "transfer_to disable_preempt"),
        ("vstd_extra/src/atomic_irc11.rs", "new load store compare_exchange swap_release"),
    ],
    "pointer-layout": [
        ("ostd-pod/src/lib.rs", "new_zeroed new_uninit as_bytes as_bytes_mut"),
        ("linked_list_owners.rs", "from_borrowed from_borrowed_mut"),
        ("specs/mm/page_table/node/mod.rs", "from_borrowed from_borrowed_mut"),
        ("specs/mm/virt_mem.rs", "read write read_volatile write_volatile tracked_borrow_at tracked_split"),
        ("mm/frame/meta.rs", "addr_of drop_meta_in_place"),
        ("mm/frame/mod.rs", "into_dyn"),
        ("mm/frame/unique.rs", "transmute"),
        ("mm/page_table/mod.rs", "as_usize from_usize"),
        ("sync/rcu/non_null/either.rs", "ALIGN_BITS"),
        ("sync/rcu/non_null/mod.rs", "ALIGN_BITS deref_target"),
        ("vstd_extra/src/array_ptr.rs", "into_ptr into_array leak_contents is_disjoint is_disjoint_ptr "
         "is_nonnull ptr_mut_fill ptr_mut_write_at ptr_mut_read_at ptr_mut_read_all ptr_ref_at ptr_ref "
         "tracked_overwrite"),
        ("vstd_extra/src/external/ptr.rs", "read_volatile_wrapper write_volatile_wrapper ptr_mut_add"),
        ("vstd_extra/src/external/smart_ptr.rs", "box_into_raw box_from_raw arc_into_raw arc_from_raw"),
    ],
    "global-state": [
        ("cpu/id.rs", "num_cpus"),
        ("io/io_mem/allocator.rs", "init"),
        ("io/io_port/allocator.rs", "init"),
        ("io/io_port/mod.rs", "initialized_allocator"),
        ("mm/frame/allocator.rs", "alloc_frame_with"),
        ("mm/frame/linked_list.rs", "lazy_get_id"),
        ("mm/frame/mod.rs", "max_paddr"),
        ("mm/kspace/kvirt_area.rs", "alloc get_kernel_page_table"),
    ],
    "unfinished": [
        ("linked_list_owners.rs", "tracked_destroy_empty"),
        ("mm/frame/unique.rs", "from try_from"),
        ("mm/kspace/kvirt_area.rs", "collect_largest_pages"),
        ("mm/kspace/mod.rs", "item_from_raw clone"),
        ("mm/page_table/boot_pt.rs", "alloc_child dfs_walk_on_leave"),
        ("mm/page_table/cursor/mod.rs", "next"),
        ("mm/page_table/mod.rs", "largest_pages new_kernel_page_table empty empty_with_owner root_paddr"),
        ("mm/page_table/node/mod.rs", "on_drop alloc"),
        ("mm/tlb.rs", "new"),
        ("mm/vm_space.rs", "item_into_raw item_from_raw"),
        ("task/kernel_stack.rs", "configured_stack_size_in_pages"),
    ],
    "external-library": [
        ("linux-bzimage/setup/src/console.rs", "print_fmt"),
        ("log/logger.rs", "__write_log_record"),
        ("vstd_extra/src/external/uefi.rs", "image_handle open_protocol_exclusive allocate_loader_pages"),
    ],
}

# (file suffix, line) -> cause for assume / admit
STMT = {
    "test-only": [("io/io_port/allocator.rs", 418, 437, 447, 450, 475, 479, 491, 503, 512),
                  ("mm/frame/test.rs", 42), ("util/id_set.rs", 1090, 1096)],
    "concurrency": [("mm/page_table/cursor/locking.rs", 252, 255)],
    "numeric-bound": [("sync/rwarc.rs", 136, 165), ("sync/rwlock.rs", 479, 783),
                      ("sync/rwmutex.rs", 387, 650), ("sync/wait.rs", 227, 259)],
    "verus-limitation": [("sync/wait.rs", 136, 381, 383, 389), ("mm/frame/mod.rs", 164, 165),
                         ("mm/frame/segment.rs", 926, 957)],
    "missing-precondition": [("builder/src/mapping.rs", 133, 147), ("boot/memory_region.rs", 261),
                             ("mm/dma/dma_stream.rs", 433), ("mm/io.rs", 2050, 2108),
                             ("mm/page_table/node/entry.rs", 1273)],
    "known-bug": [("mm/vm_space.rs", 952)],
}

AXIOM = {
    "ghost-restatement": [("specs/mm/embedding/", None)],
    "pointer-layout": [("specs/mm/io.rs", None), ("sync/rcu/non_null/either.rs", None),
                       ("sync/rcu/non_null/mod.rs", None), ("vstd_extra/src/array_ptr.rs", None),
                       ("vstd_extra/src/external/nonnull.rs", None)],
    "global-state": [("cpu/id.rs", None), ("mm/kspace/kvirt_area.rs", None)],
    "verus-limitation": [("vstd_extra/src/auxiliary.rs", None)],
    "external-library": [("vstd_extra/src/external/%s.rs" % n, None) for n in
                         "bitvec io_port iter loongarch range smallvec uefi x86".split()],
}


def main():
    raw, out = sys.argv[1:]
    items = json.load(open(raw, encoding="utf8"))
    used, result, missing = set(), [], []

    def named(table, tag, item):
        hits = []
        for cause, rules in table.items():
            for suffix, names in rules:
                where = suffix in item["file"] if suffix.endswith("/") else \
                    ("/" + item["file"]).endswith("/" + suffix)
                if where and (names is None or item["name"] in names.split()):
                    hits.append(cause)
                    used.add((tag, cause, suffix, None if names is None else item["name"]))
        return hits

    for item in items:
        kind = item["kind"]
        if kind == "external_body":
            head = item["signature"].split("(")[0]
            if re.search(r"\b(struct|enum|union)\b", head):
                continue
            if item["name"] == "ExSensitive":
                continue
            hits = named(FN, "fn", item)
        elif kind == "axiom":
            hits = named(AXIOM, "axiom", item)
        elif kind in ("assume", "admit"):
            hits = []
            for cause, rules in STMT.items():
                for suffix, *lines in rules:
                    if ("/" + item["file"]).endswith("/" + suffix) and item["line"] in lines:
                        hits.append(cause)
                        used.add(("stmt", cause, suffix, item["line"]))
        else:
            continue
        # the longest matching suffix would be ambiguous: demand exactly one cause
        if len(set(hits)) != 1:
            missing.append((kind, item["file"], item["line"], item["name"], hits))
            continue
        text = (item.get("attributes") or "") + (item["signature"] or "")
        body = item.get("body")
        result.append({
            "cause": hits[0], "kind": kind, "file": item["file"], "line": item["line"],
            "name": item["name"],
            "ghost": kind in ("axiom", "assume", "admit") or "proof fn" in item["signature"],
            "has_postcondition": bool(re.search(r"\bensures\b|\breturns\b", text)),
            "body_absent": kind == "external_body" and "fn " in item["signature"]
            and "proof fn" not in item["signature"] and (body is None or "unimplemented!" in body),
        })

    declared = {("fn", c, s, n) for c, r in FN.items() for s, ns in r for n in ns.split()}
    declared |= {("axiom", c, s, None) for c, r in AXIOM.items() for s, _ in r}
    declared |= {("stmt", c, s, n) for c, r in STMT.items() for s, *ns in r for n in ns}
    stale = declared - used
    if missing or stale:
        for entry in missing:
            print("no single cause:", *entry)
        for entry in sorted(stale, key=str):
            print("rule matches nothing:", *entry)
        sys.exit(1)

    json.dump(result, open(out, "w", encoding="utf8", newline="\n"), indent=1)
    kinds = ("external_body", "assume", "admit", "axiom")
    table = collections.Counter((e["cause"], e["kind"]) for e in result)
    print("%-22s" % "cause", *("%13s" % k for k in kinds), "%6s" % "all", "absent", "no-post")
    for cause in sorted({e["cause"] for e in result}):
        mine = [e for e in result if e["cause"] == cause]
        print("%-22s" % cause, *("%13d" % table[cause, k] for k in kinds), "%6d" % len(mine),
              "%6d" % sum(e["body_absent"] for e in mine),
              "%6d" % sum(e["kind"] == "external_body" and not e["has_postcondition"] for e in mine))
    print("total", len(result), "| body absent", sum(e["body_absent"] for e in result),
          "| no postcondition", sum(e["kind"] == "external_body" and not e["has_postcondition"] for e in result))


main()
