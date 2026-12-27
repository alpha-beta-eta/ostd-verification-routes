#!/usr/bin/env python3
"""Single-change mutants of ../proof.rs, checked in parallel. Run in WSL:
   python3 mutants/run.py   (from outside/). Writes mutants/result.txt and mutants/result.json."""
import json, os, re, subprocess
from concurrent.futures import ThreadPoolExecutor
D = os.path.dirname(os.path.abspath(__file__))
SRC = open(os.path.join(D, '..', 'proof.rs'), encoding='utf8').read()
VERUS = os.path.expanduser('~/routes/verus-7c69201/verus-x86-linux/verus')
WRITE = SRC[SRC.index('        ptr_mut_write(\n            slot_ptr'):]
WRITE = WRITE[:WRITE.index('        );\n') + len('        );\n')]
PF = '        proof { assert(false); }\n'
M = [
 # name, old, new
 ('push-no-write', WRITE, ''),
 ('push-write-0', 'Some(h) => h.as_ptr() as usize }', 'Some(h) => 0 }'),
 ('push-head-not-updated', 'self.head = Some(unsafe { NonNull::new_unchecked(slot_ptr) });', ''),
 ('push-write-before-slot', 'let slot_ptr = slot.as_ptr();', 'let slot_ptr = slot.as_ptr().with_addr(slot.as_ptr().addr().wrapping_sub(8));'),
 ('pop-head-unchanged', 'Some(unsafe { NonNull::new_unchecked(next) })\n', 'Some(original_head)\n'),
 ('pop-drops-rest-of-list', 'if next.addr() == 0 {', 'if true {'),
 ('pop-wrong-size', 'HeapSlot::new(original_head, SlotInfo::SlabSlot(SLOT_SIZE)', 'HeapSlot::new(original_head, SlotInfo::SlabSlot(PAGE_SIZE)'),
 ('new-step-doubled', 'slot_offset += SLOT_SIZE;', 'slot_offset += SLOT_SIZE + SLOT_SIZE;'),
 ('new-step-8', 'slot_offset += SLOT_SIZE;', 'slot_offset += 8;'),
 ('new-last-slot-missing', 'while slot_offset <= PAGE_SIZE - SLOT_SIZE', 'while slot_offset < PAGE_SIZE - SLOT_SIZE'),
 ('new-one-slot-too-many', 'while slot_offset <= PAGE_SIZE - SLOT_SIZE', 'while slot_offset <= PAGE_SIZE'),
 ('new-offset-plus-8', '(head_vaddr + slot_offset, Tracked(exposed))', '(head_vaddr + slot_offset + 8, Tracked(exposed))'),
 ('new-physical-address', '(head_vaddr + slot_offset, Tracked(exposed))', '(head_paddr + slot_offset, Tracked(exposed))'),
 ('new-count-1', 'nr_allocated: 0,', 'nr_allocated: 1,'),
 ('alloc-count-not-updated', 'self.nr_allocated += 1;', ''),
 ('alloc-count-plus-2', 'self.nr_allocated += 1;', 'self.nr_allocated += 2;'),
 ('dealloc-count-not-updated', 'self.meta_mut().meta.nr_allocated -= 1;', ''),
 ('dealloc-end-inclusive', 'slot_paddr < self.paddr() + self.size()', 'slot_paddr <= self.paddr() + self.size()'),
 ('dealloc-no-lower-bound', 'self.paddr() <= slot_paddr && slot_paddr', 'slot_paddr'),
 ('dealloc-start-exclusive', 'self.paddr() <= slot_paddr', 'self.paddr() < slot_paddr'),
 ('dealloc-half-page', 'slot_paddr < self.paddr() + self.size()', 'slot_paddr < self.paddr() + self.size() / 2'),
 ('large-size-is-nframes', 'Ok(Self { addr, info: SlotInfo::LargeSlot(size),', 'Ok(Self { addr, info: SlotInfo::LargeSlot(nframes),'),
 ('large-one-frame-less', 'let nframes = size / PAGE_SIZE;', 'let nframes = if size == 0 { 0 } else { size / PAGE_SIZE - 1 };'),
 ('large-free-one-page-more', 'let range = self.paddr()..self.paddr() + size;', 'let range = self.paddr()..self.paddr() + size + PAGE_SIZE;'),
 ('large-free-from-0', 'let range = self.paddr()..self.paddr() + size;', 'let range = 0..self.paddr() + size;'),
 ('paddr-is-vaddr', 'self.addr.as_ptr() as Vaddr - LINEAR_MAPPING_BASE_VADDR', 'self.addr.as_ptr() as Vaddr'),
 ('capacity-minus-1', '(PAGE_SIZE / SLOT_SIZE) as u16', '(PAGE_SIZE / SLOT_SIZE - 1) as u16'),
 # Consistency probes: `false` must not be provable where everything is available.
 ('probe-client', '    slab.drop_slab();\n}', '    slab.drop_slab();\n' + PF + '}'),
 ('probe-alloc', '        self.nr_allocated += 1;\n', '        self.nr_allocated += 1;\n' + PF),
 ('probe-dealloc', '        self.meta_mut().meta.nr_allocated -= 1;\n', '        self.meta_mut().meta.nr_allocated -= 1;\n' + PF),
 ('probe-swap', '        Ok(slot) => slot,\n', '        Ok(slot) => { proof { assert(false); } slot }\n'),
 ('probe-large', '        slot.dealloc_large();\n', '        slot.dealloc_large();\n' + PF),
]

def run(m):
    name, old, new = m
    assert SRC.count(old) == 1, (name, SRC.count(old))
    f = os.path.join(D, name + '.rs')
    open(f, 'w', encoding='utf8').write(SRC.replace(old, new))
    p = subprocess.run([VERUS, '--crate-type=lib', f], capture_output=True, text=True, timeout=600, cwd=D)
    out = p.stdout + p.stderr
    r = re.search(r'(\d+) verified, (\d+) errors', out)
    # Verus errors are read from its output only for the report; the verdict is the exit code and counts.
    errs = re.findall(r'^error(?:\[\w+\])?: (.*)\n\s+--> .*?:(\d+):', out, re.M)
    return dict(name=name, exit=p.returncode, verified=r and int(r[1]), errors=r and int(r[2]),
                first=(errs[0][0][:60] + ' @' + errs[0][1]) if errs else '',
                status='SURVIVED' if p.returncode == 0 else 'killed' if r else 'NOT-CHECKED')

with ThreadPoolExecutor(8) as ex:
    res = list(ex.map(run, M))
json.dump(res, open(os.path.join(D, 'result.json'), 'w'), indent=1)
lines = [f"{r['status']:12}{r['name']:28}{r['verified']} verified, {r['errors']} errors  {r['first']}" for r in res]
lines.append(f"total {len(res)}, killed {sum(r['status'] == 'killed' for r in res)}, survived {[r['name'] for r in res if r['status'] == 'SURVIVED']}, not checked {[r['name'] for r in res if r['status'] == 'NOT-CHECKED']}")
open(os.path.join(D, 'result.txt'), 'w').write('\n'.join(lines) + '\n')
print('\n'.join(lines))
