// SPDX-License-Identifier: MPL-2.0
// Probe derived from Asterinas OSTD 12374d133; see probes/cases.json.
#![no_std]
// BitVec<u8> replaced by a borrowed [u8] byte map: NOT the original data structure.
pub struct IdAlloc<'a> { bitset: &'a mut [u8], first_available_id: usize }
impl<'a> IdAlloc<'a> {
    pub fn alloc(&mut self) -> Option<usize> {
        if self.first_available_id < self.bitset.len() {
            let id = self.first_available_id;
            self.bitset[id] = 1;
            self.update_first_available_id(id + 1);
            Some(id)
        } else { None }
    }
    fn update_first_available_id(&mut self, start: usize) {
        let len = self.bitset.len();
        let mut i = start;
        while i < len && self.bitset[i] != 0 { i += 1; }
        self.first_available_id = i;
    }
}
pub fn alloc_flat(bitset: &mut [u8], first: usize) -> Option<usize> {
    if first < bitset.len() { bitset[first] = 1; Some(first) } else { None }
}
