// SPDX-License-Identifier: MPL-2.0
// n=11: Ext4::find_group, core/src/fs/fs_impls/ext4/fs.rs:692.
#![allow(dead_code, unused_variables, unused_imports)]
use vstd::prelude::*;

verus! {

global size_of usize == 8;

pub type Ext4Ino = u32;
#[verifier::external_body]
pub struct BlockGroup { x: u8 }

pub struct SuperBlock { nr_inodes_per_group: u32 }
impl SuperBlock {
    /// Established by the only non-test constructor, TryFrom<RawSuperBlock> (super_block.rs:187, zero is EINVAL);
    /// the field is private and never written again.
    #[verifier::type_invariant]
    spec fn wf(self) -> bool { self.nr_inodes_per_group != 0 }

    /// The relevant part of try_from (super_block.rs:185-189), kept so that the invariant is checked, not assumed.
    fn try_from(inodes_per_group: u32) -> (r: Result<Self, ()>) {
        let nr_inodes_per_group = inodes_per_group;
        if nr_inodes_per_group == 0 {
            return Err(());
        }
        Ok(Self { nr_inodes_per_group })
    }
    const fn nr_inodes_per_group(&self) -> (r: u32)
        ensures r != 0, r == self.nr_inodes_per_group,
    {
        proof { use_type_invariant(self); }
        self.nr_inodes_per_group
    }
}

pub struct Ext4 { super_block: SuperBlock, block_groups: Vec<BlockGroup> }

impl Ext4 {
    /// Finds the block group that owns an inode number.
    // Callers (all in fs.rs): 310 read_inode, 321 insert_inode and 331 remove_inode return on ino == 0 first;
    // 344 write_back_inode_desc, 491 create_inode and 528 free_inode: see result-b.jsonl.
    fn find_group(&self, ino: Ext4Ino) -> (r: Option<&BlockGroup>)
        requires ino > 0,
        ensures
            r is Some <==> ((ino - 1) / (self.super_block.nr_inodes_per_group as int)) < self.block_groups@.len(),
    {
        assert(ino > 0); // was debug_assert!(ino > 0)
        let group_idx = ((ino - 1) / self.super_block.nr_inodes_per_group()) as usize;
        // was self.block_groups.get(group_idx)
        if group_idx < self.block_groups.len() { Some(&self.block_groups[group_idx]) } else { None }
    }
}

} // verus!
