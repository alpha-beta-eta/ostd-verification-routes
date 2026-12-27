// SPDX-License-Identifier: MPL-2.0
// <MountTopology>::remove_peer, core/src/fs/vfs/path/mount_propagation.rs:360
#![allow(unused_imports, dead_code, unused_variables)]
use vstd::prelude::*;
verus! {
broadcast use vstd::group_vstd_default;

pub type PeerGroupId = u32;
pub type UniqueMountId = u64;

pub struct MountPropagation { pub peer_group_id: Option<PeerGroupId>, pub master_id: Option<PeerGroupId> } // bindability omitted
impl MountPropagation {
    pub fn peer_group_id(&self) -> (r: Option<PeerGroupId>) ensures r == self.peer_group_id { self.peer_group_id }
    pub fn master_id(&self) -> (r: Option<PeerGroupId>) ensures r == self.master_id { self.master_id }
}

// ===== trusted environment =====
#[verifier::external_body] pub struct Mount { x: u8 }
impl Mount {
    /// Takes the mount's own `propagation` lock only (mount.rs:493); no panic.
    #[verifier::external_body] pub fn set_propagation_master(&self, m: Option<PeerGroupId>) { }
}
/// Weak<Mount>. `upgrade` may fail at any time.
#[verifier::external_body] pub struct WeakMount { x: u8 }
impl WeakMount { #[verifier::external_body] pub fn upgrade(&self) -> Option<std::sync::Arc<Mount>> { unimplemented!() } }

/// alloc BTreeMap, contracts of the std documentation.
#[verifier::external_body]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(V)]
pub struct BTreeMap<K, V> { x: std::marker::PhantomData<(K, V)> }
impl<K, V> BTreeMap<K, V> {
    pub uninterp spec fn view(self) -> Map<K, V>;
    #[verifier::external_body]
    pub fn get_mut(&mut self, k: &K) -> (r: Option<&mut V>)
        ensures
            r is Some <==> old(self)@.dom().contains(*k),
            r is None ==> final(self)@ == old(self)@,
            r is Some ==> *r->0 == old(self)@[*k] && final(self)@ == old(self)@.insert(*k, *final(r->0)),
    { unimplemented!() }
    #[verifier::external_body]
    pub fn remove(&mut self, k: &K) -> (r: Option<V>)
        ensures
            final(self)@ == old(self)@.remove(*k),
            r == (if old(self)@.dom().contains(*k) { Some(old(self)@[*k]) } else { None }),
    { unimplemented!() }
    #[verifier::external_body]
    pub fn insert(&mut self, k: K, v: V) -> (r: Option<V>)
        ensures
            final(self)@ == old(self)@.insert(k, v),
            r == (if old(self)@.dom().contains(k) { Some(old(self)@[k]) } else { None }),
    { unimplemented!() }
    #[verifier::external_body]
    pub fn is_empty(&self) -> (r: bool) ensures r <==> self@ =~= Map::<K, V>::empty() { unimplemented!() }
    /// `core::mem::take(self).into_iter()` as a list: every entry once, keys distinct.
    #[verifier::external_body]
    pub fn take_entries(&mut self) -> (r: Vec<(K, V)>)
        ensures
            forall|i: int| 0 <= i < r@.len() ==> old(self)@.dom().contains(#[trigger] r@[i].0),
            forall|i: int, j: int| 0 <= i < j < r@.len() ==> r@[i].0 != r@[j].0,
    { unimplemented!() }
}

// ===== code =====
pub struct PeerGroup {
    pub id: PeerGroupId,
    pub peers: BTreeMap<UniqueMountId, WeakMount>,
    pub slaves: BTreeMap<UniqueMountId, WeakMount>,
}
pub struct MountTopology { pub peer_groups: BTreeMap<PeerGroupId, PeerGroup> }

impl MountTopology {
    /// What the call relies on. UNPROVED here: it is a consequence of the global topology invariant
    /// (a registered mount is in `peers` of exactly its own group and in `slaves` of exactly its
    /// master; every master is a live group and older than the group it feeds).
    pub open spec fn remove_pre(self, peer_id: UniqueMountId, g: PeerGroupId, m: Option<PeerGroupId>) -> bool {
        let gs = self.peer_groups@;
        gs.dom().contains(g) ==> {
            &&& gs[g].peers@.dom().contains(peer_id)
            &&& m matches Some(m) ==> {
                &&& m != g && gs.dom().contains(m)
                &&& forall|id: UniqueMountId| #[trigger] gs[g].slaves@.dom().contains(id) ==> !gs[m].slaves@.dom().contains(id)
            }
        }
    }

    // Callers: replace_mount_propagation (:464) and unregister_mount_propagation (:516). Both test
    // peer_group_id().is_some(), which gives the first precondition.
    fn remove_peer(
        &mut self,
        peer_id: UniqueMountId,
        propagation: &MountPropagation,
    ) -> (r: Option<PeerGroupId>)
        requires
            propagation.peer_group_id is Some,
            old(self).remove_pre(peer_id, propagation.peer_group_id->0, propagation.master_id),
    {
        let peer_group_id = propagation
            .peer_group_id()
            .expect("peer propagation must have a peer group");
        let upstream_master_id = propagation.master_id();
        let peer_group = self.peer_groups.get_mut(&peer_group_id)?;
        let removed_peer = peer_group.peers.remove(&peer_id);
        assert(removed_peer.is_some()); // CHANGED: debug_assert!

        if !peer_group.peers.is_empty() {
            return None;
        }

        let mut peer_group = self
            .peer_groups
            .remove(&peer_group_id)
            .expect("peer group must still exist");
        assert(peer_group.peers@ =~= Map::empty()); // CHANGED: debug_assert!

        // CHANGED: `for (mount_id, slave) in core::mem::take(&mut peer_group.slaves)` as a loop over a Vec
        let mut entries = peer_group.slaves.take_entries();
        let ghost all = entries@;
        while entries.len() > 0
            invariant
                entries@ =~= all.take(entries@.len() as int),
                entries@.len() <= all.len(),
                forall|i: int, j: int| 0 <= i < j < all.len() ==> all[i].0 != all[j].0,
                upstream_master_id matches Some(m) ==> {
                    &&& self.peer_groups@.dom().contains(m)
                    &&& forall|i: int| 0 <= i < entries@.len() ==>
                        !self.peer_groups@[m].slaves@.dom().contains(#[trigger] all[i].0)
                },
            decreases entries@.len(),
        {
            let (mount_id, slave) = entries.pop().unwrap(); // CHANGED: takes the entries in reverse order
            assert(mount_id == all[entries@.len() as int].0);
            let Some(slave_mount) = slave.upgrade() else {
                continue;
            };

            slave_mount.set_propagation_master(upstream_master_id);
            if let Some(upstream_master_id) = upstream_master_id {
                let upstream_group = self
                    .peer_groups
                    .get_mut(&upstream_master_id)
                    .expect("upstream master peer group must exist");
                let old_slave = upstream_group.slaves.insert(mount_id, slave);
                assert(old_slave.is_none()); // CHANGED: debug_assert!
            }
        }

        upstream_master_id
    }
}
}
