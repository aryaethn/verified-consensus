module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DomainLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined

/-! # The proposer walk's domain on a node's line after a reset

The per-lock domain input of `proposal_extends_prevSlot_lock` (`hDom`): every node at or below a
node `x` is in the proposer walk's domain over its erased read frame, given `x`'s block on a
viable line with a child binding `x`'s status after a line reset (`viable_line_at_read_erase` at
the proposer's cut) and the FULL edges of `x`'s line ready in the read state (as
`proposalRead_line_ready` supplies them), by `AC.domain_on_line_tree`. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The proposer walk's domain below `x` after a reset.** Let the proposal `C` of slot `s + 1`
be read at the proposer's cut `i`, `x`'s block `b` be held there above the finalized block at
state height above the reset height, every honest attestation since the reset name a block at
or below `b` or at or above a child of `b` binding `x`'s status (`hCst`), and the FULL edges of
`x`'s line be ready in the erased read state (`hReady`). Then every node at or below `x` is in the
proposer walk's domain over the erased read frame. -/
theorem proposerRead_domain_on_line (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {i s : Nat} {C : Beacon (Fintype.card V)} (hs : C.slot = s + 1)
    (hi : i ≤ r.2.events.length) {x : Node} {b : Beacon (Fintype.card V)}
    (hbx : b.root = x.root)
    (hCst : ∀ j < i, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z k, k ≤ r.2.events.length → let st := (Reads.atCut r z k).node.fg
          ∀ X ∈ st.tree, X.root = a.T →
            st.Anc X b ∨ ∃ D ∈ st.tree, ChildBinds b D x.status ∧ st.Anc D X)
    (hbk : b ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree)
    (hFb : (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
      (Reads.atCut r (r.2.key C.proposer) i).node.fg.F b)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r (r.2.key C.proposer) i).node.fg.σ b.root).h)
    (hReady : let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
      ∀ B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree,
        Extends (eraseFrame (Goldilocks.Node.frame L.node)) ⟨B.root, .full⟩ x →
        ReadyPayload B (eraseState L.node.ac).holds (eraseState L.node.ac).sampled id) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
    ∀ y, Extends (eraseFrame (Goldilocks.Node.frame L.node)) y x →
      AC.domain (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) (eraseFrame (Goldilocks.Node.frame L.node)).tree
        y := by
  intro L
  have hfg : L.node.fg = (Reads.atCut r (r.2.key C.proposer) i).node.fg := by
    have h := proposalRead_fg_eq_atCut r (r.2.key C.proposer) i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  have hrL : L.node.fg.Reachable
      (epbsAC (Family.params (Reads.atCut r (r.2.key C.proposer) i))).genesisPayload := by
    rw [hfg]; exact (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key C.proposer) i)).1
  obtain ⟨hbV, hTop⟩ := viable_line_at_read_erase hv hD hi hCst hbk hFb hh hfg
  refine AC.domain_on_line_tree (AC.erase_injOn hrL) ?_ hbV hbx.symm hReady fun _ => hTop
  rintro _ ⟨B, ⟨-, hFB⟩, rfl⟩
  exact anc_erase (Goldilocks.Anc.restrict .refl hFB)

end Consensus.EpbsGoldilocks

end
