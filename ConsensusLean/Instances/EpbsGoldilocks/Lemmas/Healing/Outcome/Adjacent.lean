module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.AfterReset
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadsTargetSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

private theorem drained_predecessor_after_gst {g a z : Time} {u s : Nat}
    (hd : DrainedAt ep r g a u z) (hu : u ≤ s) : g ≤ slotStart r (s - 1) := by
  obtain ⟨y, i, att, hy, hsign, hh, ha⟩ := hd.2.2.2.1.2.1.1
  have hr : resetCut r g < a := by
    by_contra! hle
    have hlt : evtTime r i ≤ resetCut r g := ha.trans_le hle
    have hy' : r.2.point.HonestAt y (resetCut r g) := max_eq_left hlt ▸ hy
    have := signed_height_le_at_resetCut hy' hsign hlt
    omega
  let d := 4 * r.1.ΔAC
  have hdpos : 0 < d := Int.mul_pos (by decide) r.1.ΔAC_pos
  let q := ((max g 0) / d).toNat
  have hdiv := Int.ediv_le_ediv hdpos hr.le
  change d * ((q + 3 : Nat) : Int) / d ≤ a / d at hdiv
  rw [Int.mul_ediv_cancel_left _ hdpos.ne'] at hdiv
  have hq : q + 3 ≤ (a / d).toNat := Int.toNat_le_toNat hdiv
  have hbound := hd.2.2.2.2.1.trans hu
  change (a / d).toNat + 2 * ep.k + 5 ≤ s at hbound
  have hgq : (g / d).toNat ≤ q := Int.toNat_le_toNat (Int.ediv_le_ediv hdpos (le_max_left _ _))
  exact (g_le_floor g d hdpos).trans (mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr (show (g / d).toNat + 3 ≤ s - 1 by omega)) hdpos.le)

/-- At an adjacent proposal, the source itself is the preceding-slot carrier.
Only the live branch needs FG viability and the anchor comparison in the
actual proposal frame. The finality branch uses the accepting store instead. -/
theorem adjacent_parent_of_heads_target (hclean : CleanRun r)
    {g a z : Time} {u j p : Nat} (hd : DrainedAt ep r g a u z)
    {B C : Beacon (Fintype.card V)}
    (hC : HonestProposal r j C) (hslot : C.slot = B.slot + 1)
    (hu : u ≤ B.slot) (hz : slotStart r C.slot ≤ z)
    (headsTargetProposal : ∀ b i, EmittedAt r b i → b.slot = B.slot →
      r.2.point.HonestAt (r.2.key b.signer) r.2.horizon → b.target = ⟨B.root, .pending⟩)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key C.proposer) j))}
    (he : (eventLog r (r.2.key C.proposer) j)[p]? = some e) (hc : e.cut = .fg (.block C true)) :
    let y := r.2.key C.proposer
    let pre := fgBeforeCall r y j p
    let L := proposalRead ep r j y (slotStart r C.slot)
    let raw := Goldilocks.Node.frame L.node
    let Φ := eraseFrame raw
    let A := eraseState L.node.ac
    (Goldilocks.Anc (HonestBlocks r) B pre.F ∨
      B ∈ raw.viableTree raw.tree ∧
        (∀ x d, (AC.walk (Family.params L) A Φ (slotStart r C.slot) true).1.tallies.head?.bind
          Tally.walkDomain = some (x, d) →
          Extends Φ ⟨B.root, .pending⟩ x ∨ Extends Φ x ⟨B.root, .pending⟩)) →
    ∃ P ∈ HonestBlocks r, C.parent = some P.root ∧ Goldilocks.Anc (HonestBlocks r) B P ∧
      P ∈ pre.tree := by
  intro y pre L raw Φ A hcase
  have hstart : slotStart r C.slot = slotStart r B.slot + 4 * r.1.ΔAC := by
    rw [hslot, slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one, slotStart]
  have hΔ := r.1.ΔAC_pos
  have hgst := drained_predecessor_after_gst hd hu
  have hBpos : 1 ≤ B.slot := by
    have hb := hd.2.2.2.2.1.trans hu
    unfold drainTime at hb
    omega
  have hgz : g ≤ slotStart r B.slot := hgst.trans (mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr (Nat.sub_le _ _)) (by linarith))
  refine held_parent_of_drained_accept_of_slotStart hclean hd hC hslot hgz hz he hc ?_
  rcases hcase with hfin | ⟨hViable, hAnchor⟩
  · exact Or.inl hfin
  have hfg : L.node.fg = (Reads.atCut r y j).node.fg := by
    dsimp only [L]
    rw [hslot]
    exact proposalRead_fg_eq_atCut r y j B.slot
  have hj := (List.getElem?_eq_some_iff.mp hC.1.1).1
  have hHon : r.2.point.HonestAt y (r.2.cutTime j) := by
    intro hf
    apply hC.2 (r.2.faultyAt_mono ?_ hf)
    have ht := proposed_evtTime hC.1
    exact (cutTime_le hclean.1 (Nat.le_succ j) hj).trans
      (ht.symm ▸ le_add_of_nonneg_right hΔ.le)
  have hB : B ∈ HonestBlocks r := store_subset_honestBlocks hclean.1 hj.le hHon
    (hfg ▸ hViable.1.1)
  exact Or.inr ⟨hfg, B, hViable, .refl, by omega, hAnchor,
    opening_directional_majority hclean hd hB hBpos hgst (by linarith) headsTargetProposal⟩

/-- Assemble the healed chain from the indexed adjacent and non-adjacent routes.
For adjacent proposals only the exact engine views remain as inputs: the
accepting floor, or a viable carrier comparable with the proposal anchor. -/
theorem heal_after_reset_of_proposal_views {g a z : Time} {u : Nat}
    (hd : DrainedAt ep r g a u z) (hclean : CleanRun r) (hadm : ∃ avail, Relayed r avail)
    (transfer : ShortHorizonParentTransfer r g a z)
    (deadlineTarget : ∀ i B, HonestProposal r i B → u ≤ B.slot →
      slotStart r B.slot + 6 * r.1.ΔAC ≤ z → DeadlineCastsTarget r B)
    (adjacentViews : ∀ i j B C, HonestProposal r i B → HonestProposal r j C → u ≤ B.slot →
      C.slot = B.slot + 1 → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r (r.2.key C.proposer) j))),
        (eventLog r (r.2.key C.proposer) j)[p]? = some e → e.cut = .fg (.block C true) →
        let y := r.2.key C.proposer
        let L := proposalRead ep r j y (slotStart r C.slot)
        let raw := Goldilocks.Node.frame L.node
        let Φ := eraseFrame raw
        let A := eraseState L.node.ac
        Goldilocks.Anc (HonestBlocks r) B (fgBeforeCall r y j p).F ∨
          B ∈ raw.viableTree raw.tree ∧
            (∀ x d, (AC.walk (Family.params L) A Φ (slotStart r C.slot) true).1.tallies.head?.bind
              Tally.walkDomain = some (x, d) →
              Extends Φ ⟨B.root, .pending⟩ x ∨ Extends Φ x ⟨B.root, .pending⟩)) :
    HealedFrom r u z := by
  apply heal_after_reset_of_short_horizon hd hclean hadm transfer
  intro i j B C hB hC hu hslot hz p e he hc
  have hΔ := r.1.ΔAC_pos
  have hmono : slotStart r B.slot ≤ slotStart r C.slot :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega)) (by linarith)
  have hpos : 0 < B.slot := by
    have h := hd.2.2.2.2.1.trans hu
    unfold drainTime at h
    omega
  have hheads := headsTargetProposal_iff.mp (honest_heads_target_proposal_of_deadline hclean.1 hB
    hpos (deadlineTarget i B hB hu (by linarith)))
  obtain ⟨P, hP, hpar, hBP, _⟩ := adjacent_parent_of_heads_target hclean hd hC hslot hu
    (by linarith) (fun b k hb hs _ => hheads b k hb hs) he hc
    (adjacentViews i j B C hB hC hu hslot hz p e he hc)
  exact ⟨P, hP, hpar, hBP⟩

end Consensus.EpbsGoldilocks

end
