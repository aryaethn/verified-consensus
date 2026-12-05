module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Status-bearing fast-lock provenance in a frame window -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A left row at a later honest cast is at or below the source beacon, or runs through a
child binding the source's status that is itself in the frozen domain. Its continuation in
that domain is a common descendant of the source and the row entry. -/
def WindowStatusLeftRows (r : (epbsSystem ep V).Run) (sources : Lock → Nat → Prop)
    (z : Time) : Prop :=
  ∀ L n, sources L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
    StatusPrior r sources z j →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
    ∀ A, CastState r (r.2.key c.signer) j q c A →
    let sp := Family.params (Reads.atCut r (r.2.key c.signer) (j + 1))
    ∀ st : Goldilocks.Store sp.toParams (Header sp.n),
      st.Reachable (epbsAC sp).genesisPayload → q.frame = eraseFrame st.toFrame →
      let S := {X ∈ q.frame.tree | A.targetStamp ⟨X.root, .pending⟩ <
        ETime.of (freeze sp (sp.slot q.time)) ∨
        ∃ Y ∈ q.frame.tree, Y.slot = sp.slot q.time ∧ q.frame.Anc X Y}
      ∀ P ∈ st.tree, P.root = L.target.root → st.Anc st.F P → eraseBlock P ∈ S →
        ∀ E ∈ st.tree, ∀ Y ∈ st.tree, (st.σ E.root).Th = E.root →
          1 ≤ (st.σ E.root).h → st.Anc E Y → (st.σ E.root).h < (st.σ Y.root).h →
          st.Anc E P ∨ ∃ C ∈ st.tree, st.Anc st.F C ∧ ChildBinds P C L.target.status ∧
            st.Anc C E ∧ eraseBlock C ∈ S ∧
            ∃ W ∈ st.tree, st.Anc E W ∧ eraseBlock W ∈ S

/-- If the source beacon is absent from a later cast's erased frame, the finalized floor
of that frame already extends the source's FULL or EMPTY node. -/
def WindowStatusFinalizedPast (r : (epbsSystem ep V).Run) (sources : Lock → Nat → Prop)
    (z : Time) : Prop :=
  ∀ L n, sources L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
    StatusPrior r sources z j →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (¬ ∃ B ∈ q.frame.tree, B.root = L.target.root) →
      RunExtends r L.target ⟨q.frame.F.root, .pending⟩

/-- A recent fast lock at an honest cut before a warm proposal has a counted, horizon-honest
ballot inside the window. Keep the refined path out of the lock, not just beacon ancestry. -/
theorem olderFast_counted_in_window {g : Time} {s₀ N : Nat} (hh : HealthyRun r g)
    (hg : g ≤ slotStart r s₀) {s : Nat} (hm : s₀ + 2 * ep.k ≤ s) (hsN : s + 1 ≤ N)
    {v : V} {n : Nat} (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (ht : r.2.cutTime n < slotStart r s) {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks)
    (hf : l.fast = true) (hk : s - ep.k ≤ l.slot) (h2 : l.slot + 2 ≤ s) :
    (∃ P ∈ HonestBlocks r, P.root = l.target.root) ∧
    ∃ a j, j < n ∧ EmittedAt r a j ∧ a.slot = l.slot ∧ s₀ + ep.k ≤ a.slot ∧
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon ∧ a.signer ∈ r.2.sel (.c1 a.slot) ∧
      slotStart r s₀ ≤ evtTime r j ∧ evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC ∧
      RunExtends r l.target a.target := by
  let _ : Nonempty V := ⟨v⟩
  have hv := hh.1.1
  have hs₀ : s₀ ≤ l.slot := by omega
  have hJ : JointLock r s₀ l n := jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr
    ⟨hn, v, hvn, hl, hf, hs₀⟩))
  have hF := committeeHonestHalf_of_healthy_gst hv hh.2.2 hg
  obtain ⟨hP, a, j, hj, ha, has, hla, hah, hseat⟩ :=
    refinedCountedBefore_of_run_horizon hv hF l n hJ
  obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.mp ha
  obtain ⟨-, -, hjlo, -⟩ := head_cast_sends hv hq hqa
  have hΔ := r.1.ΔAC_pos
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hbefore : evtTime r j ≤ r.2.cutTime n := cutTime_le hv (by omega) hn
  refine ⟨hP, a, j, hj, ha, has, by omega, hah, has ▸ hseat, ?_, ?_, hla⟩
  · exact (hmono (by omega : s₀ ≤ a.slot)).trans hjlo
  · linarith only [hbefore, ht, hmono (show s ≤ N by omega), hΔ]

end Consensus.EpbsGoldilocks

end
