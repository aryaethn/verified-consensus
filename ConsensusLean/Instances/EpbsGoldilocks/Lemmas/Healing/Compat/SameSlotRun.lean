module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Lemmas.Model.Laws

/-! # Fast locks of one slot, compared through their writing reads

Every lock of the joint family lies below the confirmation of a read of its slot, recorded by its
holder at an earlier event (`jointLock_writer`, from `writer_atCut` and `writer_tickPre`). Two
locks of one slot written by regular reads are then comparable: the two regular confirmations are
(`regularReads_comparable_of_relayed`), and both locks lie below the larger one
(`regular_written_comparable`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The writing read of a lock**: a tally of the lock's slot recorded by an honest node `v` at
event `j < n`, confirming `x`, with the lock's target below `x` in the honest tree. -/
def WrittenBy (r : (epbsSystem ep V).Run) (l : Lock) (n : Nat) (v : V) (j : Nat)
    (q : Tally (Fintype.card V)) (x : Node) : Prop :=
  j < n ∧ j < r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime (j + 1)) ∧
    q ∈ Reads.talliesAt r v j ∧ q.slot = l.slot ∧
    Compat.Confirms (Family.params (Reads.atCut r v j)) q x ∧ RunExtends r l.target x

theorem writtenBy_iff {l : Lock} {n : Nat} {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    {x : Node} : WrittenBy r l n v j q x ↔ j < n ∧ j < r.2.events.length ∧
      r.2.point.HonestAt v (r.2.cutTime (j + 1)) ∧ q ∈ Reads.talliesAt r v j ∧
      q.slot = l.slot ∧ Compat.Confirms (Family.params (Reads.atCut r v j)) q x ∧
      RunExtends r l.target x := Iff.rfl

private theorem cutTime_mono' (hv : (epbsSystem ep V).Valid r) {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ r.2.events.length) : r.2.cutTime a ≤ r.2.cutTime b :=
  ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono a b hab hb

/-- **Every joint lock has a writing read.** -/
theorem jointLock_writer (hv : (epbsSystem ep V).Valid r) {σ : Nat} {l : Lock} {n : Nat}
    (h : JointLock r σ l n) (hf : l.fast = true) : ∃ v j q x, WrittenBy r l n v j q x := by
  rcases jointLock_iff.mp h with h | ⟨v, j, t, pre, post, rfl, he, hw, hds, hvH, hl, -, -⟩
  · obtain ⟨hn, v, hvn, hl, -, -⟩ := honestFastLock_iff.mp h
    obtain ⟨j, hj, q, hq, hqs, x, hc, hx⟩ := writer_atCut v n l hl hf
    have hsub := store_subset_honestBlocks hv hn hvn
    obtain ⟨R, hR, -⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v n)).2.2.1 l hl
    refine ⟨v, j, q, x, hj, by omega, fun hf' => hvn (r.2.faultyAt_mono
      (cutTime_mono' hv (by omega) hn) hf'), hq, hqs, hc,
      runExtends_of_local hsub (hsub hR) hx⟩
  · have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨j', hj', q, hq, hqs, x, hc, hx⟩ := writer_tickPre v he hw hds l hl hf
    have hte : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
    have hτH : r.2.cutTime (j + 1) ≤ r.2.horizon := by
      have hv' : r.2.ExecutionValid := hv
      simp only [Model.Run.cutTime, List.getElem?_eq_getElem hj]
      exact (hv'.in_horizon _ (List.getElem_mem hj)).2
    have hvt : r.2.point.HonestAt v (r.2.cutTime (j + 1)) :=
      fun hf' => hvH (r.2.faultyAt_mono hτH hf')
    have hsub := (tickPre_store_sub hv he hw hds).trans (store_subset_honestBlocks hv hj hvt)
    have hc' := (Family.nodeStepOn_tickPre r (Compat.grows_step _ _ fun _ => True) v he hw trivial
      hds (Compat.grows_refl _)).2.1
    obtain ⟨R, hR, -⟩ := (AC.nodeChain_iff.mp hc').2.2.1 l hl
    refine ⟨v, j', q, x, hj', by omega, fun hf' => hvt (r.2.faultyAt_mono
      (cutTime_mono' hv (by omega) hj) hf'), hq, hqs, hc,
      runExtends_of_local hsub (hsub hR) hx⟩

/-- **Two locks of one slot written by regular reads are comparable**, given the relay of regular
reads (`RegularRelayed`), a slot after the GST and reads by the service horizon. -/
theorem regular_written_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hR : RegularRelayed r g z)
    {l₁ l₂ : Lock} {n₁ n₂ : Nat} {v₁ v₂ : V} {j₁ j₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {x₁ x₂ : Node} (h₁ : WrittenBy r l₁ n₁ v₁ j₁ q₁ x₁) (h₂ : WrittenBy r l₂ n₂ v₂ j₂ q₂ x₂)
    (hk₁ : q₁.kind = .regular) (hk₂ : q₂.kind = .regular) (hs : l₁.slot = l₂.slot)
    (hg : g ≤ 4 * r.1.ΔAC * l₁.slot) (hz₁ : r.2.cutTime (j₁ + 1) ≤ z)
    (hz₂ : r.2.cutTime (j₂ + 1) ≤ z) : NodesComparable r l₁.target l₂.target := by
  obtain ⟨-, hj₁, hv₁, hq₁, hqs₁, hc₁, hx₁⟩ := h₁
  obtain ⟨-, hj₂, hv₂, hq₂, hqs₂, hc₂, hx₂⟩ := h₂
  have reg : ∀ {q : Tally (Fintype.card V)} {x : Node} {L : Family.Local ep (Model.pubOf r.1)},
      q.kind = .regular → Compat.Confirms (Family.params L) q x →
      Confirmation.getConfirmation q.frame q.slot q.heads = some x := by
    intro q x L hk hc
    rcases Compat.confirms_iff.mp hc with ⟨-, h⟩ | ⟨hk', -⟩
    · exact h
    · rw [hk] at hk'; cases hk'
  have hr₁ : RegularRead r v₁ j₁ q₁ l₁.slot x₁ :=
    regularRead_iff.mpr ⟨hj₁, hv₁, hq₁, hk₁, hqs₁, hqs₁ ▸ reg hk₁ hc₁⟩
  have hr₂ : RegularRead r v₂ j₂ q₂ l₁.slot x₂ :=
    regularRead_iff.mpr ⟨hj₂, hv₂, hq₂, hk₂, hqs₂.trans hs.symm, (hqs₂.trans hs.symm) ▸ reg hk₂ hc₂⟩
  rcases nodesComparable_iff.mp
    (regularReads_comparable_of_relayed hv hnc hR hr₁ hr₂ hg hz₁ hz₂) with h | h
  · exact nodesComparable_of_common hv hnc (runExtends_trans hx₁ h) hx₂
  · exact nodesComparable_of_common hv hnc hx₁ (runExtends_trans hx₂ h)

end Consensus.EpbsGoldilocks

end
