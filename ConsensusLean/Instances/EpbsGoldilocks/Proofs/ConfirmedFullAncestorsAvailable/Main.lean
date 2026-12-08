module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample

/-! # Availability of FULL blocks on the confirmed prefix -/

public section

namespace Consensus.EpbsGoldilocks

private theorem full_on_path {n : Nat} {blocks : List (Beacon n)} {tip : Node} {B : Beacon n}
    (unique : ∀ D ∈ blocks, ∀ C ∈ blocks, D.root = C.root → D = C)
    (h : (B, .full) ∈ refinedPath blocks tip) :
    B ∈ blocks ∧ (tip = ⟨B.root, .full⟩ ∨ ∃ C ∈ blocks, ChildBinds B C .full) := by
  classical
  unfold refinedPath at h
  generalize blocks.length = k at h
  induction k generalizing tip with
  | zero => simp [refinedPath.collect] at h
  | succ k ih =>
    simp only [refinedPath.collect] at h
    split at h
    · simp at h
    rename_i C hC
    have last (he : (B, Status.full) = (C, tip.status)) :
        B ∈ blocks ∧ (tip = ⟨B.root, .full⟩ ∨ ∃ D ∈ blocks, ChildBinds B D .full) := by
      obtain ⟨rfl, hs⟩ := Prod.mk.inj he
      have hr : B.root = tip.root := by simpa using List.find?_some hC
      refine ⟨List.mem_of_find?_eq_some hC, Or.inl ?_⟩
      cases tip
      exact Node.mk.injEq .. |>.mpr ⟨hr.symm, hs.symm⟩
    cases hp : C.parent with
    | none =>
      simp only [hp, Option.bind_none, List.nil_append, List.mem_singleton] at h
      exact last h
    | some p =>
      simp only [hp, Option.bind_some] at h
      split at h
      · simp only [List.nil_append, List.mem_singleton] at h
        exact last h
      rename_i D hD
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · obtain ⟨hB, he | hbind⟩ := ih h
        · have hm := List.mem_of_find?_eq_some hD
          have hr : D.root = B.root := congrArg Node.root he
          obtain rfl := unique D hm B hB hr
          have htest := List.find?_some hD
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htest
          have hs := congrArg Node.status he
          change (if _ then Status.full else Status.empty) = Status.full at hs
          split at hs
          · exact ⟨hB, Or.inr ⟨C, List.mem_of_find?_eq_some hC,
              hp.trans (congrArg some htest.1.symm), htest.2, by assumption⟩⟩
          · cases hs
        · exact ⟨hB, Or.inr hbind⟩
      · exact last h

private theorem sampled_of_full_tip {ep : EpbsParams} {p : Model.Public}
    {L : Family.Local ep p} (h : FullParentsSampled L) {B : Beacon p.n}
    (hB : L.node.fg.blocks B.root = some B)
    (htip : AC.refinedTip (Family.params L) L.node.ac (Goldilocks.Node.frame L.node) L.time =
      ⟨B.root, .full⟩) : ∃ τ, (payloadId B, τ) ∈ L.node.ac.observations := by
  let Φ := Goldilocks.Node.frame L.node
  let H := AC.outputHead (Family.params L) L.node.ac Φ L.time
  have hext : Extends Φ ⟨B.root, .full⟩ H := by
    simp only [AC.refinedTip, Confirmation.deepest] at htip
    split at htip
    · rename_i hex
      exact htip ▸ hex.choose_spec.1.2.2
    · have hstatus : Status.pending = Status.full := congrArg Node.status htip
      cases hstatus
  rcases hext.cases_head with he | ⟨_, ⟨D, hD, hr, hsplit | ⟨_, C, hC, _, hbind⟩⟩, -⟩
  · have hs : H.status = .full := (congrArg Node.status he).symm
    obtain ⟨D, hD, hr, hdom⟩ := outputHead_full_in_domain _ _ _ _ hs
    have hDs : L.node.fg.blocks D.root = some D := hD.1.1
    rw [show D.root = B.root from hr.trans (congrArg Node.root he).symm] at hDs
    obtain rfl := Option.some.inj (hDs.symm.trans hB)
    have hn (hp : H.status = .pending) : False := Status.noConfusion (hs.symm.trans hp)
    exact sample_of_ready ((hdom.resolve_left hn).1 hs)
  · cases hsplit.1
  · have hDs : L.node.fg.blocks D.root = some D := hD.1
    rw [show D.root = B.root from hr] at hDs
    obtain rfl := Option.some.inj (hDs.symm.trans hB)
    exact h.sampled_of_binding (B := D) (C := C) hB hC.1 hbind

/-- Every FULL entry on the confirmed prefix was sampled by that reader, either on
admission of a FULL-binding child or when selecting the current FULL head. -/
theorem confirmedFullAncestorsAvailable {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams) :
    ConfirmedFullAncestorsAvailable (V := V) ep := by
  intro r avail hv _ hAdm v t B hr hB
  let i := ((epbsSystem ep V).trace r).endCut t
  let L := Reads.atCut r v i
  let tip := AC.refinedTip (Family.params L) L.node.ac (Goldilocks.Node.frame L.node) L.time
  change (B, .full) ∈ refinedPath (L.node.ac.blocks.map Prod.fst) tip at hB
  have hInv : FullParentsSampled L := run_fullParentsSampled r.2 i v
  obtain ⟨hmem, htip | ⟨C, hC, hbind⟩⟩ := full_on_path (Family.retained_headers r v i).2 hB <;>
    obtain ⟨D, hD, rfl⟩ := Family.retained_header_in_store r v i hmem
  · obtain ⟨τ, hτ⟩ := sampled_of_full_tip hInv (B := D) hD htip
    exact read_sample_available hv hAdm.relayed hr hτ
  · obtain ⟨E, hE, rfl⟩ := Family.retained_header_in_store r v i hC
    obtain ⟨τ, hτ⟩ := hInv.sampled_of_binding (B := D) (C := E) hD hE hbind
    exact read_sample_available hv hAdm.relayed hr hτ

end Consensus.EpbsGoldilocks

end
