module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedActions

public section

/-! # Signing before immediate local admission

Immediate local admissions follow their own signing cut; delayed admissions
come only from the held rows at the poll's input. These are native cut-list
facts, independent of registry admission and of stock FG execution.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

private theorem admissionCuts_att_mem (as : List (FG.Att sp.n)) {a : FG.Att sp.n}
    (hm : Cut.fg (.attestation a) ∈ admissionCuts as) : a ∈ as := by
  induction as with
  | nil => rw [admissionCuts_nil] at hm; cases hm
  | cons b bs ih =>
    rw [admissionCuts_cons] at hm
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hm)

private theorem updateCuts_attestation_source (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) {p : Nat} {a : FG.Att sp.n}
    (hp : (updateCuts st ++ updateAdmissions release st)[p]? =
      some (.fg (.attestation a))) :
    ∃ q < p, ∃ B, (updateCuts st ++ updateAdmissions release st)[q]? =
      some (.fg (.attest B (some a))) := by
  classical
  rw [updateCuts_eq, updateAdmissions_eq] at hp ⊢
  dsimp only at hp ⊢
  cases ht : AC.acToFG sp st.node.ac st.node.fg.toStore.toFrame st.envelope.now
    with
  | mk ac target =>
    simp only [ht] at hp ⊢
    cases target with
    | none =>
      cases p <;> simp at hp
    | some B =>
      unfold Node.attest at hp ⊢
      cases ha : st.node.fg.toStore.attest st.node.record st.envelope.self B with
      | none =>
        simp only [ha] at hp
        cases p with
        | zero => simp at hp
        | succ p => cases p <;> simp at hp
      | some ar =>
        rcases ar with ⟨b, record⟩
        simp only [ha] at hp ⊢
        split at hp
        · rename_i hr
          cases p with
          | zero => simp at hp
          | succ p =>
            cases p with
            | zero => simp at hp
            | succ p =>
              cases p with
              | zero =>
                have hab : b = a := by simpa using hp
                subst b
                exact ⟨1, by decide, B, by simp [hr]⟩
              | succ p => simp at hp
        · cases p with
          | zero => simp at hp
          | succ p => cases p <;> simp at hp

/-- A poll admission is either a held input row or has an earlier signing
cut in this same poll, not merely somewhere in its engine event. -/
theorem pollCuts_attestation_source (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) {p : Nat} {a : FG.Att sp.n}
    (hp : (pollCuts release st)[p]? = some (.fg (.attestation a))) :
    a ∈ st.envelope.held ∨ ∃ q < p, ∃ B,
      (pollCuts release st)[q]? = some (.fg (.attest B (some a))) := by
  classical
  rw [pollCuts_eq] at hp ⊢
  generalize he : (if release st.envelope.self st.envelope.now && st.envelope.ticked then
    admissionCuts st.envelope.held else []) = pre at hp ⊢
  by_cases hlt : p < pre.length
  · rw [List.getElem?_append_left hlt] at hp
    left
    have hm : .fg (.attestation a) ∈ pre := List.mem_of_getElem? hp
    rw [← he] at hm
    split at hm
    · exact admissionCuts_att_mem _ hm
    · cases hm
  · have hle : pre.length ≤ p := by omega
    rw [List.getElem?_append_right hle] at hp
    dsimp only at hp ⊢
    split at hp
    · rename_i hd
      obtain ⟨q, hq, B, hs⟩ := updateCuts_attestation_source release _ hp
      right
      refine ⟨pre.length + q, by omega, B, ?_⟩
      rw [ite_eq_left hd, List.getElem?_append_right (by omega)]
      simpa only [Nat.add_sub_cancel_left] using hs
    · simp at hp

end Consensus.Goldilocks.Dynasty.Simulation
end
