module
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Handlers

public section

/-! # Stable laws of FG attestation receipt -/

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type}

/-- Attestation receipt changes only the pool. Here it is the resulting pool of the handler. -/
theorem onAttestation_eq_update_atts (st : Store P ACP) (b : FG.Att P.n) :
    st.onAttestation b = { st with atts := (st.onAttestation b).atts } := by
  obtain ⟨atts, h⟩ := st.onAttestation_eq b
  rw [h]

/-- The pool contains just the old attestations and the one received, regardless of order. -/
theorem mem_onAttestation_iff {st : Store P ACP} {a b : FG.Att P.n} :
    a ∈ (st.onAttestation b).atts ↔ a ∈ st.atts ∨ a = b := by
  change a ∈ (if b ∈ st.atts then st else { st with atts := st.atts ++ [b] }).atts ↔ _
  split
  · rename_i hb
    exact ⟨Or.inl, fun h => h.elim id (fun hab => hab ▸ hb)⟩
  · exact List.mem_append.trans (or_congr Iff.rfl List.mem_singleton)

end Consensus.Goldilocks.Store

end
