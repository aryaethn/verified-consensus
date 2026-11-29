module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Handlers

public section

/-! # The Goldilocks ordered, duplicate-free attestation insertion rule -/

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type}

/-- A previously received attestation is ignored; a new one is appended. -/
theorem onAttestation_eq_if_mem (st : Store P ACP) (b : FG.Att P.n) :
    st.onAttestation b = if b ∈ st.atts then st else { st with atts := st.atts ++ [b] } := by
  rfl

end Consensus.Goldilocks.Store

end
