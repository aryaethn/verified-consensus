module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

public section

/-! # Payload identity of an envelope

An envelope names its payload by slot, root and data; a binding envelope names its block's. -/

namespace Consensus.EpbsGoldilocks

/-- Payload identity as read directly from the released envelope. -/
def envelopePayload {n : Nat} (P : Envelope n) : PayloadId := ⟨P.slot, P.root, P.payload⟩

theorem envelopePayload_eq {n : Nat} (P : Envelope n) :
    envelopePayload P = ⟨P.slot, P.root, P.payload⟩ := by rfl

theorem payloadId_of_binds {n : Nat} {P : Envelope n} {B : Beacon n} (h : P.Binds B id) :
    payloadId B = envelopePayload P := by
  obtain ⟨-, hslot, hroot, hdata⟩ := h
  simp only [payloadId, envelopePayload, hslot, hroot, ← hdata, id_eq]

end Consensus.EpbsGoldilocks

end
