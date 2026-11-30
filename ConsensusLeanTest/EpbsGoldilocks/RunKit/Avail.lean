module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

@[expose] public section

/-! # Run kit: availability from honest releases

`releasedAvail r`: a payload is available at `t` when an honest node released, by `t`, an
authenticated envelope of its own key binding a beacon with that payload identity. It is never
`True` on its own: it holds only for payloads some honest node actually released. It meets the
first two clauses of `ServiceR` on every run (`releasedAvail_release`, `releasedAvail_mono`). -/

namespace Consensus.EpbsGoldilocks.Kit

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- The payloads of honestly released envelopes. -/
def releasedAvail (r : (epbsSystem ep V).Run) (b : PayloadId) (t : Time) : Prop :=
  ∃ (v : V) (B : Beacon (Fintype.card V)) (P : Envelope (Fintype.card V)) (o : Wire.Object _)
    (τ : Time), τ ≤ t ∧
    r.2.point.HonestAt v τ ∧ r.2.key P.signer = v ∧ P.Binds B id ∧ r.2.releases v o τ ∧
    o.msg = .data (.ac (.envelope P)) ∧ Wire.authentic o (.envelope P) ∧ payloadId B = b

theorem releasedAvail_release (r : (epbsSystem ep V).Run) :
    ∀ v B (P : Envelope (Fintype.card V)) o t, r.2.point.HonestAt v t → r.2.key P.signer = v →
      P.Binds B id → r.2.releases v o t → o.msg = .data (.ac (.envelope P)) →
      Wire.authentic o (.envelope P) → releasedAvail r (payloadId B) t :=
  fun v B P o t hh hk hb hr hm ha => ⟨v, B, P, o, t, le_rfl, hh, hk, hb, hr, hm, ha, rfl⟩

theorem releasedAvail_mono (r : (epbsSystem ep V).Run) :
    ∀ b t u, releasedAvail r b t → t ≤ u → u ≤ r.2.point.horizon → releasedAvail r b u :=
  fun _ _ _ ⟨v, B, P, o, τ, hτ, h⟩ htu _ => ⟨v, B, P, o, τ, hτ.trans htu, h⟩

/-- The payload identity is read off the envelope. -/
theorem payloadId_of_binds {n : Nat} {P : Envelope n} {B : Beacon n} (h : P.Binds B id) :
    payloadId B = ⟨P.slot, P.root, P.payload⟩ := by
  obtain ⟨-, h1, h2, h3⟩ := h
  simp [payloadId, h1, h2, ← h3]

end Consensus.EpbsGoldilocks.Kit
