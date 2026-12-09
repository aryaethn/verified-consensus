module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family

public section

/-! # Which objects get the FG delay

`Wire.isFGAtt o` holds of a signed FG attestation object, and of an unsigned relay wrapper whose
nonempty carried list holds only such objects (`isFGAtt_iff`). So an object whose own message is
an AC message, an item or a non-relay wrapper is delivered with the AC delay. -/

namespace Consensus.EpbsGoldilocks.Wire

variable {n : Nat}

theorem isFGAtt_iff (o : Object n) : isFGAtt o ↔
    (o.auth = .none ∧ o.msg = .data .forwarded ∧ o.carried ≠ [] ∧
      ∀ c ∈ o.carried, IsFGAttObj c) ∨ IsFGAttObj o := by
  obtain ⟨au, m, cs⟩ := o
  have hf : ¬ IsFGAttObj (Model.Obj.mk au (.data .forwarded) cs) := by
    rintro ⟨_, h, -⟩; cases h
  cases au with
  | signed k r => exact ⟨Or.inr, fun h => h.resolve_left fun h => nomatch h.1⟩
  | none =>
    cases m with
    | item i => exact ⟨Or.inr, fun h => h.resolve_left fun h => nomatch h.2.1⟩
    | data b =>
      cases b
      case forwarded => exact ⟨Or.inl ∘ fun h => ⟨rfl, rfl, h⟩, fun h => h.elim (·.2.2) hf.elim⟩
      all_goals exact ⟨Or.inr, fun h => h.resolve_left fun h => nomatch h.2.1⟩

/-- An object whose own message is not the relay wrapper is delivered with the FG delay only if
it is a signed FG attestation object. -/
theorem not_isFGAtt_of_ne {o : Object n} (hf : o.msg ≠ .data .forwarded)
    (ha : ∀ a, o.msg ≠ .data (.fg a)) : ¬ isFGAtt o := by
  rw [isFGAtt_iff]
  rintro (⟨-, h, -⟩ | ⟨a, h, -⟩)
  exacts [hf h, ha a h]

/-- A signed object is delivered with the FG delay only if it is a signed FG attestation object. -/
theorem not_isFGAtt_of_signer {o : Object n} {k : Fin n} (hs : o.signer? = some k)
    (ha : ∀ a, o.msg ≠ .data (.fg a)) : ¬ isFGAtt o := by
  rw [isFGAtt_iff]
  rintro (⟨h, -⟩ | ⟨a, h, -⟩)
  · rw [Model.Obj.signer?, h] at hs; cases hs
  · exact ha a h

/-- An AC message is delivered with the AC delay. -/
theorem not_isFGAtt_of_ac {o : Object n} {m : Message n} (h : o.msg = .data (.ac m)) :
    ¬ isFGAtt o :=
  not_isFGAtt_of_ne (by rw [h]; nofun) (fun _ => by rw [h]; nofun)

end Consensus.EpbsGoldilocks.Wire

end
