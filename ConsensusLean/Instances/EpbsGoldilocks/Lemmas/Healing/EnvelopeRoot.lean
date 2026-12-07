module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay

/-! # Honest envelope traffic avoids the genesis root

`AC.receive` ignores an envelope for the genesis root, so no AC call adds a receipt for it, and
no AC call emits an envelope. Hence an honest node never sends or admits a genesis envelope. -/

public section

namespace Consensus.EpbsGoldilocks

open Family CallLog Model

/-- **An AC call adds only envelope receipts of a root other than the genesis root.** -/
theorem acStep_envelopes_root {sp : Goldilocks.AC.ACParams} (self : Fin sp.n)
    (A : State sp.n) (Φ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call) :
    ∀ x ∈ ((epbsAC sp).step self A Φ t c).1.envelopes,
      x ∈ A.envelopes ∨ x.1.root ≠ sp.genesisRoot := by
  classical
  intro x hx
  cases c with
  | tick =>
    change x ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t self).1.envelopes at hx
    rw [tick_envelopes] at hx
    exact Or.inl hx
  | proposal =>
    change x ∈ (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1.envelopes at hx
    unfold AC.proposal at hx
    dsimp only at hx
    split at hx <;> exact Or.inl hx
  | toFG => exact Or.inl hx
  | message m =>
    change x ∈ (AC.tryHead sp (AC.optimistic sp (AC.receive sp (eraseState A) t m)
      (eraseFrame Φ) t) (eraseFrame Φ) t self).1.envelopes at hx
    rw [tryHead_envelopes, optimistic_envelopes] at hx
    cases m <;> simp only [AC.receive] at hx
    case envelope P =>
      split at hx
      · exact Or.inl hx
      · rename_i hh
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr fun hg => hh (Or.inr hg)
        · exact Or.inl hx
    all_goals (try split at hx) <;> exact Or.inl hx
  | block B =>
    change x ∈ (AC.tryHead sp (AC.optimistic sp
      (if ∃ C u, (C,u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
        else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
      (eraseFrame Φ) t) (eraseFrame Φ) t self).1.envelopes at hx
    rw [tryHead_envelopes, optimistic_envelopes] at hx
    split at hx <;> exact Or.inl hx
  | restart => exact Or.inl hx

/-- **No AC call emits an envelope.** -/
theorem acStep_emits_no_envelope {sp : Goldilocks.AC.ACParams} (self : Fin sp.n)
    (A : State sp.n) (Φ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call) :
    ∀ em ∈ ((epbsAC sp).step self A Φ t c).2, ∀ P, em.msg ≠ .envelope P := by
  by_cases hc : c = .restart
  · subst hc
    exact fun em hem => (nomatch hem)
  · exact (AC.envelopes_step A Φ t self c hc).2.2

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **A node never sends or admits an envelope for the genesis root.** -/
theorem sendOrAdmit_envelope_root_ne {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat} {P : Envelope (Fintype.card V)}
    (hs : SendOrAdmitAt r x i (.envelope P)) : P.root ≠ ep.genesisRoot := by
  obtain ⟨-, -, e, he, ℓ, hc, h⟩ := hs
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
  have hroot := acStep_envelopes_root self e.acPre ℓ.frame (evtTime r i) ℓ.call
  have hemit := acStep_emits_no_envelope self e.acPre ℓ.frame (evtTime r i) ℓ.call
  rw [hstep] at hroot hemit
  rcases h with ⟨em, hem, hm⟩ | ⟨-, hpre, u, hpost⟩
  · exact (hemit em hem P hm).elim
  · exact ((hroot _ hpost).resolve_left fun hx => hpre ⟨u, hx⟩)

end Consensus.EpbsGoldilocks

end
