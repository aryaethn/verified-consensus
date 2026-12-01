module
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.AC

@[expose] public section

/-! # Run kit: the proposer fields and the offers

Reusable facts about the ePBS AC (`Spec/AC`) for L1 witnesses with external bids. -/

namespace Consensus.EpbsGoldilocks.Kit

open Goldilocks.AC (ACParams ETime)

/-! ## The proposer fields and the offers

`OfferKeep extra A B`: `B` keeps `A`'s proposer key, designation and offers, and adds only
offers satisfying `extra`. Every node call keeps them this way, adding only a delivered bid
(`offerKeep_step`). With every held offer an external bid `b` of the slot, a non-designated
proposer builds on `b` (`proposal_bid_offer`). -/

section Offers

variable {sp : ACParams}

def OfferKeep (extra : Bid sp.n → Prop) (A B : State sp.n) : Prop :=
  B.proposerKey = A.proposerKey ∧ B.designated = A.designated ∧
    (∀ b ∈ A.offers, b ∈ B.offers) ∧ ∀ b ∈ B.offers, b ∈ A.offers ∨ extra b

theorem OfferKeep.refl' {extra : Bid sp.n → Prop} {A B : State sp.n}
    (hk : B.proposerKey = A.proposerKey) (hd : B.designated = A.designated)
    (ho : B.offers = A.offers) : OfferKeep extra A B :=
  ⟨hk, hd, fun _ h => ho ▸ h, fun _ h => Or.inl (ho ▸ h)⟩

theorem OfferKeep.trans {e : Bid sp.n → Prop} {A B C : State sp.n} (h1 : OfferKeep e A B)
    (h2 : OfferKeep e B C) : OfferKeep e A C :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun b hb => h2.2.2.1 b (h1.2.2.1 b hb),
    fun b hb => (h2.2.2.2 b hb).elim (h1.2.2.2 b) Or.inr⟩

theorem OfferKeep.mono {e e' : Bid sp.n → Prop} {A B : State sp.n} (h : OfferKeep e A B)
    (he : ∀ b, e b → e' b) : OfferKeep e' A B :=
  ⟨h.1, h.2.1, h.2.2.1, fun b hb => (h.2.2.2 b hb).imp_right (he b)⟩

theorem offerKeep_receive (A : State sp.n) (t : Time) (m : Message sp.n) :
    OfferKeep (fun b => m = .bid b) A (AC.receive sp A t m) := by
  cases m <;> dsimp only [AC.receive]
  case bid b =>
    split_ifs
    · exact .refl' rfl rfl rfl
    · refine ⟨rfl, rfl, fun x hx => List.mem_append_left _ hx, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (by rw [List.mem_singleton.1 hx])
  all_goals first | exact .refl' rfl rfl rfl | (split_ifs <;> exact .refl' rfl rfl rfl)

theorem offerKeep_optimistic {e : Bid sp.n → Prop} (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    OfferKeep e A (AC.optimistic sp A Φ t) := by
  classical
  unfold AC.optimistic AC.record; dsimp only
  split <;> split_ifs <;> exact .refl' rfl rfl rfl

theorem offerKeep_tryHead {e : Bid sp.n → Prop} (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (self : Fin sp.n) : OfferKeep e A (AC.tryHead sp A Φ t self).1 := by
  classical
  unfold AC.tryHead; dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.proposerKey = A.proposerKey ∧ U.designated = A.designated ∧
      U.offers = A.offers := by
    have : (AC.walk sp A Φ t false false).1.proposerKey = A.proposerKey ∧
      (AC.walk sp A Φ t false false).1.designated = A.designated ∧
      (AC.walk sp A Φ t false false).1.offers = A.offers := ⟨rfl, rfl, rfl⟩
    rw [hw] at this; exact this
  split
  · exact .refl' rfl rfl rfl
  split
  · exact .refl' rfl rfl rfl
  refine OfferKeep.trans (.refl' hU.1 hU.2.1 hU.2.2) (OfferKeep.trans ?_
    (offerKeep_optimistic _ _ _))
  exact (offerKeep_receive _ _ _).mono fun b h => by cases h

theorem offerKeep_tick {e : Bid sp.n → Prop} (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (self : Fin sp.n) : OfferKeep e A (AC.tick sp A Φ t self).1 := by
  classical
  unfold AC.tick; dsimp only
  split
  · exact .refl' rfl rfl rfl
  split
  · exact offerKeep_tryHead ..
  split
  · have hU : OfferKeep e A (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact .refl' rfl rfl rfl
      · unfold AC.regular AC.record; dsimp only
        split
        · exact .refl' rfl rfl rfl
        · split_ifs <;> exact .refl' rfl rfl rfl
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU
    split
    · generalize AC.walk sp U Φ t false true = w
      obtain ⟨sc, H, d⟩ := w
      refine hU.trans (OfferKeep.trans (.refl' rfl rfl rfl) (OfferKeep.trans ?_
        (.refl' rfl rfl rfl)))
      exact (offerKeep_receive _ _ _).mono fun b h => by cases h
    · exact hU
  · exact .refl' rfl rfl rfl

theorem offerKeep_proposal {e : Bid sp.n → Prop} (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    OfferKeep e A (AC.proposal sp A Φ t).1 := by
  classical
  unfold AC.proposal; dsimp only
  split
  · exact .refl' rfl rfl rfl
  · generalize AC.walk sp A Φ t true = w
    obtain ⟨sc, H, d⟩ := w
    exact .refl' rfl rfl rfl

/-- A node call keeps the proposer fields and the offers, adding only a delivered bid. -/
theorem offerKeep_step (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) :
    OfferKeep (fun b => c = .message (.bid b)) A ((epbsAC sp).step self A Φ t c).1 := by
  classical
  have he : OfferKeep (fun b => c = .message (.bid b)) A (eraseState A) := .refl' rfl rfl rfl
  cases c with
  | tick => exact he.trans (offerKeep_tick ..)
  | proposal => exact he.trans (offerKeep_proposal ..)
  | toFG => exact he
  | message m =>
    exact he.trans (((offerKeep_receive _ _ _).mono fun b h => by rw [h]).trans
      ((offerKeep_optimistic _ _ _).trans (offerKeep_tryHead ..)))
  | block B =>
    refine he.trans (OfferKeep.trans ?_
      ((offerKeep_optimistic _ _ _).trans (offerKeep_tryHead ..)))
    split
    · exact .refl' rfl rfl rfl
    · exact .refl' rfl rfl rfl
  | restart => exact .refl' rfl rfl rfl

/-- A delivered bid is held after the call. -/
theorem bid_mem_step (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (b : Bid sp.n) : b ∈ ((epbsAC sp).step self A Φ t (.message (.bid b))).1.offers := by
  classical
  have h1 : b ∈ (AC.receive sp (eraseState A) t (.bid b)).offers := by
    dsimp only [AC.receive]
    split_ifs with h
    · exact h
    · exact List.mem_append_right _ (List.mem_singleton_self _)
  exact ((offerKeep_optimistic (e := fun _ => False) _ _ _).trans
    (offerKeep_tryHead _ _ _ self)).2.2.1 b h1

/-- A non-designated proposer whose held offers are all the external bid `b` of the slot, held,
builds on `b`. -/
theorem proposal_bid_offer {A : State sp.n} {Φ : Frame sp.n} {t : Time}
    {dh : Goldilocks.DutyHead sp.n (List (Goldilocks.FG.Att sp.n)) (Header sp.n)}
    {hd : Header sp.n} (h : (AC.proposal sp A Φ t).2 = some (dh, hd))
    (hdes : A.designated (sp.slot t) = false) {b : Bid sp.n} (hoff : ∀ x ∈ A.offers, x = b)
    (hb : b ∈ A.offers) (hs : b.slot = sp.slot t) (hk : b.builder ≠ A.proposerKey) :
    hd.bid = b := by
  classical
  unfold AC.proposal at h
  dsimp only at h
  split at h
  · cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  dsimp only
  have hf : (A.offers.filter fun x =>
      decide (x.slot = sp.slot t ∧ x.builder ≠ A.proposerKey)).head? = some b := by
    have hm : b ∈ A.offers.filter fun x =>
        decide (x.slot = sp.slot t ∧ x.builder ≠ A.proposerKey) :=
      List.mem_filter.2 ⟨hb, decide_eq_true ⟨hs, hk⟩⟩
    have hall : ∀ x ∈ A.offers.filter fun x => decide (x.slot = sp.slot t ∧
        x.builder ≠ A.proposerKey), x = b := fun x hx => hoff x (List.mem_filter.1 hx).1
    generalize A.offers.filter (fun x => decide (x.slot = sp.slot t ∧
      x.builder ≠ A.proposerKey)) = l at hm hall
    cases l with
    | nil => cases hm
    | cons x l => rw [List.head?_cons, hall x List.mem_cons_self]
  rw [hdes, hf]
  rfl

end Offers

end Consensus.EpbsGoldilocks.Kit
