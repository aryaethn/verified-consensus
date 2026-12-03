module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Frames

@[expose] public section

/-! # Healthy kit: FG stores holding a chain

A store whose held blocks are exactly a chain `cc` from genesis (`StoreChain`). On such a store
ancestry is slot order (`StoreChain.anc`) and viability is decidable (`viable_iff`). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks

/-- The store holds exactly the blocks of `cc`, keyed by root. -/
def StoreChain (st : StoreH) (cc : List Blk) : Prop :=
  ∀ (r : Nat) (X : Blk), st.blocks r = some X ↔ X ∈ cc ∧ X.root = r

theorem StoreChain.tree {st : StoreH} {cc : List Blk} (h : StoreChain st cc) :
    st.tree = {B | B ∈ cc} := by
  ext B; exact (h B.root B).trans (and_iff_left rfl)

theorem StoreChain.anc {st : StoreH} {cc : List Blk} (h : StoreChain st cc) (hc : Chain cc)
    {X Y : Blk} (hX : X ∈ cc) (hY : Y ∈ cc) : st.Anc X Y ↔ X.slot ≤ Y.slot := by
  change Goldilocks.Anc st.tree X Y ↔ _
  rw [h.tree]
  exact hc.anc_iff_slot hX hY

/-- `is_viable`, by slots. -/
def viableC (st : StoreH) (B : Blk) : Prop :=
  st.hmax ≤ (st.σ B.root).h ∨
    ((st.σ B.root).h + 1 = st.hmax ∧ (st.hj + 1 < st.hmax ∨ st.J.slot ≤ B.slot))

instance (st : StoreH) (B : Blk) : Decidable (viableC st B) := by unfold viableC; infer_instance

theorem StoreChain.viable_iff {st : StoreH} {cc : List Blk} (h : StoreChain st cc) (hc : Chain cc)
    (hJ : st.J ∈ cc) {B : Blk} (hB : B ∈ cc) : st.IsViable B ↔ viableC st B := by
  unfold Store.IsViable viableC
  rw [h.anc hc hJ hB]

/-- The finality update of `update_finality`, by slots on the chain `cc`. -/
noncomputable def updFinC (st : StoreH) (cc : List Blk) (σ : FG.ChainState spH.n) : StoreH :=
  let st₁ : StoreH := { st with hmax := max st.hmax σ.h }
  let st₂ : StoreH :=
    match st₁.blocks σ.J with
    | some X =>
        if st₁.F.slot ≤ X.slot ∧ (st₁.hj < σ.hj ∨ (st₁.hj = σ.hj ∧ st₁.J.root < σ.J)) then
          { st₁ with J := X, hj := σ.hj }
        else st₁
    | none => st₁
  match st₂.blocks σ.F with
  | some X =>
      if st₂.F.slot ≤ X.slot ∧ st₂.F.root ≠ X.root ∧ X.slot ≤ st₂.J.slot ∧
          (∃ B ∈ cc, X.slot ≤ B.slot ∧ viableC st₂ B) then
        { st₂ with F := X }
      else st₂
  | none => st₂

theorem StoreChain.mk' {st st' : StoreH} {cc : List Blk} (h : StoreChain st cc)
    (hb : st'.blocks = st.blocks) : StoreChain st' cc := by
  intro r X; rw [hb]; exact h r X

theorem hvd_iff {st : StoreH} {cc : List Blk} (h : StoreChain st cc) (hc : Chain cc)
    (hJ : st.J ∈ cc) {X : Blk} (hX : X ∈ cc) :
    st.HasViableDescendant X ↔ ∃ B ∈ cc, X.slot ≤ B.slot ∧ viableC st B := by
  unfold Store.HasViableDescendant
  rw [h.tree]
  constructor
  · rintro ⟨B, hB, ha, hv⟩
    exact ⟨B, hB, (h.anc hc hX hB).1 ha, (h.viable_iff hc hJ hB).1 hv⟩
  · rintro ⟨B, hB, ha, hv⟩
    exact ⟨B, hB, (h.anc hc hX hB).2 ha, (h.viable_iff hc hJ hB).2 hv⟩

open Classical in
theorem updFin_eq {st : StoreH} {cc : List Blk} (h : StoreChain st cc) (hc : Chain cc)
    (hF : st.F ∈ cc) (hJ : st.J ∈ cc) (σ : FG.ChainState spH.n) :
    st.updateFinality σ = updFinC st cc σ := by
  have hmem : ∀ r X, st.blocks r = some X → X ∈ cc := fun r X hX => ((h r X).1 hX).1
  have h₁ : StoreChain ({ st with hmax := max st.hmax σ.h } : StoreH) cc := h.mk' rfl
  have fin : ∀ st₂ : StoreH, st₂.blocks = st.blocks → st₂.F = st.F → st₂.J ∈ cc →
      ∀ X, st.blocks σ.F = some X →
      (st₂.Anc st₂.F X ↔ st₂.F.slot ≤ X.slot) ∧ (st₂.Anc X st₂.J ↔ X.slot ≤ st₂.J.slot) ∧
        (st₂.HasViableDescendant X ↔ ∃ B ∈ cc, X.slot ≤ B.slot ∧ viableC st₂ B) ∧
        (st₂.F ≠ X ↔ st₂.F.root ≠ X.root) := by
    intro st₂ hb hF₂ hJ₂ X hx
    have h₂ : StoreChain st₂ cc := h.mk' hb
    have hX := hmem _ _ hx
    refine ⟨h₂.anc hc (hF₂ ▸ hF) hX, h₂.anc hc hX hJ₂, hvd_iff h₂ hc hJ₂ hX,
      not_congr ⟨fun e => e ▸ rfl, fun e => hc.eq_of_root (hF₂ ▸ hF) hX e⟩⟩
  cases hj : st.blocks σ.J with
  | none =>
    cases hx : st.blocks σ.F with
    | none => simp only [Store.updateFinality, updFinC, hj, hx]
    | some Y =>
      obtain ⟨a1, a2, a3, a4⟩ := fin { st with hmax := max st.hmax σ.h } rfl rfl hJ Y hx
      simp only [Store.updateFinality, updFinC, hj, hx] at a1 a2 a3 a4 ⊢
      simp only [a1, a2, a3, a4]
  | some X =>
    have hX := hmem _ _ hj
    simp only [Store.updateFinality, updFinC, hj, h₁.anc hc hF hX, Store.LexLt]
    by_cases hc' : st.F.slot ≤ X.slot ∧ (st.hj < σ.hj ∨ (st.hj = σ.hj ∧ st.J.root < σ.J))
    · simp only [hc', and_self, ite_true]
      cases hx : st.blocks σ.F with
      | none => simp only
      | some Y =>
        obtain ⟨a1, a2, a3, a4⟩ := fin { st with hmax := max st.hmax σ.h, J := X, hj := σ.hj }
          rfl rfl hX Y hx
        simp only at a1 a2 a3 a4 ⊢
        simp only [a1, a2, a3, a4]
    · simp only [hc', ite_false]
      cases hx : st.blocks σ.F with
      | none => simp only
      | some Y =>
        obtain ⟨a1, a2, a3, a4⟩ := fin { st with hmax := max st.hmax σ.h } rfl rfl hJ Y hx
        simp only at a1 a2 a3 a4 ⊢
        simp only [a1, a2, a3, a4]

/-- The store with `B` inserted. -/
def insertS (st : StoreH) (B : Blk) (σ : FG.ChainState spH.n) : StoreH :=
  { st with
    blocks := Function.update st.blocks B.root (some B)
    σ := Function.update st.σ B.root σ }

theorem StoreChain.insert {st : StoreH} {cc : List Blk} (h : StoreChain st cc) {B : Blk}
    (hnew : st.blocks B.root = none) (σ : FG.ChainState spH.n) :
    StoreChain (insertS st B σ) (cc ++ [B]) := by
  intro r X
  simp only [insertS, Function.update_apply, List.mem_append, List.mem_singleton]
  split
  · rename_i hr
    subst hr
    constructor
    · rintro ⟨⟩; exact ⟨Or.inr rfl, rfl⟩
    · rintro ⟨hX | rfl, hXr⟩
      · have := (h _ X).2 ⟨hX, hXr⟩; rw [hnew] at this; cases this
      · rfl
  · rename_i hr
    rw [h r X]
    constructor
    · rintro ⟨hX, hXr⟩; exact ⟨Or.inl hX, hXr⟩
    · rintro ⟨hX | rfl, hXr⟩
      · exact ⟨hX, hXr⟩
      · exact absurd hXr.symm hr

open Classical in
theorem onBlock_chain {st : StoreH} {cc : List Blk} (h : StoreChain st cc) {B P : Blk}
    (hc : Chain (cc ++ [B])) (hF : st.F ∈ cc) (hJ : st.J ∈ cc) (hP : P ∈ cc)
    (hpar : B.parent = some P.root) (hnew : st.blocks B.root = none) {σ : FG.ChainState spH.n}
    (hσ : spH.toParams.fg.stateTransition (st.σ P.root) B.fgView = some σ) :
    st.onBlock B = some ((updFinC (insertS st B σ) (cc ++ [B]) σ).addAtts B.fgPayload) := by
  have h' := h.insert hnew σ
  have hPb : st.blocks P.root = some P := (h _ P).2 ⟨hP, rfl⟩
  have hFc : st.F ∈ cc ++ [B] := List.mem_append_left _ hF
  have hanc : Goldilocks.Anc (insert B st.tree) st.F B := by
    have : insert B st.tree = {X | X ∈ cc ++ [B]} := by
      rw [h.tree]; ext X
      simp only [List.mem_append, List.mem_singleton]
      exact or_comm
    rw [this]
    refine (hc.anc_iff_slot hFc (by simp)).2 ?_
    obtain ⟨i, hi, hiF⟩ := mem_index hF
    have h1 := hc.slot_lt (i := i) (j := cc.length) hi (by simp)
    rw [List.getElem_append_left hi, hiF] at h1
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at h1
    exact h1.le
  unfold Store.onBlock
  rw [hpar]
  dsimp only
  rw [hnew, hPb]
  split
  · rename_i hcond
    rcases hcond with hcond | hcond | hcond
    · exact (Bool.false_ne_true hcond).elim
    · exact (Bool.false_ne_true hcond).elim
    · exact absurd hanc hcond
  split
  · rename_i h0; exact absurd (hσ.symm.trans h0) (by simp)
  rename_i σ' h0
  obtain rfl : σ = σ' := Option.some.inj (hσ.symm.trans h0)
  congr 2
  exact updFin_eq h' hc hFc (List.mem_append_left _ hJ) σ

/-- Membership of an attestation, with its decidability fixed at `N`. -/
def attIn (a : FG.Att N) (l : List (FG.Att N)) : Prop := a ∈ l

instance (a : FG.Att N) (l : List (FG.Att N)) : Decidable (attIn a l) :=
  inferInstanceAs (Decidable (a ∈ l))

/-- `valid_attestation`, with its decidability fixed at `N`. -/
def validC (σ : FG.ChainState N) (a : FG.Att N) : Prop := σ.validAtt a

instance (σ : FG.ChainState N) (a : FG.Att N) : Decidable (validC σ a) :=
  inferInstanceAs (Decidable (σ.validAtt a))

/-- The filter of `proposal_attestations` on a chain. -/
def propAttP (st : StoreH) (cc : List Blk) (H : Blk) (a : FG.Att N) : Prop :=
  validC (st.σ H.root) a ∧ ¬ ∃ X ∈ cc, X.slot ≤ H.slot ∧ attIn a X.fgPayload

instance (st : StoreH) (cc : List Blk) (H : Blk) (a : FG.Att N) : Decidable (propAttP st cc H a) :=
  @instDecidableAnd _ _ (instDecidableValidC _ _) (@instDecidableNot _ (@List.decidableBEx _ _
    (fun _ => @instDecidableAnd _ _ (Nat.decLe _ _) (instDecidableAttIn _ _)) _))

/-- `proposal_attestations` on a store holding the chain `cc`, by slots. -/
def propAttsC (st : StoreH) (cc : List Blk) (H : Blk) : List (FG.Att N) :=
  st.atts.filter fun a => decide (propAttP st cc H a)

open Classical in
theorem propAtts_eq {st : StoreH} {cc : List Blk} (h : StoreChain st cc) (hc : Chain cc) {H : Blk}
    (hH : H ∈ cc) : st.proposalAttestations H = propAttsC st cc H := by
  unfold Store.proposalAttestations propAttsC propAttP validC attIn
  congr 1
  funext a
  refine decide_eq_decide.mpr (and_congr Iff.rfl (not_congr ?_))
  unfold Store.OnChain
  rw [h.tree]
  constructor
  · rintro ⟨X, hX, ha, hm⟩; exact ⟨X, hX, (h.anc hc hX hH).1 ha, hm⟩
  · rintro ⟨X, hX, ha, hm⟩; exact ⟨X, hX, (h.anc hc hX hH).2 ha, hm⟩

end Consensus.EpbsGoldilocks.Healthy

end
