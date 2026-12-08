module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCuts

public section

namespace Consensus.Goldilocks.Dynasty.Node

variable {P : Params} {A : NodeAC P} {R : Registry P.n}

/-- A successful native block handler has exactly two adjacent cuts. The
admission witness is retained, rather than inferred from a replay fallback. -/
theorem onBlock_cuts_cases (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (b : A.Blk) :
    (onBlock encode self st t b).2 = [] ∨
    (onBlock encode self st t b).2 = [.fg (.block b false)] ∨
    ∃ fg, st.fg.onBlock encode b = some fg ∧ b.slot ≤ P.slotOf t ∧
      (onBlock encode self st t b).2 =
        [.fg (.block b true), (acCall self { st with fg } t (.block b)).2] := by
  classical
  unfold onBlock
  split
  · exact Or.inl rfl
  · rename_i ht
    split
    · exact Or.inr (Or.inl rfl)
    · rename_i fg he
      exact Or.inr (Or.inr ⟨fg, he, by omega, rfl⟩)

/-- Native block adjacency: accepted FG cuts and AC block calls occur as a
pair, with successful registry admission and the same clock. Other cuts
cannot masquerade as either half of the pair. -/
inductive BlockLaws (encode : A.Payload → Nat) (self : Fin P.n) (t : Time) :
    NodeState A R → List (Cut A) → Prop
  | nil (st) : BlockLaws encode self t st []
  | other (st) (c : Cut A) (cs)
      (hfg : ∀ b, c ≠ .fg (.block b true))
      (hac : ∀ l : ACLabel A, c = .ac l → ∀ b, l.call ≠ .block b)
      (tail : BlockLaws encode self t (cutPost encode self t st c) cs) :
      BlockLaws encode self t st (c :: cs)
  | block (st) (b : A.Blk) (fg) (cs)
      (accepted : st.fg.onBlock encode b = some fg)
      (not_future : b.slot ≤ P.slotOf t)
      (tail : BlockLaws encode self t
        (cutPost encode self t
          (cutPost encode self t st (.fg (.block b true)))
          (acCall self { st with fg } t (.block b)).2) cs) :
      BlockLaws encode self t st
        (.fg (.block b true) :: (acCall self { st with fg } t (.block b)).2 :: cs)

theorem blockLaws_append (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (cs ds : List (Cut A))
    (hc : BlockLaws encode self t st cs)
    (hd : BlockLaws encode self t (cs.foldl (cutPost encode self t) st) ds) :
    BlockLaws encode self t st (cs ++ ds) := by
  induction hc with
  | nil => exact hd
  | other st c cs hfg hac _ ih => exact .other st c _ hfg hac (ih hd)
  | block st b fg cs ha ht _ ih => exact .block st b fg _ ha ht (ih hd)

theorem blockLaws_onBlock (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (b : A.Blk) :
    BlockLaws encode self t st (onBlock encode self st t b).2 := by
  rcases onBlock_cuts_cases encode self t st b with he | he | ⟨fg, ha, ht, he⟩
  · rw [he]; exact .nil _
  · rw [he]
    exact .other _ _ _ (by intros; simp) (by intros; contradiction) (.nil _)
  · rw [he]
    exact .block _ _ _ _ ha ht (.nil _)

theorem blockLaws_ac (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (l : ACLabel A) (hl : ∀ b, l.call ≠ .block b) :
    BlockLaws encode self t st [.ac l] := by
  refine .other _ _ _ (by intros; simp) ?_ (.nil _)
  intro l' he
  cases he
  exact hl

theorem blockLaws_attestation (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (a : FG.Att P.n) :
    BlockLaws encode self t st [.fg (.attestation a)] :=
  .other _ _ _ (by intros; simp) (by intros; contradiction) (.nil _)

theorem blockLaws_attest (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (b : A.Blk) :
    BlockLaws encode self t st (attest self st b).2 := by
  classical
  unfold attest
  split <;> exact .other _ _ _ (by intros; simp) (by intros; contradiction) (.nil _)

/-- Indexed acceptance retains both the actual admission witness and the
immediately following AC block call. -/
theorem blockLaws_accept_next (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (cs : List (Cut A)) (h : BlockLaws encode self t st cs)
    (k : Nat) (b : A.Blk) (hk : cs[k]? = some (.fg (.block b true))) :
    ∃ fg, ((cs.take k).foldl (cutPost encode self t) st).fg.onBlock encode b = some fg ∧
      b.slot ≤ P.slotOf t ∧
      cs[k + 1]? = some (acCall self
        { (cs.take k).foldl (cutPost encode self t) st with fg } t (.block b)).2 := by
  induction h generalizing k with
  | nil => simp at hk
  | other st c cs hfg hac ht ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      exact (hfg b hk).elim
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      simpa only [List.take_succ_cons, List.foldl_cons, List.getElem?_cons_succ] using ih k hk
  | block st b' fg cs ha ht tail ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Cut.fg.injEq,
        FGLabel.block.injEq] at hk
      obtain ⟨rfl, _⟩ := hk
      exact ⟨fg, ha, ht, rfl⟩
    | succ k =>
      cases k with
      | zero => cases hk
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk
        simpa only [List.take_succ_cons, List.foldl_cons, List.getElem?_cons_succ,
          Nat.succ_eq_add_one] using ih k hk

/-- Every AC block call has its successful FG admission immediately before it. -/
theorem blockLaws_block_prev (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (cs : List (Cut A)) (h : BlockLaws encode self t st cs)
    (k : Nat) (l : ACLabel A) (b : A.Blk)
    (hk : cs[k]? = some (.ac l)) (hb : l.call = .block b) :
    ∃ j, k = j + 1 ∧ cs[j]? = some (.fg (.block b true)) := by
  induction h generalizing k with
  | nil => simp at hk
  | other st c cs hfg hac ht ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      exact (hac l hk b hb).elim
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      obtain ⟨j, hj, he⟩ := ih k hk
      exact ⟨j + 1, by omega, he⟩
  | block st b' fg cs ha ht tail ih =>
    cases k with
    | zero => cases hk
    | succ k =>
      cases k with
      | zero =>
        have he : l = (⟨.block b', fg.toStore.toFrame,
            (A.step self st.ac fg.toStore.toFrame t (.block b')).2⟩ : ACLabel A) := by
          exact (Option.some.inj hk).symm |> Cut.ac.inj
        have hbb : b' = b := by rw [he] at hb; cases hb; rfl
        subst b'
        exact ⟨0, rfl, rfl⟩
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk
        obtain ⟨j, hj, he⟩ := ih k hk
        exact ⟨j + 2, by omega, he⟩

/-- The native AC cut contract: exact observed frame and emissions. No stock
FG handler premise is imposed on the intervening dynasty cuts. -/
def ACLabelLaw (self : Fin P.n) (t : Time) (st : NodeState A R) : Cut A → Prop
  | .ac l => l.frame = st.fg.toStore.toFrame ∧
      (A.step self st.ac l.frame t l.call).2 = l.emits
  | .fg _ => True

noncomputable def ACLaws (encode : A.Payload → Nat) (self : Fin P.n) (t : Time) :
    NodeState A R → List (Cut A) → Prop
  | _, [] => True
  | st, c :: cs => ACLabelLaw self t st c ∧
      ACLaws encode self t (cutPost encode self t st c) cs

theorem acLaws_nil (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) : ACLaws encode self t st [] := by trivial

theorem acLaws_cons (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (c : Cut A) (cs : List (Cut A)) :
    ACLaws encode self t st (c :: cs) ↔ ACLabelLaw self t st c ∧
      ACLaws encode self t (cutPost encode self t st c) cs := by rfl

theorem acLabelLaw_ac (self : Fin P.n) (t : Time) (st : NodeState A R) (l : ACLabel A) :
    ACLabelLaw self t st (.ac l) ↔ l.frame = st.fg.toStore.toFrame ∧
      (A.step self st.ac l.frame t l.call).2 = l.emits := by rfl

theorem acLabelLaw_fg (self : Fin P.n) (t : Time) (st : NodeState A R)
    (l : FGLabel P A.Payload) : ACLabelLaw self t st (.fg l) := by trivial

theorem acLaws_append (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (cs ds : List (Cut A))
    (hc : ACLaws encode self t st cs)
    (hd : ACLaws encode self t (cs.foldl (cutPost encode self t) st) ds) :
    ACLaws encode self t st (cs ++ ds) := by
  induction cs generalizing st with
  | nil => exact hd
  | cons c cs ih =>
    exact ⟨hc.1, ih _ hc.2 hd⟩

theorem acLaws_acCall (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (c : A.Call) :
    ACLaws encode self t st [(acCall self st t c).2] := by
  exact ⟨⟨rfl, rfl⟩, trivial⟩

theorem acLaws_onBlock (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (b : A.Blk) :
    ACLaws encode self t st (onBlock encode self st t b).2 := by
  classical
  have hfold := foldl_cutPost_onBlock encode self st t b
  unfold onBlock at hfold ⊢
  by_cases hf : P.slotOf t < b.slot <;> simp only [hf, ↓reduceIte] at hfold ⊢
  · trivial
  · split
    · exact ⟨trivial, trivial⟩
    · rename_i fg he
      simp only [he] at hfold
      change True ∧ ACLabelLaw self t
        (cutPost encode self t st (.fg (.block b true)))
        (acCall self { st with fg } t (.block b)).2 ∧ True
      refine ⟨trivial, ?_, trivial⟩
      have hfg := congrArg NodeState.fg hfold
      change (cutPost encode self t
        (cutPost encode self t st (.fg (.block b true)))
        (acCall self { st with fg } t (.block b)).2).fg = fg at hfg
      have ha : (acCall self { st with fg } t (.block b)).2 =
          .ac ⟨.block b, fg.toStore.toFrame,
            (A.step self st.ac fg.toStore.toFrame t (.block b)).2⟩ := by rfl
      rw [ha, cutPost_ac] at hfg
      have hac := cutPost_fg_ac encode self t st (.block b true)
      change _ = _ ∧ _ = _
      constructor
      · exact congrArg (fun s => s.toStore.toFrame) hfg.symm
      · rw [hac]

theorem acLaws_onMessage (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (m : A.Msg) :
    ACLaws encode self t st (onMessage self st t m).2 :=
  acLaws_acCall encode self t st (.message m)

theorem acLaws_restart (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) : ACLaws encode self t st (restart self st t).2 :=
  acLaws_acCall encode self t st .restart

theorem acLaws_onAttestation (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (a : FG.Att P.n) :
    ACLaws encode self t st (onAttestation st a).2 := by
  exact ⟨trivial, trivial⟩

theorem acLaws_attest (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (b : A.Blk) : ACLaws encode self t st (attest self st b).2 := by
  classical
  unfold attest
  split <;> exact ⟨trivial, trivial⟩

theorem acLaws_getElem (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (cs : List (Cut A)) (h : ACLaws encode self t st cs)
    (k : Nat) (l : ACLabel A) (hk : cs[k]? = some (.ac l)) :
    l.frame = ((cs.take k).foldl (cutPost encode self t) st).fg.toStore.toFrame ∧
      (A.step self ((cs.take k).foldl (cutPost encode self t) st).ac l.frame t l.call).2 =
        l.emits := by
  induction cs generalizing st k with
  | nil => simp at hk
  | cons c cs ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst c
      exact h.1
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      simpa only [List.take_succ_cons, List.foldl_cons] using ih _ h.2 k hk

end Consensus.Goldilocks.Dynasty.Node

end
