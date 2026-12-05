module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCuts

public section

namespace Consensus.Goldilocks.Dynasty.Node

variable {P : Params} {A : NodeAC P} {R : Registry P.n}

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
