module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLaw
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Handlers

public section

namespace Consensus.Goldilocks.Dynasty.Node

variable {P : Params} {A : NodeAC P} {R : Registry P.n}

/-- Each FG cut executes on the actual native pre-state. In particular a
refusal needs a native refusal witness; stuttering alone is insufficient. -/
noncomputable def FGLabelLaw (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) : Cut A → Prop
  | .ac _ => True
  | .fg l =>
      let next := cutPost encode self t st (.fg l)
      FGLabel.StepWith (OnBlockLaw.dynasty R encode) self (st.fg.toStore, st.record) l
        (next.fg.toStore, next.record)

noncomputable def FGLaws (encode : A.Payload → Nat) (self : Fin P.n) (t : Time) :
    NodeState A R → List (Cut A) → Prop
  | _, [] => True
  | st, c :: cs => FGLabelLaw encode self t st c ∧
      FGLaws encode self t (cutPost encode self t st c) cs

theorem fgLaws_nil (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) : FGLaws encode self t st [] := by trivial

theorem fgLaws_cons (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (c : Cut A) (cs : List (Cut A)) :
    FGLaws encode self t st (c :: cs) ↔ FGLabelLaw encode self t st c ∧
      FGLaws encode self t (cutPost encode self t st c) cs := by rfl

theorem fgLabelLaw_ac (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (l : ACLabel A) : FGLabelLaw encode self t st (.ac l) := by trivial

theorem fgLabelLaw_fg (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (l : FGLabel P A.Payload) :
    FGLabelLaw encode self t st (.fg l) ↔
      FGLabel.StepWith (OnBlockLaw.dynasty R encode) self (st.fg.toStore, st.record) l
        ((cutPost encode self t st (.fg l)).fg.toStore,
          (cutPost encode self t st (.fg l)).record) := by rfl

theorem fgLaws_append (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (cs ds : List (Cut A))
    (hc : FGLaws encode self t st cs)
    (hd : FGLaws encode self t (cs.foldl (cutPost encode self t) st) ds) :
    FGLaws encode self t st (cs ++ ds) := by
  induction cs generalizing st with
  | nil => exact hd
  | cons c cs ih => exact ⟨hc.1, ih _ hc.2 hd⟩

theorem fgLaws_acCall (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (c : A.Call) :
    FGLaws encode self t st [(acCall self st t c).2] := by
  exact ⟨trivial, trivial⟩

theorem fgLaws_onBlock (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (b : A.Blk) :
    FGLaws encode self t st (onBlock encode self st t b).2 := by
  classical
  unfold onBlock
  split
  · trivial
  · split
    · rename_i he
      refine ⟨?_, trivial⟩
      rw [fgLabelLaw_fg, cutPost_block_false]
      exact Or.inr ⟨rfl, OnBlockLaw.dynasty_refuse he, rfl⟩
    · rename_i fg he
      refine ⟨?_, trivial, trivial⟩
      rw [fgLabelLaw_fg, cutPost_block_true, he, Option.getD_some]
      change (true = true ∧ _ ∧ _) ∨ _
      left
      exact ⟨rfl, OnBlockLaw.dynasty_accept he, rfl⟩

theorem fgLaws_onMessage (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (m : A.Msg) :
    FGLaws encode self t st (onMessage self st t m).2 :=
  fgLaws_acCall encode self t st (.message m)

theorem fgLaws_restart (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) : FGLaws encode self t st (restart self st t).2 :=
  fgLaws_acCall encode self t st .restart

theorem fgLaws_onAttestation (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (a : FG.Att P.n) :
    FGLaws encode self t st (onAttestation st a).2 := by
  change FGLabelLaw encode self t st (.fg (.attestation a)) ∧ True
  rw [fgLabelLaw_fg, cutPost_attestation]
  exact ⟨rfl, trivial⟩

theorem fgLaws_attest (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (b : A.Blk) : FGLaws encode self t st (attest self st b).2 := by
  classical
  unfold attest
  split
  · rename_i he
    refine ⟨?_, trivial⟩
    rw [fgLabelLaw_fg, cutPost_attest_none]
    change _ = _ ∧ _
    exact ⟨rfl, by simp only [he]; trivial⟩
  · rename_i a record he
    refine ⟨?_, trivial⟩
    rw [fgLabelLaw_fg, cutPost_attest_some]
    change _ = _ ∧ _
    refine ⟨rfl, ?_⟩
    simp only [he, Option.map_some, Option.getD_some]
    exact ⟨trivial, trivial⟩

theorem fgLaws_getElem (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (cs : List (Cut A)) (h : FGLaws encode self t st cs)
    (k : Nat) (l : FGLabel P A.Payload) (hk : cs[k]? = some (.fg l)) :
    FGLabelLaw encode self t ((cs.take k).foldl (cutPost encode self t) st) (.fg l) := by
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
