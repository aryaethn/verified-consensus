module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceInput
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run

public section

/-! # Selected-law execution of the native dynasty cut history

The AC and FG components execute at their actual native prestates. Forgetting
registry bookkeeping gives the selected dynasty cut law, not stock admission.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {sp : AC.ACParams} {R : Registry sp.n}

/-- The native FG law and the unconditional AC projection jointly give the
selected-handler cut law, without substituting stock block admission. -/
theorem cutPost_stepWith (self : Fin sp.n) (t : Time)
    (st : NodeState (goldilocksNode sp) R) (c : Cut (goldilocksNode sp))
    (ha : Node.ACLabelLaw self t st c)
    (hf : Node.FGLabelLaw AsChainShape.encodeAC self t st c)
    (hb : ∀ B, c = .fg (.block B true) → B.slot ≤ sp.toParams.slotOf t) :
    Goldilocks.Node.CutStepWith (OnBlockLaw.dynasty R AsChainShape.encodeAC)
      self t (project st) c
      (project (Node.cutPost AsChainShape.encodeAC self t st c)) := by
  cases c with
  | ac l =>
    obtain ⟨hframe, hemits⟩ := (Node.acLabelLaw_ac self t st l).mp ha
    rw [Node.cutPost_ac_project]
    simp only [project_eq, Goldilocks.Node.CutStepWith, Goldilocks.Node.frame]
    exact ⟨hframe, Prod.ext rfl hemits, trivial, trivial⟩
  | fg l =>
    rw [Node.fgLabelLaw_fg] at hf
    have hac := Node.cutPost_fg_ac AsChainShape.encodeAC self t st l
    simp only [project_eq]
    cases l with
    | block B accepted =>
      cases accepted with
      | true =>
        rcases hf with ⟨_, hacc, hrec⟩ | ⟨hfalse, _, _⟩
        · exact ⟨hb B rfl, hacc, hac, hrec⟩
        · cases hfalse
      | false =>
        rcases hf with ⟨hfalse, _, _⟩ | ⟨_, hrefuse, heq⟩
        · cases hfalse
        · exact ⟨hrefuse, by rw [Node.cutPost_block_false]⟩
    | attestation a =>
      exact ⟨congrArg Prod.fst hf, hac, congrArg Prod.snd hf⟩
    | attest B signed =>
      obtain ⟨hstore, hsign⟩ := hf
      cases he : st.fg.toStore.attest st.record self B with
      | none =>
        rw [he] at hsign
        rcases hsign with ⟨rfl, _⟩
        exact ⟨he, by rw [Node.cutPost_attest_none]⟩
      | some ar =>
        rcases ar with ⟨a, record⟩
        rw [he] at hsign
        rcases hsign with ⟨rfl, hrec⟩
        refine ⟨?_, hstore, hac⟩
        rw [Node.cutPost_attest_some]
        simp only [he, Option.map_some, Option.getD_some]

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Native FG execution uses the registry-sensitive block law, independently
of the signing-calendar and own-proposal duties needed by a local run. -/
theorem nativeFGTrace_toExec (H : Set (Fin (Fintype.card V))) :
    Goldilocks.Store.FGExecWith
      (OnBlockLaw.dynasty (canonicalRegistry (Fintype.card V) epochOf)
        (AsChainShape.encodeAC (sp := S.params (pubOf E) hn)))
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload H
      (nativeFGTrace S epochOf rho hn) := by
  refine ⟨?_, fun _ _ hc _ => nativeFGTrace_exec S epochOf rho hn hc⟩
  intro y _
  change (nativeFGTrace S epochOf rho hn).state y 0 = _
  rw [nativeFGTrace_state]
  change (((nativeTrace S epochOf rho hn).init y).fg.toStore,
    ((nativeTrace S epochOf rho hn).init y).record) = _
  rw [nativeTrace_init_fg, nativeTrace_init_eq]
  rfl

theorem timedMicroState_cutStepWith (v : V) (i k : Nat) (t : Time)
    (c : Cut (goldilocksNode (S.params (pubOf E) hn)))
    (hc : (timedCutsAt S epochOf rho hn v i)[k]? = some (t, c)) :
    Goldilocks.Node.CutStepWith
      (OnBlockLaw.dynasty (canonicalRegistry (Fintype.card V) epochOf)
        (AsChainShape.encodeAC (sp := S.params (pubOf E) hn)))
      (rho.ownKey v) t (project (timedMicroState S epochOf rho hn v i k)) c
      (project (timedMicroState S epochOf rho hn v i (k + 1))) := by
  rw [timedMicroState_succ S epochOf rho hn v i k hc]
  apply cutPost_stepWith
  · cases c with
    | ac l =>
      exact (Node.acLabelLaw_ac _ _ _ _).mpr
        (timedMicroState_ac_law S epochOf rho hn v i k t l hc)
    | fg l => exact Node.acLabelLaw_fg _ _ _ l
  · cases c with
    | ac l => exact Node.fgLabelLaw_ac _ _ _ _ l
    | fg l =>
      rw [Node.fgLabelLaw_fg]
      exact (timedMicroState_succ S epochOf rho hn v i k hc) ▸
        timedMicroState_fg_law S epochOf rho hn v i k t l hc
  · intro B he
    subst c
    obtain ⟨_, _, ht, _⟩ := timedMicroState_accept_next S epochOf rho hn v i k t B hc
    exact ht

theorem nativeTrace_cutStepWith {k : Nat}
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeTrace S epochOf rho hn).label k = some c) :
    Goldilocks.Node.CutStepWith
      (OnBlockLaw.dynasty (canonicalRegistry (Fintype.card V) epochOf)
        (AsChainShape.encodeAC (sp := S.params (pubOf E) hn)))
      ((nativeTrace S epochOf rho hn).node k) ((nativeTrace S epochOf rho hn).time k)
      (project ((nativeTrace S epochOf rho hn).state ((nativeTrace S epochOf rho hn).node k) k)) c
      (project ((nativeTrace S epochOf rho hn).post k)) := by
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc
  have ht := nativeTrace_at S epochOf rho hn he hg
  have hlaw := timedMicroState_cutStepWith S epochOf rho hn e.node i j _ c hg
  rw [hnode, hk, nativeTrace_state_at S epochOf rho hn he
    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hg).1), ht.2.2.2.2.2]
  exact hk ▸ hlaw

end Consensus.Goldilocks.Dynasty.Simulation

end
