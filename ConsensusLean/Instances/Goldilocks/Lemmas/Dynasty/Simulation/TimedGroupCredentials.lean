module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCredentials
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts

public section

/-! # Credentials of native block event groups

A delivery tag identifies an actual admission in its engine segment.
Its credential therefore belongs to that block, including refused calls.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem block_tag_call
    {cs : List (Cut (goldilocksNode (S.params (pubOf E) hn)))}
    {B : Blk (S.params (pubOf E) hn)}
    (ht : deliveryTag cs = some (.block B)) :
    ∃ acc, .fg (.block B acc) ∈ cs := by
  obtain ⟨c, hc, ht⟩ := deliveryTag_source cs (.block B) ht
  cases c with
  | fg l =>
    cases l <;> simp only [admissionTag_eq, Option.some.injEq,
      Goldilocks.Node.Event.block.injEq, reduceCtorEq] at ht
    subst B
    exact ⟨_, hc⟩
  | ac l =>
    rw [admissionTag_eq] at ht
    cases hl : l.call <;> simp [hl] at ht

theorem block_group_call
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {B : Blk (S.params (pubOf E) hn)}
    (hg : (projectedTrace S epochOf rho hn).GroupAtWith
      (nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg)
      y j t (.block B)) :
    ∃ k, (projectedTrace S epochOf rho hn).BlockCallAt y k B ∧
      (projectedTrace S epochOf rho hn).time k = t := by
  classical
  have hmem : ∃ acc, .fg (.block B acc) ∈
      nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg
        y j t (.block B) := by
    rw [nativeEventLabels_nonTick S epochOf rho hn _ proposer dg y j t _
      (fun _ _ h => by cases h), nativeNonTickLabels_eq]
    split
    · rename_i h
      have hq := (nativeEventQuery_iff S epochOf rho hn y j t (.block B) _).mp h.choose_spec
      cases he : rho.events[h.choose]? with
      | none => simp [he] at hq
      | some e =>
        cases e with
        | restart v u => simp [he] at hq
        | tick v u =>
          simp only [he] at hq
          exact block_tag_call S hn hq.2.2.2.2
        | deliver v o u =>
          simp only [he] at hq
          exact block_tag_call S hn hq.2.2.2
    · have hne := hg.1
      rw [nativeEventLabels_nonTick S epochOf rho hn _ proposer dg y j t _
        (fun _ _ h => by cases h), nativeNonTickLabels_eq, dite_eq_right ‹_›] at hne
      exact (hne rfl).elim
  obtain ⟨acc, off, hoff⟩ := hmem.imp (fun _ => List.mem_iff_getElem?.mp)
  have hb := hg.2.1 off (List.getElem?_eq_some_iff.mp hoff).1
  refine ⟨j + off, ⟨acc, hb.1, ?_⟩, hb.2.1⟩
  exact hb.2.2.2.2.trans (congrArg some (List.getElem_of_getElem? hoff).choose_spec)

/-- A block-labelled native event has the selected proposer even when its
admission is refused. -/
theorem projectedTrace_group_proposerCredential (hv : rho.ExecutionValid)
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {B : Blk (S.params (pubOf E) hn)}
    (hh : rho.key y ∉ rho.faultyAt t)
    (hg : (projectedTrace S epochOf rho hn).GroupAtWith
      (nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn)
        (NodeAsChainShape.CanonicalTrace.runProposer rho hn) dg)
      y j t (.block B)) :
    B.proposer = NodeAsChainShape.CanonicalTrace.runProposer rho hn B.slot := by
  obtain ⟨k, hc, ht⟩ := block_group_call S epochOf rho hn _ dg hg
  exact (projectedTrace_block_call_credentials S epochOf rho hn hv hc (ht ▸ hh)).2.2

/-- The root checked at a native block event is the digest of that tagged
block, rather than a different recursively processed block. -/
theorem projectedTrace_group_rootOk (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {B : Blk (S.params (pubOf E) hn)}
    (hh : rho.key y ∉ rho.faultyAt t)
    (hg : (projectedTrace S epochOf rho hn).GroupAtWith
      (nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer
        (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot))
      y j t (.block B)) :
    B.RootOk (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) := by
  obtain ⟨k, hc, ht⟩ := block_group_call S epochOf rho hn proposer _ hg
  exact (projectedTrace_block_call_credentials S epochOf rho hn hv hc (ht ▸ hh)).1

end Consensus.Goldilocks.Dynasty.Simulation
end
