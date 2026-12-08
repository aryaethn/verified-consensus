module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDeliveryCoverage
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedGroupQueries
public section
namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
theorem deliveryTag_not_tick {cs : List (Cut (goldilocksNode (S.params (pubOf E) hn)))}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    (h : deliveryTag cs = some tag) : ∀ x due, tag ≠ .tick x due := by
  obtain ⟨c, _, hc⟩ := deliveryTag_source cs tag h
  intro x due ht
  subst tag
  cases c with
  | fg l => cases l <;> simp [admissionTag_eq] at hc
  | ac l =>
    rw [admissionTag_eq] at hc
    cases hl : l.call <;> simp [hl] at hc

theorem nativeTrace_delivery_groupAt (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (hnodes : ∀ k, tr.node k = (nativeTrace S epochOf rho hn).node k)
    (htimes : ∀ k, tr.time k = (nativeTrace S epochOf rho hn).time k)
    (hevents : ∀ k, tr.event k = (nativeTrace S epochOf rho hn).event k)
    (hpositions : ∀ k, tr.pos k = (nativeTrace S epochOf rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S epochOf rho hn).label k)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {v : V} {i a : Nat} {t : Time}
    {o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some (.deliver v o t))
    (ha : a < (timedCutsAt S epochOf rho hn v i).length)
    (hs : nativeSegmentStart S epochOf rho hn i a = a) :
    ∃ tag, tr.GroupAtWith (nativeEventLabels S epochOf rho hn tr proposer dg)
      (rho.ownKey v) (nativeCutMap S epochOf rho hn i + a) t tag := by
  obtain ⟨tag, htag⟩ := nativeSegmentLabels_delivery_tag S epochOf rho hn hv he ha hs
  have hnt := deliveryTag_not_tick S hn htag
  refine ⟨tag, nativeTrace_nonTick_groupAt S epochOf rho hn hv tr hnodes htimes hevents
    hpositions hlabels proposer dg (i := i) ?_ hnt⟩
  rw [nativeEventQuery_iff]
  exact ⟨⟨a, rfl, by simpa only [Model.Run.ownKey, rho.key.apply_symm_apply] using ha, hs⟩,
    by simpa only [he, Model.Run.ownKey, rho.key.apply_symm_apply, Nat.add_sub_cancel_left] using
    (show v = v ∧ t = t ∧ deliveryTag (nativeSegmentLabels S epochOf rho hn i a) = some tag
      from ⟨rfl, rfl, htag⟩)⟩

theorem nativeTrace_private_tick_groupAt (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (hnodes : ∀ k, tr.node k = (nativeTrace S epochOf rho hn).node k)
    (htimes : ∀ k, tr.time k = (nativeTrace S epochOf rho hn).time k)
    (hevents : ∀ k, tr.event k = (nativeTrace S epochOf rho hn).event k)
    (hpositions : ∀ k, tr.pos k = (nativeTrace S epochOf rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S epochOf rho hn).label k)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {v : V} {i a : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t))
    (hp : ¬ (S.params (pubOf E) hn).toParams.IsPublic t)
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    (ha : a < (timedCutsAt S epochOf rho hn v i).length)
    (hs : nativeSegmentStart S epochOf rho hn i a = a)
    (htag : deliveryTag (nativeSegmentLabels S epochOf rho hn i a) = some tag) :
    tr.GroupAtWith (nativeEventLabels S epochOf rho hn tr proposer dg)
      (rho.ownKey v) (nativeCutMap S epochOf rho hn i + a) t tag := by
  apply nativeTrace_nonTick_groupAt S epochOf rho hn hv tr hnodes htimes hevents
    hpositions hlabels proposer dg (i := i)
  · rw [nativeEventQuery_iff]
    refine ⟨⟨a, rfl, ?_, hs⟩, ?_⟩
    · simpa only [Model.Run.ownKey, rho.key.apply_symm_apply] using ha
    simpa only [he, Model.Run.ownKey, rho.key.apply_symm_apply, Nat.add_sub_cancel_left] using
      (show v = v ∧ t = t ∧ ¬ (S.params (pubOf E) hn).toParams.IsPublic t ∧
        deliveryTag (nativeSegmentLabels S epochOf rho hn i a) = some tag from
          ⟨rfl, rfl, hp, htag⟩)
  · exact deliveryTag_not_tick S hn htag
end Consensus.Goldilocks.Dynasty.Simulation
end
