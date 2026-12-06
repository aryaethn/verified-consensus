module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDeliveryCoverage
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedGroupQueries
public section
namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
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
    (hnodes : ∀ k, tr.node k = (nativeTrace S P rho hn).node k)
    (htimes : ∀ k, tr.time k = (nativeTrace S P rho hn).time k)
    (hevents : ∀ k, tr.event k = (nativeTrace S P rho hn).event k)
    (hpositions : ∀ k, tr.pos k = (nativeTrace S P rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S P rho hn).label k)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {v : V} {i : Nat} {t : Time}
    {o : (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object}
    (he : rho.events[i]? = some (.deliver v o t))
    (hne : timedCutsAt S P rho hn v i ≠ []) :
    ∃ tag, tr.GroupAtWith (nativeEventLabels S P rho hn tr proposer dg)
      (rho.ownKey v) (nativeCutMap S P rho hn i) t tag := by
  obtain ⟨tag, htag⟩ := timedDelivery_has_admission S P rho hn hv he hne
  have hnt := deliveryTag_not_tick S hn htag
  refine ⟨tag, nativeTrace_nonTick_groupAt S P rho hn hv tr hnodes htimes hevents
    hpositions hlabels proposer dg (i := i) ?_ hnt⟩
  rw [nativeEventQuery_iff]
  exact ⟨rfl, by simpa only [he, Model.Run.ownKey, rho.key.apply_symm_apply] using
    (show v = v ∧ t = t ∧ deliveryTag ((timedCutsAt S P rho hn v i).map Prod.snd) = some tag
      from ⟨rfl, rfl, htag⟩)⟩

theorem nativeTrace_private_tick_groupAt (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (hnodes : ∀ k, tr.node k = (nativeTrace S P rho hn).node k)
    (htimes : ∀ k, tr.time k = (nativeTrace S P rho hn).time k)
    (hevents : ∀ k, tr.event k = (nativeTrace S P rho hn).event k)
    (hpositions : ∀ k, tr.pos k = (nativeTrace S P rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S P rho hn).label k)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t))
    (hp : ¬ (S.params (pubOf E) hn).toParams.IsPublic t)
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    (htag : deliveryTag ((timedCutsAt S P rho hn v i).map Prod.snd) = some tag) :
    tr.GroupAtWith (nativeEventLabels S P rho hn tr proposer dg)
      (rho.ownKey v) (nativeCutMap S P rho hn i) t tag := by
  apply nativeTrace_nonTick_groupAt S P rho hn hv tr hnodes htimes hevents
    hpositions hlabels proposer dg (i := i)
  · rw [nativeEventQuery_iff]
    refine ⟨rfl, ?_⟩
    simpa only [he, Model.Run.ownKey, rho.key.apply_symm_apply] using
      (show v = v ∧ t = t ∧ ¬ (S.params (pubOf E) hn).toParams.IsPublic t ∧
        deliveryTag ((timedCutsAt S P rho hn v i).map Prod.snd) = some tag from
          ⟨rfl, rfl, hp, htag⟩)
  · exact deliveryTag_not_tick S hn htag
end Consensus.Goldilocks.Dynasty.Simulation
end
