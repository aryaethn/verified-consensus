module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedPhaseOrder
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem deliveryTag_phase_two
    {cs : List (Cut (goldilocksNode (S.params (pubOf E) hn)))}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    (h : deliveryTag cs = some tag) : tag.phase = 2 := by
  obtain ⟨c, _, hc⟩ := deliveryTag_source cs tag h
  cases c with
  | fg l => cases l <;> simp [admissionTag_eq] at hc <;> subst tag <;> rfl
  | ac l =>
    rw [admissionTag_eq] at hc
    cases hl : l.call <;> simp [hl] at hc
    subst tag
    rfl

/-- Away from public ticks, native tags are either restart or admission.
A private flush is an admission even though its engine event is a tick. -/
private theorem nativeEventQuery_private_phase
    {y : Fin (Fintype.card V)} {j i : Nat} {t : Time}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    (hq : NativeEventQuery S P rho hn y j t tag i) :
    ∃ e, rho.events[i]? = some e ∧ e.time = t ∧
      (tag.phase = 0 ∧ e.phase = 0 ∨ tag.phase = 2 ∧ 0 < e.phase) := by
  obtain ⟨e, he, _⟩ := nativeEventQuery_origin S P rho hn hq
  rw [nativeEventQuery_iff] at hq
  cases e with
  | restart v u =>
    simp only [he] at hq
    exact ⟨_, he, hq.2.2.1, Or.inl ⟨by rw [hq.2.2.2]; rfl, rfl⟩⟩
  | deliver v o u =>
    simp only [he] at hq
    exact ⟨_, he, hq.2.2.1, Or.inr ⟨deliveryTag_phase_two S hn hq.2.2.2,
      by change 0 < 2; decide⟩⟩
  | tick v u =>
    simp only [he] at hq
    exact ⟨_, he, hq.2.2.1, Or.inr ⟨deliveryTag_phase_two S hn hq.2.2.2.2,
      by change 0 < 1; decide⟩⟩

private theorem projectedTrace_private_group_phase (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    (hp : ¬ (S.params (pubOf E) hn).toParams.IsPublic t)
    (hg : (projectedTrace S P rho hn).GroupAtWith
      (nativeEventLabels S P rho hn (projectedTrace S P rho hn) proposer dg) y j t tag) :
    ∃ i a e, rho.events[i]? = some e ∧ j = nativeCutMap S P rho hn i + a ∧ e.time = t ∧
      (tag.phase = 0 ∧ e.phase = 0 ∨ tag.phase = 2 ∧ 0 < e.phase) ∧
      a < (nativeEventAddresses S P rho hn i).length := by
  have hnt : ∀ x due, tag ≠ .tick x due := by
    intro x due ht
    subst tag
    exact hp (projectedTrace_tick_public S P rho hn hv proposer dg ⟨x, due, hg⟩)
  have hl := hg.1
  rw [nativeEventLabels_nonTick S P rho hn _ proposer dg _ _ _ _ hnt,
    nativeNonTickLabels_eq] at hl
  split at hl
  · rename_i h
    obtain ⟨e, he, ht, hphase⟩ := nativeEventQuery_private_phase S P rho hn h.choose_spec
    obtain ⟨a, hj, ha, _⟩ := ((nativeEventQuery_iff S P rho hn _ _ _ _ _).mp
      h.choose_spec).1
    obtain ⟨f, hf, hnode⟩ := nativeEventQuery_origin S P rho hn h.choose_spec
    cases he.symm.trans hf
    refine ⟨_, a, e, he, hj, ht, hphase, ?_⟩
    rw [nativeEventAddresses_length S P rho hn he, hnode]
    exact ha
  · exact (hl rfl).elim

/-- The local-run phase law also covers private flushes, not only public
times. Their admission tags cannot precede a later restart at the same time. -/
theorem projectedTrace_phase_order (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y y' : Fin (Fintype.card V)} {j j' : Nat} {t : Time}
    {tag tag' : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    (hg : (projectedTrace S P rho hn).GroupAtWith
      (nativeEventLabels S P rho hn (projectedTrace S P rho hn) proposer dg) y j t tag)
    (hg' : (projectedTrace S P rho hn).GroupAtWith
      (nativeEventLabels S P rho hn (projectedTrace S P rho hn) proposer dg) y' j' t tag')
    (hj : j < j') : tag.phase ≤ tag'.phase := by
  by_cases hp : (S.params (pubOf E) hn).toParams.IsPublic t
  · exact nativeTrace_phase_order S P rho hn (projectedTrace S P rho hn)
      (projectedTrace_node S P rho hn) (projectedTrace_time S P rho hn)
      (projectedTrace_event S P rho hn) (projectedTrace_pos S P rho hn)
      (projectedTrace_label S P rho hn) proposer dg hv hp hg hg' hj
  · obtain ⟨i, a, e, he, rfl, ht, hph, ha⟩ :=
      projectedTrace_private_group_phase S P rho hn hv proposer dg hp hg
    obtain ⟨i', a', e', he', rfl, ht', hph', ha'⟩ :=
      projectedTrace_private_group_phase S P rho hn hv proposer dg hp hg'
    have hi : i ≤ i' := by
      by_contra! h
      have := nativeCutMap_mono S P rho hn (Nat.succ_le_of_lt h)
      rw [nativeCutMap_succ] at this
      omega
    rcases hi.lt_or_eq with hi | rfl
    swap
    · cases he.symm.trans he'
      rcases hph with ⟨h, hphase⟩ | ⟨h, hphase⟩ <;>
        rcases hph' with ⟨h', hphase'⟩ | ⟨h', hphase'⟩ <;> omega
    have ho := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv he he' hi
    rcases ho with ho | ⟨_, ho⟩
    · rw [ht, ht'] at ho
      exact (lt_irrefl _ ho).elim
    · rcases hph with ⟨h, hphase⟩ | ⟨h, hphase⟩ <;>
        rcases hph' with ⟨h', hphase'⟩ | ⟨h', hphase'⟩ <;> omega

end Consensus.Goldilocks.Dynasty.Simulation
end
