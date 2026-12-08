module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWindow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ScheduledOwnProposal
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Accepted native anchors in the finality recurrence window -/

public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Goldilocks.Dynasty.Simulation
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- A ready selected duty constructs an actual adjacent own acceptance, with
its native tick position, projected readiness and release at the slot start retained. -/
theorem final_duty_own_released {cap : Capability} (Q : HealthyQueryAt S A V cfg M cap)
    {s : Nat} {y : Fin (Fintype.card V)} (hs : 0 < s)
    (ht : Q.grid.slotTime s ≤ Q.run.2.horizon)
    (hsel : y ∈ Q.run.2.sel (.proposer s))
    (hr : Q.run.2.point.Ready Q.duration (Q.run.2.key y) (Q.grid.slotTime s)) :
    ∃ B q, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace y q (q + 1) B ∧ B.slot = s ∧ B.proposer = y ∧
      Q.trace.time (q + 1) = Q.params.toParams.slotTime s ∧
      Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration y (Q.trace.time (q + 1)) ∧
      Q.trace.pos (q + 1) ≠ 0 ∧
      Q.run.2.releases (Q.run.2.key y) (blockObj Q.params B) (Q.params.ts s) := by
  have htime : Q.grid.slotTime s = Q.params.ts s := by
    change (s : Time) * (4 * Q.run.1.ΔAC) = 4 * Q.run.1.ΔAC * (s : Time)
    ring
  obtain ⟨i, he⟩ := final_duty_tick Q
    (by change 0 ≤ (s : Time) * (4 * Q.run.1.ΔAC)
        exact mul_nonneg (Nat.cast_nonneg _) (by linarith [Q.run.1.ΔAC_pos])) ht hr
  rw [htime] at he
  have hk : Q.run.2.ownKey (Q.run.2.key y) = y := Q.run.2.key.symm_apply_apply y
  have hh : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.params.ts s) := by
    rw [← htime]
    exact hr.1
  have hc : 4 * Q.params.Δ ≤ Q.duration + 1 := by
    change 4 * Q.run.1.ΔAC ≤ 19 * Q.run.1.ΔAC + 1
    linarith [Q.run.1.ΔAC_pos]
  have hw : ∀ u, max 0 (Q.params.ts s - Q.duration - 1) ≤ u →
      u ≤ Q.params.ts s →
      (nativeACTrace S (fun n => (cfg.policies M n).toFGPolicy)
        Q.run.2 Q.hn).awake (Q.run.2.ownKey (Q.run.2.key y)) u := by
    intro u hu hut
    rw [hk, nativeACTrace_awake_iff, nativeTrace_awake_iff]
    rw [htime] at hr ht
    exact ⟨hr.2 u hu hut, (le_max_left 0 _).trans hu, hut.trans ht⟩
  obtain ⟨B, q, ho, hb, hp, hτ, hpos, hrel⟩ := ready_scheduled_ownProposalAt_released S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision
    hs he (by rw [hk]; exact hsel) hh hc hw
  rw [hk] at ho hp
  have ht' : Q.trace.time (q + 1) = Q.params.toParams.slotTime s := hτ
  refine ⟨B, q, ho, hb, hp, ht', ?_, hpos, hrel⟩
  rw [ht']
  change Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration y (Q.params.ts s)
  rw [← htime]
  exact final_ready_projected Q ht hr

/-- A ready selected duty returns its own accepted proposal (`final_duty_own_released`
without the release). -/
theorem final_duty_own {cap : Capability} (Q : HealthyQueryAt S A V cfg M cap)
    {s : Nat} {y : Fin (Fintype.card V)} (hs : 0 < s)
    (ht : Q.grid.slotTime s ≤ Q.run.2.horizon)
    (hsel : y ∈ Q.run.2.sel (.proposer s))
    (hr : Q.run.2.point.Ready Q.duration (Q.run.2.key y) (Q.grid.slotTime s)) :
    ∃ B q, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace y q (q + 1) B ∧ B.slot = s ∧ B.proposer = y ∧
      Q.trace.time (q + 1) = Q.params.toParams.slotTime s ∧
      Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration y (Q.trace.time (q + 1)) ∧
      Q.trace.pos (q + 1) ≠ 0 := by
  obtain ⟨B, q, ho, hb, hp, ht', hready, hpos, -⟩ := final_duty_own_released Q hs ht hsel hr
  exact ⟨B, q, ho, hb, hp, ht', hready, hpos⟩

private theorem final_four_own (Q : FinalQueryAt S A V cfg M) :
    ∃ (start : Nat) (B : Fin 4 → Blk Q.params) (q : Fin 4 → Nat), ∀ a,
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace (B a).proposer (q a) (q a + 1) (B a) ∧
      (B a).slot = start + a.val * A.finalSlots ∧ 0 < (B a).slot ∧
      Q.query < Q.trace.time (q a + 1) ∧
      Q.trace.time (q a + 1) + Q.params.Δ ≤ Q.deadline ∧
      Q.trace.time (q a + 1) = Q.params.toParams.slotTime (B a).slot ∧
      Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B a).proposer
        (Q.trace.time (q a + 1)) ∧
      Q.trace.ProposesAt (B a).proposer (q a + 1) (B a) ∧
      Q.trace.AcceptAt (B a).proposer (q a + 1) (B a) := by
  classical
  obtain ⟨start, hd⟩ := final_window_duties Q
  have one (a : Fin 4) : ∃ B q,
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace B.proposer q (q + 1) B ∧
      B.slot = start + a.val * A.finalSlots ∧ 0 < B.slot ∧
      Q.query < Q.trace.time (q + 1) ∧
      Q.trace.time (q + 1) + Q.params.Δ ≤ Q.deadline ∧
      Q.trace.time (q + 1) = Q.params.toParams.slotTime B.slot ∧
      Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration B.proposer
        (Q.trace.time (q + 1)) ∧
      Q.trace.ProposesAt B.proposer (q + 1) B ∧
      Q.trace.AcceptAt B.proposer (q + 1) B := by
    obtain ⟨hs, hf, hb, hnon, hr⟩ := hd a
    obtain ⟨y, hy⟩ := hnon
    have hτ : Q.grid.slotTime (start + a.val * A.finalSlots) =
        Q.params.toParams.slotTime (start + a.val * A.finalSlots) := by
      change (_ : Time) * (4 * Q.run.1.ΔAC) = 4 * Q.run.1.ΔAC * _
      ring
    obtain ⟨B, q, ho, hslot, hp, ht, hready, hpos⟩ := final_duty_own Q.toHealthyQueryAt hs
      ((le_add_of_nonneg_right Q.params.toParams.hΔ.le).trans (hb.trans Q.deadline_bounded))
      hy (hr y hy).1
    have hcall := ((Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho).choose_spec.2.2.2.2.1
    have hacc : Q.trace.AcceptAt B.proposer (q + 1) B := hp ▸ hcall
    have hprop : Q.trace.ProposesAt B.proposer (q + 1) B :=
      ⟨⟨⟨true, hacc⟩, hpos⟩, rfl, by rwa [hslot]⟩
    refine ⟨B, q, hp ▸ ho, hslot, hslot ▸ hs, ?_, ?_, ?_, hp ▸ hready, hprop, hacc⟩
    · rwa [ht, ← hτ]
    · rwa [ht, ← hτ]
    · rwa [hslot]
  choose B q h using one
  exact ⟨start, B, q, h⟩

/-- Four scheduled own proposals retain their actual adjacent proposal witnesses,
strict acceptance order, freshness and publication slack. -/
theorem final_four_own_ordered (Q : FinalQueryAt S A V cfg M) :
    ∃ (start : Nat) (B : Fin 4 → Blk Q.params) (q : Fin 4 → Nat),
      StrictMono (fun a => q a + 1) ∧ ∀ a,
        Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
          Q.trace (B a).proposer (q a) (q a + 1) (B a) ∧
        (B a).slot = start + a.val * A.finalSlots ∧ 0 < (B a).slot ∧
        Q.query < Q.trace.time (q a + 1) ∧
        Q.trace.time (q a + 1) + Q.params.Δ ≤ Q.deadline ∧
        Q.trace.time (q a + 1) = Q.params.toParams.slotTime (B a).slot ∧
        Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B a).proposer
          (Q.trace.time (q a + 1)) ∧
        Q.trace.ProposesAt (B a).proposer (q a + 1) (B a) ∧
        Q.trace.AcceptAt (B a).proposer (q a + 1) (B a) := by
  obtain ⟨start, B, q, h⟩ := final_four_own Q
  refine ⟨start, B, q, ?_, h⟩
  intro a b hab
  have hg : 0 < A.finalSlots := by
    have := A.two_le_fgSlots
    simp only [ContractAssumptions.finalSlots, ContractAssumptions.fgDelay]
    omega
  have hs : (B a).slot < (B b).slot := by
    rw [(h a).2.1, (h b).2.1]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hab hg) _
  have ht : Q.trace.time (q a + 1) < Q.trace.time (q b + 1) := by
    rw [(h a).2.2.2.2.2.1, (h b).2.2.2.2.2.1]
    change 4 * Q.run.1.ΔAC * ((B a).slot : Time) <
      4 * Q.run.1.ΔAC * ((B b).slot : Time)
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hs) (by linarith [Q.run.1.ΔAC_pos])
  by_contra hn
  rw [projectedTrace_time, projectedTrace_time] at ht
  exact (not_lt_of_ge (nativeTrace_time_mono S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid
      (Nat.le_of_not_gt hn))) ht

/-- Four actual accepted proposals at the final gap, strictly ordered in
native cut order, fresh after the query and with publication slack. -/
theorem final_four_ordered (Q : FinalQueryAt S A V cfg M) :
    ∃ (start : Nat) (B : Fin 4 → Blk Q.params) (k : Fin 4 → Nat),
      StrictMono k ∧ ∀ a,
        (B a).slot = start + a.val * A.finalSlots ∧ 0 < (B a).slot ∧
        Q.query < Q.trace.time (k a) ∧
        Q.trace.time (k a) + Q.params.Δ ≤ Q.deadline ∧
        Q.trace.time (k a) = Q.params.toParams.slotTime (B a).slot ∧
        Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B a).proposer
          (Q.trace.time (k a)) ∧
        Q.trace.ProposesAt (B a).proposer (k a) (B a) ∧
        Q.trace.AcceptAt (B a).proposer (k a) (B a) := by
  obtain ⟨start, B, q, hmono, h⟩ := final_four_own_ordered Q
  exact ⟨start, B, fun a => q a + 1, hmono, fun a => (h a).2⟩

end Consensus.Goldilocks.Dynasty.FinalProgress
end
