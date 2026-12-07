module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalAnchors
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Assembly of the final query's anchor window

The finality anchors are proposed by the designated proposer of their slot,
still honest one delay after it, and span at most the timeout. -/

public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Goldilocks.Dynasty.Simulation
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- Four accepted finality anchors at the final gap, each proposed by its slot's
designated proposer, which stays honest one delay after the slot start. -/
theorem final_four_designated (Q : FinalQueryAt S A V cfg M) :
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
        Q.trace.AcceptAt (B a).proposer (q a + 1) (B a) ∧
        Generic.HonestProposal Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
          (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
          (B a).slot (B a).proposer (q a + 1) (B a) := by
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
      Q.trace.AcceptAt B.proposer (q + 1) B ∧
      Generic.HonestProposal Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
        B.slot B.proposer (q + 1) B := by
    obtain ⟨hs, hf, hb, hnon, hr⟩ := hd a
    let y := (Q.run.2.sel (.proposer (start + a.val * A.finalSlots))).min' hnon
    have hy : y ∈ Q.run.2.sel (.proposer (start + a.val * A.finalSlots)) :=
      Finset.min'_mem _ hnon
    have hdes : y = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn
        (start + a.val * A.finalSlots) := by
      rw [NodeAsChainShape.CanonicalTrace.runProposer_eq]
      simp only [y, hnon, dite_true]
    have hτ : Q.grid.slotTime (start + a.val * A.finalSlots) =
        Q.params.toParams.slotTime (start + a.val * A.finalSlots) := by
      change (_ : Time) * (4 * Q.run.1.ΔAC) = 4 * Q.run.1.ΔAC * _
      ring
    have hbd : Q.grid.slotTime (start + a.val * A.finalSlots) + Q.params.Δ ≤
        Q.run.2.horizon := hb.trans Q.deadline_bounded
    obtain ⟨B, q, ho, hslot, hp, ht, hready, hpos⟩ := final_duty_own Q hs
      ((le_add_of_nonneg_right Q.params.toParams.hΔ.le).trans hbd) hy (hr y hy).1
    have hcall := ((Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho).choose_spec.2.2.2.2.1
    have hacc : Q.trace.AcceptAt B.proposer (q + 1) B := hp ▸ hcall
    have hprop : Q.trace.ProposesAt B.proposer (q + 1) B :=
      ⟨⟨⟨true, hacc⟩, hpos⟩, rfl, by rwa [hslot]⟩
    have hhon : Q.run.2.key y ∉ Q.run.2.faultyAt
        (Q.params.toParams.slotTime (start + a.val * A.finalSlots) + Q.params.Δ) := by
      have h := (hr y hy).2
      change Q.run.2.key y ∉ Q.run.2.faultyAt
        (min (Q.grid.slotTime _ + Q.run.1.ΔAC) Q.run.2.horizon) at h
      rw [min_eq_left hbd] at h
      rwa [hτ] at h
    refine ⟨B, q, hp ▸ ho, hslot, hslot ▸ hs, ?_, ?_, ?_, hp ▸ hready, hacc,
      ⟨?_, ?_, hprop, rfl⟩⟩
    · rwa [ht, ← hτ]
    · rwa [ht, ← hτ]
    · rwa [hslot]
    · rw [hslot, hp]
      exact hhon
    · rw [hslot, hp]
      exact hdes
  choose B q h using one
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

/-- The final anchors span at most the timeout `δt` slots. -/
theorem final_anchor_span {start : Nat} :
    start + 3 * A.finalSlots ≤ start + S.δt := by
  have h : 3 * A.finalSlots ≤ S.δt := A.timeout
  omega

end Consensus.Goldilocks.Dynasty.FinalProgress
end
