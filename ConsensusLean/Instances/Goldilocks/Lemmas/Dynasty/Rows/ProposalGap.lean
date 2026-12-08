module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWindow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ScheduledOwnProposal
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Tactic.Linarith

public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape Blocks
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- A ready selected duty constructs an actual native proposal, with no
assumed successful return or propagation premise. -/
theorem final_ready_proposes (Q : HealthyQueryAt S A V cfg M cap)
    {s : Nat} {y : Fin (Fintype.card V)} (hs : 0 < s)
    (ht : Q.grid.slotTime s ≤ Q.run.2.horizon)
    (hsel : y ∈ Q.run.2.sel (.proposer s))
    (hr : Q.run.2.point.Ready Q.duration (Q.run.2.key y) (Q.grid.slotTime s)) :
    ∃ k B, Q.trace.ProposesAt y k B ∧ B.slot = s := by
  have htime : Q.grid.slotTime s = Q.params.ts s := by
    change (s : Time) * (4 * Q.run.1.ΔAC) = 4 * Q.run.1.ΔAC * (s : Time)
    ring
  have hΔ := Q.run.1.ΔAC_pos
  obtain ⟨i, he⟩ := final_duty_tick Q
    (by change 0 ≤ (s : Time) * (4 * Q.run.1.ΔAC); positivity) ht hr
  rw [htime] at he
  have hk : Q.run.2.ownKey (Q.run.2.key y) = y := Q.run.2.key.symm_apply_apply y
  have hc : 4 * Q.params.Δ ≤ Q.duration + 1 := by
    change 4 * Q.run.1.ΔAC ≤ 19 * Q.run.1.ΔAC + 1
    linarith [Q.run.1.ΔAC_pos]
  have hw : ∀ u, max 0 (Q.params.ts s - Q.duration - 1) ≤ u →
      u ≤ Q.params.ts s →
      (Simulation.nativeACTrace S (fun n => (cfg.policies M n).toFGPolicy)
        Q.run.2 Q.hn).awake (Q.run.2.ownKey (Q.run.2.key y)) u := by
    intro u hu hut
    rw [hk, Simulation.nativeACTrace_awake_iff, Simulation.nativeTrace_awake_iff]
    rw [htime] at hr ht
    exact ⟨hr.2 u hu hut, (le_max_left 0 _).trans hu, hut.trans ht⟩
  obtain ⟨B, q, ho, hb, hp, htB, hpos⟩ := ready_scheduled_ownProposalAt S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision hs he
    (by rw [hk]; exact hsel) (by rw [← htime]; exact hr.1) hc hw
  rw [hk] at ho hp
  obtain ⟨l, _, _, _, _, hcall, _, _, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  refine ⟨q + 1, B, ⟨?_, hp, ?_⟩, hb⟩
  · exact ⟨⟨true, hcall⟩, hpos⟩
  · rw [hb]
    exact htB

/-- Pattern recurrence supplies actual proposals on every bounded slot window.
The pattern-span reserve is explicit, rather than silently treating four-anchor
recurrence as single-duty recurrence at the observation horizon. -/
theorem final_proposal_gap (Q : HealthyQueryAt S A V cfg M cap) {s₀ N : Nat}
    (hs : max Q.start 0 + Q.grid.slotLen ≤ Q.grid.slotTime s₀)
    (hN : Q.grid.slotTime N + ((finalWindow A).span : Time) * Q.grid.slotLen +
      Q.params.Δ ≤ Q.stop) :
    ∀ a, s₀ ≤ a → a + (Q.index : Nat) ≤ N + 1 →
      ∃ x, a ≤ x ∧ x < a + (Q.index : Nat) ∧
        Q.run.2.key (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn x) ∉
          Q.run.2.faultyAt (Q.params.toParams.slotTime x + Q.params.Δ) ∧
        ∃ k B, Q.trace.ProposesAt
          (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn x) k B ∧ B.slot = x := by
  have hL := Q.grid.slotLen_pos
  have hΔ := Q.params.toParams.hΔ
  have hspan : 0 ≤ ((finalWindow A).span : Time) * Q.grid.slotLen := by positivity
  intro a ha haN
  have hcast : (a : Time) + ((Q.index : Nat) : Time) ≤ (N : Time) + 1 := by
    exact_mod_cast haN
  have has : Q.grid.slotTime s₀ ≤ Q.grid.slotTime a :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hL.le
  have hpat : ((if cap = .final then finalWindow A else Pattern.single).span : Time) ≤
      (finalWindow A).span := by
    split_ifs
    · exact le_rfl
    · exact_mod_cast Nat.zero_le _
  have hend : Q.grid.slotTime a - Q.grid.slotLen +
      ((⟨if cap = .final then finalWindow A else Pattern.single, Q.index, 1⟩ :
        Recurrence).len : Time) * Q.grid.slotLen ≤
      Q.grid.slotTime N + ((finalWindow A).span : Time) * Q.grid.slotLen := by
    simp only [Recurrence.len, Nat.cast_add, TimeGrid.slotTime]
    nlinarith [mul_le_mul_of_nonneg_right hcast hL.le, mul_le_mul_of_nonneg_right hpat hL.le]
  obtain ⟨x, hxl, hxr, hready⟩ := query_recurrence Q
    (Q.grid.slotTime a - Q.grid.slotLen) (by linarith)
    (by linarith)
    (by change _ ≤ Q.run.2.horizon; linarith [Q.stop_bounded])
  have h0 : 0 ∈ (if cap = .final then finalWindow A else Pattern.single).offsets := by
    split_ifs
    · simp [finalWindow]
    · simp [Pattern.single]
  have hxready := hready 0 h0
  rw [Nat.add_zero] at hxready
  have hlo : (a : Int) - 1 < (x : Int) := by
    apply (mul_lt_mul_iff_left₀ hL).mp
    change (a : Time) * Q.grid.slotLen - Q.grid.slotLen <
      (x : Time) * Q.grid.slotLen at hxl
    nlinarith only [hxl]
  have hhi : (x : Int) ≤ (a : Int) - 1 + ((Q.index : Nat) : Int) := by
    apply (mul_le_mul_iff_left₀ hL).mp
    change (x : Time) * Q.grid.slotLen ≤ (a : Time) * Q.grid.slotLen - Q.grid.slotLen +
      ((Q.index : Nat) : Time) * Q.grid.slotLen at hxr
    nlinarith only [hxr]
  have hax : a ≤ x := by exact_mod_cast (show (a : Int) ≤ x by omega)
  have hxa : x < a + (Q.index : Nat) := by
    exact_mod_cast (show (x : Int) < (a : Int) + ((Q.index : Nat) : Int) by omega)
  have hxN : x ≤ N := Nat.lt_succ_iff.mp (hxa.trans_le haN)
  have hxt : Q.grid.slotTime x + Q.params.Δ ≤ Q.run.2.horizon := by
    have hm : Q.grid.slotTime x ≤ Q.grid.slotTime N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hxN) hL.le
    linarith [Q.stop_bounded]
  have hpositive : 0 < x := by
    apply Nat.pos_of_ne_zero
    intro he
    have : s₀ = 0 := Nat.eq_zero_of_le_zero (ha.trans (hax.trans he.le))
    simp only [this, TimeGrid.slotTime, Nat.cast_zero, zero_mul] at hs
    linarith [le_max_right Q.start 0]
  let y := NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn x
  have hcard := Q.valid.selValid (.proposer x)
  change (Q.run.2.sel (.proposer x)).card = min 1 (Fintype.card V) at hcard
  rw [min_eq_left Q.hn] at hcard
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hy : y ∈ Q.run.2.sel (.proposer x) := by
    dsimp only [y]
    rw [NodeAsChainShape.CanonicalTrace.runProposer_eq, hp]
    simp
  obtain ⟨hr, hh⟩ := hxready.2 y hy
  have hh' : Q.run.2.key y ∉ Q.run.2.faultyAt
      (Q.params.toParams.slotTime x + Q.params.Δ) := by
    change Q.run.2.key y ∉ Q.run.2.faultyAt
      (min (Q.grid.slotTime x + 1 * Q.run.1.ΔAC) Q.run.2.horizon) at hh
    rw [one_mul, min_eq_left hxt] at hh
    have he : Q.params.toParams.slotTime x = Q.grid.slotTime x := by
      rw [Q.params.slotTime_eq]
      change 4 * Q.run.1.ΔAC * (x : Time) = (x : Time) * (4 * Q.run.1.ΔAC)
      ring
    rw [he]
    exact hh
  obtain ⟨k, B, hb, hslot⟩ := final_ready_proposes Q hpositive (by linarith) hy hr
  exact ⟨x, hax, hxa, hh', k, B, hb, hslot⟩

/-- Every interval read by the native timed reset has an actual designated
proposal. Query maturity pays the final pattern's unused tail and the honest
hold, so the resulting honesty predicate is not horizon-clamped. -/
theorem final_reset_proposal_gap (Q : HealthyQueryAt S A V cfg M cap) {s₀ N : Nat}
    (hs : Q.start + 4 * Q.params.Δ ≤ Q.params.toParams.slotTime s₀)
    (hN : Q.params.toParams.slotTime N + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ <
      Q.start + (16 * (healthyDrainLen S Q.index : Time) +
        24 * ((S.δt + (Q.index : Nat) - 1 : Nat) : Time) + 52) * Q.params.Δ +
        4 * ((A.signGap : Time) * Q.params.Δ)) :
    ∀ a, s₀ ≤ a → a + (Q.index : Nat) ≤ N + 1 →
      ∃ x, a ≤ x ∧ x < a + (Q.index : Nat) ∧
        Q.run.2.key (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn x) ∉
          Q.run.2.faultyAt (Q.params.toParams.slotTime x + Q.params.Δ) ∧
        ∃ k B, Q.trace.ProposesAt
          (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn x) k B ∧ B.slot = x := by
  have hΔ := Q.run.1.ΔAC_pos
  have hr0 : 0 ≤ Q.start := by
    change 0 ≤ max Q.gst 0 + 19 * Q.run.1.ΔAC + 1
    linarith [le_max_right Q.gst 0]
  have hgrid : ∀ s, Q.params.toParams.slotTime s = Q.grid.slotTime s := by
    intro s
    rw [Q.params.slotTime_eq]
    change 4 * Q.run.1.ΔAC * (s : Time) = (s : Time) * (4 * Q.run.1.ΔAC)
    ring
  apply final_proposal_gap Q
  · rw [max_eq_left hr0, ← hgrid]
    exact hs
  · have hm := Q.mature
    change max Q.gst 0 + ((19 + healMargin S A Q.index : Nat) : Time) *
      Q.run.1.ΔAC ≤ Q.query at hm
    have hstart : Q.start = max Q.gst 0 + 19 * Q.run.1.ΔAC + 1 := rfl
    have hρ : ((S.δt + (Q.index : Nat) - 1 : Nat) : Time) =
        (S.δt : Time) + ((Q.index : Nat) : Time) - 1 := by
      rw [Nat.cast_sub (by have := Q.index.1.pos; omega)]
      push_cast
      rfl
    have hspan : (finalWindow A).span = 3 * A.finalSlots := by
      simp only [Pattern.span, finalWindow, List.foldr_cons, List.foldr_nil]
      omega
    have htout : 3 * A.finalSlots ≤ S.δt := A.timeout
    have htout' : 3 * (A.finalSlots : Time) ≤ S.δt := by exact_mod_cast htout
    rw [hρ, hstart] at hN
    rw [← hgrid, hspan]
    change Q.params.toParams.slotTime N + ((3 * A.finalSlots : Nat) : Time) *
      (4 * Q.run.1.ΔAC) + Q.run.1.ΔAC ≤ Q.stop
    simp only [healMargin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hm
    have hq : Q.query ≤ Q.stop := Q.query_stop
    have hk : 0 ≤ (S.k : Time) := Nat.cast_nonneg _
    have hX : 0 ≤ ((Q.index : Nat) : Time) := Nat.cast_nonneg _
    have hG : 0 ≤ (A.signGap : Time) := Nat.cast_nonneg _
    change 4 * Q.run.1.ΔAC * (N : Time) + 2 * Q.run.1.ΔAC +
      (A.signGap : Time) * Q.run.1.ΔAC <
      max Q.gst 0 + 19 * Q.run.1.ΔAC + 1 +
        (16 * (healthyDrainLen S Q.index : Time) +
          24 * ((S.δt : Time) + ((Q.index : Nat) : Time) - 1) + 52) * Q.run.1.ΔAC +
        4 * ((A.signGap : Time) * Q.run.1.ΔAC) at hN
    push_cast
    have hgap : (8 * (S.k : Time) + 4 * (S.δt : Time) +
        4 * ((Q.index : Nat) : Time) + 29 + 2 * (A.signGap : Time) -
        12 * (A.finalSlots : Time)) * Q.run.1.ΔAC ≥ 1 := by
      have hD1 : (1 : Time) ≤ Q.run.1.ΔAC := hΔ
      nlinarith only [hD1, mul_nonneg hk hΔ.le, mul_nonneg hX hΔ.le,
        mul_nonneg hG hΔ.le, mul_le_mul_of_nonneg_right htout' hΔ.le]
    nlinarith only [hm, hq, hN, hΔ, mul_nonneg hk hΔ.le, mul_nonneg hX hΔ.le,
      mul_nonneg hG hΔ.le, mul_le_mul_of_nonneg_right htout' hΔ.le, hgap]

end Consensus.Goldilocks.Dynasty.FinalProgress
end
