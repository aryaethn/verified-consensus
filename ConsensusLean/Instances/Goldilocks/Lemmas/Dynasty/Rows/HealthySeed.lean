module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalAssembly
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalCoverTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Arith
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The post-drain seed proposal of a healthy query

`healthy_seed_proposal`: for the reset `a` of a healthy query, the progress recurrence applied
right before the drain time supplies a slot `u` within the recurrence gap after the drain whose
designated proposer is honest and ready, proposes its own block at `t_u` and stays honest one
delay later; the slot is after `ḡ + 4Δ` and `c_z − 6Δ`, at least `8Δ` before the query, and early
enough that `δt` more slots end by the query. `final_seeded_of_start` places it `δt` slots
before any slot after the query; `final_seeded_designated` adds it to the four final anchors. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape Blocks
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- **The post-drain seed proposal of a healthy query**, for its reset `a`: the capability's
recurrence, whose pattern fits from the query to the window end, gives a slot `u` with
`drainTime a ≤ t_u ≤ drainTime a + 4(X − 1)Δ` whose designated proposer is honest one delay
after `t_u` and proposes its own block at `t_u`. -/
theorem healthy_seed_proposal (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hspan : Q.query + (((if cap = .final then finalWindow A else Pattern.single).span : Nat) :
      Time) * Q.grid.slotLen ≤ Q.stop) :
    ∃ (u : Nat) (Bs : Blk Q.params) (zs : Fin (Fintype.card V)) (qs : Nat),
      Bs.slot = u ∧
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace zs qs (qs + 1) Bs ∧
      Q.trace.time (qs + 1) = Q.params.ts u ∧
      zs = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u ∧
      Q.run.2.key zs ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ) ∧
      Healing.drainTime Q.params a ≤ Q.params.ts u ∧
      Q.params.ts u ≤ Healing.drainTime Q.params a +
        4 * (((Q.index.1 : Nat) : Time) - 1) * Q.params.Δ ∧
      AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u ∧
      Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ ∧
      Q.params.ts u + 8 * Q.params.Δ ≤ Q.query ∧
      Q.params.ts u + 4 * (S.δt : Time) * Q.params.Δ ≤ Q.query + 1 := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ : (1 : Time) ≤ Q.run.1.ΔAC := Q.run.1.ΔAC_pos
  have hΔs : Q.params.Δ = Q.run.1.ΔAC := rfl
  have hk : (2 : Time) ≤ S.k := by exact_mod_cast S.two_le_k
  have hδ6 : (6 : Time) ≤ S.δt := by exact_mod_cast A.six_le_δt
  have hx1 : (1 : Time) ≤ ((Q.index.1 : Nat) : Time) := by exact_mod_cast Q.index.1.pos
  have hG : (0 : Time) ≤ A.signGap := Nat.cast_nonneg _
  have hL : (0 : Time) ≤ (healthyDrainLen S Q.index.1 : Nat) := Nat.cast_nonneg _
  -- the reset is inside the envelope, which ends before the query; `c_z < a`
  have henv := final_reset_envelope Q ha
  have hbq := final_reset_before_query Q
  have hqd : Q.query ≤ Q.deadline := Q.query_deadline
  obtain ⟨_, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  have hrun := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hca := Generic.selected_cutZ_lt_reset_of_geometry
    (heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision)
    (Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn _ Q.deadline)
    hrun.toLocalRun hz0 hzd hsnap ha (by linarith)
  change Healing.cutZ Q.params.toParams Q.gst < a at hca
  have hcz := Healing.lt_cutZ Q.params Q.gst
  have hg0 := AC.gbar_nonneg Q.gst
  have ha0 : 0 ≤ a := by linarith
  -- the drain slot `d`
  set d : Nat := Q.params.slot a + 2 * Q.params.k + 5 with hd
  have hdrain : Healing.drainTime Q.params a = Q.params.ts d := Healing.drainTime_eq a
  have hsa : Q.params.ts (Q.params.slot a : Int) ≤ a :=
    (AC.ts_le_iff_le_slot Q.params ha0 _).2 le_rfl
  have hsa' : a < Q.params.ts ((Q.params.slot a : Int) + 1) :=
    not_le.mp ((AC.ts_le_iff_le_slot Q.params ha0 _).not.mpr (by omega))
  have hdts : Q.params.ts d = Q.params.ts (Q.params.slot a : Int) +
      4 * Q.params.Δ * (2 * (Q.params.k : Time) + 5) := by
    simp only [hd, AC.ACParams.ts]; push_cast; ring
  have hts1 : Q.params.ts ((Q.params.slot a : Int) + 1) =
      Q.params.ts (Q.params.slot a : Int) + 4 * Q.params.Δ := by
    simp only [AC.ACParams.ts]; ring
  have hkp : (Q.params.k : Time) = S.k := rfl
  -- the query's margin over the reset envelope
  have hm := Q.mature
  change max Q.gst 0 + ((19 + healMargin S A Q.index : Nat) : Time) * Q.run.1.ΔAC ≤ Q.query at hm
  rw [Obligations.healMargin_val] at hm
  have hstart : Q.start = max Q.gst 0 + 19 * Q.run.1.ΔAC + 1 := rfl
  change max Q.gst 0 + 19 * Q.run.1.ΔAC + 1 +
    (Obligations.healthyResetCoeff S Q.index.1 : Time) * Q.run.1.ΔAC +
      4 * (A.signGap : Time) * Q.run.1.ΔAC ≤ Q.query at hbq
  change a ≤ max Q.gst 0 + 19 * Q.run.1.ΔAC + 1 +
    (Obligations.healthyResetCoeff S Q.index.1 : Time) * Q.run.1.ΔAC +
      4 * (A.signGap : Time) * Q.run.1.ΔAC at henv
  rw [Obligations.healthyResetCoeff_val] at henv
  push_cast at hm henv
  change AC.gbar Q.gst + 8 * Q.run.1.ΔAC < _ at hcz
  have hgb : AC.gbar Q.gst = max Q.gst 0 := rfl
  -- the drain is late enough after readiness and early enough before the query
  have hdlo : Q.start + 1 ≤ Q.params.ts d := by
    rw [hdts, hstart]
    change _ ≤ _ + 4 * Q.run.1.ΔAC * (2 * (S.k : Time) + 5)
    rw [hts1] at hsa'
    change Healing.cutZ Q.params.toParams Q.gst < a at hca
    nlinarith
  have hdhi : Q.params.ts d + 4 * ((Q.index.1 : Nat) : Time) * Q.run.1.ΔAC ≤
      Q.query + 1 + (4 - 4 * (S.δt : Time) - A.signGap) * Q.run.1.ΔAC := by
    rw [hdts]
    change 4 * Q.run.1.ΔAC * ((Q.params.slot a : Int) : Time) +
      4 * Q.run.1.ΔAC * (2 * (S.k : Time) + 5) + _ ≤ _
    change 4 * Q.run.1.ΔAC * ((Q.params.slot a : Int) : Time) ≤ a at hsa
    nlinarith
  -- the recurrence right before the drain
  have hlen : (⟨if cap = .final then finalWindow A else Pattern.single, Q.index, 1⟩ :
      Recurrence).len = (Q.index.1 : Nat) +
        (if cap = .final then finalWindow A else Pattern.single).span := rfl
  have hslotLen : Q.grid.slotLen = 4 * Q.run.1.ΔAC := rfl
  have hfit : Q.params.ts d - 1 +
      ((⟨if cap = .final then finalWindow A else Pattern.single, Q.index, 1⟩ :
        Recurrence).len : Time) * Q.grid.slotLen ≤ Q.stop := by
    rw [hlen, hslotLen]
    rw [hslotLen] at hspan
    push_cast
    nlinarith
  obtain ⟨u, hu, huend, hdu⟩ := query_recurrence Q (Q.params.ts d - 1)
    (by rw [max_eq_left (by linarith : (0 : Time) ≤ Q.start)]; linarith) hfit
    (hfit.trans Q.stop_bounded)
  have h0 : (0 : Nat) ∈ (if cap = .final then finalWindow A else Pattern.single).offsets := by
    split_ifs <;> simp [finalWindow, Pattern.single]
  have hr0 := hdu 0 h0
  change HonestReadyIn _ _ _ _ _ _ ((1 : Time) * Q.run.1.ΔAC) at hr0
  simp only [one_mul, Nat.add_zero] at hr0
  have hgu : Q.grid.slotTime u = Q.params.ts u := by
    change (u : Time) * (4 * Q.run.1.ΔAC) = 4 * Q.run.1.ΔAC * (u : Time)
    ring
  rw [hgu] at hu
  change Q.grid.slotTime u ≤ _ + ((Q.index.1 : Nat) : Time) * Q.grid.slotLen at huend
  rw [hgu, hslotLen] at huend
  -- `t_u` is a slot start after `t_d − 1` in the gap: `d ≤ u ≤ d + X − 1`
  have hud : d ≤ u := by
    by_contra hc
    have : u + 1 ≤ d := Nat.succ_le_of_lt (not_le.mp hc)
    have h := (AC.ts_le_iff Q.params).2 (show ((u + 1 : Nat) : Int) ≤ (d : Int) by
      exact_mod_cast this)
    simp only [AC.ACParams.ts] at h hu
    push_cast at h
    have hΔ' : (1 : Time) ≤ Q.params.Δ := hΔ
    linarith
  have hux : u + 1 ≤ d + (Q.index.1 : Nat) := by
    by_contra hc
    have h := (AC.ts_le_iff Q.params).2
      (show ((d + (Q.index.1 : Nat) : Nat) : Int) ≤ (u : Int) by
        exact_mod_cast Nat.le_of_lt_succ (not_le.mp hc))
    rw [← hΔs] at huend
    simp only [AC.ACParams.ts] at h huend
    push_cast at h
    linarith
  have htu_lo : Q.params.ts d ≤ Q.params.ts u := (AC.ts_le_iff Q.params).2 (by exact_mod_cast hud)
  have htu_hi : Q.params.ts u ≤ Q.params.ts d +
      4 * (((Q.index.1 : Nat) : Time) - 1) * Q.params.Δ := by
    have h := (AC.ts_le_iff Q.params).2
      (show (u : Int) ≤ ((d + (Q.index.1 : Nat) - 1 : Nat) : Int) by
        exact_mod_cast Nat.le_sub_of_add_le hux)
    simp only [AC.ACParams.ts] at h ⊢
    have hx : ((d + (Q.index.1 : Nat) - 1 : Nat) : Time) =
        (d : Time) + ((Q.index.1 : Nat) : Time) - 1 := by
      have : 1 ≤ d + (Q.index.1 : Nat) := le_trans Q.index.1.pos (Nat.le_add_left _ _)
      push_cast [Nat.cast_sub this]
      ring
    rw [hx] at h
    linarith
  have hu0 : 0 < u :=
    Nat.lt_of_lt_of_le (show 0 < Q.params.slot a + 2 * Q.params.k + 5 from Nat.succ_pos _) hud
  have hq6 : Q.params.ts u + 8 * Q.params.Δ ≤ Q.query := by
    rw [hΔs] at htu_hi ⊢
    have hGΔ : (0 : Time) ≤ A.signGap * Q.run.1.ΔAC := mul_nonneg hG (by linarith only [hΔ])
    have hδΔ : 6 * Q.run.1.ΔAC ≤ (S.δt : Time) * Q.run.1.ΔAC :=
      mul_le_mul_of_nonneg_right hδ6 (by linarith only [hΔ])
    linarith only [htu_hi, hdhi, hGΔ, hδΔ, hΔ]
  obtain ⟨Bs, qs, ho, hslot, ht, -, -, hprop⟩ := final_designated_own Q hu0
    (by rw [hgu]; linarith) hr0
  refine ⟨u, Bs, Bs.proposer, qs, hslot, ho, ?_, ?_, ?_, hdrain ▸ htu_lo, hdrain ▸ htu_hi,
    ?_, ?_, hq6, ?_⟩
  · rw [ht, hslot]
    rfl
  · have := hprop.designated
    rwa [hslot] at this
  · have := hprop.honest
    rw [hslot] at this
    exact this
  · have h1 := hdlo.trans htu_lo
    rw [hstart] at h1
    rw [hgb, hΔs]
    linarith
  · have h2 : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u := by
      have h3 : a ≤ Q.params.ts d := by
        rw [hdts]
        have hΔ' : (0 : Time) ≤ 4 * Q.params.Δ := by rw [hΔs]; linarith only [hΔ]
        have hk0 : (1 : Time) ≤ 2 * (Q.params.k : Time) + 5 := by
          have : (0 : Time) ≤ (Q.params.k : Time) := Nat.cast_nonneg _
          linarith only [this]
        have hm' := le_mul_of_one_le_right hΔ' hk0
        rw [hts1] at hsa'
        linarith only [hsa', hm']
      exact hca.le.trans (h3.trans htu_lo)
    have hΔ' : (0 : Time) ≤ Q.params.Δ := by rw [hΔs]; linarith only [hΔ]
    linarith only [h2, hΔ']
  · rw [hΔs] at htu_hi ⊢
    have hGΔ : (0 : Time) ≤ A.signGap * Q.run.1.ΔAC := mul_nonneg hG (by linarith only [hΔ])
    linarith only [htu_hi, hdhi, hGΔ]

set_option backward.isDefEq.respectTransparency false in
/-- **The post-drain seed before any slot after the query**: for the reset `a` of a final
query, the honest designated post-drain seed proposal of `healthy_seed_proposal` lies at least
`δt` slots before every slot `start` that begins after the query. -/
theorem final_seeded_of_start (Q : FinalQueryAt S A V cfg M) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (start : Nat) (hq : Q.query < Q.params.ts start) :
    ∃ (u : Nat) (Bs : Blk Q.params) (zs : Fin (Fintype.card V)) (qs : Nat),
      Bs.slot = u ∧
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace zs qs (qs + 1) Bs ∧
      Q.trace.time (qs + 1) = Q.params.ts u ∧
      zs = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u ∧
      Q.run.2.key zs ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ) ∧
      Healing.drainTime Q.params a ≤ Q.params.ts u ∧
      Q.params.ts u ≤ Healing.drainTime Q.params a +
        4 * (((Q.index.1 : Nat) : Time) - 1) * Q.params.Δ ∧
      AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u ∧
      Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ ∧
      u + S.δt ≤ start := by
  have hfit := final_pattern_fits Q
  have hspan : Q.toHealthyQueryAt.query +
      (((if Capability.final = .final then finalWindow A else Pattern.single).span : Nat) :
        Time) * Q.toHealthyQueryAt.grid.slotLen ≤ Q.toHealthyQueryAt.stop := by
    simp only [↓reduceIte]
    rw [Q.stop_eq]
    have hlen : (⟨finalWindow A, Q.index, 1⟩ : Recurrence).len =
        (Q.index : Nat) + (finalWindow A).span := rfl
    rw [hlen] at hfit
    have hΔ : (1 : Time) ≤ Q.run.1.ΔAC := Q.run.1.ΔAC_pos
    have hsl : Q.grid.slotLen = 4 * Q.run.1.ΔAC := rfl
    change Q.query + _ * Q.grid.slotLen ≤ _
    rw [hsl] at hfit ⊢
    have hx : (0 : Time) ≤ ((Q.index : Nat) : Time) := Nat.cast_nonneg _
    have hD : Q.params.Δ = Q.run.1.ΔAC := rfl
    push_cast at hfit ⊢
    nlinarith [Q.deadline_bounded]
  obtain ⟨u, Bs, zs, qs, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, hδ⟩ :=
    healthy_seed_proposal Q.toHealthyQueryAt ha hspan
  refine ⟨u, Bs, zs, qs, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  by_contra hc
  have hle : start + 1 ≤ u + S.δt := Nat.succ_le_of_lt (not_le.mp hc)
  have hts := (AC.ts_le_iff Q.params).2 (show ((start + 1 : Nat) : Int) ≤ ((u + S.δt : Nat) : Int)
    by exact_mod_cast hle)
  have hΔ : (1 : Time) ≤ Q.params.Δ := Q.run.1.ΔAC_pos
  simp only [AC.ACParams.ts] at hts hδ hq
  push_cast at hts hq
  change Q.query < 4 * Q.params.Δ * (start : Time) at hq
  linarith only [hts, hδ, hq, hΔ]

set_option backward.isDefEq.respectTransparency false in
/-- **The final anchors with a post-drain seed**: the four accepted final anchors and, for the
reset `a`, the honest designated post-drain seed proposal of `healthy_seed_proposal`, at least
`δt` slots before the first anchor. -/
theorem final_seeded_designated (Q : FinalQueryAt S A V cfg M) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a) :
    ∃ (start : Nat) (B : Fin 4 → Blk Q.params) (q : Fin 4 → Nat),
      StrictMono (fun i => q i + 1) ∧
      (∀ i, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
            Q.trace (B i).proposer (q i) (q i + 1) (B i) ∧
          (B i).slot = start + i.val * A.finalSlots ∧ 0 < (B i).slot ∧
          Q.query < Q.trace.time (q i + 1) ∧
          Q.trace.time (q i + 1) + Q.params.Δ ≤ Q.deadline ∧
          Q.trace.time (q i + 1) = Q.params.toParams.slotTime (B i).slot ∧
          Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B i).proposer
            (Q.trace.time (q i + 1)) ∧
          Q.trace.AcceptAt (B i).proposer (q i + 1) (B i) ∧
          Generic.HonestProposal Q.trace
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
            (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
            (B i).slot (B i).proposer (q i + 1) (B i)) ∧
      ∃ (u : Nat) (Bs : Blk Q.params) (zs : Fin (Fintype.card V)) (qs : Nat),
        Bs.slot = u ∧
        Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
          Q.trace zs qs (qs + 1) Bs ∧
        Q.trace.time (qs + 1) = Q.params.ts u ∧
        zs = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u ∧
        Q.run.2.key zs ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ) ∧
        Healing.drainTime Q.params a ≤ Q.params.ts u ∧
        Q.params.ts u ≤ Healing.drainTime Q.params a +
          4 * (((Q.index.1 : Nat) : Time) - 1) * Q.params.Δ ∧
        AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u ∧
        Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ ∧
        u + S.δt ≤ start := by
  obtain ⟨start, B, q, hmono, h⟩ := final_four_designated Q
  obtain ⟨-, hs0, -, hq0, -, ht0, -⟩ := h 0
  simp only [Fin.val_zero, zero_mul, Nat.add_zero] at hs0
  rw [ht0, hs0] at hq0
  exact ⟨start, B, q, hmono, h, final_seeded_of_start Q ha start hq0⟩

end Consensus.Goldilocks.Dynasty.FinalProgress
end
