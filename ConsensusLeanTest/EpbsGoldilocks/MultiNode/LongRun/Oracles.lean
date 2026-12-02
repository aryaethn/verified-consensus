module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.LongRun.Cuts
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Avail

@[expose] public section

/-! # The long two-validator run: the oracles

Every tally of the run reads clean votes in a run frame (`tally_ok`). Genesis never meets a
counting clause: no vote targets or extends `(genesis, FULL)` and no PTC sample says YES on it
(`head_genesis`, `ptc_genesis`). The proposed block is in a tally's frame only from time `4`, when
its envelope has been released. So both oracles hold for any availability predicate that holds
for the proposed payload from time `4` (`headOracle_of`, `ptcOracle_of`). -/

namespace Consensus.EpbsGoldilocks.MultiNode.LongRun

open Goldilocks Kit Model

theorem v1_cases (v : V1) : v = 0 ∨ v = 1 := by revert v; decide

/-- Validator `1` has no event: its node stays initial. -/
theorem sb_one : ∀ i, run1.stateBefore i 1 = run1.initWorld 1
  | 0 => rfl
  | i + 1 => by
    by_cases hi : i < 15
    · rw [Run.stateBefore_succ run1 (evs_get i hi)]
      simp only [Run.step, ev]
      rw [Function.update_of_ne (by decide)]
      exact sb_one i
    · unfold Run.stateBefore
      rw [List.take_of_length_le (by rw [evs_length]; omega)]
      have := sb_one 15
      unfold Run.stateBefore at this
      rwa [List.take_of_length_le (by rw [evs_length])] at this

theorem talliesAt_one (i : Nat) : Reads.talliesAt R1 1 i = [] := by
  unfold Reads.talliesAt Reads.atCut
  have h0 : (run1.initWorld 1).st.node.ac.tallies = [] := rfl
  change ((run1.stateBefore (i + 1) 1).st.node.ac.tallies.take _).reverse = []
  rw [sb_one, h0, List.take_nil, List.reverse_nil]

theorem tally_ok (v : V1) (i : Nat) (hi : i < 15) :
    ∀ q ∈ Reads.talliesAt R1 v i, TallyOK 0 (FOK (blk it1)) q := by
  intro q hq
  rcases v1_cases v with rfl | rfl
  swap
  · rw [talliesAt_one] at hq; cases hq
  obtain ⟨ph, T, R, h⟩ := inv_cut (i + 1) (by omega)
  have hq' : q ∈ (Reads.atCut R1 0 (i + 1)).node.ac.tallies :=
    List.mem_of_mem_take (List.mem_reverse.1 hq)
  exact h.clean.tallies q hq'

/-- No refined edge leaves `(genesis, FULL)` in a run frame. -/
theorem extends_genesis_full {Φ : Frame sp1.n} {t : Time} (hΦ : FOK (blk it1) Φ t) {y : Node}
    (h : Extends Φ ⟨0, .full⟩ y) : y = ⟨0, .full⟩ := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, -⟩
  · exact h.symm
  · exfalso
    obtain ⟨B, hB, hr, hc⟩ := hc
    rcases hc with ⟨hs, -⟩ | ⟨-, C, hC, -, hp, -, hb⟩
    · cases hs
    · have hB0 := hΦ.1 B hB hr
      subst hB0
      have := hΦ.2.1 C hC hp
      change C.acPayload.parentPayload = some _ at hb
      rw [this] at hb; cases hb

theorem actual_genesis {q : Tally sp1.n} (hq : TallyOK 0 (FOK (blk it1)) q) :
    (Confirmation.actual q.frame q.heads ⟨0, .full⟩).card = 0 := by
  rw [Finset.card_eq_zero]
  unfold Confirmation.actual
  rw [Finset.image_eq_empty]
  apply Finset.eq_empty_of_forall_notMem
  intro v hv
  simp only [Finset.mem_filter] at hv
  exact hq.heads v hv.1 (extends_genesis_full hq.frame hv.2.1)

theorem score_genesis {q : Tally sp1.n} (hq : TallyOK 0 (FOK (blk it1)) q) :
    q.heads.score (· = ⟨0, .full⟩) = 0 := by
  rw [Declaration.score, Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  simp only [Finset.mem_filter] at hi
  obtain ⟨-, h⟩ := hi
  split_ifs at h
  obtain ⟨v, ⟨hv, -⟩, -, ht⟩ := h
  exact hq.heads v hv ht

theorem ptc_score_genesis {q : Tally sp1.n} (hq : TallyOK 0 (FOK (blk it1)) q)
    {p : PtcDeclaration sp1.n} (hp : q.ptc = some p) (d : Nat) :
    p.score (· = ⟨0, d, true⟩) = 0 := by
  rw [Declaration.score, Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  simp only [Finset.mem_filter] at hi
  obtain ⟨-, h⟩ := hi
  split_ifs at h
  obtain ⟨v, ⟨hv, -⟩, -, ht⟩ := h
  have := hq.ptc p hp v hv (by rw [ht])
  rw [ht] at this; cases this

theorem card_c1 (s : Nat) : (run1.sel (.c1 s)).card = 1 := rfl

section Avail

variable {avail : PayloadId → Time → Prop}
  (havail : ∀ t, 4 ≤ t → avail (payloadId (blk it1)) t)
include havail

theorem headOracle_of : HeadOracle R1 avail := by
  intro v i hi q hq _ B hB
  change i < 15 at hi
  have hok := tally_ok v i hi q hq
  by_cases h0 : B.root = 0
  · obtain rfl := hok.frame.1 B hB h0
    dsimp only
    intro hc
    exfalso
    have ha : (Confirmation.actual q.frame q.heads ⟨G1.root, .full⟩).card = 0 := actual_genesis hok
    rw [ha] at hc; omega
  · obtain ⟨rfl, ht⟩ := hok.frame.2.2 B hB h0
    exact fun _ => havail _ ht

theorem ptcOracle_of : PtcOracle R1 avail := by
  intro v i hi q hq _ p hp B hB _ hc
  change i < 15 at hi
  have hok := tally_ok v i hi q hq
  by_cases h0 : B.root = 0
  · obtain rfl := hok.frame.1 B hB h0
    exfalso
    have hs : p.score (· = ⟨G1.root, G1.acPayload.bid.digest, true⟩) = 0 :=
      ptc_score_genesis hok hp _
    rw [hs] at hc
    omega
  · obtain ⟨rfl, ht⟩ := hok.frame.2.2 B hB h0
    exact havail _ ht

end Avail

/-! ## Released envelopes and the service clause -/

theorem sendsAt_tick {v : V1} {i : Nat} {τ : Time} (h : run1.SendsAt v i τ) :
    i < 15 ∧ τ = i := by
  rcases h with h | ⟨o, h⟩
  · have hi : i < 15 := evs_length ▸ (List.getElem?_eq_some_iff.1 h).1
    rw [evs_get i hi] at h
    simp only [ev, Option.some.injEq, Event.tick.injEq] at h
    exact ⟨hi, h.2.symm⟩
  · exact absurd h no_deliver

/-- Every honestly released envelope is the proposed block's, released from time `4`. -/
theorem released_envelope {b : PayloadId} {t : Time} (h : releasedAvail R1 b t) :
    ∃ P : Envelope pub1.n, b = ⟨P.slot, P.root, P.payload⟩ ∧ P.root = (blk it1).root ∧ 4 ≤ t := by
  obtain ⟨v, B, P, o, τ, hτ, -, -, hb, ⟨i, hs, ho⟩, hm, -, rfl⟩ := h
  obtain ⟨hi, rfl⟩ := sendsAt_tick hs
  have hg := (released_good i hi o ho).self
  rw [hm] at hg
  obtain ⟨hph, hr⟩ := hg.2.1 P rfl
  refine ⟨P, payloadId_of_binds hb, hr, le_trans ?_ hτ⟩
  simp only [decide_eq_true_eq] at hph
  exact_mod_cast hph

theorem cutTime_succ (i : Nat) (hi : i < 15) : run1.cutTime (i + 1) = i := by
  simp [Run.cutTime, evs_get i hi, ev, Event.time]

/-- From the cut after the tick of time `4` on, the node holds `P4` stamped `4` and its sample. -/
theorem held_late (i : Nat) (h5 : 5 ≤ i) (h15 : i ≤ 15) :
    (P4, (4 : Time)) ∈ (run1.stateBefore i 0).st.node.ac.envelopes ∧
      ∃ u ≤ (4 : Time), (obs1, u) ∈ (run1.stateBefore i 0).st.node.ac.observations := by
  rcases (show i = 5 ∨ 6 ≤ i by omega) with rfl | h6
  · obtain ⟨u, hu, -, -, -, -, h4, -⟩ := run_facts
    exact ⟨h4.reqE _ List.mem_cons_self, u, hu, h4.reqO _ List.mem_cons_self⟩
  · obtain ⟨u, hu, hl⟩ := inv_late
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 6 := ⟨i - 6, by omega⟩
    have h := (hl j (by omega)).1
    exact ⟨h.reqE _ List.mem_cons_self, u, hu, h.reqO _ List.mem_cons_self⟩

/-- The envelope-triggered service clause: for a start `a` from `4` with a represented deadline
`a + 1`, the cut after the tick of time `a` holds the envelope and the matching sample. -/
theorem serviceR3_of {avail : PayloadId → Time → Prop}
    (hav : ∀ b t, avail b t → releasedAvail R1 b t) :
    ∀ B (P : Envelope pub1.n) s₀ t v w, P.Binds B id → avail (payloadId B) t → 0 ≤ w →
      let b := payloadId B
      let envs := (Reads.atCut R1 v R1.2.events.length).node.ac.envelopes
      (P, s₀) ∈ envs → (∀ τ, (P, τ) ∈ envs → s₀ ≤ τ) →
      let a := max t w
      let d := if s₀ < a + R1.1.ΔAC then a + R1.1.ΔAC else s₀ + R1.1.ΔAC
      d ≤ R1.2.horizon → R1.2.point.HonestAt v d → R1.2.point.AwakeOnClosed v w d →
        ∃ i ≤ R1.2.events.length, let z := R1.2.cutTime i
          max a s₀ ≤ z ∧ z < d ∧ (P, s₀) ∈ (Reads.atCut R1 v i).node.ac.envelopes ∧
            ∃ receipt ≤ z, (b, receipt) ∈ Reads.samples (Reads.atCut R1 v i).node.ac := by
  dsimp only
  intro B P s₀ t v w hbind hb _ hP hmin hd _ _
  rcases v1_cases v with rfl | rfl
  swap
  · exfalso
    change (P, s₀) ∈ (run1.stateBefore 15 1).st.node.ac.envelopes at hP
    rw [sb_one] at hP; cases hP
  obtain ⟨_, _, _, ht⟩ := released_envelope (hav _ _ hb)
  obtain ⟨-, h15⟩ := inv_final
  have hall := run1_envelopeReceipts
  obtain ⟨rfl, hs₀⟩ := hall.2.2 P s₀ hP
  have hs4 : s₀ = 4 := le_antisymm (hmin 4 hall.2.1) hs₀
  subst hs4
  have hId : payloadId B = obs1 := payloadId_of_binds hbind
  change (if (4 : Int) < max t w + 1 then max t w + 1 else 4 + 1) ≤ 14 at hd
  have hw : (4 : Int) ≤ max t w := le_trans ht (le_max_left _ _)
  generalize hA : max t w = a at hw hd
  have hlt : (4 : Int) < a + 1 := by omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hd
  obtain ⟨n, rfl⟩ : ∃ n : Nat, a = (n : Int) := ⟨a.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hd' : (n : Int) + 1 ≤ 14 := hd
  have hw' : (4 : Int) ≤ n := hw
  have hn4 : 4 ≤ n := by omega
  have hn13 : n ≤ 13 := by omega
  obtain ⟨he, u, hu, ho⟩ := held_late (n + 1) (by omega) (by omega)
  refine ⟨n + 1, by change n + 1 ≤ 15; omega, ?_⟩
  change max (n : Int) 4 ≤ run1.cutTime (n + 1) ∧
    run1.cutTime (n + 1) < (if (4 : Int) < (n : Int) + 1 then (n : Int) + 1 else 4 + 1) ∧ _
  rw [cutTime_succ n (by omega), ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  refine ⟨le_of_eq (max_eq_left (by exact_mod_cast hn4)), Int.lt_succ _, he, u,
    le_trans hu (by exact_mod_cast hn4), hId ▸ ho⟩

end Consensus.EpbsGoldilocks.MultiNode.LongRun
