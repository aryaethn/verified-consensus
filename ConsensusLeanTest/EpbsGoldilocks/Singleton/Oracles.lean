module
public import ConsensusLeanTest.EpbsGoldilocks.Singleton.Cuts
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Avail

@[expose] public section

/-! # The silent singleton run: the oracles

Every tally of the run reads clean votes in a run frame (`tally_ok`). Genesis never meets a
counting clause: no vote targets or extends `(genesis, FULL)` and no PTC sample says YES on it
(`head_genesis`, `ptc_genesis`). The proposed block is in a tally's frame only from time `4`, when
its envelope has been released. So both oracles hold for any availability predicate that holds
for the proposed payload from time `4` (`headOracle_of`, `ptcOracle_of`). -/

namespace Consensus.EpbsGoldilocks.Singleton

open Goldilocks Kit Model

theorem v1_eq (v : V1) : v = 0 := Subsingleton.elim v 0

theorem tally_ok (v : V1) (i : Nat) (hi : i < 6) :
    ∀ q ∈ Reads.talliesAt R1 v i, TallyOK 0 (FOK (blk it1)) q := by
  intro q hq
  obtain rfl := v1_eq v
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
  change i < 6 at hi
  have hok := tally_ok v i hi q hq
  by_cases h0 : B.root = 0
  · obtain rfl := hok.frame.1 B hB h0
    dsimp only
    intro hc
    exfalso
    have ha : (Confirmation.actual q.frame q.heads ⟨G1.root, .full⟩).card = 0 := actual_genesis hok
    have hs : q.heads.score (· = ⟨G1.root, .full⟩) = 0 := score_genesis hok
    have hn : (run1.sel (.c1 q.slot)).card = 1 := card_c1 _
    rcases hc with hc | ⟨-, hc⟩ | ⟨-, -, hc⟩
    · rw [ha] at hc; omega
    · rw [ha, hn] at hc; omega
    · rw [hs] at hc; omega
  · obtain ⟨rfl, ht⟩ := hok.frame.2.2 B hB h0
    exact fun _ => havail _ ht

theorem ptcOracle_of : PtcOracle R1 avail := by
  intro v i hi q hq _ p hp B hB _ hc
  change i < 6 at hi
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
    i < 6 ∧ τ = i := by
  rcases h with h | ⟨o, h⟩
  · have hi : i < 6 := evs_length ▸ (List.getElem?_eq_some_iff.1 h).1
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

/-- The service clause, given the node's record of its block and sample at the tick of time `4`. -/
theorem serviceR3_of {avail : PayloadId → Time → Prop}
    (hav : ∀ b t, avail b t → releasedAvail R1 b t)
    (hblk : (blk it1, (4 : Time)) ∈ (Reads.atCut R1 0 5).node.ac.blocks)
    (hobs : ∃ u ≤ (4 : Time), (payloadId (blk it1), u) ∈
      Reads.samples (Reads.atCut R1 0 5).node.ac) :
    ∀ B s₀ t v w, avail (payloadId B) t → 0 ≤ w →
      let b := payloadId B
      let blocks := (Reads.atCut R1 v R1.2.events.length).node.ac.blocks
      (B, s₀) ∈ blocks → (∀ τ, (B, τ) ∈ blocks → s₀ ≤ τ) →
      let a := max t w
      let d := if s₀ < a + R1.1.ΔAC then a + R1.1.ΔAC else s₀ + R1.1.ΔAC
      d ≤ R1.2.horizon → R1.2.point.HonestAt v d → R1.2.point.AwakeOnClosed v w d →
        ∃ i ≤ R1.2.events.length, let z := R1.2.cutTime i
          max a s₀ ≤ z ∧ z < d ∧ (B, s₀) ∈ (Reads.atCut R1 v i).node.ac.blocks ∧
            ∃ receipt ≤ z, (b, receipt) ∈ Reads.samples (Reads.atCut R1 v i).node.ac := by
  dsimp only
  intro B s₀ t v w hb _ hB _ hd _ _
  obtain rfl := v1_eq v
  obtain ⟨P, hP, hroot, ht⟩ := released_envelope (hav _ _ hb)
  have hBr : B.root = (blk it1).root := by
    have := congrArg PayloadId.root hP; simp only [payloadId] at this; rw [this, hroot]
  obtain ⟨_, -, _, _, _, -, -, h6, -⟩ := run_facts
  have hB' : (B, s₀) ∈ (run1.stateBefore 6 0).st.node.ac.blocks := by
    have e : run1.events.length = 6 := evs_length
    change (B, s₀) ∈ (run1.stateBefore run1.events.length 0).st.node.ac.blocks at hB
    rw [e] at hB; exact hB
  obtain ⟨rfl, hs₀⟩ : B = blk it1 ∧ 4 ≤ s₀ := by
    rcases h6.blocks _ hB' with h' | ⟨-, h1, h2⟩
    · cases h'; exact absurd hBr.symm (blk_root_ne it1)
    · exact ⟨h1, h2⟩
  change (if s₀ < max t w + 1 then max t w + 1 else s₀ + 1) ≤ 5 at hd
  have hw : 4 ≤ max t w := le_trans ht (le_max_left _ _)
  have ha4 : max t w = 4 ∧ s₀ = 4 := by
    generalize max t w = a at hw hd ⊢
    have hs : (4 : Int) ≤ s₀ := hs₀
    have ha : (4 : Int) ≤ a := hw
    have k1 : ∀ x y : Int, 4 ≤ x → 4 ≤ y → y < x + 1 → x + 1 ≤ 5 → x = 4 ∧ y = 4 := by
      intros; omega
    have k2 : ∀ x y : Int, 4 ≤ x → ¬ y < x + 1 → y + 1 ≤ 5 → False := by intros; omega
    split_ifs at hd with hlt
    · exact k1 a s₀ ha hs hlt hd
    · exact (k2 a s₀ ha hlt hd).elim
  refine ⟨5, by simp [evs_length], ?_⟩
  have hz : R1.2.cutTime 5 = 4 := by
    simp [Run.cutTime, evs_get 4 (by decide), ev, Event.time]
  change max (max t w) s₀ ≤ R1.2.cutTime 5 ∧
    R1.2.cutTime 5 < (if s₀ < max t w + 1 then max t w + 1 else s₀ + 1) ∧ _
  rw [hz, ha4.1, ha4.2]
  refine ⟨le_of_eq (max_self _), by decide, hblk, ?_⟩
  obtain ⟨u, hu, hmem⟩ := hobs
  exact ⟨u, hu, hmem⟩

end Consensus.EpbsGoldilocks.Singleton
