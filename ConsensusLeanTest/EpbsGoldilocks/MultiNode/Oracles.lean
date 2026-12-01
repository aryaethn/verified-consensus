module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Valid
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Avail

@[expose] public section

/-! # The two-node run: the oracles and the service clause

Every tally of either node reads clean votes in a run frame (`tally_ok`); genesis never meets a
counting clause, and `B2` is in a tally's frame only from time `4`, when `k1` has released its
envelope (`avail2_B2`). So both oracles hold for `avail2`, the payloads of honestly released
envelopes (`headOracle2`, `ptcOracle2`). Every honestly released envelope binds `B2`'s root from
time `4` (`released_envelope`), and both nodes hold their envelopes from `4` with a sample of its
payload by `4`, so the service clause holds (`serviceR2`). Every held sample is of an available
payload, at the cut time and at its receipt time (`samples_available`, `sampleSound2`). -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks Kit Model

/-- The availability of the witness: payloads of honestly released envelopes. -/
noncomputable abbrev avail2 : PayloadId → Time → Prop := releasedAvail R2

theorem itemOK2 : ItemOK bid1 it2 := (chain0 restC).2.2.2.1

theorem honest2 (v : V2) (t : Time) : R2.2.point.HonestAt v t := by
  change v ∉ (∅ : Finset V2)
  exact Finset.notMem_empty v

theorem key_k1 : R2.2.key k1 = 1 := rfl

/-- `k1`'s envelope, released at the delivery of `oItem` (time `4`), makes `B2`'s payload
available from `4`. -/
theorem avail2_B2 : ∀ t, 4 ≤ t → avail2 (payloadId B2) t := by
  intro t ht
  have hm : Obj.msg oEnvD = .data (.ac (.envelope P2env)) := rfl
  refine ⟨1, B2, P2env, oEnvDE, 4, ht, honest2 1 4, key_k1, P2env_binds itemOK2 bid1_builder,
    ⟨11, Or.inr ⟨oItemE, e11 restC⟩, oEnvD_released⟩, hm, rfl, rfl⟩

theorem tally_ok (v : V2) (i : Nat) (hi : i < 16) :
    ∀ q ∈ Reads.talliesAt R2 v i, TallyOK 0 (FOK B2) q := by
  intro q hq
  obtain ⟨ph, T, R, h, -⟩ := inv_cut (i + 1) (by omega) v
  have hq' : q ∈ (Reads.atCut R2 v (i + 1)).node.ac.tallies :=
    List.mem_of_mem_take (List.mem_reverse.1 hq)
  exact h.clean.tallies q hq'

/-- No refined edge leaves `(genesis, FULL)` in a run frame. -/
theorem extends_genesis_full {Φ : Frame sp2.n} {t : Time} (hΦ : FOK B2 Φ t) {y : Node}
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

theorem actual_genesis {q : Tally sp2.n} (hq : TallyOK 0 (FOK B2) q) :
    (Confirmation.actual q.frame q.heads ⟨0, .full⟩).card = 0 := by
  rw [Finset.card_eq_zero]
  unfold Confirmation.actual
  rw [Finset.image_eq_empty]
  apply Finset.eq_empty_of_forall_notMem
  intro v hv
  simp only [Finset.mem_filter] at hv
  exact hq.heads v hv.1 (extends_genesis_full hq.frame hv.2.1)

theorem score_genesis {q : Tally sp2.n} (hq : TallyOK 0 (FOK B2) q) :
    q.heads.score (· = ⟨0, .full⟩) = 0 := by
  rw [Declaration.score, Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  simp only [Finset.mem_filter] at hi
  obtain ⟨-, h⟩ := hi
  split_ifs at h
  obtain ⟨v, ⟨hv, -⟩, -, ht⟩ := h
  exact hq.heads v hv ht

theorem ptc_score_genesis {q : Tally sp2.n} (hq : TallyOK 0 (FOK B2) q)
    {p : PtcDeclaration sp2.n} (hp : q.ptc = some p) (d : Nat) :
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

theorem headOracle2 : HeadOracle R2 avail2 := by
  intro v i hi q hq _ B hB
  change i < (evC0 ++ restC).length at hi
  rw [evC_length] at hi
  have hok := tally_ok v i hi q hq
  by_cases h0 : B.root = 0
  · obtain rfl := hok.frame.1 B hB h0
    dsimp only
    intro hc
    exfalso
    have ha : (Confirmation.actual q.frame q.heads ⟨Gen.root, .full⟩).card = 0 := actual_genesis hok
    have hs : q.heads.score (· = ⟨Gen.root, .full⟩) = 0 := score_genesis hok
    rcases hc with hc | ⟨-, -, hc⟩
    · rw [ha] at hc; omega
    · rw [hs] at hc; omega
  · obtain ⟨rfl, ht⟩ := hok.frame.2.2 B hB h0
    exact fun _ => avail2_B2 _ ht

theorem ptcOracle2 : PtcOracle R2 avail2 := by
  intro v i hi q hq _ p hp B hB _ hc
  change i < (evC0 ++ restC).length at hi
  rw [evC_length] at hi
  have hok := tally_ok v i hi q hq
  by_cases h0 : B.root = 0
  · obtain rfl := hok.frame.1 B hB h0
    exfalso
    have hs : p.score (· = ⟨Gen.root, Gen.acPayload.bid.digest, true⟩) = 0 :=
      ptc_score_genesis hok hp _
    rw [hs] at hc
    omega
  · obtain ⟨rfl, ht⟩ := hok.frame.2.2 B hB h0
    exact avail2_B2 _ ht

/-! ## Times -/

theorem event_time_ge4 {i : Nat} {e : Event V2 P2.Object} (he : run2.events[i]? = some e)
    (hi : 9 ≤ i) : 4 ≤ e.time := by
  have hl := events_lt he
  rcases (by omega : i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e9 restC] at he; cases he; decide
  · rw [e10 restC] at he; cases he; decide
  · rw [e11 restC] at he; cases he; decide
  · rw [e12] at he; cases he; decide
  · rw [e13] at he; cases he; decide
  · rw [e14] at he; cases he; decide
  · rw [e15] at he; cases he; decide

theorem cutTime_succ {k : Nat} {e : Event V2 P2.Object} (he : run2.events[k]? = some e) :
    run2.cutTime (k + 1) = e.time := by
  simp [Run.cutTime, he]

theorem cutTime_ge4 {i : Nat} (h : 10 ≤ i) (hi : i ≤ 16) : 4 ≤ run2.cutTime i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hk : k < run2.events.length := by
    change k < (evC0 ++ restC).length; rw [evC_length]; omega
  obtain ⟨e, he⟩ : ∃ e, run2.events[k]? = some e := ⟨_, List.getElem?_eq_getElem hk⟩
  rw [cutTime_succ he]
  exact event_time_ge4 he (by omega)

/-- Every sample a node holds at a cut is of a payload available at that cut's time. -/
theorem samples_available (v : V2) (i : Nat) (hi : i ≤ 16) :
    ∀ e ∈ Reads.samples (Reads.atCut R2 v i).node.ac, avail2 e.1 (R2.2.cutTime i) := by
  obtain ⟨ph, T, R, h, hph⟩ := inv_cut i hi v
  intro e he
  obtain ⟨h1, h2, -⟩ := h.obs e he
  rw [h2]
  exact avail2_B2 _ (cutTime_ge4 (hph h1) hi)

/-- Every sample a node holds at a cut is of a payload available at its receipt time. -/
theorem samples_sound (v : V2) (i : Nat) (hi : i ≤ 16) :
    ∀ b τ, (b, τ) ∈ Reads.samples (Reads.atCut R2 v i).node.ac → avail2 b τ := by
  obtain ⟨ph, T, R, h, -⟩ := inv_cut i hi v
  intro b τ he
  obtain ⟨-, h2, h3⟩ := h.obs _ he
  change b = payloadId B2 at h2
  rw [h2]
  exact avail2_B2 _ h3

/-! ## The service clause -/

/-- Every honestly released envelope binds `B2`'s root, from time `4`. -/
theorem released_envelope {b : PayloadId} {t : Time} (h : avail2 b t) :
    ∃ P : Envelope pub2.n, b = ⟨P.slot, P.root, P.payload⟩ ∧ P.root = B2.root ∧ 4 ≤ t := by
  obtain ⟨v, B, P, o, τ, hτ, -, -, hb, ⟨i, hs, ho⟩, hm, -, rfl⟩ := h
  obtain ⟨e, he, -, het⟩ := hs.exists_event
  have hi := events_lt he
  have hg := (released_good i hi o ho).self
  rw [hm] at hg
  obtain ⟨hph, hr⟩ := hg.2.1 P rfl
  have h9 : 9 ≤ i := of_decide_eq_true hph
  exact ⟨P, payloadId_of_binds hb, hr.2.2.1, (het ▸ event_time_ge4 he h9).trans hτ⟩

theorem atCut_final (v : V2) :
    Reads.atCut R2 v R2.2.events.length = (run2.stateBefore 16 v).st := by
  change (run2.stateBefore (evC0 ++ restC).length v).st = _
  rw [evC_length]

theorem cutTime14 : run2.cutTime 14 = 4 := by rw [cutTime_succ e13]; rfl

/-- The service clause, triggered by a held envelope: both nodes hold their envelopes from time
`4`, recorded by the cut after time `4`, with a sample of the bound payload by `4`. -/
theorem serviceR3_env :
    ∀ B (P : Envelope (Fintype.card V2)) e₀ t v w, P.Binds B id → avail2 (payloadId B) t →
      0 ≤ w →
      let b := payloadId B
      let envelopes := (Reads.atCut R2 v R2.2.events.length).node.ac.envelopes
      (P, e₀) ∈ envelopes → (∀ τ, (P, τ) ∈ envelopes → e₀ ≤ τ) →
      let a := max t w
      let d := if e₀ < a + R2.1.ΔAC then a + R2.1.ΔAC else e₀ + R2.1.ΔAC
      d ≤ R2.2.horizon → R2.2.point.HonestAt v d → R2.2.point.AwakeOnClosed v w d →
        ∃ i ≤ R2.2.events.length, let z := R2.2.cutTime i
          max a e₀ ≤ z ∧ z < d ∧ (P, e₀) ∈ (Reads.atCut R2 v i).node.ac.envelopes ∧
            ∃ receipt ≤ z, (b, receipt) ∈ Reads.samples (Reads.atCut R2 v i).node.ac := by
  dsimp only
  intro B P e₀ t v w hPB hb _ hP _ hd _ _
  obtain ⟨-, -, -, ht⟩ := released_envelope hb
  obtain ⟨u0, hu0, -, d14, -, d16, -⟩ := final0
  obtain ⟨u1, hu1, -, -, f14, -, f16, -⟩ := final1
  rw [atCut_final] at hP
  have henv : ∀ (k : Fin pub2.n) (ph : Bool) (T : Time) (R : Req) (L : Loc),
      Inv bid1 it2 k ph T R L → (P, e₀) ∈ L.node.ac.envelopes →
      payloadId B = payloadId B2 ∧ 4 ≤ e₀ := by
    intro k ph T R L h hm
    obtain ⟨-, hbind, h4⟩ := h.env _ hm
    exact ⟨(payloadId_of_binds hPB).trans (payloadId_of_binds hbind).symm, h4⟩
  obtain ⟨hpid, he₀⟩ : payloadId B = payloadId B2 ∧ 4 ≤ e₀ := by
    rcases fin2_cases v with rfl | rfl
    · exact henv _ _ _ _ _ d16 hP
    · exact henv _ _ _ _ _ f16 hP
  change (if e₀ < max t w + 1 then max t w + 1 else e₀ + 1) ≤ 5 at hd
  have hw : 4 ≤ max t w := le_trans ht (le_max_left _ _)
  have ha4 : max t w = 4 ∧ e₀ = 4 := by
    generalize max t w = a at hw hd ⊢
    have hs : (4 : Int) ≤ e₀ := he₀
    have ha : (4 : Int) ≤ a := hw
    have k1' : ∀ x y : Int, 4 ≤ x → 4 ≤ y → y < x + 1 → x + 1 ≤ 5 → x = 4 ∧ y = 4 := by
      intros; omega
    have k2 : ∀ x y : Int, 4 ≤ x → ¬ y < x + 1 → y + 1 ≤ 5 → False := by intros; omega
    split_ifs at hd with hlt
    · exact k1' a e₀ ha hs hlt hd
    · exact (k2 a e₀ ha hlt hd).elim
  change ∃ i ≤ (evC0 ++ restC).length, max (max t w) e₀ ≤ run2.cutTime i ∧
    run2.cutTime i < (if e₀ < max t w + 1 then max t w + 1 else e₀ + 1) ∧ _
  rw [evC_length, ha4.1, ha4.2]
  rw [ha4.2] at hP
  rw [hpid]
  rcases fin2_cases v with rfl | rfl
  · refine ⟨14, by decide, by rw [cutTime14]; decide, by rw [cutTime14]; decide,
      d16.envSnap _ hP (by change (4 : Int) < ((5 : Nat) : Int); decide), u0,
      by rw [cutTime14]; exact hu0,
      d14.reqO _ List.mem_cons_self⟩
  · have hs := f16.envSnap _ hP (by change (4 : Int) < ((5 : Nat) : Int); decide)
    change (P, (4 : Time)) ∈ (run2.stateBefore 15 1).st.node.ac.envelopes at hs
    rw [step_other restC e14 (by decide)] at hs
    exact ⟨14, by decide, by rw [cutTime14]; decide, by rw [cutTime14]; decide, hs, u1,
      by rw [cutTime14]; exact hu1, f14.reqO _ List.mem_cons_self⟩

theorem serviceR2 : ServiceR R2 avail2 :=
  ⟨releasedAvail_release R2, releasedAvail_mono R2, serviceR3_env⟩

theorem sampleSound2 : SampleSound R2 avail2 := by
  intro v i hi _
  change i ≤ (evC0 ++ restC).length at hi
  rw [evC_length] at hi
  exact samples_sound v i hi

theorem run2_admissible : (epbsSystem ep2 V2).Valid R2 ∧ ¬ (epbsSystem ep2 V2).Excuse R2 ∧
    Admissible ep2 R2 avail2 :=
  ⟨run2_valid, run2_noExcuse, ptcOracle2, headOracle2, serviceR2, sampleSound2⟩

end Consensus.EpbsGoldilocks.MultiNode
