module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.LongRun.Oracles

@[expose] public section

/-! # ePBS Goldilocks M2 (lane W2): G4(b) reads

The long run `LongRun.R1` (two validators, `Δ = 1`, horizon `14`): validator `0` is awake
throughout, holds every C1 and PTC seat and self-builds `B1` at slot `1` (time `t = 4`);
validator `1` is honest, never awake, and proposes the later slots, so nothing else is built.

* `longRun_admissible`: validity, no excuse and the four-clause `Admissible` for `avail1`, the
  payloads of honestly released envelopes (`B1`'s from time `4`, nothing before:
  `avail1_before`).
* `longRun_reads`: the read premises of G4(b) (`ProposalReads`) for `B1`: it is `Proposed` at
  event `4` by a ready proposer, its builder releases on time (`PromptRelease`), and validator `0`
  is a `ReadyRead` reader at `t + 2Δ = 6`, `t + 6Δ = 10` and `t + 10Δ = 14`, awake and AC-joined
  throughout both batch windows `[t, t + 2Δ]` and `[t + 4Δ, t + 6Δ]` (the guard of `6d6dafae7`).
* `longRun_sleepy`: the run is `Sleepy`, so the antecedent of the `t + 6Δ` beacon read holds
  through its `Sleepy` disjunct.

`HealthyBatch` does not hold in this run: validator `1` is honest and asleep, against the full
participation of `Healthy`. The vacuity note lists what a Healthy multi-slot witness needs.

* `healthyBatch_honest_vote`: a `HealthyBatch` slot is never silent. Its fault bound leaves an
  assigned key honest through the horizon, and `PromptHeads` makes that key release, by `t + Δ`,
  a HEAD vote extending the batch candidate that every ready reader holds before `t + 2Δ`. So the
  vote-free `s+1` batch of the F10 question is outside the premises of the FULL reads of G4(b)
  (`OptimisticFullRead` and the `t + 10Δ` read both assume `HealthyBatch (s+1) _ ⟨b, FULL⟩`). -/

namespace Consensus.EpbsGoldilocks.MultiNode.Reads

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **A healthy batch has an honest HEAD vote on its candidate.** -/
theorem healthyBatch_honest_vote (r : (epbsSystem ep V).Run) (s den : Nat) (x : Node)
    (full : Option (Beacon (Fintype.card V))) (hden : 1 ≤ den)
    (hH : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ r.2.horizon)
    (h : HealthyBatch ep r s den x full) :
    ∃ k ∈ r.2.sel (.c1 s),
      r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC) ∧
      ∃ i u o, ∃ a : HeadVote (Fintype.card V), 4 * r.1.ΔAC * s ≤ u ∧
        u ≤ 4 * r.1.ΔAC * s + r.1.ΔAC ∧
        r.2.SendsAt (r.2.key k) i u ∧ o ∈ r.2.releasesAt i ∧ o.msg = .data (.ac (.head a)) ∧
        Wire.authentic o (.head a) ∧ a.signer = k ∧ a.slot = s ∧
        ∃ q ∈ Reads.talliesAt r (r.2.key k) i, q.kind = .voter ∧ q.emittedHead = some a ∧
          q.time = u ∧ Extends q.frame x a.target := by
  obtain ⟨-, hf, hp⟩ := h
  have hex : ∃ k ∈ r.2.sel (.c1 s), r.2.key k ∉ r.2.point.faultyAt r.2.horizon := by
    by_contra hno
    push Not at hno
    have hsub : (r.2.sel (.c1 s)).map r.2.key.toEmbedding ⊆ r.2.point.faultyAt r.2.horizon := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hv
      exact hno k hk
    unfold HeadFaultBound at hf
    dsimp only at hf
    rw [Finset.inter_eq_left.2 hsub] at hf
    have := Nat.le_mul_of_pos_left ((r.2.sel (.c1 s)).map r.2.key.toEmbedding).card hden
    omega
  obtain ⟨k, hk, hhon⟩ := hex
  have hon : r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :=
    fun hm => hhon (r.2.point.faultyAt_mono hH hm)
  obtain ⟨i, u, o, a, h1, h2, h3, h4, h5, h6, h7, h8, q, hq, hq1, hq2, hq3, hq4, -⟩ := hp k hk hon
  exact ⟨k, hk, hon, i, u, o, a, h1, h2, h3, h4, h5, h6, h7, h8, q, hq, hq1, hq2, hq3, hq4⟩

/-! ## The long run -/

section LongRun

open LongRun Goldilocks Kit Model

/-- The availability of the witness: payloads of honestly released envelopes. -/
noncomputable abbrev avail1 : PayloadId → Time → Prop := releasedAvail R1

theorem itemOK_it1 : ItemOK it1 := by
  obtain ⟨_, -, _, _, _, -, h4, -⟩ := run_facts
  exact h4.item rfl

theorem B1_slot : B1.slot = 1 := itemOK_it1.slot

theorem honest1 (v : V1) (t : Time) : R1.2.point.HonestAt v t := by
  change v ∉ (∅ : Finset V1)
  exact Finset.notMem_empty v

theorem awake0 (t : Time) : R1.1.awake 0 t = true := rfl

theorem avail1_B1 : ∀ t, 4 ≤ t → avail1 (payloadId B1) t := by
  obtain ⟨_, -, P, _, cs', hP, h4, -, -, hr, -⟩ := run_facts
  have hit := h4.item rfl
  intro t ht
  refine ⟨0, B1, P, oEnv P cs', 4, ht, honest1 0 4, by rw [hP.2.2.2]; rfl, ?_, ⟨4, ?_, hr⟩,
    rfl, ?_, rfl⟩
  · refine ⟨hP.2.2.2.trans (by change k0 = it1.header.bid.builder; rw [hit.bid]),
      hP.1.trans hit.slot.symm, hP.2.1, ?_⟩
    change P.payload = it1.header.bid.digest
    rw [hit.bid, hP.2.2.1]; rfl
  · left; rw [evs_get 4 (by decide)]; rfl
  · change (oEnv P cs').auth = _
    rw [hP.2.2.2]; rfl

/-- The availability is not `True`: nothing is available before time `4`. -/
theorem avail1_before (b : PayloadId) (t : Time) (ht : t < 4) : ¬ avail1 b t := by
  intro h
  obtain ⟨-, -, -, h4⟩ := released_envelope h
  exact absurd ht (not_lt.2 h4)

theorem run1_sampleSound : SampleSound R1 avail1 := by
  intro v i hi _ b τ hs
  rcases v1_cases v with rfl | rfl
  · obtain ⟨_, _, _, h⟩ := inv_cut i (evs_length ▸ hi)
    obtain ⟨hb, ht⟩ := h.obs (b, τ) hs
    change b = payloadId B1 at hb
    rw [hb]; exact avail1_B1 τ ht
  · change (b, τ) ∈ (run1.stateBefore i 1).st.node.ac.observations at hs
    rw [sb_one] at hs; cases hs

theorem run1_serviceR : ServiceR R1 avail1 :=
  ⟨releasedAvail_release R1, releasedAvail_mono R1, serviceR3_of (fun _ _ h => h)⟩

/-- **The long run is admissible.** -/
theorem longRun_admissible : (epbsSystem ep1 V1).Valid R1 ∧ ¬ (epbsSystem ep1 V1).Excuse R1 ∧
    Admissible ep1 R1 avail1 :=
  ⟨run1_valid, run1_noExcuse, ptcOracle_of avail1_B1, headOracle_of avail1_B1,
    run1_serviceR, run1_sampleSound⟩

theorem readyRead0 (t : Time) (h0 : 0 ≤ t) (h14 : t ≤ 14) : ReadyRead ep1 R1 0 t :=
  ⟨h0, h14, honest1 0 t, fun _ _ _ => rfl⟩

/-- Validator `0` never restarts, so it is AC-joined at every cut. -/
theorem joined0 (d : Time) :
    let L := localAt ep1 R1 0 d
    AC.joined (Family.params L) L.node.ac d := by
  dsimp only
  unfold localAt Reads.atCut
  have hle : ((epbsSystem ep1 V1).trace R1).endCut d ≤ 15 := Nat.findGreatest_le _
  obtain ⟨_, _, _, h⟩ := inv_cut _ hle
  unfold AC.joined
  rw [h.rt]
  exact bot_le

/-- **G4(b) reads.** The slot-`1` proposal `B1` is `Proposed` at event `4` by a ready proposer and
released on time, and validator `0` is a ready reader at `t + 2Δ`, `t + 6Δ` and `t + 10Δ`, awake
and joined throughout both batch windows. -/
theorem longRun_reads :
    let Δ := R1.1.ΔAC
    let t : Time := 4 * Δ * B1.slot
    Proposed ep1 R1 4 B1 ∧ ReadyRead ep1 R1 (R1.2.key B1.proposer) t ∧ PromptRelease ep1 R1 B1 ∧
      ReadyRead ep1 R1 0 (t + 2*Δ) ∧
      (∀ d, t ≤ d → d ≤ t + 2*Δ → R1.1.awake 0 d = true ∧
        let L := localAt ep1 R1 0 d
        AC.joined (Family.params L) L.node.ac d) ∧
      ReadyRead ep1 R1 0 (t + 6*Δ) ∧
      (∀ d, t + 4*Δ ≤ d → d ≤ t + 6*Δ → R1.1.awake 0 d = true ∧
        let L := localAt ep1 R1 0 d
        AC.joined (Family.params L) L.node.ac d) ∧
      ReadyRead ep1 R1 0 (t + 10*Δ) := by
  obtain ⟨_, -, P, cs, cs', hP, h4, -, hr, henv, -⟩ := run_facts
  have hit := h4.item rfl
  have ht : (4 * R1.1.ΔAC * B1.slot : Time) = 4 := by rw [B1_slot]; rfl
  have hΔ : R1.1.ΔAC = 1 := rfl
  dsimp only
  rw [ht, hΔ]
  refine ⟨⟨?_, _, hr, it1, rfl, ?_, ?_⟩, readyRead0 4 (by decide) (by decide), ?_,
    readyRead0 _ (by decide) (by decide), fun d _ _ => ⟨rfl, joined0 d⟩,
    readyRead0 _ (by decide) (by decide), fun d _ _ => ⟨rfl, joined0 d⟩,
    readyRead0 _ (by decide) (by decide)⟩
  · rw [ht, evs_get 4 (by decide)]; rfl
  · rw [B1_slot]; rfl
  · rfl
  · unfold PromptRelease
    rw [ht]
    refine ⟨P, oEnv P cs', 4, le_rfl, by decide, honest1 _ 4, ⟨4, ?_, henv⟩, rfl, ?_,
      ?_, hP.1.trans B1_slot.symm, hP.2.1, ?_⟩
    · left; rw [evs_get 4 (by decide)]; change some (ev 4) = some (.tick (R1.2.key _) 4)
      rw [show R1.2.key B1.acPayload.bid.builder = 0 from by
        change it1.header.bid.builder = k0; rw [hit.bid]]; rfl
    · change (oEnv P cs').auth = _
      rw [hP.2.2.2]; rfl
    · rw [hP.2.2.2]; change k0 = it1.header.bid.builder; rw [hit.bid]
    · change P.payload = it1.header.bid.digest
      rw [hit.bid, hP.2.2.1]; rfl

theorem awake_eq_zero {v : V1} {t : Time} (h : R1.1.awake v t = true) : v = 0 := by
  simpa [env1] using h

/-- Validator `0` is the only validator ready at a time of `[0, 14]`, in any retained view. -/
theorem readyAt_eq (p : EnvPoint V1) (hp : p.env = env1) (hf : ∀ u, p.faultyAt u = ∅)
    {c : Time} (hc : 0 ≤ c) (t : Time) (h0 : 0 ≤ t) : p.readyAt c t = {0} := by
  classical
  ext v
  simp only [EnvPoint.readyAt, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨-, ha⟩
    have := ha t (max_le h0 (le_trans (Int.sub_le_self _ (by decide : (0 : Int) ≤ 1))
      (Int.sub_le_self _ hc))) le_rfl
    rw [hp] at this
    exact awake_eq_zero this
  · rintro rfl
    refine ⟨by simp [EnvPoint.HonestAt, hf], fun u _ _ => by rw [hp]; rfl⟩

/-- **The long run is `Sleepy`**: synchronous (only validator `0` ever sends or is awake), and
validator `0` alone is ready, against no fault. -/
theorem longRun_sleepy :
    (epbsSystem ep1 V1).Sleepy (epbsProgress ep1 V1).toExternal (epbsContract ep1) R1 := by
  have hnowake : ∀ u, ¬ Wakes R1.1 0 u := fun u hw => by
    have := hw.2; simp [env1] at this
  have hsent : ∀ v o t, run1.releases v o t → v = 0 := by
    rintro v o t ⟨i, hs, -⟩
    rcases hs with h | ⟨o', h⟩
    · have hi : i < 15 := evs_length ▸ (List.getElem?_eq_some_iff.1 h).1
      rw [evs_get i hi] at h
      simp only [ev, Option.some.injEq, Event.tick.injEq] at h
      exact h.1.symm
    · exact absurd h no_deliver
  have held : ∀ (w : V1) (m : (epbsSystem ep1 V1).Obs) (v : V1) (t d : Time),
      (∃ o, m = ⟨R1.1, o⟩ ∧ run1.releases v o t) → t ≤ d → R1.1.awake w d = true →
      CommLog.Held R1.2.point ((epbsSystem ep1 V1).log R1) w m d := by
    rintro w m v t d ⟨o, rfl, hr⟩ htd hw
    obtain rfl := awake_eq_zero hw
    obtain rfl := hsent v o t hr
    exact ⟨t, htd, Or.inl ⟨o, rfl, hr⟩, fun u _ _ => hnowake u⟩
  have hpos : ∀ a : Time, a ≤ max a 0 + 1 - 1 := fun a => by
    rw [Int.add_sub_cancel]; exact le_max_left _ _
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v m t hs _ _ w a hta _ _ _ haw
    exact held w m v t _ hs (le_trans hta (hpos a)) (haw _ (hpos a) le_rfl)
  · intro v m t hs _ _ w a hta _ _ _ haw
    exact held w m v t _ hs (le_trans hta (hpos a)) (haw _ (hpos a) le_rfl)
  · intro u x τ _ _ _ hx; exact absurd hx List.not_mem_nil
  · intro t h0 _
    unfold EnvPoint.ReadyAbove
    rw [readyAt_eq _ rfl (fun _ => rfl) (by decide) _ h0]
    change (1 / 2 : ℚ) * (((({0} : Finset V1).card : ℕ) : ℚ) + (((∅ : Finset V1).card : ℕ) : ℚ)) <
      ((({0} : Finset V1).card : ℕ) : ℚ)
    norm_num
  · intro t h0 _ hK
    simp only [le_refl, ↓reduceIte]
    rw [readyAt_eq _ rfl (fun _ => rfl) (by decide) _ h0]
    have hK0 : (0 : V1) ∈ (Model.sysExternal epbsSchema (epbsFamily ep1) V1).selected env1
        (run1.key, run1.sel) t := by
      unfold Model.sysExternal
      dsimp only
      split
      · exact Finset.mem_univ _
      · rename_i role hrole
        change (if t % (4 * 1) = 1 then some (Role.c1 _) else none) = some role at hrole
        split at hrole
        · cases hrole; exact Finset.mem_map.2 ⟨⟨0, by decide⟩, Finset.mem_singleton_self _, rfl⟩
        · cases hrole
    have hK1 : (0 : V1) ∈ (epbsProgress ep1 V1).toExternal.selected
        ((epbsSystem ep1 V1).pt R1).env ((epbsProgress ep1 V1).toExternal.ext R1) t := hK0
    generalize (epbsProgress ep1 V1).toExternal.selected ((epbsSystem ep1 V1).pt R1).env
      ((epbsProgress ep1 V1).toExternal.ext R1) t = K at hK1 ⊢
    rw [Finset.inter_eq_left.2 (Finset.singleton_subset_iff.2 hK1)]
    change (1 / 2 : ℚ) * (((({0} : Finset V1).card + ((∅ : Finset V1) ∩ K).card : ℕ)) : ℚ) <
      ((({0} : Finset V1).card : ℕ) : ℚ)
    simp only [Finset.empty_inter, Finset.card_empty, Finset.card_singleton]
    norm_num

end LongRun

/-! ## Honest HEAD targets are never PENDING below their slot -/

section StatusVotes

variable (sp : Goldilocks.AC.ACParams)

theorem present_pending {x : Node} {k : Bool} (h : (AC.present x k).status = .pending) :
    x.status = .pending ∧ k = true := by
  unfold AC.present at h
  dsimp only at h
  by_cases hx : x.status = .pending
  · refine ⟨hx, ?_⟩
    cases k
    · simp [hx] at h
    · rfl
  · rw [ite_eq_right (fun hc => hx hc.1)] at h
    exact absurd h hx

/-- **Honest status votes.** Every HEAD ballot an honest `tryHead` emits names a non-PENDING
status unless its target beacon is of the vote's own slot: the honest half of CMP's
`StatusVotes` hypothesis. -/
theorem tryHead_status (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    ∀ e ∈ (AC.tryHead sp A Φ t self).2, ∀ v, e.msg = .head v →
      (AC.beacon sp Φ v.target).slot ≠ v.slot → v.target.status ≠ .pending := by
  classical
  intro e he v hv hs hp
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  generalize AC.walk sp A Φ t false = w at he
  obtain ⟨U, H, d⟩ := w
  dsimp only at he
  split at he
  · cases he
  split at he
  · cases he
  rw [List.mem_singleton] at he
  subst he
  simp only [Message.head.injEq] at hv
  subst hv
  obtain ⟨-, hk⟩ := present_pending hp
  exact hs (beq_iff_eq.1 hk)

end StatusVotes

end Consensus.EpbsGoldilocks.MultiNode.Reads

end
