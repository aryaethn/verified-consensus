module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.GrowingPremises
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.AC.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Growing.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Writer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Ancestry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Arith
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The reset-form suppliers of the finite latest-result and fast-source inductions

The reset-form facts of the clean cluster's inductions, read with each node honest at its own
cut.

* `reset_syncACAt`: from the GST on, the reset service is AC synchrony on the projection, with each
  sender honest at its send or acceptance and each recipient at its call (the growing form of
  `Healing.ResetService.syncAC`);
* `carry_of_senders`: `Carry_y` for slot-`s` votes, each sent or admitted in `[t_s, t_s + 2Δ)` by
  a node honest then, with heads above the voter's `Σ.F` that are genesis or accepted while
  honest before `t_s + 2Δ`. The deliveries come from the reset service, a head accepted before
  the GST from the catch-up `Catch(2Δ)`; the voter's side is read on the prefix through its vote
  (`carryAt_of_delivered`);
* `result_carry_reset_at`, `honest_votes_carry_reset_at`: its instances for the counted votes of a
  result (its writer honest at its update) and for the label-`m` votes of nodes honest at them;
* `writer_merged_reset_at`: the writer-pool merge under that synchrony from `t_s`;
* `live_locks_of_stored_at`: the live locks at a first-successor vote from the stored-lock
  comparisons, the fault bound at the voter's cut and the earlier votes (the static argument on
  the prefix through the vote).

The node-layer and seed-layer facts are the proved `carryAt_of_delivered` and `writer_votes_at`.
The AC state projection uses the prefix through the cut;
acceptance relay and catch-up use the growing run's shared lifts. -/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a : Time}
variable {hold : Time}

/-- **CS at a slot committee on the AC projection**: from the reset's cut on, the committee
members honest at the later cut are awake and joined at the earlier cut. -/
theorem faultBoundK_late_at
    {b : Time} {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold) {s : Nat}
    (hgs : gbar g ≤ sp.ts s) (hsb : sp.ts s ≤ b)
    {t d : Time} (ht : cutZ sp.toParams g ≤ t) (htd : t ≤ d) (hdb : d ≤ b) :
    AC.FaultBoundK (Generic.dictOfTime sp cm) s tr.projAC (H d) t := by
  have rc := hp.run
  have htb := htd.trans hdb
  have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
  have hgt : gbar g ≤ t := by have := lt_cutZ sp g; linarith
  have ht0 : 0 ≤ t := (AC.gbar_nonneg g).trans hgt
  have hst : sp.slot (gbar g) + 3 ≤ sp.slot t := by
    have h := (AC.ts_le_iff_le_slot sp ht0 ((sp.slot (gbar g) + 3 : Nat) : Int)).mp
      ((cutZ_eq sp g) ▸ ht)
    exact_mod_cast h
  have hsub : (Generic.dictOfTime sp cm).committee s ∩ H d ⊆
      (Generic.dictOfTime sp cm).committee s ∩
        {y | y ∈ H d ∧ tr.projAC.awake y t ∧ AC.JoinedAt tr.projAC y t} := by
    rintro z ⟨hzK, hzd⟩
    have hz := rc.antitone htd hzd
    refine ⟨hzK, hzd, hp.awake z t hz hgt htb, ?_⟩
    have hj : tr.JoinedAt z t := fun k hk hkt => by
      change 0 < sp.slot t ∧ tr.time k ≤ sp.toParams.slotTime (sp.slot t - 1)
      have he : sp.toParams.slotTime (sp.slot t - 1) = sp.ts ((sp.slot t - 1 : Nat) : Int) :=
        sp.slotTime_eq _
      refine ⟨by omega, (hp.restart_le_before_at (rc.antitone hkt hz) hk
        (hkt.trans htb)).trans ?_⟩
      rw [he]
      exact (AC.ts_le_iff sp).mpr (by omega)
    have hjp := Compose.projAC_joinedAt_iff (tr := tr.upTo t) rc.time_nonneg z t
    have hjpre : (tr.upTo t).JoinedAt z t := fun k hk hkt =>
      hj k ((RunTrace.upTo_restartAt tr).mp hk).2 hkt
    intro k hk hkt
    obtain ⟨ℓ, hc, hr⟩ := hk
    refine hjp.mp hjpre k ?_ hkt
    rw [RunTrace.upTo_projAC]
    exact ⟨ℓ, (Trace.upTo_callAt _).mpr ⟨hkt, hc⟩, hr⟩
  have hf := hp.committee_cs2_at hgs hsb (ht0.trans htd) hdb
  have hsplit : ((Generic.dictOfTime sp cm).committee s ∩ H d).ncard +
      ((Generic.dictOfTime sp cm).committee s ∩ (H d)ᶜ).ncard = sp.committeeSize := by
    rw [← hp.committeeFacts.hsize s]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _)
  unfold AC.FaultBoundK
  exact lt_of_lt_of_le (by omega) (Set.ncard_le_ncard hsub)

end Consensus.Goldilocks.Healing.Growing.KernelProof

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload Vote gbar)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-! ### Node-local facts at a cut, on the prefix through its time -/

/-- An AC call at a time `≤ d` is a call of the AC projection of the prefix through `d`. -/
private theorem projAC_callAt_upTo {d : Time} {y : Fin sp.n} {k : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hk : tr.time k ≤ d) (hc : tr.projAC.CallAt y k ℓ) :
    (tr.upTo d).projAC.CallAt y k ℓ := by
  rw [RunTrace.upTo_projAC]
  exact (Trace.upTo_callAt _).mpr ⟨hk, hc⟩

/-- An AC call of the prefix's AC projection is one of the run's. -/
private theorem projAC_callAt_of_upTo {d : Time} {y : Fin sp.n} {k : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hc : (tr.upTo d).projAC.CallAt y k ℓ) :
    tr.time k ≤ d ∧ tr.projAC.CallAt y k ℓ := by
  rw [RunTrace.upTo_projAC] at hc
  exact (Trace.upTo_callAt _).mp hc

/-- The prefix's AC deadlines at a cut through `d` are the run's. -/
private theorem projAC_deadline_upTo
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {d : Time} {y : Fin sp.n} {k : Nat} (hk : tr.time k ≤ d) (τ : Time) :
    (tr.upTo d).projAC.deadline y k τ = tr.projAC.deadline y k τ := by
  rw [Compose.projAC_deadline, Compose.projAC_deadline, RunTrace.upTo_deadline hrun.time_mono hk]

/-- A cast of a node honest at its cut, read on the prefix through its time: its frame is held
while honest, its head is in the frame above `F` by the slot's `Δ`, and its slot is the
cut's. -/
theorem castAt_facts_at {ini}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcast : AC.CastAt tr.projAC y i ℓ e) :
    (FrameOK ℓ.frame ∧ ℓ.frame.tree ⊆ tr.HonestBlocksAt H) ∧
      ((∃ Hd ∈ ℓ.frame.tree, Hd.root = e.msg.head ∧ ℓ.frame.Anc ℓ.frame.F Hd) ∧
        tr.time i ≤ sp.ts e.msg.slot + sp.Δ) ∧
      e.msg.slot = sp.slot (tr.time i) :=
  ⟨Compose.Growing.frameIn_at hrun hnc hy hcast.1,
    Compose.Growing.cast_head_fcRoot_at hrun hnc hy hcast,
    (Compose.Growing.castAt_spec_at hrun hnc hy hcast).2.1⟩

/-! ### The reset service on the AC projection -/

/-- **The reset service gives AC synchrony** on every source window from the GST on, with each
sender honest at its send or acceptance and each recipient at its call. -/
theorem reset_syncACAt
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold) {lo hi : Time}
    (hg : g ≤ lo) :
    SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) lo hi tr.projAC := by
  have rc := hp.run
  refine ⟨?_, ?_⟩
  · intro x i m hx hsa hai _ y j ℓ hy hcj hdl
    have hsa' : tr.SendOrAdmitAt x i m := by
      obtain ⟨ℓ₀, hc₀, hm⟩ := hsa
      refine ⟨ℓ₀, Compose.projAC_callAt.1 hc₀, ?_⟩
      rwa [Compose.Growing.projAC_state_at rc hx] at hm
    have he : max (tr.time i) g = tr.time i := max_eq_left (hg.trans hai)
    rw [Compose.projAC_deadline] at hdl
    obtain ⟨k, hk, h1, h2, h3⟩ := hp.sync.message x i m hx hsa' y j hy
      ⟨_, Compose.projAC_callAt.1 hcj⟩ (by rw [he]; exact hdl)
    refine ⟨k, hk, h1, ?_, ?_⟩
    · rcases h2 with ⟨ℓ', hc', hm'⟩ | ⟨ℓ', hc', e, he', hem⟩
      · exact ⟨ℓ', Compose.projAC_callAt.2 hc', Or.inl hm'⟩
      · exact ⟨ℓ', Compose.projAC_callAt.2 hc', Or.inr ⟨e, he', hem⟩⟩
    · rw [Compose.projAC_deadline]
      change tr.time k < tr.deadline y k (tr.time i) sp.Δ
      simpa only [he] using h3
  · intro x i B hx hacc hai _ y j ℓ hy hcj hdl hanc
    apply Consensus.Goldilocks.Growing.LocalRun.acRelayAt rc.toLocalRun
      (σ := tr.time i) hx hacc hy hcj hanc
    intro k hki hx' hk hj hF
    have hgi : g ≤ tr.time k := hki ▸ hg.trans hai
    have he : max (tr.time k) g = tr.time i := (max_eq_left hgi).trans hki
    simpa only [he] using hp.sync.relay x k B hx' hk hgi y j hy hj
      (by rw [he, ← Compose.projAC_deadline]; exact hdl) hF

/-- **The pre-GST catch-up on the AC projection**: a block that a node accepted while honest
before `ḡ` is accepted before `ḡ + 2Δ` by a node honest at a later call whose `Σ.F` it extends. -/
private theorem reset_catch_at {ini}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) {w : Fin sp.n} {kw : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hw : w ∈ H (tr.time kw))
    (ha : tr.projAC.AcceptAt w kw B) (hkw : tr.time kw < gbar g) {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time i))
    (hcy : tr.projAC.CallAt y i ℓ) (hi : gbar g + 2 * sp.Δ ≤ tr.time i)
    (hanc : Anc (tr.HonestBlocksAt H) ℓ.frame.F B) :
    ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < gbar g + 2 * sp.Δ := by
  exact Consensus.Goldilocks.Growing.LocalRun.acCatchAt hrun.toLocalRun
    hcatch hw ha hkw hy hcy hi hanc

/-! ### Carries after the reset -/

/-- **`Carry_y` from senders honest at their sends, after the reset's cut**: for a node honest at
its slot-`(s+1)` vote, the slot-`s` votes each sent or admitted at a time in `[t_s, t_s + 2Δ)` by
a node honest then, with heads above the voter's `Σ.F` that are genesis or accepted while honest
before `t_s + 2Δ`. Each delivery comes from the reset service, a pre-GST acceptance from the
catch-up; the voter's side is read on the prefix through its vote. -/
theorem carry_of_senders {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {s : Nat} (hts : cutZ sp.toParams g ≤ sp.ts s)
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hcast : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) {CV : Set (Vote sp.n)}
    (hW : ∀ v ∈ CV, v.slot = s ∧
      (∃ w k, w ∈ H (tr.time k) ∧ tr.projAC.SendOrAdmit w k v ∧ sp.ts s ≤ tr.time k ∧
        tr.time k < sp.ts s + 2 * sp.Δ) ∧
      ∃ Hv : AC.Blk sp.n (List (FG.Att sp.n)), Hv.root = v.head ∧
        Anc (tr.HonestBlocksAt H) ℓ.frame.F Hv ∧
        (Hv.root = sp.genesisRoot ∨ ∃ w k, w ∈ H (tr.time k) ∧ tr.projAC.AcceptAt w k Hv ∧
          tr.time k < sp.ts s + 2 * sp.Δ)) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV := by
  have hrun := hp.run
  have hm := hrun.time_mono
  have hΔ : (0 : Time) < sp.Δ := sp.toParams.hΔ
  have hd := hrun.time_nonneg i
  have hr := (Compose.goldilocks_ac_projection_from (hrun.upTo hd) (hp.noColl.upTo _)).localRun
  have hsub := RunTrace.honestBlocks_upTo_subset (H := H) hm hd
  have hc' : AC.CastAt (tr.upTo (tr.time i)).projAC y i ℓ e :=
    ⟨projAC_callAt_upTo le_rfl hcast.1, hcast.2⟩
  have hsync := reset_syncACAt hp (lo := g) (hi := sp.ts s + 2 * sp.Δ) le_rfl
  have hgs : gbar g + 8 * sp.Δ < sp.ts s := (lt_cutZ sp g).trans_le hts
  have hgg := AC.le_gbar g
  have hti : sp.ts s + 4 * sp.Δ ≤ tr.time i := by
    have hsl := (castAt_facts_at hrun hp.noColl hy hcast).2.2
    have h := (AC.ts_le_iff_le_slot sp hd ((s + 1 : Nat) : Int)).2 (by rw [← hsl, hs])
    have hts1 : sp.ts ((s + 1 : Nat) : Int) = sp.ts s + 4 * sp.Δ := by
      simp only [ACParams.ts]; push_cast; ring
    linarith only [h, hts1]
  have hcarry := Compose.Growing.carryAt_of_delivered hr hrun.vstart hy hc'
      hs (CV := CV) fun v hv => by
    obtain ⟨hvs, ⟨w, k, hwk, hsend, hk1, hk2⟩, Hv, hHvr, hFHv, hacc⟩ := hW v hv
    refine ⟨hvs, ⟨tr.time k, hk1, hk2, fun hdl => ?_⟩, Hv, hHvr, ?_⟩
    · rw [projAC_deadline_upTo hrun le_rfl] at hdl
      obtain ⟨k', hk'i, hk'1, ⟨ℓp, hcp, hpm⟩, hk'2⟩ := hsync.1 w k v hwk hsend
        (show g ≤ tr.time k by linarith only [hk1, hgs, hgg, hΔ]) hk2.le y i ℓ hy hcast.1 hdl
      have hk'd : tr.time k' ≤ tr.time i := hm hk'i
      exact (AC.messageServedBefore_iff _ _ _ _).mpr (Or.inl ⟨k', hk'i, hk'1,
        ⟨ℓp, projAC_callAt_upTo hk'd hcp, hpm⟩, by rw [projAC_deadline_upTo hrun hk'd]; exact hk'2⟩)
    rcases hacc with hg | ⟨w', kw, hwkw, hkw, hkwt⟩
    · exact Or.inr (Or.inl hg)
    by_cases hgk : g ≤ tr.time kw
    · refine Or.inl ⟨tr.time kw, hkwt, fun hdl => ?_⟩
      rw [projAC_deadline_upTo hrun le_rfl] at hdl
      obtain ⟨ky, hky, ⟨ℓa, hca, hcall⟩, hkyt⟩ := hsync.2 w' kw Hv hwkw hkw hgk hkwt.le y i ℓ
        hy hcast.1 hdl hFHv
      have hkyd : tr.time ky ≤ tr.time i := hm hky
      exact ⟨ky, hky, ⟨ℓa, projAC_callAt_upTo hkyd hca, hcall⟩,
        by rw [projAC_deadline_upTo hrun hkyd]; exact hkyt⟩
    · obtain ⟨ky, hky, ⟨ℓa, hca, hcall⟩, hkyt⟩ := reset_catch_at hrun hp.catchUp hwkw hkw
        (lt_of_lt_of_le (not_le.mp hgk) hgg) hy hcast.1
        (by linarith only [hti, hgs, hΔ]) hFHv
      exact Or.inr (Or.inr ⟨ky, ⟨ℓa, projAC_callAt_upTo (hm hky) hca, hcall⟩,
        show tr.time ky < sp.ts s + 3 * sp.Δ by linarith only [hkyt, hgs, hΔ]⟩)
  refine ⟨hcarry.awake.1, hcarry.joined, fun v hv => ?_, hcarry.holds⟩
  obtain ⟨Hv, hHv, hHvr, hacc⟩ := hcarry.heads v hv
  refine ⟨Hv, hsub hHv, hHvr, fun X hX => ?_⟩
  rcases hacc X (RunTrace.anc_upTo_of_right hrun.toLocalRun hp.noColl hd hHv hX) with
    hg | ⟨k, ⟨ℓa, hca, hcall⟩, hkt⟩
  · exact Or.inl hg
  · exact Or.inr ⟨k, ⟨ℓa, (projAC_callAt_of_upTo hca).2, hcall⟩, hkt⟩

/-- **A result's counted votes reach the next voters after the reset's cut** (`Carry_y`): the
writer honest at its update, the voter at its slot-`(s+1)` vote, with the voter's `Σ.F` at or
below the result. -/
theorem result_carry_reset_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x : Fin sp.n} {r s : Nat}
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)} (hx : x ∈ H (tr.time r))
    (hres : AC.ResultAt tr.projAC x r s C CV) (hts : cutZ sp.toParams g ≤ sp.ts s)
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hcast : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hFC : Anc (tr.HonestBlocksAt H) ℓ.frame.F C) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV :=
  carry_of_senders hp hts hy hcast hs fun v hv => by
    obtain ⟨h₁, ⟨k, hk⟩, Hv, -, hHvr, hCHv, h₃⟩ :=
      Compose.Growing.writer_votes_at hp.run hp.noColl hx (Or.inl hres) v hv
    exact ⟨h₁, ⟨x, k, hk⟩, Hv, hHvr, hFC.trans hCHv, h₃.imp_right fun ⟨k, hk⟩ => ⟨x, k, hk⟩⟩

/-- **The label-`m` votes of nodes honest at them, all extending `B`, reach a label-`(m+1)` vote
above `B`** after the reset's cut (`Carry_y`): each vote is its own voter's, sent at its cast
within `Δ` of `t_m`, with its head in its frame, accepted by its voter while honest. -/
theorem honest_votes_carry_reset_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {i m : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hcast : AC.CastAt tr.projAC y i ℓ e) (hm : e.msg.slot = m + 1)
    (hts : cutZ sp.toParams g ≤ sp.ts m) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hall : ∀ z q e', z ∈ H (tr.time q) → AC.VoteAt tr.projAC z q e' → e'.msg.slot = m →
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B)
    (hFB : Anc (tr.HonestBlocksAt H) ℓ.frame.F B) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e m
      {v | ∃ z q e', z ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC z q e' ∧ e'.msg = v ∧
        v.slot = m} := by
  have hrun := hp.run
  have hΔ : (0 : Time) < sp.Δ := sp.toParams.hΔ
  refine carry_of_senders hp hts hy hcast hm ?_
  rintro v ⟨z, q, e', hz, ⟨ell', hc'⟩, rfl, hslot⟩
  obtain ⟨⟨-, hΦU⟩, ⟨⟨Hd, hHd, hHdr, -⟩, hqt⟩, hsl⟩ := castAt_facts_at hrun hp.noColl hz hc'
  obtain ⟨Hv, hHv, hHvr, hBHv⟩ := hall z q e' hz ⟨ell', hc'⟩ hslot
  obtain rfl : Hd = Hv :=
    (Compose.Growing.honest_blocks_coherent hrun hp.noColl).1 (hΦU hHd) hHv (hHdr.trans hHvr.symm)
  have hq0 := hrun.time_nonneg q
  have htq : sp.ts m ≤ tr.time q :=
    (AC.ts_le_iff_le_slot sp hq0 m).mpr (by rw [← hsl, hslot])
  have hqt' : tr.time q < sp.ts m + 2 * sp.Δ := by
    rw [hslot] at hqt
    linarith only [hqt, hΔ]
  refine ⟨hslot, ⟨z, q, hz, ⟨ell', hc'.1, Or.inl ⟨e', hc'.2, rfl⟩⟩, htq, hqt'⟩, Hd, hHdr,
    hFB.trans hBHv, ?_⟩
  have hrq := (Compose.goldilocks_ac_projection_from
    (hrun.upTo hq0) (hp.noColl.upTo _)).localRun
  rcases Compose.frame_anc_acceptedU hrq.toU hz q ell' (projAC_callAt_upTo le_rfl hc'.1) Hd hHd Hd
      .refl with hg | ⟨k, hk, ℓa, hca, hcall⟩
  · exact Or.inl hg
  · obtain ⟨hkd, hca⟩ := projAC_callAt_of_upTo hca
    exact Or.inr ⟨z, k, hrun.antitone hkd hz, ⟨ℓa, hca, hcall⟩,
      (hrun.time_mono hk).trans_lt hqt'⟩

/-- **The next-label voter's merged view of label `s` is in the writer's pool** or names an
equivocator of it, after the reset's cut: the writer-pool merge under the AC synchrony from
`t_s` that the reset service gives. -/
theorem writer_merged_reset_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x : Fin sp.n} {r s : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hx : x ∈ H (tr.time r)) (hres : AC.ResultAt tr.projAC x r s C CV)
    (hts : cutZ sp.toParams g ≤ sp.ts s) {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hcast : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) :
    ∀ v ∈ (AC.mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes, v.slot = s →
      v ∈ (tr.projAC.state x r).pool s ∨
        v.val ∈ AC.equivocators {w | w ∈ (tr.projAC.state x r).pool s} := by
  have hΔ : (0 : Time) < sp.Δ := sp.toParams.hΔ
  obtain ⟨ellX, hupd, -⟩ := hres
  have hg : g ≤ sp.ts s := by
    have := lt_cutZ sp g
    have := AC.le_gbar g
    linarith
  exact AC.Growing.writer_merged
    (Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl) hx hupd
    hy hcast hs (reset_syncACAt hp hg)

/-- **The live locks at a first-successor vote are compatible with `B`**, from the stored-lock
comparisons at the cut, the fault bound at the voter's cut and the earlier votes of nodes honest
at them: the static argument on the prefix through the vote (the growing form of
`AC.live_locks_of_stored_before`). -/
theorem live_locks_of_stored_at {ini}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) (K : AC.CommitteeDict sp.n) (hP : AC.CommitteePAt K tr.projAC H)
    {s : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))}
    (hf : 2 * (K.committee (s + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hy : y ∈ H (tr.time i)) (hcast : AC.CastAt tr.projAC y i ℓ e)
    (hes : e.msg.slot = s + 1) (hB : B ∈ ℓ.frame.tree)
    (hstored : ∀ l ∈ (tr.projAC.state y i).locks, sp.slot (tr.time i) ≤ l.slot + sp.k →
      l.slot ≤ s → ∀ Y ∈ tr.HonestBlocksAt H, Y.root = l.block →
        Compatible (tr.HonestBlocksAt H) Y B)
    (hE : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (s + 1) B) :
    ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) L B := by
  have hd := hrun.time_nonneg i
  have hm := hrun.time_mono
  have hR := Compose.goldilocks_ac_projection_from (hrun.upTo hd) (hnc.upTo _)
  have hr := hR.localRun
  have hsub := RunTrace.honestBlocks_upTo_subset (H := H) hm hd
  have hc' : AC.CastAt (tr.upTo (tr.time i)).projAC y i ℓ e :=
    ⟨projAC_callAt_upTo le_rfl hcast.1, hcast.2⟩
  have hBU := (AC.frameIn_of_callAt hr hy hc'.1).2 hB
  have hanc : ∀ {X C}, C ∈ (tr.upTo (tr.time i)).HonestBlocks (H (tr.time i)) →
      Anc (tr.HonestBlocksAt H) X C →
        Anc ((tr.upTo (tr.time i)).HonestBlocks (H (tr.time i))) X C :=
    fun hC h => RunTrace.anc_upTo_of_right hrun.toLocalRun hnc hd hC h
  have hstate : (tr.upTo (tr.time i)).projAC.state y i = tr.projAC.state y i := by
    rw [RunTrace.upTo_projAC]
    exact Trace.upTo_state tr.projAC y fun k hk => hm hk.le
  have h := AC.live_locks_of_stored_before hR K
    (by rw [RunTrace.upTo_projAC]; exact AC.CommitteePAt.upTo hm hrun.antitone hP _) hf hy hc' hes
    (fun l hl hl1 hl2 Y hY hYr => (hstored l (hstate ▸ hl) hl1 hl2 Y (hsub hY) hYr).imp
      (hanc hBU) (hanc hY))
    (fun x hx j hj e' hv hslot => by
      obtain ⟨ℓ', hc''⟩ := hv
      obtain ⟨hjd, hcj⟩ := projAC_callAt_of_upTo hc''.1
      obtain ⟨Hv, hHv, hHvr, hBHv⟩ :=
        hE x j hj (hrun.antitone hjd hx) e' ⟨ℓ', hcj, hc''.2⟩ hslot
      obtain ⟨⟨Hd, hHd, hHdr, -⟩, -⟩ := Compose.cast_head_fcRoot hr hrun.vstart hx hc''
      have hHdU := (AC.frameIn_of_callAt hr hx hc''.1).2 hHd
      obtain rfl : Hd = Hv :=
        (Compose.Growing.honest_blocks_coherent hrun hnc).1 (hsub hHdU) hHv (hHdr.trans hHvr.symm)
      exact ⟨Hd, hHdU, hHdr, hanc hHdU hBHv⟩)
  intro L hL
  exact (h L hL).imp (Anc.mono hsub) (Anc.mono hsub)

end Consensus.Goldilocks.Healing.Growing.KernelProof

end
