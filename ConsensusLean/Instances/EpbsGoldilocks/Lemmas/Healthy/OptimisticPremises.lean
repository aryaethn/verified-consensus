module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticBase
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Run-level premises of the optimistic window

At a read `u` in the first two delays of slot `s`:

* `window_join`: a reader awake and joined at `u` restarted no later than the start of slot
  `s - 1`, and has no restart event between the last cut before slot `s` and the read.
* `poolAbove_atCut` / `window_poolAbove`: under `PromptHeads`, the slot-`s` ballots of the reader's
  pool are assigned to the committee, and those of a seat honest at `ts s + 2Δ` target a node at or
  above the candidate in the honest tree. A pooled ballot of such a seat was emitted by its signer,
  which emits one HEAD per slot, so it is the prompt vote, whose signing frame extends the
  candidate. -/

public section

namespace Consensus.EpbsGoldilocks

section Run

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- Events from the cut that ends time `τ` on are later than `τ`. -/
private theorem evtTime_gt_of_endCut_le' {τ : Time} {j : Nat}
    (hj : j < r.2.events.length) (h : ((epbsSystem ep V).trace r).endCut τ ≤ j) :
    τ < evtTime r j := by
  by_contra hn
  exact absurd (event_lt_endCut hj (not_lt.mp hn)) (not_lt.mpr h)

/-- **Join and no restart across the window.** -/
theorem window_join (hv : (epbsSystem ep V).Valid r) {v : V} {s : Nat} {u : Time}
    (hAJ : Batch.AwakeJoined ep r v (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))
    (hu₀ : (Family.params (localAt ep r v u)).ts s ≤ u)
    (hu₁ : u < (Family.params (localAt ep r v u)).ts s + 2 * (Family.params (localAt ep r v u)).Δ) :
    (localAt ep r v u).node.ac.restartTime ≤
        (((Family.params (localAt ep r v u)).ts ((s : Int) - 1) : Time) : WithBot Time) ∧
      ∀ j, ((epbsSystem ep V).trace r).endCut ((Family.params (localAt ep r v u)).ts s - 1) ≤ j →
        j < ((epbsSystem ep V).trace r).endCut u → ∀ w, r.2.events[j]? ≠ some (.restart v w) := by
  set P := Family.params (localAt ep r v u) with hPdef
  have hΔ : (0 : Int) < P.Δ := P.toParams.hΔ
  have hts : P.ts s = 4 * r.1.ΔAC * s := rfl
  have hPΔ : P.Δ = r.1.ΔAC := rfl
  have hj : AC.joined P (localAt ep r v u).node.ac u :=
    (hAJ u (by rw [← hts]; exact hu₀) (by rw [← hts, ← hPΔ]; exact hu₁.le)).2
  have hslot : P.slot u = s := by
    refine Consensus.ProtocolBlocks.slot_of_mem P s hu₀ ?_
    simp only [Goldilocks.AC.ACParams.ts] at hu₁ ⊢
    push_cast
    linarith
  have hJ : (localAt ep r v u).node.ac.restartTime ≤
      ((P.ts ((s : Int) - 1) : Time) : WithBot Time) := by
    unfold AC.joined at hj
    rw [hslot] at hj
    exact hj
  refine ⟨hJ, fun j hj₁ hj₂ w he => ?_⟩
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hlo := evtTime_gt_of_endCut_le' hjl hj₁
  rw [Family.evtTime_of he] at hlo
  have hw : ((w : Time) : WithBot Time) ≤ (localAt ep r v u).node.ac.restartTime :=
    restart_le_atCut r hv v hj₂ he
  have hle := WithBot.coe_le_coe.mp (hw.trans hJ)
  change P.ts s - 1 < w at hlo
  simp only [Goldilocks.AC.ACParams.ts] at hle hlo
  linarith

/-- **The run-level pool facts at a cut before `ts s + 2Δ`.** Under `PromptHeads` for `x`, every
slot-`s` ballot of the pool is assigned to the committee, a seat of `Hn` (honest at `ts s + 2Δ`)
targets a node at or above `x` in the honest tree, and a seat outside `F` is in `Hn`. -/
theorem poolAbove_atCut (hv : (epbsSystem ep V).Valid r) {s : Nat} {x : Node}
    {full : Option (Beacon (Fintype.card V))} (hPH : PromptHeads ep r s x full)
    (Hn F : Finset (Fin (Fintype.card V)))
    (hHn : ∀ k ∈ Hn, r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))
    (hF : ∀ k ∈ r.2.sel (.c1 s), k ∉ F → k ∈ Hn) (v : V) {i : Nat}
    (hi : i ≤ r.2.events.length) (hit : r.2.cutTime i ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    PoolAboveRun r x s (r.2.sel (.c1 s)) Hn F (Reads.atCut r v i).node.ac.heads := by
  have hseat : ∀ e ∈ (Reads.atCut r v i).node.ac.heads, e.1.slot = s →
      e.1.signer ∈ r.2.sel (.c1 s) := fun e he hs =>
    hs ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv v i)).2 e he
  have above : ∀ e ∈ (Reads.atCut r v i).node.ac.heads, e.1.slot = s → e.1.signer ∈ Hn →
      RunExtends r x e.1.target := by
    rintro ⟨a, w⟩ he hs hk
    have hkH := hHn _ hk
    obtain ⟨j', -, hea⟩ := pool_ballot_emitted hv hi he
      (fun hf => hkH (r.2.faultyAt_mono hit hf))
    obtain ⟨i', u', o, a', hu1, hu2, hsend, ho, hom, -, hsig, hsl, q, hq, -, -, hqt, hext, -⟩ :=
      hPH a.signer (hseat _ he hs) hkH
    have hsend' : r.2.SendsAt (r.2.key a'.signer) i' u' := hsig ▸ hsend
    obtain ⟨j'', -, hea'⟩ := emittedAt_of_release hv hsend' ho hom
    have heq : a = a' := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a a' j' j'' hea hea'
      hsig.symm (hs.trans hsl.symm)
    subst heq
    have hev : ∃ ev : Model.Event V (Model.protoOf (epbsFamily ep) r.1).Object,
        r.2.events[i']? = some ev ∧ ev.time = u' := by
      rcases hsend with h | ⟨o', h⟩
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, rfl⟩
    obtain ⟨ev, hev, hevt⟩ := hev
    have hi' : i' < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have htime : r.2.cutTime (i' + 1) = u' := by
      have := Family.evtTime_of hev
      rw [hevt] at this
      exact this
    have hΔ := r.1.ΔAC_pos
    have hvi : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (i' + 1)) :=
      fun hf => hkH (r.2.faultyAt_mono (by rw [htime]; linarith) hf)
    exact runExtends_of_tally hv hi' hvi hq hext
  refine poolAboveRun_iff.mpr ⟨poolRun_iff.mpr fun e he hs => ⟨hseat e he hs, fun hnF =>
    nodesComparable_iff.mpr (Or.inl (above e he hs (hF _ (hseat e he hs) hnF)))⟩, above⟩

/-- **The run-level pool facts at a read in the window** `[ts s, ts s + 2Δ)`. -/
theorem window_poolAbove (hv : (epbsSystem ep V).Valid r) {s : Nat} {x : Node}
    {full : Option (Beacon (Fintype.card V))} (hPH : PromptHeads ep r s x full)
    (Hn F : Finset (Fin (Fintype.card V)))
    (hHn : ∀ k ∈ Hn, r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))
    (hF : ∀ k ∈ r.2.sel (.c1 s), k ∉ F → k ∈ Hn) (v : V) {u : Time}
    (hu₀ : (Family.params (localAt ep r v u)).ts s ≤ u)
    (hu₁ : u < (Family.params (localAt ep r v u)).ts s + 2 * (Family.params (localAt ep r v u)).Δ) :
    PoolAboveRun r x s (r.2.sel (.c1 s)) Hn F (localAt ep r v u).node.ac.heads := by
  have hts : (Family.params (localAt ep r v u)).ts s = 4 * r.1.ΔAC * s := rfl
  have hPΔ : (Family.params (localAt ep r v u)).Δ = r.1.ΔAC := rfl
  rw [hts, hPΔ] at hu₁
  rw [hts] at hu₀
  have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * s :=
    mul_nonneg (mul_nonneg (by decide) r.1.ΔAC_pos.le) (by positivity)
  have hcut : r.2.cutTime (((epbsSystem ep V).trace r).endCut u) ≤ u := by
    by_cases h : ((epbsSystem ep V).trace r).endCut u = 0
    · rw [h]
      change (0 : Time) ≤ u
      linarith
    · exact Nat.findGreatest_of_ne_zero rfl h
  exact poolAbove_atCut hv hPH Hn F hHn hF v (Nat.findGreatest_le _) (by linarith)

end Run

end Consensus.EpbsGoldilocks

end
