module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.HonestBallots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The candidate's line after the reset, at an optimistic beacon read

For a slot `s` (`t = 4ΔAC·s`) with `PromptHeads` for `⟨b, PENDING⟩` and a drained run (Joint's
fault bound `hF` and carry step `hK`), at the window's reads:

* `window_line`: every horizon-honest ballot of slot at least `s` emitted before slot `s + 1`
  descends from `⟨b, PENDING⟩` (it is the signer's prompt vote, `honestEmitsOnce_of_run`).
* `window_lineVoted`: `b` is voted by `t + Δ` (`LineVotedBy`).
* `window_lines` / `window_targetsOnLine`: the high joint locks held before such a cut are
  comparable with `b` (`rootsComparable_high`), so the honest attestations above the reset height
  name blocks on `b`'s line (`honestTargetsOnLineBefore_of_lines`).
* `window_height`: `b`'s state is above the reset height in every store holding `b`
  (`hHigh_of_drained`, seeded by a prompt vote).
* `window_finalized`: at a read whose store holds `b`, `b` is above the finalized tip
  (`finalized_anc_candidate_before`). -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- Events before the cut that ends time `u` are at most `u`. -/
private theorem evtTime_le_of_lt_endCut'' (hv : (epbsSystem ep V).Valid r) {u : Time} {j : Nat}
    (h : j < ((epbsSystem ep V).trace r).endCut u) : evtTime r j ≤ u := by
  have hk : ((epbsSystem ep V).trace r).endCut u ≤ r.2.events.length := Nat.findGreatest_le _
  have hne : ((epbsSystem ep V).trace r).endCut u ≠ 0 := by omega
  have hle : r.2.cutTime (((epbsSystem ep V).trace r).endCut u) ≤ u :=
    Nat.findGreatest_of_ne_zero rfl hne
  obtain ⟨k, hk'⟩ : ∃ k, ((epbsSystem ep V).trace r).endCut u = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [hk'] at h hk hle
  exact (Family.evtTime_le_evtTime hv (Nat.le_of_lt_succ h) (by omega)).trans hle

/-- The prompt vote of a seat honest at `t + 2Δ`: emitted at an event of time at most `t + Δ`,
above `x` in the honest tree, and in a ready reader's full view in the window. -/
private theorem prompt_vote (hv : (epbsSystem ep V).Valid r) {s : Nat} {x : Node}
    {full : Option (Beacon (Fintype.card V))} (hPH : PromptHeads ep r s x full)
    {k : Fin (Fintype.card V)} (hk : k ∈ r.2.sel (.c1 s))
    (hkH : r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC)) :
    ∃ (a : HeadVote (Fintype.card V)) (j : Nat), a.signer = k ∧ a.slot = s ∧ EmittedAt r a j ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * s + r.1.ΔAC ∧ RunExtends r x a.target ∧
      ∀ w, ReadyRead ep r w (4 * r.1.ΔAC * s + 2 * r.1.ΔAC) →
        ∃ z, 4 * r.1.ΔAC * s ≤ z ∧ z < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ∧
          a ∈ ((localAt ep r w z).node.ac.headView
            (Goldilocks.Node.frame (localAt ep r w z).node) s ⊤).support := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨i, u', o, a, -, hu', hsend, ho, hom, -, hka, has, q, hq, -, -, -, hext, -, harr⟩ :=
    hPH k hk hkH
  have hev : ∃ ev : Model.Event V (Model.protoOf (epbsFamily ep) r.1).Object,
      r.2.events[i]? = some ev ∧ ev.time = u' := by
    rcases hsend with h | ⟨o', h⟩
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩
  obtain ⟨ev, hev, hevt⟩ := hev
  have hi : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have htime : r.2.cutTime (i + 1) = u' := by
    have := Family.evtTime_of hev
    rw [hevt] at this
    exact this
  have hvi : r.2.point.HonestAt (r.2.key k) (r.2.cutTime (i + 1)) :=
    fun hf => hkH (r.2.point.faultyAt_mono (by rw [htime]; linarith) hf)
  have hsend' : r.2.SendsAt (r.2.key a.signer) i u' := hka ▸ hsend
  obtain ⟨j, hji, hea⟩ := emittedAt_of_release hv hsend' ho hom
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    (j + 1) (i + 1) (by omega) hi
  refine ⟨a, j, hka, has, hea, ?_, runExtends_of_tally hv hi hvi hq hext, harr⟩
  change r.2.cutTime (j + 1) ≤ r.2.cutTime (i + 1) at hmono
  rw [htime] at hmono
  exact hmono.trans hu'

/-- **Horizon-honest ballots of slot `s` are at or above `⟨b, PENDING⟩`**: every horizon-honest
ballot of slot at least `s` emitted before slot `s + 1` is the signer's prompt vote. -/
theorem window_line (hv : (epbsSystem ep V).Valid r) {s : Nat} {x : Node}
    {full : Option (Beacon (Fintype.card V))} (hPH : PromptHeads ep r s x full)
    (hH : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ r.2.horizon) {k : Nat}
    (hk : ∀ jc < k, evtTime r jc < 4 * r.1.ΔAC * (s + 1 : Nat)) :
    ∀ c jc, jc < k → EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      s ≤ c.slot → RunExtends r x c.target := by
  intro c jc hjc hc hcH hcs
  have hsl : c.slot = s := le_antisymm (emittedAt_slot_le hv hc (hk jc hjc)) hcs
  have hseat : c.signer ∈ r.2.sel (.c1 s) := hsl ▸ emittedAt_seated hv hc
  obtain ⟨a, j, hka, has, hea, -, hext, -⟩ :=
    prompt_vote hv hPH hseat (fun hf => hcH (r.2.point.faultyAt_mono hH hf))
  have heq : c = a := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c a jc j hc hea
    hka.symm (hsl.trans has.symm)
  exact heq ▸ hext

/-- **`b` is voted by `t + Δ`**, by the prompt vote of a seat honest at `t + 2Δ`. -/
theorem window_lineVoted (hv : (epbsSystem ep V).Valid r)
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    {b : Beacon (Fintype.card V)} (hb : b ∈ HonestBlocks r)
    {full : Option (Beacon (Fintype.card V))}
    (hPH : PromptHeads ep r b.slot ⟨b.root, .pending⟩ full)
    {k : Fin (Fintype.card V)} (hk : k ∈ r.2.sel (.c1 b.slot))
    (hkH : r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
    {z : Time} (hz : 4 * r.1.ΔAC * b.slot + r.1.ΔAC ≤ z) : LineVotedBy r b z := by
  obtain ⟨a, j, -, has, hea, hcut, ⟨B', -, hE⟩, -⟩ := prompt_vote hv hPH hk hkH
  obtain ⟨C, hC, hCr, hbC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B', ∅⟩) hinj hb hE
  exact lineVotedBy_iff.mpr ⟨a, j, hea, hcut.trans hz, has.ge,
    ballotAbove_iff.mpr ⟨b, hb, rfl, C, hC, hCr, hbC⟩⟩

/-- **The high joint locks held before a cut of slot `s` are comparable with `b`.** -/
theorem window_lines (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u₀ : Nat} {z₀ : Time} (hD : DrainedAt ep r g aR u₀ z₀)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {b : Beacon (Fintype.card V)} (hb : b ∈ HonestBlocks r)
    {full : Option (Beacon (Fintype.card V))}
    (hPH : PromptHeads ep r b.slot ⟨b.root, .pending⟩ full)
    (hH : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon)
    {k₀ : Fin (Fintype.card V)} (hk₀ : k₀ ∈ r.2.sel (.c1 b.slot))
    (hk₀H : r.2.point.HonestAt (r.2.key k₀) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
    (hz : 4 * r.1.ΔAC * b.slot + r.1.ΔAC ≤ z₀) {k : Nat}
    (hk : ∀ jc < k, evtTime r jc < 4 * r.1.ΔAC * (b.slot + 1 : Nat))
    (hkl : k ≤ r.2.events.length) (hkz : ∀ jc < k, evtTime r jc ≤ z₀) :
    ∀ l n, n ≤ k → HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      RootsComparable r l.target.root b.root := by
  have hinj := honestBlocks_rootInj hv hnc
  have hVoted := window_lineVoted hv hinj hb hPH hk₀ hk₀H hz
  intro l n hn hl
  have hnz : r.2.cutTime n ≤ z₀ := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · change (0 : Time) ≤ z₀
      have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * b.slot :=
        mul_nonneg (mul_nonneg (by decide) r.1.ΔAC_pos.le) (by positivity)
      linarith [r.1.ΔAC_pos]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact hkz m (by omega)
  refine rootsComparable_high hv hnc hD hb hF hK hVoted hl (hn.trans hkl) hnz
    fun c jc hc hcH hjc hcs T hT hTr => ?_
  obtain ⟨B', -, hext⟩ := window_line hv hPH hH hk c jc (lt_of_lt_of_le hjc hn) hc hcH hcs
  obtain ⟨C, hC, hCr, hbC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B', ∅⟩) hinj hb hext
  obtain rfl : C = T := hinj hC hT (hCr.trans hTr.symm)
  exact Or.inr hbC

/-- **The honest attestations above the reset height name blocks on `b`'s line** before a cut
of slot `s`. -/
theorem window_targetsOnLine (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u₀ : Nat} {z₀ : Time} (hD : DrainedAt ep r g aR u₀ z₀)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {b : Beacon (Fintype.card V)} (hb : b ∈ HonestBlocks r)
    {full : Option (Beacon (Fintype.card V))}
    (hPH : PromptHeads ep r b.slot ⟨b.root, .pending⟩ full)
    (hH : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon)
    {k₀ : Fin (Fintype.card V)} (hk₀ : k₀ ∈ r.2.sel (.c1 b.slot))
    (hk₀H : r.2.point.HonestAt (r.2.key k₀) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
    (hz : 4 * r.1.ΔAC * b.slot + r.1.ΔAC ≤ z₀) {k : Nat}
    (hk : ∀ jc < k, evtTime r jc < 4 * r.1.ΔAC * (b.slot + 1 : Nat))
    (hkl : k ≤ r.2.events.length) (hkz : ∀ jc < k, evtTime r jc ≤ z₀) :
    HonestTargetsOnLineBefore r (resetHeight r g) b k :=
  honestTargetsOnLineBefore_of_lines (heldBlocks_coherent hv hnc)
    (attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD hF))
    (window_lines hv hnc hD hF hK hb hPH hH hk₀ hk₀H hz hk hkl hkz)

/-- Events before the cut of a read of the window are before slot `s + 1`. -/
theorem window_events_before (hv : (epbsSystem ep V).Valid r) {s : Nat} {u : Time}
    (hu₁ : u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    ∀ jc < ((epbsSystem ep V).trace r).endCut u, evtTime r jc < 4 * r.1.ΔAC * (s + 1 : Nat) := by
  intro jc hjc
  have hΔ := r.1.ΔAC_pos
  have := evtTime_le_of_lt_endCut'' hv hjc
  push_cast
  linarith

/-- **`b`'s state is above the reset height in every store holding `b`**, from the prompt vote
of a seat honest at `t + 2Δ` (its target is `b`'s root, as a ready reader's view shows). -/
theorem window_height (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u₀ : Nat} {z₀ : Time} (hD : DrainedAt ep r g aR u₀ z₀)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {b : Beacon (Fintype.card V)} (hb : b ∈ HonestBlocks r) (hu₀ : u₀ ≤ b.slot)
    {full : Option (Beacon (Fintype.card V))}
    (hPH : PromptHeads ep r b.slot ⟨b.root, .pending⟩ full)
    {w : V} (hRR : ReadyRead ep r w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
    {k₀ : Fin (Fintype.card V)} (hk₀ : k₀ ∈ r.2.sel (.c1 b.slot))
    (hk₀H : r.2.point.HonestAt (r.2.key k₀) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
    (hz : 4 * r.1.ΔAC * b.slot + r.1.ΔAC ≤ z₀) {y : V} {i : Nat}
    (hbi : b ∈ (Reads.atCut r y i).node.fg.tree) :
    resetHeight r g + 1 ≤ ((Reads.atCut r y i).node.fg.σ b.root).h := by
  classical
  have hinj := honestBlocks_rootInj hv hnc
  obtain ⟨a, j, -, has, hea, hcut, ⟨B', -, hE⟩, harr⟩ := prompt_vote hv hPH hk₀ hk₀H
  obtain ⟨z, -, hz₁, hsup⟩ := harr w hRR
  obtain ⟨B, hB, hBr, hBs⟩ : ∃ B ∈ (localAt ep r w z).node.fg.tree,
      B.root = a.target.root ∧ B.slot ≤ a.slot := by
    have h := (mem_headView_top_support.mp hsup).2
    unfold State.headStamp at h
    split at h
    · obtain ⟨B, hB, hr, hs, -⟩ := ‹∃ B ∈ _, _›
      exact ⟨B, hB.1, hr, hs⟩
    · exact absurd h (lt_irrefl _)
  have hBH : B ∈ HonestBlocks r :=
    store_subset_honestBlocks hv (Nat.findGreatest_le _) (readAt_honest hRR hz₁.le) hB
  have hab : a.target.root = b.root :=
    root_eq_of_extends_slot (Φ := ⟨HonestBlocks r, B', ∅⟩) hinj hb hE hBH hBr (hBs.trans has.le)
  exact hHigh_of_drained hv hnc hD hF hK hea (hcut.trans hz) (hu₀.trans has.ge) hb hab hbi

/-- **At a read of the window whose store holds `b`, `b` is above the finalized tip.** -/
theorem window_finalized (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u₀ : Nat} {z₀ : Time} (hD : DrainedAt ep r g aR u₀ z₀)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {b : Beacon (Fintype.card V)} (hb : b ∈ HonestBlocks r) (hu₀ : u₀ ≤ b.slot)
    {full : Option (Beacon (Fintype.card V))}
    (hPH : PromptHeads ep r b.slot ⟨b.root, .pending⟩ full)
    {v : V} (hRR : ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
    (hAJ : Batch.AwakeJoined ep r v (4 * r.1.ΔAC * b.slot) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
    {k₀ : Fin (Fintype.card V)} (hk₀ : k₀ ∈ r.2.sel (.c1 b.slot))
    (hk₀H : r.2.point.HonestAt (r.2.key k₀) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
    (hz : 4 * r.1.ΔAC * b.slot + r.1.ΔAC ≤ z₀) {u : Time}
    (hu₀' : 4 * r.1.ΔAC * b.slot ≤ u) (hu₁ : u < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC)
    (huz : u ≤ z₀) (hbt : b ∈ (localAt ep r v u).node.fg.tree) :
    (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F b := by
  have hΔ := r.1.ΔAC_pos
  have hH : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon := hRR.2.1
  have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * b.slot :=
    mul_nonneg (mul_nonneg (by decide) hΔ.le) (by positivity)
  -- the read's cut follows the reader's tick at `t`
  obtain ⟨kt, hkt⟩ := List.mem_iff_getElem?.mp (hv.tick_total v _ h0 (by linarith)
    (fun hf => hRR.2.2.1 (r.2.point.faultyAt_mono (by linarith) hf))
    (hAJ _ le_rfl (by linarith)).1)
  have hktl : kt < r.2.events.length := (List.getElem?_eq_some_iff.mp hkt).1
  have hkk : kt < ((epbsSystem ep V).trace r).endCut u :=
    event_lt_endCut hktl ((Family.evtTime_of hkt).trans_le hu₀')
  obtain ⟨j, hj⟩ : ∃ j, ((epbsSystem ep V).trace r).endCut u = j + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  have hk : ((epbsSystem ep V).trace r).endCut u ≤ r.2.events.length := Nat.findGreatest_le _
  have hvh := readAt_honest hRR hu₁.le
  have hlines := window_lines hv hnc hD hF hK hb hPH hH hk₀ hk₀H hz
    (window_events_before hv hu₁) hk (fun jc hjc => (evtTime_le_of_lt_endCut'' hv hjc).trans huz)
  have hbh := window_height hv hnc hD hF hK hb hu₀ hPH hRR hk₀ hk₀H hz hbt
  change (Reads.atCut r v (((epbsSystem ep V).trace r).endCut u)).node.fg.Anc
    (Reads.atCut r v (((epbsSystem ep V).trace r).endCut u)).node.fg.F b
  change b ∈ (Reads.atCut r v (((epbsSystem ep V).trace r).endCut u)).node.fg.tree at hbt
  rw [hj] at hbt hk hvh hbh ⊢
  exact finalized_anc_candidate_before hv hnc hD
    (attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD hF))
    hk hvh hbt (by omega) hk hvh (fun l n hn hl => hlines l n (by omega) hl) hbt
    (fun Y hY => (readAt_store_slot (v := v) hv hu₁ Y (by
      change Y ∈ (Reads.atCut r v (((epbsSystem ep V).trace r).endCut u)).node.fg.tree
      rw [hj]; exact hY)).trans (Nat.le_succ _))

/-- **The line facts of every read of the window** (`optimisticBeacon_of_parts`'s `hline`), from
Joint's fault bound and carry step for every drain to `t + 2Δ` at slot `s`, `PromptHeads` with a
seat honest at `t + 2Δ`, and a reader ready at `t + 2Δ` and awake over the window. -/
theorem window_hline (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {b : Beacon (Fintype.card V)} (hb : b ∈ HonestBlocks r)
    (hFK : ∀ g a, DrainedAt ep r g a b.slot (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
      CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3) ∧
        JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {full : Option (Beacon (Fintype.card V))}
    (hPH : PromptHeads ep r b.slot ⟨b.root, .pending⟩ full)
    {v : V} (hRR : ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
    (hAJ : Batch.AwakeJoined ep r v (4 * r.1.ΔAC * b.slot) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
    {k₀ : Fin (Fintype.card V)} (hk₀ : k₀ ∈ r.2.sel (.c1 b.slot))
    (hk₀H : r.2.point.HonestAt (r.2.key k₀) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC)) :
    ∀ g a, DrainedAt ep r g a b.slot (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
      ∀ u, 4 * r.1.ΔAC * b.slot ≤ u → u < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC →
      HonestTargetsOnLineBefore r (resetHeight r g) b (((epbsSystem ep V).trace r).endCut u) ∧
      (b ∈ (localAt ep r v u).node.fg.tree →
        resetHeight r g + 1 ≤ ((localAt ep r v u).node.fg.σ b.root).h) ∧
      (b ∈ (localAt ep r v u).node.fg.tree →
        (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F b) := by
  intro g a hD u hu₀ hu₁
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hF, hK⟩ := hFK g a hD
  have hz : 4 * r.1.ΔAC * b.slot + r.1.ΔAC ≤ 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC := by linarith
  exact ⟨window_targetsOnLine hv hnc hD hF hK hb hPH hRR.2.1 hk₀ hk₀H hz
      (window_events_before hv hu₁) (Nat.findGreatest_le _)
      (fun jc hjc => (evtTime_le_of_lt_endCut'' hv hjc).trans hu₁.le),
    fun hbt => window_height hv hnc hD hF hK hb le_rfl hPH hRR hk₀ hk₀H hz hbt,
    fun hbt => window_finalized hv hnc hD hF hK hb le_rfl hPH hRR hAJ hk₀ hk₀H hz hu₀ hu₁ hu₁.le
      hbt⟩

end Consensus.EpbsGoldilocks

end
