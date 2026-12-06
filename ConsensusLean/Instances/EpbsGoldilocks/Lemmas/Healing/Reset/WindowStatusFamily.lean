module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.WindowStatusCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SlowCarryWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowConfDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusParts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.PreFloorLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusReadinessRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFirstCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.AcceptTime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastViewCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The window status step for the written locks: family inputs

The status step's family-specific inputs over `WrittenAny r B.slot z` in the frame window with
the seed `B`, `z = ts N + 2Δ`: the finalized case (`olderFast_statusFinalCase_of_seed`, whose
counted ballot comes from `writtenAny_counted`), and step D with the slow targets in the
proposer's frame discharged (`slowTargetInProposerFrame_of_window`). -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The window floor facts at a slot `σ ≥ s₀`**: `1 ≤ σ`, the GST before `ts(σ − 1)` and
`ts(σ)`, and the committee bound from `σ`. -/
theorem windowFloor_at {g : Time} {s₀ σ : Nat} (hh : HealthyRun r g)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hσ : s₀ ≤ σ) [Nonempty V] :
    1 ≤ σ ∧ g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat) ∧ g ≤ 4 * r.1.ΔAC * σ ∧
      CommitteeHonestHalf r σ := by
  have hΔ := r.1.ΔAC_pos
  have hg' : max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * s₀ := hg
  have h0 := le_max_right g 0
  have hgm := le_max_left g 0
  have hσ1 : 1 ≤ σ := by
    by_contra h
    have hs : s₀ = 0 := by omega
    rw [hs] at hg'
    simp only [Nat.cast_zero, mul_zero] at hg'
    linarith
  have h1 : 4 * r.1.ΔAC * (s₀ : Int) ≤ 4 * r.1.ΔAC * (σ : Int) :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hσ) (by linarith only [hΔ])
  have hsub : ((σ - 1 : Nat) : Int) = (σ : Int) - 1 := by omega
  have hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat) := by
    rw [hsub]; linarith
  have hgσ' : g ≤ 4 * r.1.ΔAC * σ := by linarith
  exact ⟨hσ1, hgσ, hgσ', committeeHonestHalf_of_healthy_gst hh.1.1 hh.2.2 hgσ'⟩

/-- **The window floor facts from the seed**: `1 ≤ B.slot`, the GST before `ts(B.slot − 1)` and
`ts(B.slot)`, and the committee bound from `B.slot` (`windowFloor_at`). -/
theorem seedFloor_of_window {g : Time} {s₀ : Nat} (hh : HealthyRun r g)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) {B : Beacon (Fintype.card V)}
    (hBs₀ : s₀ ≤ B.slot) [Nonempty V] :
    1 ≤ B.slot ∧ g ≤ 4 * r.1.ΔAC * (B.slot - 1 : Nat) ∧ g ≤ 4 * r.1.ΔAC * B.slot ∧
      CommitteeHonestHalf r B.slot :=
  windowFloor_at hh hg hBs₀

private theorem writtenAny_counted_in_window {g : Time} {N : Nat} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hσ1 : 1 ≤ σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat)) {L : Lock} {n : Nat}
    (hL : WrittenAny r σ (slotStart r N + 2 * r.1.ΔAC) L n) :
    ∃ a j, EmittedAt r a j ∧ a.slot = L.slot ∧ σ ≤ a.slot ∧ a.slot ≤ N ∧
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon ∧ RunExtends r L.target a.target := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  obtain ⟨-, a, j, hjn, ha, has, hla, -, hah⟩ :=
    writtenAny_counted hv hnc hnet hb hh.2.2 hCH hσ1 hgσ hL
  refine ⟨a, j, ha, has, has ▸ hL.2.1, ?_, hah, hla⟩
  -- emitted by `z = ts N + 2Δ`, so of slot at most `N`
  have hjz : r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC :=
    (cutTime_le hv (by omega) hL.2.2.1).trans hL.2.2.2
  have ht := (emittedAt_time hv ha).1
  by_contra hlt
  have hN : (N : Int) + 1 ≤ a.slot := by exact_mod_cast (show N + 1 ≤ a.slot by omega)
  have := mul_le_mul_of_nonneg_left hN (show (0 : Int) ≤ 4 * r.1.ΔAC by linarith)
  change r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * (N : Int) + 2 * r.1.ΔAC at hjz
  linarith

/-- **The finalized case of the status step for the written locks**, from the seed and
the counted ballot's window bounds. -/
theorem statusFinalCase_writtenAny {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B) :
    StatusFinalCase r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC) := by
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  obtain ⟨hσ1, hgσ, -, hCH⟩ := seedFloor_of_window hh hg hBs₀
  exact olderFast_statusFinalCase_of_seed hh hnet hb hW hg le_rfl hB (by omega) hBs₀ hcasts
    le_rfl fun _ _ hL => writtenAny_counted_in_window hh hnet hb hCH hσ1 hgσ hL

/-- **The older slow-lock carry in a frame window** (`olderSlowCarry_of_window`) with the slow
targets in the proposer's frame from the seed (`slowTargetInProposerFrame_of_window`). -/
theorem olderSlowCarry_of_window_seed {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B)
    (hDom : ConfWalkDomainPending r (slotStart r N + 2 * r.1.ΔAC)
      (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC)))
    (hAnc : ConfAnchorPendingNode r (slotStart r N + 2 * r.1.ΔAC)
      (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC)))
    (hSt : StatusCarryStepIH r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC))
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : HonestProposal r i C) (hCN : C.slot ≤ N)
    (hBC : B.slot + ep.k ≤ C.slot) :
    OlderSlowCarry r C :=
  olderSlowCarry_of_window hh hnet hb hW hg hmargin hB hBs₀ hcasts hDom hAnc hSt hC hCN hBC
    (slowTargetInProposerFrame_iff.mpr
      (slowTargetInProposerFrame_of_window hh hnet hb hW hg hB hBs₀ hcasts hC hCN hBC))

/-- **The status cover at one cast for the written locks** (the per-cast cover premise of
`statusCarry_at_cast_of_parts`): for a FULL or EMPTY source `L` of `WrittenAny r σ z` and an
honest cast `c` of a later slot at event `j`, above `L`'s beacon, given BallotAbove for the
ballots before `j` (the prior hypothesis of `StatusCarryStepIH`) and `StatusPrior`. The first
successor from `statusFirstCover_writtenAny`, later slots from `statusCoverLater_of_prior`. -/
theorem statusCoverAt_writtenAny (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (hσ1 : 1 ≤ σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat)) {L : Lock} {n : Nat} (hL : WrittenAny r σ z L n)
    (hst : L.target.status ≠ .pending) {c : HeadVote (Fintype.card V)} {j : Nat}
    (hc : EmittedAt r c j) (hjz : r.2.cutTime (j + 1) ≤ z) (hlt : L.slot < c.slot)
    (hab : BallotAbove r L.target.root c)
    (hprev : ∀ b j', j' < j → EmittedAt r b j' → L.slot < b.slot →
      BallotAbove r L.target.root b)
    (hprior : StatusPrior r (WrittenAny r σ z) z j) :
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
        (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
          Extends q.frame L.target v.target) ∧
        K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
          2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩ := by
  by_cases h1 : c.slot = L.slot + 1
  · exact statusFirstCover_iff.mp
      (statusFirstCover_writtenAny hv hnc hnet hzH hH hCH hσ1 hgσ) L n hL hst c j hc hjz h1 hab
  · have hΔ := r.1.ΔAC_pos
    have hgL : g ≤ 4 * r.1.ΔAC * L.slot :=
      hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show σ - 1 ≤ L.slot by
        have := hL.2.1; omega)) (by linarith))
    exact statusCoverLater_of_prior hv hnc hH hnet hzH hL hgL hst hc hjz (by omega) hprev hprior

/-- **Readiness of the carried line for the written locks** (`StatusReadyInput` over
`WrittenAny r σ z`): `statusReadyInput_of_lineSampled` with the sampled line
(`statusLineSampled_of_service`) and the FULL-domain retention (`statusFullRetained_of_service`),
both from the counted ballot (`writtenAny_counted`) and the floor. -/
theorem statusReadyInput_writtenAny {g z : Time} (hh : HealthyRun r g)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hσ1 : 1 ≤ σ) (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat)) :
    StatusReadyInput r (WrittenAny r σ z) z := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  obtain ⟨avail, hAdm⟩ := hh.2.1
  have hC : RefinedCountedBefore r (WrittenAny r σ z) :=
    refinedCountedBefore_iff.mpr fun l n hl => by
      obtain ⟨hR, a, j, hj, ha, has, hla, -⟩ :=
        writtenAny_counted hv hnc hnet hzH hh.2.2 hCH hσ1 hgσ hl
      exact ⟨hR, a, j, hj, ha, has, hla⟩
  have hQg : ∀ l n, WrittenAny r σ z l n → g ≤ 4 * r.1.ΔAC * l.slot :=
    fun l n hl => hgσ.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show σ - 1 ≤ l.slot by have := hl.2.1; omega)) (by linarith))
  exact statusReadyInput_of_lineSampled
    (statusLineSampled_of_service hv hnc hh.2.2 hnet hzH hC hQg)
    (statusFullRetained_of_service hv hnc hh.2.2 hnet hzH hAdm hC hQg)

private theorem statusDomainInput_of_windowSeed {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (hcasts : HeadsTargetProposal r B) (hBs₀ : s₀ ≤ B.slot) :
    StatusDomainInput r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC) := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  obtain ⟨hσ1, hgσ, -, hCH⟩ := seedFloor_of_window hh hg hBs₀
  obtain ⟨avail, hAdm⟩ := hh.2.1
  have hC : RefinedCountedBefore r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC)) :=
    refinedCountedBefore_iff.mpr fun l n hl => by
      obtain ⟨hR, a, j, hj, ha, has, hla, -⟩ :=
        writtenAny_counted hv hnc hnet hb hh.2.2 hCH hσ1 hgσ hl
      exact ⟨hR, a, j, hj, ha, has, hla⟩
  have hQg : ∀ l n, WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC) l n →
      g ≤ 4 * r.1.ΔAC * l.slot :=
    fun l n hl => hgσ.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show B.slot - 1 ≤ l.slot by have := hl.2.1; omega)) (by linarith))
  exact windowStatusDomain_of_seed hh hnet hb hW hg le_rfl le_rfl hB hσ1 hBs₀ hcasts
    (fun _ _ hL => writtenAny_counted_in_window hh hnet hb hCH hσ1 hgσ hL)
    (fun _ _ hL hf _ _ hc hjz hlt _ hq hqe _ hP hPr =>
      full_source_sampled_before_freeze_of_service hv hnc hh.2.2 hnet hb hAdm hC hQg
        hL hf hc hjz hlt hq hqe hP hPr)

/-- **Readiness of the written locks at the warm floor `s₀ + k`** (`StatusReadyInput` over
`WrittenAny r (s₀ + k) z`), with no seed: `statusReadyInput_writtenAny` at the floor facts of
`windowFloor_at`. -/
theorem statusReadyInput_warmFloor {g z : Time} {s₀ : Nat} (hh : HealthyRun r g)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) [Nonempty V] :
    StatusReadyInput r (WrittenAny r (s₀ + ep.k) z) z := by
  obtain ⟨hσ1, hgσ, -, hCH⟩ := windowFloor_at (σ := s₀ + ep.k) hh hg (Nat.le_add_right _ _)
  exact statusReadyInput_writtenAny hh hnet hzH hCH hσ1 hgσ

/-- **The status domain for the written locks from an early seed**: the window counted
ballot and strict pre-freeze FULL receipts discharge the status domain. -/
theorem statusDomainInput_writtenAny {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) :
    ∀ i B, HonestProposal r i B → HeadsTargetProposal r B → s₀ ≤ B.slot → B.slot ≤ s₀ + ep.k →
      StatusDomainInput r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
        (slotStart r N + 2 * r.1.ΔAC) :=
  fun _ _ hB hcasts hBs₀ _ => statusDomainInput_of_windowSeed hh hnet hb hW hg hB hcasts hBs₀

open Goldilocks in
/-- If the counted target `T` is strictly above the source beacon `P`, the X3 witness above
`T` retains the source's binding edge. Only the rest of the path needs beacon ancestry. -/
theorem runExtends_of_counted_strict_anc (hh : CleanRun r) {x y : Node}
    {P T W : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hT : T ∈ HonestBlocks r)
    (hPr : P.root = x.root) (hTr : T.root = y.root) (hPT : P ≠ T)
    (hxy : RunExtends r x y) (hTW : Anc (HonestBlocks r) T W) :
    RunExtends r x ⟨W.root, .pending⟩ := by
  have hcoh := honestBlocks_coherent hh
  obtain ⟨G, hG, hpath⟩ := runExtends_iff.mp hxy
  let Φ : Frame (Fintype.card V) := ⟨HonestBlocks r, G, ∅⟩
  have hx : x = ⟨P.root, x.status⟩ := by rw [hPr]
  have hpath' : Extends Φ ⟨P.root, x.status⟩ y := hx ▸ hpath
  obtain ⟨T', hT', hT'r, hPT'⟩ := anc_of_extends (Φ := Φ) hcoh.1 hP hpath'
  have hEq : T' = T := hcoh.1 hT' hT (hT'r.trans hTr.symm)
  rw [hEq] at hPT'
  have hgeo {B C : Beacon (Fintype.card V)} (h : ParentIn Φ.tree B C) : B.slot < C.slot :=
    hcoh.2 B h.1 C h.2.1 h.2.2
  have hpend : RunExtends r x ⟨T.root, .pending⟩ :=
    runExtends_iff.mpr ⟨G, hG, extends_through_pending (Φ := Φ) hcoh.1 hgeo hpath hP hPr
      ((hPT'.slot_le hcoh).2 hPT) T hT hTr .refl⟩
  exact runExtends_trans hpend (runExtends_pending_of_anc (honestChildBinds hh.1 hh.2) hT hTW _)

open Goldilocks Family in
/-- When the counted target is itself a viable head, select its block in the emitting store.
At the same root this is the source block; on a strict edge its binding comes from the ballot. -/
private theorem castWitness_of_viable_target (hh : CleanRun r) {x : Node}
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = x.root)
    {a : HeadVote (Fintype.card V)} {i : Nat} (ha : EmittedAt r a i)
    (hxa : RunExtends r x a.target)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) i)
    (hqe : q.emittedHead = some a) {D : Beacon (Fintype.card V)}
    (hD : D ∈ q.frame.viableHeads) (hDr : D.root = a.target.root) :
    ∃ p < (eventLog r (r.2.key a.signer) i).length,
      ∃ W ∈ (fgBeforeCall r (r.2.key a.signer) i p).tree,
        (fgBeforeCall r (r.2.key a.signer) i p).IsViable W ∧
        (W = P ∨ RunExtends r x ⟨W.root, .pending⟩) := by
  obtain ⟨p, _, _, hp, _, _, hfr⟩ := cast_call_store hh.1 hq hqe
  rw [hfr] at hD
  obtain ⟨W, ⟨hW, -, hV⟩, rfl⟩ := hD
  refine ⟨p, (List.getElem?_eq_some_iff.mp hp).1, W, hW, hV, ?_⟩
  by_cases he : W = P
  · exact Or.inl he
  · obtain ⟨q', hq', hqe', hhon⟩ := emittedAt_iff.mp ha
    have hy := (head_cast_sends hh.1 hq' hqe').2.1 ▸ hhon
    have hWH := fgBeforeCall_honestBlocks hh.1 (emittedAt_lt_length hh.1 ha) hy hW
    exact Or.inr (runExtends_of_counted_strict_anc hh hP hWH hPr hDr (Ne.symm he) hxa .refl)

open Goldilocks in
/-- The counted ballot supplies a particular viable line to relay. Beacon ancestry of an
arbitrary held window-height block does not specify which status its line binds. -/
def RefinedHeldWitness (r : (epbsSystem ep V).Run) (s₀ N M : Nat) (top : Prop)
    (J : Beacon (Fintype.card V)) : Prop :=
  let z := slotStart r N + 2 * r.1.ΔAC
  ∀ L n, WrittenAny r (s₀ + ep.k) z L n → L.target.status ≠ .pending →
    ∀ P ∈ HonestBlocks r, P.root = L.target.root →
    ∀ a i, i < n → EmittedAt r a i → a.slot = L.slot → RunExtends r L.target a.target →
    ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z → L.slot < c.slot →
      ∃ W : Beacon (Fintype.card V), LineHeight r (slotStart r s₀) z M top J W ∧
        W.slot < c.slot ∧
        (∃ k ≤ j, W ∈ (Reads.atCut r (r.2.key c.signer) k).node.fg.tree ∧
          r.2.cutTime k < 4 * r.1.ΔAC * (c.slot - 1 : Nat) + 3 * r.1.ΔAC) ∧
        (W = P ∨ RunExtends r L.target ⟨W.root, .pending⟩)

open Goldilocks Family in
/-- Relay the specific viable block selected in the counted cast, not an arbitrary
window-height descendant. The relay premise is independent of the status of the edge. -/
theorem refinedHeldWitness_of_castWitness {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hg : g ≤ slotStart r s₀)
    (hRelay :
      ∀ (a c : HeadVote (Fintype.card V)) (i j p : Nat) (W : Beacon (Fintype.card V)),
        EmittedAt r a i → EmittedAt r c j → a.slot < c.slot →
        g ≤ slotStart r a.slot → evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC →
        slotStart r s₀ ≤ evtTime r i → evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC →
        slotStart r s₀ ≤ evtTime r j → evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC →
        p < (eventLog r (r.2.key a.signer) i).length →
        W ∈ (fgBeforeCall r (r.2.key a.signer) i p).tree →
        (fgBeforeCall r (r.2.key a.signer) i p).IsViable W →
        LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J W ∧ W.slot < c.slot ∧
        ∃ k ≤ j, W ∈ (Reads.atCut r (r.2.key c.signer) k).node.fg.tree ∧
          r.2.cutTime k < 4 * r.1.ΔAC * (c.slot - 1 : Nat) + 3 * r.1.ΔAC)
    (hSelect : ∀ (x : Node) (P : Beacon (Fintype.card V)) (a : HeadVote (Fintype.card V)) i,
      x.status ≠ .pending → P ∈ HonestBlocks r → P.root = x.root → EmittedAt r a i →
      RunExtends r x a.target →
      ∃ p < (eventLog r (r.2.key a.signer) i).length,
        ∃ W ∈ (fgBeforeCall r (r.2.key a.signer) i p).tree,
          (fgBeforeCall r (r.2.key a.signer) i p).IsViable W ∧
          (W = P ∨ RunExtends r x ⟨W.root, .pending⟩)) :
    RefinedHeldWitness r s₀ N M top J := by
  intro L n hL hst P hP hPr a i hi ha has hLa c j hc hjz hlt
  have hv := hh.1.1
  have hmono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by linarith only [r.1.ΔAC_pos])
  have hsa : s₀ ≤ a.slot := by have := hL.2.1; omega
  have hsc : s₀ ≤ c.slot := by omega
  have hltac : a.slot < c.slot := by omega
  have hia := (hmono hsa).trans (emittedAt_time hv ha).1
  have hih : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC :=
    (cutTime_le hv (by omega) hL.2.2.1).trans hL.2.2.2
  have hjc := (hmono hsc).trans (emittedAt_time hv hc).1
  obtain ⟨p, hp, W, hW, hWV, hline⟩ := hSelect L.target P a i hst hP hPr ha hLa
  obtain ⟨hHeight, hWs, hhold⟩ :=
    hRelay a c i j p W ha hc hltac (hg.trans (hmono hsa)) hjz hia hih hjc hjz hp hW hWV
  exact ⟨W, hHeight, hWs, hhold, hline⟩

/-- The receiving cast holds an older window-height witness before freeze for each rooted
resolved source. The witness either binds the source's status along its line or is the source
beacon itself, in which case the domain proof supplies the FULL receipts separately. -/
def WarmHeldWitness (r : (epbsSystem ep V).Run) (s₀ N M : Nat) (top : Prop)
    (J : Beacon (Fintype.card V)) : Prop :=
  let z := slotStart r N + 2 * r.1.ΔAC
  ∀ L n, WrittenAny r (s₀ + ep.k) z L n → L.target.status ≠ .pending →
    ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z → L.slot < c.slot →
    BallotAbove r L.target.root c →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ P ∈ q.frame.tree, P.root = L.target.root) →
      ∃ W : Beacon (Fintype.card V), LineHeight r (slotStart r s₀) z M top J W ∧
        W.slot < c.slot ∧
        (∃ k ≤ j, W ∈ (Reads.atCut r (r.2.key c.signer) k).node.fg.tree ∧
          r.2.cutTime k < 4 * r.1.ΔAC * (c.slot - 1 : Nat) + 3 * r.1.ΔAC) ∧
        (RunExtends r L.target ⟨W.root, .pending⟩ ∨ W.root = L.target.root)

/-- The status domain only needs the refined witness on casts that still contain the source. -/
theorem warmHeldWitness_of_refined {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hWitness : RefinedHeldWitness r s₀ N M top J) : WarmHeldWitness r s₀ N M top J := by
  intro L n hL hst c j hc hjz hlt _ _ _ _ _
  have : Nonempty V := ⟨r.2.key c.signer⟩
  obtain ⟨hσ1, hgσ, -, hCH⟩ := windowFloor_at hh hg (Nat.le_add_right s₀ ep.k)
  obtain ⟨⟨P, hP, hPr⟩, a, i, hi, ha, has, hLa, -, -⟩ :=
    writtenAny_counted hh.1.1 hh.1.2 hnet hb hh.2.2 hCH hσ1 hgσ hL
  obtain ⟨W, hH, hWs, hhold, hline⟩ := hWitness L n hL hst P hP hPr a i hi ha has hLa c j hc hjz hlt
  exact ⟨W, hH, hWs, hhold, hline.elim (fun h => Or.inr (h ▸ hPr)) Or.inl⟩

open Goldilocks Family in
private theorem statusFinalAt_warmFloor_of_held {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    {x : Node} {P W : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = x.root)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC) (hs : s₀ ≤ c.slot)
    (hab : BallotAbove r x.root c)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqe : q.emittedHead = some c) (hmem : ¬ ∃ B ∈ q.frame.tree, B.root = x.root)
    (hHeight : LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J W)
    {k : Nat} (hkj : k ≤ j) (hWk : W ∈ (Reads.atCut r (r.2.key c.signer) k).node.fg.tree)
    (hline : W.root = x.root ∨ RunExtends r x ⟨W.root, .pending⟩) :
    RunExtends r x ⟨q.frame.F.root, .pending⟩ := by
  have hv := hh.1.1
  have hcoh := honestBlocks_coherent hh.1
  have hj := emittedAt_lt_length hv hc
  obtain ⟨qc, hqc, hqce, hch⟩ := emittedAt_iff.mp hc
  have hy := (head_cast_sends hv hqc hqce).2.1 ▸ hch
  have hlo : slotStart r s₀ ≤ evtTime r j :=
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hs)
      (by linarith only [r.1.ΔAC_pos])).trans (head_cast_sends hv hq hqe).2.2.1
  obtain ⟨p, -, hfr, hV⟩ := fgAtCast_of_frameWindow hv hW hh.1 hHeight
    (horizon_faults_below_intersection hh.2.2.2.1.1) hq hqe hy hlo hjz
  let st := fgBeforeCall r (r.2.key c.signer) j p
  have hr := reachable_fgBeforeCall (r := r) (r.2.key c.signer) j p
  have hsub : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hj hy
  have hWs : W ∈ st.tree := (fgBeforeCall_tree_bounds _ j p).1 (fg_blocks_mono hv _ hkj hWk)
  have hFW := (hV hWs).2.1
  obtain ⟨P', hP', hPr', T, hT, hTr, hPT⟩ := ballotAbove_iff.mp hab
  have hPP : P' = P := hcoh.1 hP' hP (hPr'.trans hPr.symm)
  rw [hPP] at hPT
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, ⟨self, em, hem, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hqe
  obtain ⟨D, hD, hDr⟩ := tryHead_target_root A q.frame q.time self
    (cast_frame_F_mem r hv hq hqe) em hem c hm
  rw [hfr] at hD
  obtain ⟨D₀, ⟨hD₀, hFD⟩, hD₀r⟩ := hD
  have hTD : T = D₀ := hcoh.1 hT (hsub hD₀)
    (hTr.trans ((congrArg (fun X : Beacon _ => X.root) hD₀r).trans hDr).symm)
  subst T
  have hPD : st.Anc P D₀ := ProtocolBlocks.anc_of_anc_universe hr hcoh hsub hPT hD₀
  have hPs : P ∈ st.tree := anc_mem_left hPD hD₀
  have hnotFP : ¬ st.Anc st.F P := fun hFP =>
    hmem ⟨eraseBlock P, hfr ▸ ⟨P, ⟨hPs, hFP⟩, rfl⟩, hPr⟩
  have hPF := (Goldilocks.Anc.total (Store.accepted_tree _ _ _ _ hr).2.1 hPD hFD).resolve_right
    hnotFP
  have hltPF : P.slot < st.F.slot := (hPF.mono hsub).slot_le hcoh |>.2
    (fun he => hnotFP (he ▸ .refl))
  rcases hline with hWr | hline
  · have hWP := hcoh.1 (hsub hWs) hP (hWr.trans hPr.symm)
    exact (hltPF.not_ge (hWP ▸ (hFW.slot_le hcoh).1)).elim
  rw [hfr]
  change RunExtends r x ⟨st.F.root, .pending⟩
  exact olderFast_statusThroughFloor hh.1 hP hPr (hsub hWs) hltPF hFW
    (nodesComparable_iff.mpr (Or.inl hline))

open Goldilocks Family in
/-- A refined held witness discharges the finalized case of status carry at the warm floor. -/
theorem statusFinalCase_warmFloor {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hWitness : RefinedHeldWitness r s₀ N M top J) :
    StatusFinalCase r (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC) := by
  refine statusFinalCase_iff.mpr fun L n hL hst c j hc hjz hlt hab _ q hq hqe => ?_
  by_cases hmem : ∃ P ∈ q.frame.tree, P.root = L.target.root
  · exact Or.inl hmem
  have : Nonempty V := ⟨r.2.key c.signer⟩
  obtain ⟨hσ1, hgσ, -, hCH⟩ := windowFloor_at hh hg (Nat.le_add_right s₀ ep.k)
  obtain ⟨⟨P, hP, hPr⟩, a, i, hi, ha, has, hLa, -, -⟩ :=
    writtenAny_counted hh.1.1 hh.1.2 hnet hb hh.2.2 hCH hσ1 hgσ hL
  obtain ⟨W, hHeight, -, ⟨k, hkj, hWk, -⟩, hline⟩ :=
    hWitness L n hL hst P hP hPr a i hi ha has hLa c j hc hjz hlt
  exact Or.inr (statusFinalAt_warmFloor_of_held hh hW hP hPr hc hjz
    (by have := hL.2.1; omega) hab hq hqe hmem hHeight hkj hWk
      (hline.imp (fun h : W = P => h ▸ hPr) id))

open Goldilocks Goldilocks.AC Family in
private theorem statusDomainAt_warmFloor_of_held {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {L : Lock} {n : Nat} (hL : WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) L n)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC) (hlt : L.slot < c.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqe : q.emittedHead = some c) (hroot : ∃ P ∈ q.frame.tree, P.root = L.target.root)
    {W : Beacon (Fintype.card V)} (hheight : LineHeight r (slotStart r s₀)
      (slotStart r N + 2 * r.1.ΔAC) M top J W) (hWs : W.slot < c.slot)
    {k : Nat} (hkj : k ≤ j) (hWk : W ∈ (Reads.atCut r (r.2.key c.signer) k).node.fg.tree)
    (hkt : r.2.cutTime k < 4 * r.1.ΔAC * (c.slot - 1 : Nat) + 3 * r.1.ΔAC)
    (hrel : RunExtends r L.target ⟨W.root, .pending⟩ ∨ W.root = L.target.root)
    (a : Node) (d : Node → Prop) (hd : q.walkDomain = some (a, d)) : d L.target := by
  let v := r.2.key c.signer
  let z := slotStart r N + 2 * r.1.ΔAC
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hsrc : s₀ ≤ L.slot := by have := hL.2.1; omega
  have hlo : slotStart r s₀ ≤ evtTime r j :=
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (hsrc.trans hlt.le))
      (show 0 ≤ 4 * r.1.ΔAC by linarith)).trans (head_cast_sends hv hq hqe).2.2.1
  have hhi : evtTime r j ≤ z := hjz
  obtain ⟨qc, hqc, hqce, hch⟩ := emittedAt_iff.mp hc
  have hjh : r.2.point.HonestAt v (evtTime r j) :=
    (head_cast_sends hv hqc hqce).2.1 ▸ hch
  have hmargin := horizon_faults_below_intersection hh.2.2.2.1.1
  rcases hrel with hline | hWr
  · exact windowStatus_domain_below_seed hh.1 hW hheight hmargin hq hqe hjh hlo hhi
      hkj hWk (by omega) hWs hroot hline hkt a d hd
  have : Nonempty V := ⟨v⟩
  obtain ⟨hσ1, hgσ, hgσ', hCH⟩ := windowFloor_at hh hg (Nat.le_add_right s₀ ep.k)
  have hC : RefinedCountedBefore r (WrittenAny r (s₀ + ep.k) z) :=
    refinedCountedBefore_iff.mpr fun l m hl => by
      obtain ⟨hR, w, i, hi, hw, hws, hlw, -⟩ :=
        writtenAny_counted hv hnc hnet hb hh.2.2 hCH hσ1 hgσ hl
      exact ⟨hR, w, i, hi, hw, hws, hlw⟩
  have hQg : ∀ l m, WrittenAny r (s₀ + ep.k) z l m → g ≤ 4 * r.1.ΔAC * l.slot :=
    fun l m hl => hgσ'.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hl.2.1)
      (by linarith))
  obtain ⟨avail, hAdm⟩ := hh.2.1
  obtain ⟨A, hA⟩ := castState_of_tally hv hq hqe
  obtain ⟨⟨-, hKeep, hEnv, hObs⟩, -, -, -, -, -, hWalk, -⟩ := castState_iff.mp hA
  have hs : 0 < c.slot := by omega
  obtain ⟨-, hfreeze, -⟩ := cast_times hv hq hqe hs
  have hkt' := hkt.trans_eq hfreeze.symm
  obtain ⟨p, -, hframe, hV⟩ := fgAtCast_of_frameWindow hv hW hh.1 hheight hmargin
    hq hqe hjh hlo hhi
  have hWin := (fgBeforeCall_tree_bounds (r := r) v j p).1 (fg_blocks_mono hv v hkj hWk)
  have hWt : eraseBlock W ∈ q.frame.tree :=
    hframe ▸ ⟨W, ⟨hWin, (hV hWin).2.2.1⟩, rfl⟩
  have htarget : L.target = ⟨W.root, L.target.status⟩ := by
    cases h : L.target
    rw [h] at hWr
    exact congrArg₂ Node.mk hWr.symm rfl
  rw [htarget]
  refine windowStatus_domain_at_viableHead hh.1 hW hheight hmargin hq hqe hjh hlo hhi
    hkj hWk hKeep hkt' ?_ a d ?_
  · intro hf
    obtain ⟨E, hEb, ⟨t, htf, ht⟩, ρ, hρf, hρ⟩ :=
      full_source_sampled_before_freeze_of_service hv hnc hh.2.2 hnet hb hAdm hC hQg
        hL hf hc hjz hlt hq hqe hWt hWr
    obtain ⟨u, hu, huB⟩ := block_entry_of_early_cut hv (emittedAt_lt_length hv hc) hkj hWk
    have huA : (eraseBlock W, u) ∈ A.blocks := by
      rcases hKeep _ huB with h | h
      · exact h
      · rwa [blocks_erased hv _ j _ huB] at h
    have htA := hEnv _ ht
    have hρA := hObs _ hρ
    have huf := hu.trans_lt hkt'
    have htf' := htf.trans_eq hfreeze.symm
    refine ⟨⟨E, ⟨t, htA⟩, hEb, ρ, hρA⟩, ?_, ?_⟩
    · simp only [State.targetStamp, ↓reduceIte, max_lt_iff]
      exact ⟨stamp_lt_of_entry huA rfl huf,
        stamp_lt_of_entry htA ⟨_, u, huA, rfl, hEb⟩ htf'⟩
    · intro B hB _ hEq
      obtain ⟨-, -, -, -, -, hinj, -⟩ := walkInput_of_head_cast r hv hq hqe
      have hBW : B = eraseBlock W := hinj hB hWt (congrArg Node.root hEq).symm
      subst B
      have hId : (⟨E.slot, E.root, E.payload⟩ : PayloadId) = payloadId (eraseBlock W) := by
        obtain ⟨-, h1, h2, h3⟩ := hEb
        simp only [payloadId, h1, h2, ← h3, id]
      exact Or.inr ⟨⟨(eraseBlock W, u), huA, rfl, huf⟩, (E, t), htA, hEb, htf',
        (⟨E.slot, E.root, E.payload⟩, ρ), hρA, hId, hρf.trans_eq hfreeze.symm⟩
  · unfold WalkInput at hWalk
    rw [hWalk]; exact hd

open Goldilocks Goldilocks.AC Family in
/-- The warm-floor status domain from the pre-freeze witness, without an early seed. A binding
witness supplies a line in the domain; at a terminal witness, the counted ballot supplies the
FULL receipts, including the fresh check at the first successor. -/
theorem statusDomainInput_warmFloor {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hWitness : WarmHeldWitness r s₀ N M top J) :
    StatusDomainInput r (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC) := by
  refine statusDomainInput_iff.mpr fun L n hL hst c j hc hjz hlt hab _ q hq hqe hroot a d hd => ?_
  obtain ⟨W, hheight, hWs, ⟨k, hkj, hWk, hkt⟩, hrel⟩ :=
    hWitness L n hL hst c j hc hjz hlt hab q hq hqe hroot
  exact statusDomainAt_warmFloor_of_held hh hnet hb hW hg hL hc hjz hlt hq hqe hroot
    hheight hWs hkj hWk hkt hrel a d hd

open Goldilocks Family in
/-- A resolved effective target has a window-height witness at its root or above its status,
held by the receiver before the first applicable freeze. Demoted EMPTY targets are PENDING
and use the pending-domain carry instead. -/
def WarmHeldWitnessEff (r : (epbsSystem ep V).Run) (s₀ N M : Nat) (top : Prop)
    (J : Beacon (Fintype.card V)) : Prop :=
  let z := slotStart r N + 2 * r.1.ΔAC
  ∀ L n, WrittenAny r (s₀ + ep.k) z L n → (effTarget r L).status ≠ .pending →
    ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z → L.slot < c.slot →
      ∃ W : Beacon (Fintype.card V), LineHeight r (slotStart r s₀) z M top J W ∧ W.slot < c.slot ∧
        (∃ k ≤ j, W ∈ (Reads.atCut r (r.2.key c.signer) k).node.fg.tree ∧
          r.2.cutTime k < 4 * r.1.ΔAC * (c.slot - 1 : Nat) + 3 * r.1.ΔAC) ∧
        (RunExtends r (effTarget r L) ⟨W.root, .pending⟩ ∨ W.root = (effTarget r L).root)

theorem warmHeldWitnessEff_iff {s₀ N M : Nat} {top : Prop} {J : Beacon (Fintype.card V)} :
    WarmHeldWitnessEff r s₀ N M top J ↔
      ∀ L n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) L n →
        (effTarget r L).status ≠ .pending →
        ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC →
          L.slot < c.slot →
          ∃ W : Beacon (Fintype.card V),
            LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J W ∧
            W.slot < c.slot ∧
            (∃ k ≤ j, W ∈ (Reads.atCut r (r.2.key c.signer) k).node.fg.tree ∧
              r.2.cutTime k < 4 * r.1.ΔAC * (c.slot - 1 : Nat) + 3 * r.1.ΔAC) ∧
            (RunExtends r (effTarget r L) ⟨W.root, .pending⟩ ∨ W.root = (effTarget r L).root) :=
  Iff.rfl

open Goldilocks Family in
/-- Relay an actual FULL witness, an in-domain exact EMPTY witness, or the viable line
of a strictly extending counted ballot. -/
theorem warmHeldWitnessEff_of_window {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) : WarmHeldWitnessEff r s₀ N M top J := by
  intro L n hL hst c j hc hjz hlt
  classical
  have hChosen : SupportersChoseTarget r L := by
    by_contra hn
    exact hst (by rw [effTarget_def, ite_eq_right hn])
  have heff := effTarget_eq_of_chosen hChosen
  rw [heff]
  rw [heff] at hst
  have hv := hh.1.1
  have : Nonempty V := ⟨r.2.key c.signer⟩
  obtain ⟨hσ1, hgσ, hgσ', hCH⟩ := windowFloor_at hh hg (Nat.le_add_right s₀ ep.k)
  obtain ⟨⟨P, hP, hPr⟩, b₀, i₀, hi₀, hb₀, hbs₀, hLb, -, -⟩ :=
    writtenAny_counted hv hh.1.2 hnet hb hh.2.2 hCH hσ1 hgσ hL
  have hmargin := horizon_faults_below_intersection hh.2.2.2.1.1
  have hΔ := r.1.ΔAC_pos
  have hmono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by positivity)
  have hσL : s₀ + ep.k ≤ L.slot := hL.2.1
  have hs₀L : s₀ ≤ L.slot := by omega
  obtain ⟨b, i, hbi, hbs, p, hp, W, hWi, hWV, hrel⟩ : ∃ b i,
      EmittedAt r b i ∧ b.slot = L.slot ∧ ∃ p < (eventLog r (r.2.key b.signer) i).length,
        ∃ W ∈ (fgBeforeCall r (r.2.key b.signer) i p).tree,
          (fgBeforeCall r (r.2.key b.signer) i p).IsViable W ∧
          (RunExtends r L.target ⟨W.root, .pending⟩ ∨ W.root = L.target.root) := by
    -- A presented counted supporter need not have chosen EMPTY. Use the actual chooser.
    by_cases hChooser : ∃ y i q b aq dq, ExactTargetBallot r L y i q b ∧
        q.walkDomain = some (aq, dq) ∧ dq L.target
    · obtain ⟨y, i, q, b, aq, dq, hExact, hWalk, hdom⟩ := hChooser
      obtain ⟨hq, hqb, hy, hbs, ht⟩ := exactTargetBallot_iff.mp hExact
      have hkey := emitted_signer_key hv hq hqb
      rw [← hkey] at hq hy
      have hemit := emittedAt_iff.mpr ⟨q, hq, hqb, hy⟩
      obtain ⟨p, hp, W, hWi, hWV, hW⟩ := emitted_domain_cast_witness hh.1 hemit
        (ht.symm ▸ hst) hq hqb hWalk (ht.symm ▸ hdom)
      exact ⟨b, i, hemit, hbs, p, hp, W, hWi, hWV, by rw [ht] at hW; exact hW.elim Or.inr Or.inl⟩
    have hterminal : L.target.status = .full ∨ ¬ ∃ y i q b, ExactTargetBallot r L y i q b := by
      by_cases hf : L.target.status = .full
      · exact Or.inl hf
      have hemt : L.target.status = .empty := by
        cases h : L.target.status <;> simp_all
      exact Or.inr ((supportersChoseTarget_iff.mp hChosen hemt).resolve_left hChooser)
    obtain ⟨F, -, hpath⟩ := runExtends_iff.mp hLb
    have hcoh := honestBlocks_coherent hh.1
    rcases root_or_slot_lt (Φ := ⟨HonestBlocks r, F, ∅⟩) hcoh.1 hpath hP hPr with
      ⟨-, hpend | he⟩ | ⟨T, hT, hTr, hPT⟩
    · exact (hst hpend).elim
    · by_cases hf : L.target.status = .full
      · obtain ⟨qb, hqb, hqbe, -⟩ := emittedAt_iff.mp hb₀
        obtain ⟨p, hp, W, hWi, hWV, hW⟩ := emitted_full_cast_witness hh.1 hb₀ (he ▸ hf) hqb hqbe
        exact ⟨b₀, i₀, hb₀, hbs₀, p, hp, W, hWi, hWV, by rw [he]; exact hW.elim Or.inr Or.inl⟩
      obtain ⟨qb, hqb, hqbe, hy⟩ := emittedAt_iff.mp hb₀
      exact ((hterminal.resolve_left hf) ⟨_, i₀, qb, b₀,
        exactTargetBallot_iff.mpr ⟨hqb, hqbe, hy, hbs₀, he.symm⟩⟩).elim
    · obtain ⟨qb, hqb, hqbe, hbon⟩ := emittedAt_iff.mp hb₀
      have hiHon := (head_cast_sends hv hqb hqbe).2.1 ▸ hbon
      have hil := (hmono (hbs₀ ▸ hs₀L)).trans (emittedAt_time hv hb₀).1
      have hih : evtTime r i₀ ≤ slotStart r N + 2 * r.1.ΔAC :=
        (cutTime_le hv (Nat.succ_le_of_lt hi₀) hL.2.2.1).trans hL.2.2.2
      obtain ⟨p, hp, W, hWi, hWV, hTW⟩ :=
        emitted_target_viable_descendant hW hh.1 hb₀ hiHon hil hih hmargin hT hTr
      exact ⟨b₀, i₀, hb₀, hbs₀, p, hp, W, hWi, hWV, Or.inl (runExtends_of_counted_strict_anc
        hh.1 hP hT hPr hTr (fun h => hPT.ne (congrArg (fun B : Beacon _ => B.slot) h)) hLb hTW)⟩
  obtain ⟨qb, hqb, hqbe, hbon⟩ := emittedAt_iff.mp hbi
  have hia := (head_cast_sends hv hqb hqbe).2.1 ▸ hbon
  obtain ⟨qc, hqc, hqce, hcon⟩ := emittedAt_iff.mp hc
  have hjh := (head_cast_sends hv hqc hqce).2.1 ▸ hcon
  have hcastSlot : b.slot < c.slot := hbs.trans_lt hlt
  have hs₀b : s₀ ≤ b.slot := hbs ▸ hs₀L
  have hil := (hmono hs₀b).trans (emittedAt_time hv hbi).1
  have hih : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC :=
    (emittedAt_time_lt hv hbi hc hcastSlot).le.trans hjz
  have hjl := (hmono (hs₀b.trans hcastSlot.le)).trans (emittedAt_time hv hc).1
  obtain ⟨p', _, _, hp', _, _, _⟩ := cast_call_store hv hqc hqce
  have hpq : 0 < (eventLog r (r.2.key c.signer) j).length :=
    Nat.zero_lt_of_lt (List.getElem?_eq_some_iff.mp hp').1
  have hF := floor_anc_of_frameWindow hW hh.1 hp hpq hia hjh hil hih hjl hjz hWi hWV hmargin
  have htime := (emittedAt_time hv hbi).2
  have hWs₀ := slotStart_le_of_held hv (isCall_of_log_index hp).1 hWi
  have hWs : W.slot < c.slot := by
    by_contra! h
    have h' : (b.slot : Int) + 1 ≤ W.slot := by exact_mod_cast (show b.slot + 1 ≤ W.slot by omega)
    have hm := mul_le_mul_of_nonneg_left h' (show 0 ≤ 4 * r.1.ΔAC by positivity)
    rw [mul_add, mul_one] at hm
    change evtTime r i ≤ _ at htime
    linarith only [hWs₀, hm, htime, hΔ]
  have hgc : g ≤ 4 * r.1.ΔAC * (c.slot - 1 : Nat) :=
    hgσ'.trans (hmono (show s₀ + ep.k ≤ c.slot - 1 by have := hL.2.1; omega))
  refine ⟨W, lineHeight_of_viable hW hh.1 hp hia hil hih hWi hWV, hWs, ?_, hrel⟩
  exact line_stored_before_cast_freeze hv hnet hjh hjz hqc hqce hgc hcastSlot
    ⟨_, i + 1, emittedAt_lt_length hv hbi, hia, (fgBeforeCall_tree_bounds _ i p).2 hWi, htime⟩
    (by simpa [fgBeforeCall] using hF)

open Goldilocks Family in
/-- The held witness for an older slow lock with a resolved effective target. A witness
at the target root is the caller's honest block `P`; otherwise it extends the target
in the refined tree. No choice of counted ballot by the caller is needed. -/
theorem olderSlowHeldWitness_of_window_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {l : Lock} {n : Nat} (hl : WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n)
    (hst : (effTarget r l).status ≠ .pending)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = (effTarget r l).root)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC) (hlt : l.slot < c.slot) :
    ∃ W, LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J W ∧ W.slot < c.slot ∧
      (∃ k ≤ j, W ∈ (Reads.atCut r (r.2.key c.signer) k).node.fg.tree ∧
        r.2.cutTime k < slotStart r (c.slot - 1) + 3 * r.1.ΔAC) ∧
      (W = P ∨ RunExtends r (effTarget r l) ⟨W.root, .pending⟩) := by
  obtain ⟨W, hH, hWs, ⟨k, hkj, hWk, hkt⟩, hrel⟩ :=
    warmHeldWitnessEff_of_window hh hnet hb hW hg l n hl hst c j hc hjz hlt
  refine ⟨W, hH, hWs, ⟨k, hkj, hWk, hkt⟩, hrel.elim Or.inr fun hr => Or.inl ?_⟩
  have hv := hh.1.1
  have hj := emittedAt_lt_length hv hc
  obtain ⟨q, hq, hqe, hhon⟩ := emittedAt_iff.mp hc
  have hjh := (head_cast_sends hv hq hqe).2.1 ▸ hhon
  have hkh : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime k) := fun hf =>
    hjh (r.2.point.faultyAt_mono (cutTime_le hv (by omega) (Nat.succ_le_of_lt hj)) hf)
  have hWB := store_subset_honestBlocks hv (hkj.trans hj.le) hkh hWk
  exact (honestBlocks_coherent hh.1).1 hWB hP (hr.trans hPr.symm)

open Goldilocks Goldilocks.AC Family in
/-- A resolved effective target whose root is still in the frame belongs to the cast's
recorded domain. The held witness is independent of the prior-carry induction. -/
theorem statusDomainInput_warmFloor_eff {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {L : Lock} {n : Nat} (hL : WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) L n)
    (hst : (effTarget r L).status ≠ .pending)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC) (hlt : L.slot < c.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqe : q.emittedHead = some c) (hroot : ∃ B ∈ q.frame.tree, B.root = (effTarget r L).root)
    {a : Node} {d : Node → Prop} (hd : q.walkDomain = some (a, d)) : d (effTarget r L) := by
  obtain ⟨W, hH, hWs, ⟨k, hkj, hWk, hkt⟩, hrel⟩ :=
    warmHeldWitnessEff_of_window hh hnet hb hW hg L n hL hst c j hc hjz hlt
  rcases effTarget_cases (r := r) (l := L) with heff | ⟨heff, -⟩
  · rw [heff] at hroot hrel ⊢
    exact statusDomainAt_warmFloor_of_held hh hnet hb hW hg hL hc hjz hlt hq hqe hroot
      hH hWs hkj hWk hkt hrel a d hd
  · exact (hst (by rw [heff])).elim

open Goldilocks Family in
/-- I3 for a resolved effective target: its root is still present or the finalized floor
lies above the effective target. -/
theorem statusFinalCase_warmFloor_eff {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {L : Lock} {n : Nat} (hL : WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) L n)
    (hst : (effTarget r L).status ≠ .pending)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC) (hlt : L.slot < c.slot)
    (hab : BallotAbove r (effTarget r L).root c)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqe : q.emittedHead = some c) :
    (∃ B ∈ q.frame.tree, B.root = (effTarget r L).root) ∨
      RunExtends r (effTarget r L) ⟨q.frame.F.root, .pending⟩ := by
  classical
  by_cases hmem : ∃ P ∈ q.frame.tree, P.root = (effTarget r L).root
  · exact Or.inl hmem
  obtain ⟨P, hP, hPr, -⟩ := ballotAbove_iff.mp hab
  obtain ⟨W, hH, -, ⟨k, hkj, hWk, -⟩, hrel⟩ :=
    warmHeldWitnessEff_of_window hh hnet hb hW hg L n hL hst c j hc hjz hlt
  exact Or.inr (statusFinalAt_warmFloor_of_held hh hW hP hPr hc hjz
    (by have := hL.2.1; omega) hab hq hqe hmem hH hkj hWk hrel.symm)

open Goldilocks Family in
/-- FULL is unchanged by the effective-target filter. -/
theorem statusDomainInput_warmFloor_full {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) :
    StatusDomainInput r (fun L n =>
      WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) L n ∧ L.target.status = .full)
      (slotStart r N + 2 * r.1.ΔAC) := by
  apply statusDomainInput_iff.mpr
  intro L n ⟨hL, hf⟩ hst c j hc hjz hlt _ _ q hq hqe hroot a d hd
  have heff := effTarget_eq_of_status (r := r) (l := L) (by rw [hf]; decide)
  rw [← heff]
  exact statusDomainInput_warmFloor_eff hh hnet hb hW hg hL (heff.symm ▸ hst) hc hjz hlt hq hqe
    (heff.symm ▸ hroot) hd

/-- **The status step for the written locks in a frame window** (`StatusCarryStepIH` over
`WrittenAny r B.slot z`, `z = ts N + 2Δ`, with the seed `B`), assembled per cast
(`statusCarry_at_cast_of_parts`): the counted ballot (`writtenAny_counted`), the finalized case
(`statusFinalCase_writtenAny`), the anchor with the IH (`statusAnchorInput_writtenAny` from the
seeded pre-floor locks `preFloorCasterLocksNode_of_frameWindow`), and the cover with the IH's
prior ballots (`statusCoverAt_writtenAny`). The generic walk domain and readiness are taken as
inputs. -/
theorem statusCarryStepIH_writtenAny {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B)
    (hD : StatusDomainInput r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC))
    (hReady : StatusReadyInput r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC)) :
    StatusCarryStepIH r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC) := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  obtain ⟨hσ1, hgσ, -, hCH⟩ := seedFloor_of_window hh hg hBs₀
  have hC : RefinedCountedBefore r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC)) :=
    refinedCountedBefore_iff.mpr fun l n hl => by
      obtain ⟨hR, a, j, hj, ha, has, hla, -⟩ :=
        writtenAny_counted hv hnc hnet hb hh.2.2 hCH hσ1 hgσ hl
      exact ⟨hR, a, j, hj, ha, has, hla⟩
  have hA := statusAnchorInput_writtenAny hh hnet hb hCH hσ1 hgσ
    (preFloorCasterLocksNode_of_frameWindow hh hnet hb le_rfl hW hg le_rfl hB hBs₀ hcasts)
  have hFin := statusFinalCase_writtenAny hh hnet hb hW hg hB hBs₀ hcasts
  rw [statusCarryStepIH_iff]
  intro L n hL hst c j hc hjz hlt hab P hP hPr hroots hprev hnode hprior
  exact statusCarry_at_cast_of_parts hv hnc (castFrameStore_of_run hv) hC
    (honestTargetSlot_of_run hv hnc) hFin hD hReady hL hst hc hjz hlt hab hprior
    (statusAnchorInputIH_iff.mp hA L n hL hst c j hc hjz hlt hab P hP hPr hroots hprev hnode
      hprior)
    (statusCoverAt_writtenAny hv hnc hnet hb hh.2.2 hCH hσ1 hgσ hL hst hc hjz hlt hab hprev
      hprior)

/-- **The older slow-lock carry in a frame window from the seed** (`olderSlowCarry_of_window_seed`)
with the combined induction's inputs discharged: the walk domain
(`confWalkDomainPending_writtenAny`), the anchor (`confAnchorPendingNode_writtenAny` from
`preFloorCasterLocks_of_frameWindow`) and the status step (`statusCarryStepIH_writtenAny` with
the seeded status domain and `statusReadyInput_writtenAny`). -/
theorem olderSlowCarry_of_window_status {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : HonestProposal r i C) (hCN : C.slot ≤ N)
    (hBC : B.slot + ep.k ≤ C.slot) :
    OlderSlowCarry r C := by
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  obtain ⟨hσ1, hgσ, -, hCH⟩ := seedFloor_of_window hh hg hBs₀
  exact olderSlowCarry_of_window_seed hh hnet hb hW hg hmargin hB hBs₀ hcasts
    (confWalkDomainPending_writtenAny hh hnet hb hCH hW hg le_rfl
      ⟨i', B, hB, hcasts, hBs₀, le_rfl⟩)
    (confAnchorPendingNode_writtenAny hh hnet hb hCH hσ1 hgσ
      (preFloorCasterLocks_of_frameWindow hh hnet hb le_rfl hW hg le_rfl hB hBs₀ hcasts))
    (statusCarryStepIH_writtenAny hh hnet hb hW hg hB hBs₀ hcasts
      (statusDomainInput_of_windowSeed hh hnet hb hW hg hB hcasts hBs₀)
      (statusReadyInput_writtenAny hh hnet hb hCH hσ1 hgσ)) hC hCN hBC

open Goldilocks Family in
/-- The older slow-lock carry in a warm frame window, from the later-ballot carry and the
refined witness delivered to a later caster. PENDING targets use their original counted
ballot's viable witness; only resolved targets use the refined witness cut. -/
theorem olderSlowCarry_of_window_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : HonestProposal r i C)
    (hwarm : s₀ + 2 * ep.k ≤ C.slot) (hCN : C.slot ≤ N)
    (hCarry : ∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC →
        l.slot < a.slot → BallotAbove r l.target.root a ∧ RunExtends r l.target a.target)
    (hOW : ∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      l.target.status ≠ .pending → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a ja, ja < n → EmittedAt r a ja → a.slot = l.slot → RunExtends r l.target a.target →
      ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC →
      l.slot < c.slot → ∃ W, LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC)
        M top J W ∧ W.slot < c.slot ∧
        (∃ k ≤ j, W ∈ (Reads.atCut r (r.2.key c.signer) k).node.fg.tree ∧
          r.2.cutTime k < slotStart r (c.slot - 1) + 3 * r.1.ΔAC) ∧
        (W = P ∨ RunExtends r l.target ⟨W.root, .pending⟩)) :
    OlderSlowCarry r C := by
  let z := slotStart r N + 2 * r.1.ΔAC
  let s := C.slot - 1
  let y := r.2.key C.proposer
  let _ : Nonempty V := ⟨y⟩
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have mono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by linarith only [hΔ])
  have hCz : slotStart r C.slot ≤ slotStart r N + 2 * r.1.ΔAC := by
    linarith only [mono hCN, hΔ]
  have hpos : 0 < C.slot := by omega
  have htime : evtTime r i = slotStart r C.slot := by
    simp only [evtTime, Model.Run.cutTime, hC.1.1]; rfl
  have hy : r.2.point.HonestAt y (evtTime r i) := fun hf =>
    hC.2 (r.2.point.faultyAt_mono (htime.trans_le (le_add_of_nonneg_right hΔ.le)) hf)
  obtain ⟨p, _, he, -⟩ := proposal_call_logged hC.1 hpos
  have hi := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hcut : HonestCut r y i := ⟨hi.le, fun hf =>
    hy (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ i) hi) hf)⟩
  have hgσ : g ≤ slotStart r (s₀ + ep.k - 1) := by
    linarith only [hg, le_max_left g 0, mono (show s₀ ≤ s₀ + ep.k - 1 by omega), hΔ]
  have hCH := committeeHonestHalf_of_healthy_gst hv hh.2.2
    (hgσ.trans (mono (Nat.sub_le (s₀ + ep.k) 1)))
  have hstep : slotStart r C.slot = slotStart r s + 4 * r.1.ΔAC := by
    conv_lhs => rw [show C.slot = s + 1 by dsimp [s]; omega]
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hsz : slotStart r s + 3 * r.1.ΔAC ≤ z := by linarith only [hstep, hCz, hΔ]
  have hsh : slotStart r s ≤ r.2.horizon := by linarith only [hsz, hb, hΔ]
  obtain ⟨k, hk, hkh⟩ := exists_honest_seat hv hCH (show s₀ + ep.k ≤ s by dsimp [s]; omega)
    hsh Fintype.card_pos
  obtain ⟨c, jc, hc, -, hcs⟩ := honest_seat_casts hv hb hh.2.2.2.1.2 s
    (by dsimp [s]; omega) (hgσ.trans (mono (by dsimp [s]; omega))) hsz k hk hkh
  have hcz : r.2.cutTime (jc + 1) ≤ z := by
    have ht := (emittedAt_time hv hc).2
    rw [hcs] at ht
    change r.2.cutTime (jc + 1) ≤ slotStart r s + r.1.ΔAC at ht
    linarith only [ht, hsz, hΔ]
  refine olderSlowCarry_iff.mpr ?_
  intro v n hn hvn hnt l hl hslow hkl hl2
  change C.slot - ep.k ≤ l.slot at hkl
  obtain ⟨w, j, q, x, hw, hk, -⟩ := slowLock_regular_writer hh.1.1 hn hvn hl hslow
  have hWritten : WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n :=
    ⟨⟨w, j, q, x, hw, fun h => absurd (hk.symm.trans h) (by decide),
      fastWriter_iff.mpr fun _ hf => absurd hf (by simp [hslow])⟩,
      by omega, hn, hnt.le.trans hCz⟩
  obtain ⟨⟨P, hP, hPr⟩, a, ja, hja, ha, has, hla, habove, -⟩ :=
    writtenAny_counted hv hnc hnet hb hh.2.2 hCH (by omega) hgσ hWritten
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp habove
  have hcoh := honestBlocks_coherent hh.1
  have hRP : R = P := hcoh.1 hR hP (hRr.trans hPr.symm)
  subst R
  have hAge : P.slot + 1 < C.slot := by
    have ht := (honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) a ja ha T hT hTr).1
    have slotLe {X Y : Beacon (Fintype.card V)} (h : Anc (HonestBlocks r) X Y) :
        X.slot ≤ Y.slot := by
      induction h with
      | refl => exact le_rfl
      | tail _ h ih => exact ih.trans (hcoh.2 _ h.1 _ h.2.1 h.2.2).le
    have hle := slotLe hRT
    omega
  have hwitness : ∃ W, W ∈ (fgBeforeCall r y i 0).toFrame.viableHeads ∧
      Anc (HonestBlocks r) P W ∧
      (l.target.status ≠ .pending → W = P ∨ RunExtends r l.target ⟨W.root, .pending⟩) := by
    by_cases hst : l.target.status = .pending
    · have hja' : evtTime r ja ≤ slotStart r C.slot :=
        (cutTime_le hv (Nat.succ_le_of_lt hja) hn).trans hnt.le
      have hAz := hja'.trans hCz
      obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp ha
      have hay := (head_cast_sends hv hq hqa).2.1 ▸ hhon
      have hAl := (mono (show s₀ ≤ a.slot by have := hWritten.2.1; omega)).trans
        (emittedAt_time hv ha).1
      have hm := horizon_faults_below_intersection hh.2.2.2.1.1
      obtain ⟨p', hp', W, hW', hWV, hTW⟩ :=
        emitted_target_viable_descendant hW hh.1 ha hay hAl hAz hm hT hTr
      have hLine := lineHeight_of_viable hW hh.1 hp' hay hAl hAz hW' hWV
      exact ⟨W, proposal_holds_cast_witness hh hnet hW hg hC hCN ha (by omega)
        (by have := hWritten.2.1; omega) hLine hp' hW', hRT.trans hTW, fun h => (h hst).elim⟩
    obtain ⟨W, hLine, -, ⟨k', hkj, hHeld, -⟩, href⟩ :=
      hOW l n hWritten hst P hP hPr a ja hja ha has hla c jc hc hcz (by dsimp [s] at hcs; omega)
    obtain ⟨q, hq, hqc, _⟩ := emittedAt_iff.mp hc
    obtain ⟨u, _, _, hu, -, -, -⟩ := cast_call_store hv hq hqc
    have hu0 := (Nat.zero_le u).trans_lt (List.getElem?_eq_some_iff.mp hu).1
    have hV := proposal_holds_cast_witness hh hnet hW hg hC hCN hc
      (by dsimp [s] at hcs; omega) (by dsimp [s] at hcs; omega) hLine hu0
      (held_atCut_mono _ hkj hHeld)
    refine ⟨W, hV, ?_, fun _ => href⟩
    rcases href with rfl | hpath
    · exact .refl
    have hWh := store_subset_honestBlocks hv hcut.1 hcut.2 hV.1
    obtain ⟨G, -, hE⟩ := runExtends_iff.mp hpath
    have hx : l.target = ⟨P.root, l.target.status⟩ := by rw [hPr]
    rw [hx] at hE
    obtain ⟨W', hW', hWr, hPW'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hcoh.1 hP hE
    exact hcoh.1 hW' hWh hWr ▸ hPW'
  obtain ⟨W, hV, hPW, hRef⟩ := hwitness
  exact proposal_above_of_prevSlot_votes_warm hh hnet hb hW hg hC hwarm hCN
    (fun a j ha hs hj => (hCarry l n hWritten a j ha (hj.trans hCz) (by omega)).2)
    (proposal_frame_or_floor_of_viable_witness hh.1 hpos hcut hP hPr hAge hPW hRef hV)

end Consensus.EpbsGoldilocks

end
