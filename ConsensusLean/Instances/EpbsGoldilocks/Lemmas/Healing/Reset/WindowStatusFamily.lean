module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.WindowStatusCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SlowCarryWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowConfDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusParts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.PreFloorLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusReadinessRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFirstCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastViewCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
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

/-- **The window floor facts from the seed**: `1 ≤ B.slot`, the GST before `ts(B.slot − 1)` and
`ts(B.slot)`, and the committee bound from `B.slot`. -/
theorem seedFloor_of_window {g : Time} {s₀ : Nat} (hh : HealthyRun r g)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) {B : Beacon (Fintype.card V)}
    (hBs₀ : s₀ ≤ B.slot) [Nonempty V] :
    1 ≤ B.slot ∧ g ≤ 4 * r.1.ΔAC * (B.slot - 1 : Nat) ∧ g ≤ 4 * r.1.ΔAC * B.slot ∧
      CommitteeHonestHalf r B.slot := by
  have hΔ := r.1.ΔAC_pos
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hg' : max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * s₀ := hg
  have h0 := le_max_right g 0
  have hgm := le_max_left g 0
  have hσ1 : 1 ≤ B.slot := by
    by_contra h
    have hs : s₀ = 0 := by omega
    rw [hs] at hg'
    simp only [Nat.cast_zero, mul_zero] at hg'
    linarith
  have h1 : 4 * r.1.ΔAC * (s₀ : Int) ≤ 4 * r.1.ΔAC * (B.slot : Int) := hmono hBs₀
  have hsub : ((B.slot - 1 : Nat) : Int) = (B.slot : Int) - 1 := by omega
  have hgσ : g ≤ 4 * r.1.ΔAC * (B.slot - 1 : Nat) := by
    rw [hsub]; linarith
  have hgσ' : g ≤ 4 * r.1.ΔAC * B.slot := by linarith
  exact ⟨hσ1, hgσ, hgσ', committeeHonestHalf_of_healthy_gst hh.1.1 hh.2.2 hgσ'⟩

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
