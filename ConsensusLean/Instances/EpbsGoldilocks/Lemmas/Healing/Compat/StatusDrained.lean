module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusAssembly
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusReadinessRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusFirst
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusFinal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarryLater
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The status carry in a drained admissible run, with the discharged inputs

`statusCarried_of_drained_noSplit` (StatusAssembly.lean) with the anchor's lock clause from the
source comparison (`statusLockNoSplit_of_sources`), the confirmation clause from the earlier
supporter (`statusConfirmNoSplit_of_support`,
`statusEventSupport_of_quorum`), and the readiness inputs from the drained run
(`statusLineSampled_of_drained`, `statusFullRetained_of_drained`), and the final case from the
attestations' sources (`statusFinalCase_of_prior`), and the anchor's lock provenance
(`castLockProvenance_of_valid`). The remaining named inputs: `StatusDomainInput`,
`SlowFirstRead` and `StatusFirstCountFast` (the first-successor cover of slow and fast sources),
`StatusCutSource` (discharged for the high source family by `statusCutSource_highSourceLock`),
and the family's same-slot comparability, beacon carry and committee fault bound. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Full beacon carry for the bounded reset family. The slow source's saved-read floor
supplies its whole window, so the two kinds have the same ballot contract. -/
theorem ballotAbove_of_boundedHighSource (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) :
    ∀ L n, (HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n ∧
      n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z) → r.2.cutTime n ≤ z →
      ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
        BallotAbove r L.target.root b := by
  intro L n ⟨hL, hn, hnz⟩ _
  cases hf : L.fast
  · exact ballotAbove_of_high_slow_of_reset_floor hv hnc hD hL hnz hf
  · exact ballotAbove_of_high_fast_of_drained hv hnc hD hL hn hnz hf

/-- Status carry for the bounded reset family. Finality uses only fast attestation witnesses;
the cover and readiness query finalized ancestry only at their actual casts. -/
theorem statusCarried_of_drained_resetHigh (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) :
    let Q := fun L n =>
      HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n ∧
        n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z
    RefinedCountedBefore r Q → RefinedSameSlot r Q → StatusDomainInput r Q z →
    StatusFirstCover r Q z →
    (∀ L n, Q L n → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
      L.slot + 1 < c.slot → ∀ a i, EmittedAt r a i → a.slot = c.slot - 1 →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key c.signer) (j + 1)).node.fg.F B) →
    (∀ L n, Q L n → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
      L.slot < c.slot → ∀ B ∈ HonestBlocks r, B.root = c.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key c.signer) (j + 1)).node.fg.F B) →
    StatusCarried r Q z := by
  intro Q hC hS hDom hFirst hCoverFB hLineFB
  have hσ (L n) (hL : Q L n) := (highSourceLock_iff.mp hL.1).1.slot_ge
  have hQh (L n) (hL : Q L n) := (highSourceLock_iff.mp hL.1).2
  have hQz (L n) (hL : Q L n) := hL.2.2
  have hΔ := r.1.ΔAC_pos
  have hg (L n) (hL : Q L n) : g ≤ 4 * r.1.ΔAC * L.slot := by
    refine (g_lt_slot_start g _ (by positivity)).le.trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := hσ L n hL
    exact_mod_cast (show (g / (4 * r.1.ΔAC)).toNat + 1 ≤ L.slot by omega)
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g _ (by positivity))
  have hF' := committeeHonestHalf_low hv hD hF
  have hBA := ballotAbove_of_boundedHighSource hv hnc hD
  have hFin := statusFinalCase_of_resetFast_carry hv hnc hD hD.2.2.1.2.1.1 hF hQh
    (fun _ _ => boundedHighSource_of_resetFast) hC hS hQz hBA
  have hConf := statusConfirmNoSplit_of_support hv hnc hC hQz hBA
    (statusEventSupport_of_quorum hv hF' (fun L n hL => by have := hσ L n hL; omega)
      (honestEmitsOnce_of_run hv) optimisticQuorum_of_run)
  have hN := statusLockNoSplit_of_sources_by_comp hv hnc hC hS
    (statusCutSourceBy_resetHigh hv hnc) hQz hBA
    (fun L n hL c j hc hjz hlt l h₀ hHeld hLive hs a i hi ha has => by
        by_cases hf : L.fast = false
        · exact Or.inl (slowSource_comparable_with_live_olderLock hv hnc hD
            (highSourceLock_iff.mp hL.1).1 hf hc hjz hlt hs.le hHeld hLive (hg l j h₀))
        · have hiz :=
            (cutTime_le hv (Nat.succ_le_succ hi.le) (emittedAt_lt_length hv hc)).trans hjz
          exact Or.inr (hBA l j h₀ (hQz l j h₀) a i ha hiz (has ▸ hs))) hConf
  exact statusCarried_of_statusCast hv hnc hC hFin (statusCast_of_parts
    (statusWalkInput_of_good
      (statusAnchorGood_of_locks hv (castLockProvenance_of_valid hv) hN) hDom)
    (statusCoverInput_of_views_by hv hnc (honestViewMajority_of_drained hv hnc hD) hFirst hg hQz hBA
      hCoverFB)
    (statusReadyInput_of_lineSampled (statusLineSampled_of_drained_by hv hnc hD hC hg hLineFB)
      (statusFullRetained_of_drained hv hnc hD hAdm hC hg)))

/-- **`StatusCarried` in a drained admissible run** from the remaining named inputs. -/
theorem statusCarried_of_drained_admissible (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    (hS : RefinedSameSlot r Q)
    (hQc : StatusCutSource r Q) {σ : Nat} (hF : CommitteeHonestHalf r σ)
    (hσ : ∀ L n, Q L n → σ ≤ L.slot)
    {H : Nat} (hA : AttSourcedByLock r Q H)
    (hQh : ∀ l n, Q l n → HighAt r H l.target.root) (hH1 : 1 ≤ H) (hDom : StatusDomainInput r Q z)
    (hSlow : SlowFirstRead r Q z) (hFast : StatusFirstCountFast r Q z)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b)
    (hFB : ∀ L n, Q L n → ∀ v j s, L.slot < s → r.2.point.HonestAt v (r.2.cutTime (j + 1)) →
      ∀ a j', EmittedAt r a j' → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B) :
    StatusCarried r Q z :=
  statusCarried_of_drained_noSplit hv hnc hD hC
    (statusFinalCase_of_prior hv hnc hD.2.2.1.2.1.1 hA hQh hC hS hQz hBA)
    (castLockProvenance_of_valid hv)
    (statusLockNoSplit_of_sources hv hnc hC hS hQc hQz hBA
      (statusConfirmNoSplit_of_support hv hnc hC hQz hBA
        (statusEventSupport_of_quorum hv hF hσ (honestEmitsOnce_of_run hv)
          optimisticQuorum_of_run)))
    hDom
    (statusFirstCover_of_count (statusFirstCount_of_parts hv hnc hD hQg hH1 hQh hSlow hFast))
    hQg hQz hBA hFB
    (statusLineSampled_of_drained hv hnc hD hC hQg hFB)
    (statusFullRetained_of_drained hv hnc hD hAdm hC hQg)

/-- **The status carry step in a drained admissible run** (`StatusCarryStep`), from the same named
inputs as `statusCarried_of_drained_admissible`: the voter's cast step
(`statusCarryStep_of_cast`) with the cast assembled as there. -/
theorem statusCarryStep_of_drained_admissible (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    (hS : RefinedSameSlot r Q)
    (hQc : StatusCutSource r Q) {σ : Nat} (hF : CommitteeHonestHalf r σ)
    (hσ : ∀ L n, Q L n → σ ≤ L.slot)
    {H : Nat} (hA : AttSourcedByLock r Q H)
    (hQh : ∀ l n, Q l n → HighAt r H l.target.root) (hH1 : 1 ≤ H) (hDom : StatusDomainInput r Q z)
    (hSlow : SlowFirstRead r Q z) (hFast : StatusFirstCountFast r Q z)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b)
    (hFB : ∀ L n, Q L n → ∀ v j s, L.slot < s → r.2.point.HonestAt v (r.2.cutTime (j + 1)) →
      ∀ a j', EmittedAt r a j' → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B) :
    StatusCarryStep r Q z :=
  statusCarryStep_of_cast hv hnc (castFrameStore_of_run hv) hC (honestTargetSlot_of_run hv hnc)
    (statusFinalCase_of_prior hv hnc hD.2.2.1.2.1.1 hA hQh hC hS hQz hBA)
    (statusCast_of_parts
      (statusWalkInput_of_good (statusAnchorGood_of_locks hv (castLockProvenance_of_valid hv)
        (statusLockNoSplit_of_sources hv hnc hC hS hQc hQz hBA
          (statusConfirmNoSplit_of_support hv hnc hC hQz hBA
            (statusEventSupport_of_quorum hv hF hσ (honestEmitsOnce_of_run hv)
              optimisticQuorum_of_run)))) hDom)
      (statusCoverInput_of_views hv hnc (honestViewMajority_of_drained hv hnc hD)
        (statusFirstCover_of_count (statusFirstCount_of_parts hv hnc hD hQg hH1 hQh hSlow hFast))
        hQg hQz hBA hFB)
      (statusReadyInput_of_lineSampled (statusLineSampled_of_drained hv hnc hD hC hQg hFB)
        (statusFullRetained_of_drained hv hnc hD hAdm hC hQg)))

/-- **Every later honest ballot above a FULL or EMPTY source's beacon extends the source**, in a
drained admissible run (`statusCarry_all` from `statusCarryStep_of_drained_admissible`): for
every source `L` of `Q` with a FULL or EMPTY target and every honest ballot `c` emitted by `z`, of
a later slot and above `L`'s beacon, `c`'s target extends `L`'s target. -/
theorem statusCarry_all_of_drained_admissible (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    (hS : RefinedSameSlot r Q)
    (hQc : StatusCutSource r Q) {σ : Nat} (hF : CommitteeHonestHalf r σ)
    (hσ : ∀ L n, Q L n → σ ≤ L.slot)
    {H : Nat} (hA : AttSourcedByLock r Q H)
    (hQh : ∀ l n, Q l n → HighAt r H l.target.root) (hH1 : 1 ≤ H) (hDom : StatusDomainInput r Q z)
    (hSlow : SlowFirstRead r Q z) (hFast : StatusFirstCountFast r Q z)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b)
    (hFB : ∀ L n, Q L n → ∀ v j s, L.slot < s → r.2.point.HonestAt v (r.2.cutTime (j + 1)) →
      ∀ a j', EmittedAt r a j' → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B) :
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot < c.slot →
      BallotAbove r L.target.root c → RunExtends r L.target c.target :=
  statusCarry_all (statusCarryStep_of_drained_admissible hv hnc hD hAdm hC hS hQc hF hσ hA hQh
    hH1 hDom hSlow hFast hQg hQz hBA hFB)

end Consensus.EpbsGoldilocks

end
