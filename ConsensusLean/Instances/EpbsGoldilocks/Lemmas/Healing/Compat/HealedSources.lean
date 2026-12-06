module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerStatusLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusDrained
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LowFinalized
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The healed readers' sources: R's bounded reset family and the finalized floors

The source family of the healed read point (`HealthyReadPoint.healed`,
Milestones/Statements/Healing.lean:103-114): R's bounded reset family `ResetSources` (high source
locks of slot at least `slot(g) + 2`, at the reset height, held by `z`), whose refined targets are
pairwise comparable (R's status carry). Every honest reader's finalized floor `⟨F, PENDING⟩` at a
cut by `z` is below a source (`floor_refinedSource`): a justification above the reset height
carries an honest attestation sourced by a high joint lock above `F`; at most the reset height,
`F` is below every high block (G1.2), in particular the reset seed's. -/

public section

namespace Consensus.EpbsGoldilocks

open FGProjection.RunCuts (HeldBlocks)

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **R's bounded reset family**: high source locks of slot at least `slot(g) + 2` at the reset
height, held at a cut by `z` (the family of `statusCarried_of_drained_resetHigh`). -/
def ResetSources (r : (epbsSystem ep V).Run) (g z : Time) (L : Lock) (n : Nat) : Prop :=
  HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n ∧
    n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z

theorem resetSources_iff {g z : Time} {L : Lock} {n : Nat} : ResetSources r g z L n ↔
    HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n ∧
      n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z := Iff.rfl

/-- A high joint lock of the reset family held by `z` is a reset source. -/
theorem HighLock.resetSource {g z : Time} {L : Lock} {n : Nat}
    (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) L n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z) : ResetSources r g z L n :=
  ⟨(hl.mono (by omega)).highSource, hn, hnz⟩

/-- A reset source's target root names an honest block (its height witness). -/
theorem ResetSources.root (hv : (epbsSystem ep V).Valid r) {g z : Time} {L : Lock} {n : Nat}
    (hl : ResetSources r g z L n) : ∃ R ∈ HonestBlocks r, R.root = L.target.root := by
  obtain ⟨x, i, hi, hx, X, hX, hXr, -⟩ := highAt_iff.mp (highSourceLock_iff.mp hl.1).2
  exact ⟨X, store_subset_honestBlocks hv hi hx hX, hXr⟩

/-- **A node below an effective source of `Q`** (adv6 §54): below the effective target
`effTarget r l` of a lock of `Q`, which is the raw target unless that is an EMPTY node no honest
exact-target ballot had in its walk domain (then its root's PENDING node). -/
def EffSourceOf (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (x : Node) : Prop :=
  ∃ l n, Q l n ∧ RunExtends r x (effTarget r l)

theorem effSourceOf_iff {Q : Lock → Nat → Prop} {x : Node} :
    EffSourceOf r Q x ↔ ∃ l n, Q l n ∧ RunExtends r x (effTarget r l) := Iff.rfl

/-- **Comparability passes to the effective target** (it is below the raw one,
`effTarget_runExtends`): a node comparable with a lock's raw target, whose root names an honest
block, is comparable with its effective target. -/
theorem nodesComparable_effTarget (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {l : Lock} (hR : ∃ R ∈ HonestBlocks r,
      R.root = l.target.root) {x : Node} (h : NodesComparable r l.target x) :
    NodesComparable r (effTarget r l) x := by
  obtain ⟨R, hR, hRr⟩ := hR
  have he := effTarget_runExtends (r := r) (l := l) hR hRr
  rcases nodesComparable_iff.mp h with h | h
  · exact nodesComparable_iff.mpr (Or.inl (runExtends_trans he h))
  · exact nodesComparable_of_common hv hnc he h

/-- **Named input: the status carry for effective targets** (`StatusCarried` with the earlier
source's target effective, adv6 §51/§54). An earlier source of `Q` whose effective target is not
PENDING (so its raw target, a status some honest exact-target ballot chose, or one no honest
ballot named exactly) is below every honest ballot of a later source's slot cast by `z` that
counts for the later source and is above the earlier one's root. The raw form is false in the
§50 run: a presented `⟨B, EMPTY⟩` lock is not below the next slot's honest ballots on `B`'s FULL
side; its effective target `⟨B, PENDING⟩` is. -/
def EffStatusCarried (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n L' n', Q L n → Q L' n' → L.slot < L'.slot → (effTarget r L).status ≠ .pending →
    ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z → c.slot = L'.slot →
      RunExtends r L'.target c.target →
      BallotAbove r L.target.root c → RunExtends r (effTarget r L) c.target

theorem effStatusCarried_iff {Q : Lock → Nat → Prop} {z : Time} : EffStatusCarried r Q z ↔
    ∀ L n L' n', Q L n → Q L' n' → L.slot < L'.slot → (effTarget r L).status ≠ .pending →
      ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z → c.slot = L'.slot →
        RunExtends r L'.target c.target →
        BallotAbove r L.target.root c → RunExtends r (effTarget r L) c.target := Iff.rfl

/-- An effective target that is not PENDING is the raw target (a demotion is PENDING), so the raw
status carry gives the effective one. -/
theorem effStatusCarried_of_statusCarried {Q : Lock → Nat → Prop} {z : Time}
    (h : StatusCarried r Q z) : EffStatusCarried r Q z := by
  intro L n L' n' hL hL' hlt hp c j hc hjz hcs hL'c hab
  rcases effTarget_cases (r := r) (l := L) with he | ⟨he, -⟩
  · rw [he] at hp ⊢
    exact statusCarried_iff.mp h L n L' n' hL hL' hlt hp c j hc hjz hcs hL'c hab
  · rw [he] at hp; exact absurd rfl hp

/-- **`EffStatusCarried` for the reset family in a drained admissible run**, from the raw status
carry (`statusCarried_of_drained_resetHigh`). The single place where the healed sources take the
status carry: an effective carry supplied directly replaces it here. -/
theorem effStatusCarried_of_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) : EffStatusCarried r (ResetSources r g z) z :=
  effStatusCarried_of_statusCarried (statusCarried_of_drained_resetHigh hv hnc hD hAdm)

set_option backward.isDefEq.respectTransparency false in
/-- **A reader's finalized floor is below a reset source.** At a cut `j` by `z` of a node honest
then, in a run drained by `z`, `⟨F, PENDING⟩` refines the target of a source of
`ResetSources g z`: above the reset height, the justification's honest attestation is sourced by a
high joint lock whose block is above `J ⪰ F` (`attSourcedByLock_of_drained`); at most the reset
height, `F` is below every high block (`F_anc_of_hj_lt_h_of_safe`), in particular the reset seed
lock's (`highSeed_of_drained_held`). -/
theorem floor_refinedSource (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {v : V} {j : Nat} (hj : j ≤ r.2.events.length)
    (hvj : r.2.point.HonestAt v (r.2.cutTime j)) (hjz : r.2.cutTime j ≤ z) :
    EffSourceOf r (ResetSources r g z)
      ⟨(Reads.atCut r v j).node.fg.F.root, .pending⟩ := by
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hsubH := honestBlocks_subset_held (r := r)
  set S := (Reads.atCut r v j).node.fg with hS
  have hR : S.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload :=
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1
  have hheld : ∀ (w : V) (k : Nat), (Reads.atCut r w k).node.fg.tree ⊆ HeldBlocks r :=
    fun w k _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, k, h⟩
  have hSH := store_subset_honestBlocks hv hj hvj
  have hFm : S.F ∈ S.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
  have hFH : S.F ∈ HonestBlocks r := hSH hFm
  have hn0 : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  -- the floor below an honest block `P` of a reset source's target root refines that target
  have finish : ∀ {l : Lock} {n : Nat}, ResetSources r g z l n → ∀ {P : Beacon (Fintype.card V)},
      P ∈ HonestBlocks r → P.root = l.target.root → Goldilocks.Anc (HonestBlocks r) S.F P →
      EffSourceOf r (ResetSources r g z) ⟨S.F.root, .pending⟩ := by
    intro l n hl P hP hPr hFP
    refine effSourceOf_iff.mpr ⟨l, n, hl, ?_⟩
    have hxe : effTarget r l = ⟨P.root, (effTarget r l).status⟩ := by
      have hr := effTarget_root (r := r) (l := l)
      cases hlt : effTarget r l; rw [hlt] at hr; simp only [Node.mk.injEq, and_true]
      exact hr.trans hPr.symm
    rw [hxe]
    exact runExtends_pending_of_anc (honestChildBinds hv hnc) hFH hFP (effTarget r l).status
  -- fewer than `2q − n`, so fewer than `q`, validators are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V :=
      hD.2.2.1.2.1.1
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [hf])
  have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext k
      simp [Hs, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
      Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hV : Hsᶜ.ncard < 2 * (Family.params (Reads.atCut r v j)).toParams.fg.q -
      (Family.params (Reads.atCut r v j)).toParams.n := by
    rw [hc]
    change r.2.point.faultCount r.2.horizon <
      2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
    omega
  have hq : Hsᶜ.ncard < (Family.params (Reads.atCut r v j)).toParams.fg.q := by
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
    (g_le_floor g (4 * r.1.ΔAC) (by positivity))
  by_cases hhighJ : resetHeight r g + 1 ≤ S.hj
  · -- the justification is honestly attested above `H`, by a high joint lock above it
    obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ := ProtocolBlocks.J_honest_att hR hq hhighJ
    obtain ⟨j', hj', t, o, hso, ho, hom⟩ := held_att_released hv hn0 hY ha haH
    obtain ⟨l, hl, T, hT, hTr, L, hL, hLr, hTL⟩ :=
      attSourcedByLock_iff.mp (attSourcedByLock_of_drained hv hnc hD) j' _ t o hso ho haH a hom hah
    have hJm : S.J ∈ S.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hR).2.1
    have hTJ : T = S.J := hcoh.1 hT (hheld v j hJm) (hTr.trans haT)
    rw [hTJ] at hTL
    have hFJ : Goldilocks.Anc (HeldBlocks r) S.F S.J :=
      Goldilocks.Anc.mono (hheld v j) (Goldilocks.Store.cache_invariants _ _ _ _ hR).2.2.1
    obtain ⟨⟨P, hP, hPr⟩, -⟩ := refinedCountedBefore_of_run_horizon hv hF3 l (j' + 1)
      (highLock_iff.mp hl).1
    obtain rfl : P = L := hcoh.1 (hsubH hP) hL (hPr.trans hLr.symm)
    have hj1 : j' + 1 ≤ r.2.events.length := by omega
    have hj1z : r.2.cutTime (j' + 1) ≤ z := (cutTime_le hv (by omega) hj).trans hjz
    obtain ⟨y, i, t', hi, ht0, hk, hyt, hPy⟩ := hP
    have hFP : Goldilocks.Anc (HonestBlocks r) S.F P :=
      Goldilocks.Anc.mono (fun Z hZ => ⟨y, i, t', hi, ht0, hk, hyt, hZ⟩)
        (store_anc_of_held_anc hcoh (hFJ.trans hTL) hPy)
    exact finish (hl.resetSource hj1 hj1z) ⟨y, i, t', hi, ht0, hk, hyt, hPy⟩ hPr hFP
  · -- a low justification: `F` is below every high block, in particular the seed lock's
    obtain ⟨l, n, hl, hn, hnz, -, -⟩ := highSeed_of_drained_held hv hnc hD hF3
    obtain ⟨x, i', hi', hx, X, hX, hXr, hXh⟩ := highAt_iff.mp (highLock_iff.mp hl).2
    have hR₂ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x i')).1
    have hFX := Goldilocks.Anc.mono (store_subset_honestBlocks hv hi' hx)
      (ProtocolBlocks.F_anc_of_hj_lt_h_of_safe hR hR₂ hcoh (hheld v j) (hheld x i') hV
        (fun a b ha hb hav => FGProjection.RunCuts.held_atts_not_slashable r hv
          (S := HeldBlocks r) (fun _ h => h) (let ⟨Y, hY, h⟩ := ha; ⟨Y, hheld v j hY, h⟩)
          (let ⟨Y, hY, h⟩ := hb; ⟨Y, hheld x i' hY, h⟩) hav) hX (by omega))
    exact finish (hl.resetSource hn hnz) (store_subset_honestBlocks hv hi' hx hX) hXr hFX

set_option backward.isDefEq.respectTransparency false in
/-- **Reset sources' effective targets are comparable** (`nodesComparable_of_sources` with R's
derived inputs): an earlier source is carried to a later source's counted ballot
(`ballotAbove_of_boundedHighSource`, `boundedHighSource_counted`), with its effective status when
FULL or EMPTY (`EffStatusCarried`); sources of one slot by `boundedSource_sameSlot`, down to the
effective targets (`nodesComparable_effTarget`). -/
theorem resetSources_nodesComparable (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) (hSt : EffStatusCarried r (ResetSources r g z) z)
    {L L' : Lock} {n n' : Nat} (hL : ResetSources r g z L n) (hL' : ResetSources r g z L' n') :
    NodesComparable r (effTarget r L) (effTarget r L') := by
  have hΔ := r.1.ΔAC_pos
  have hgσ : g ≤ 4 * r.1.ΔAC * ((g / (4 * r.1.ΔAC)).toNat + 2 : Nat) :=
    (g_lt_slot_start g _ (by positivity)).le.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ _) (by positivity))
  have hF₂ := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ
  have hBA := ballotAbove_of_boundedHighSource hv hnc hD
  have hCB := honestChildBinds hv hnc
  have lower : ∀ {L L' : Lock} {n n' : Nat}, ResetSources r g z L n → ResetSources r g z L' n' →
      L.slot < L'.slot → NodesComparable r (effTarget r L) (effTarget r L') := by
    intro L L' n n' hL hL' hlt
    obtain ⟨-, c, j, hjn, hc, hcs, hL'c, -⟩ :=
      boundedHighSource_counted hv hnc hD hF₂ hL'.1 hL'.2.1 hL'.2.2
    have hjz : r.2.cutTime (j + 1) ≤ z :=
      (cutTime_le hv (by omega) hL'.2.1).trans hL'.2.2
    have hab := hBA L n hL hL.2.2 c j hc hjz (hcs ▸ hlt)
    have hLc : RunExtends r (effTarget r L) c.target := by
      by_cases hp : (effTarget r L).status = .pending
      · obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hab
        have h := runExtends_pending_of_anc hCB hR hRT c.target.status
        have he : effTarget r L = ⟨R.root, .pending⟩ := by
          have hr := effTarget_root (r := r) (l := L)
          cases hlt : effTarget r L; rw [hlt] at hr hp
          simp only [Node.mk.injEq] at hp ⊢; exact ⟨hr.trans hRr.symm, hp⟩
        rwa [hTr, ← he] at h
      · exact effStatusCarried_iff.mp hSt L n L' n' hL hL' hlt hp c j hc hjz hcs hL'c hab
    obtain ⟨R', hR', hR'r⟩ := hL'.root hv
    exact nodesComparable_of_common hv hnc hLc
      (runExtends_trans (effTarget_runExtends hR' hR'r) hL'c)
  rcases lt_trichotomy L.slot L'.slot with hlt | heq | hgt
  · exact lower hL hL' hlt
  · have h := boundedSource_sameSlot hv hnc hD.2.2.2.1.1 hF₂ hgσ (highSourceLock_iff.mp hL.1).1
      (highSourceLock_iff.mp hL'.1).1 hL.2.1 hL'.2.1 hL.2.2 hL'.2.2 heq
    have h' := nodesComparable_effTarget hv hnc (hL.root hv) h
    exact nodesComparable_iff.mpr (nodesComparable_iff.mp (nodesComparable_effTarget hv hnc
      (hL'.root hv) (nodesComparable_iff.mpr (nodesComparable_iff.mp h').symm))).symm
  · exact nodesComparable_iff.mpr (nodesComparable_iff.mp (lower hL' hL hgt)).symm

/-- **Nodes below effective reset sources are compatible** (`resetSources_nodesComparable`; the
`compare` input of `confirmedReads_compatible_of_sources` for
`Q := EffSourceOf r (ResetSources g z)`). -/
theorem resetSources_compatible (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) (hSt : EffStatusCarried r (ResetSources r g z) z)
    {a b : Node} (ha : EffSourceOf r (ResetSources r g z) a)
    (hb : EffSourceOf r (ResetSources r g z) b) : CompatibleNodes r a b := by
  obtain ⟨L, n, hL, haL⟩ := effSourceOf_iff.mp ha
  obtain ⟨L', n', hL', hbL'⟩ := effSourceOf_iff.mp hb
  rcases nodesComparable_iff.mp (resetSources_nodesComparable hv hnc hD hSt hL hL') with h | h
  · exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc (runExtends_trans haL h) hbL')
  · exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc haL (runExtends_trans hbL' h))

/-- **Named input: reset sources are comparable with the actual confirmation events after `d`.**
Every confirmation output `x` (`ConfirmedEvent`: a successful optimistic selection, or any regular
selection, vetoed or not) of a node honest at its event in `(d, z]` is refined-comparable with
every reset source's target. A comparability statement only; it does not place `x` below a
source. -/
def SourceEventComparable (r : (epbsSystem ep V).Run) (g z d : Time) : Prop :=
  ∀ v e p x, d < evtTime r e → evtTime r e ≤ z → r.2.point.HonestAt v (evtTime r e) →
    ConfirmedEvent r v e p x → ∀ l n, ResetSources r g z l n →
      NodesComparable r (effTarget r l) x

theorem sourceEventComparable_iff {g z d : Time} : SourceEventComparable r g z d ↔
    ∀ v e p x, d < evtTime r e → evtTime r e ≤ z → r.2.point.HonestAt v (evtTime r e) →
      ConfirmedEvent r v e p x → ∀ l n, ResetSources r g z l n →
        NodesComparable r (effTarget r l) x := Iff.rfl

/-- `ConfirmedEvent` with the slot `m` of the confirmation exposed: the regular tally's slot for a
regular result (vetoed or not), the call's slot for a successful optimistic selection. -/
def ConfirmedEventAt (r : (epbsSystem ep V).Run) (y : V) (i p : Nat) (x : Node) (m : Nat) :
    Prop :=
  ∃ e, (eventLog r y i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
  ((∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
    q.kind = .regular ∧ q.slot = m ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some x) ∨
    let sp := Family.params (Reads.atCut r y i)
    let t := evtTime r i
    let Φ := eraseFrame ℓ.frame
    sp.slot t = m ∧ ∃ U, OptimisticInput e ℓ t U ∧ Confirmation.optimisticSelect sp Φ t
      (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some x)

theorem confirmedEventAt_iff {y : V} {i p : Nat} {x : Node} {m : Nat} :
    ConfirmedEventAt r y i p x m ↔
    ∃ e, (eventLog r y i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
    ((∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
      q.kind = .regular ∧ q.slot = m ∧
        Confirmation.getConfirmation q.frame q.slot q.heads = some x) ∨
      let sp := Family.params (Reads.atCut r y i)
      let t := evtTime r i
      let Φ := eraseFrame ℓ.frame
      sp.slot t = m ∧ ∃ U, OptimisticInput e ℓ t U ∧ Confirmation.optimisticSelect sp Φ t
        (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some x) := Iff.rfl

/-- Every confirmation event has its slot. -/
theorem ConfirmedEvent.at {y : V} {i p : Nat} {x : Node} (h : ConfirmedEvent r y i p x) :
    ∃ m, ConfirmedEventAt r y i p x m := by
  obtain ⟨e, he, ℓ, hc, h | h⟩ := h
  · obtain ⟨q, hq, hk, hx⟩ := h
    exact ⟨q.slot, e, he, ℓ, hc, Or.inl ⟨q, hq, hk, rfl, hx⟩⟩
  · exact ⟨_, e, he, ℓ, hc, Or.inr ⟨rfl, h⟩⟩

/-- **Confirmations of events in `(lo, hi]` are carried to the horizon `z`, under a
per-confirmation premise `P`.** A confirmation output `x` of slot `m` (`ConfirmedEventAt`) by a
reader honest at its event in `(lo, hi]`, with `P x m`: has an honest supporter of slot `m` cast
before the event; is below every honest ballot of a later slot cast by `z`; and is comparable with
every reset source of slot at most `m`. -/
def CarriedOn (r : (epbsSystem ep V).Run) (g z lo hi : Time) (P : Node → Nat → Prop) : Prop :=
  ∀ v e p x m, ConfirmedEventAt r v e p x m →
    lo < evtTime r e → evtTime r e ≤ hi → r.2.point.HonestAt v (evtTime r e) → P x m →
    (∃ c j, EmittedAt r c j ∧ c.slot = m ∧ r.2.cutTime (j + 1) ≤ evtTime r e ∧
      RunExtends r x c.target) ∧
    (∀ c j, EmittedAt r c j → m < c.slot → r.2.cutTime (j + 1) ≤ z → RunExtends r x c.target) ∧
    (∀ l n, ResetSources r g z l n → l.slot ≤ m →
      NodesComparable r (effTarget r l) x)

theorem carriedOn_iff {g z lo hi : Time} {P : Node → Nat → Prop} :
    CarriedOn r g z lo hi P ↔
    ∀ v e p x m, ConfirmedEventAt r v e p x m →
      lo < evtTime r e → evtTime r e ≤ hi → r.2.point.HonestAt v (evtTime r e) → P x m →
      (∃ c j, EmittedAt r c j ∧ c.slot = m ∧ r.2.cutTime (j + 1) ≤ evtTime r e ∧
        RunExtends r x c.target) ∧
      (∀ c j, EmittedAt r c j → m < c.slot → r.2.cutTime (j + 1) ≤ z →
        RunExtends r x c.target) ∧
      (∀ l n, ResetSources r g z l n → l.slot ≤ m →
      NodesComparable r (effTarget r l) x) := Iff.rfl

/-- Two adjacent event windows combine. -/
theorem CarriedOn.append {g z lo mid hi : Time} {P : Node → Nat → Prop}
    (h₁ : CarriedOn r g z lo mid P) (h₂ : CarriedOn r g z mid hi P) :
    CarriedOn r g z lo hi P := by
  intro v e p x m hx hlo hhi hon hP
  by_cases he : evtTime r e ≤ mid
  · exact h₁ v e p x m hx hlo he hon hP
  · exact h₂ v e p x m hx (lt_of_not_ge he) hhi hon hP

/-- **Named input: confirmations are carried, under a per-confirmation premise `P`** (the
approved window: events in `(d, z]`, `CarriedOn`). The adversarial check (§30/§30b/§30c) finds the
clauses true with `P x m` = x's line FG-viable in each later voter's restricted walk set (P2),
and, for a regular `x` whose next-slot voters hold slow (z) locks, the anchor compatibility of
those locks with `x` (P1); both are dischargeable under `DrainedAt`. `P` is left abstract here;
its supplier fixes it. -/
def ConfirmationCarried (r : (epbsSystem ep V).Run) (g z d : Time) (P : Node → Nat → Prop) :
    Prop :=
  CarriedOn r g z d z P

theorem confirmationCarried_iff {g z d : Time} {P : Node → Nat → Prop} :
    ConfirmationCarried r g z d P ↔ CarriedOn r g z d z P := Iff.rfl

/-- **Named input: confirmations of one slot are comparable** (the shared-signer overlap): two
confirmation outputs of the same slot `m`, by readers honest at their events in `(b, z]`, both
with `P`, are comparable. Stratified by the confirmation's slot, not its event time. -/
def SameSlotConfirmationsComparable (r : (epbsSystem ep V).Run) (b z : Time)
    (P : Node → Nat → Prop) : Prop :=
  ∀ v e p x v' e' p' x' m, ConfirmedEventAt r v e p x m → ConfirmedEventAt r v' e' p' x' m →
    b < evtTime r e → evtTime r e ≤ z → r.2.point.HonestAt v (evtTime r e) → P x m →
    b < evtTime r e' → evtTime r e' ≤ z → r.2.point.HonestAt v' (evtTime r e') → P x' m →
    NodesComparable r x x'

theorem sameSlotConfirmationsComparable_iff {b z : Time} {P : Node → Nat → Prop} :
    SameSlotConfirmationsComparable r b z P ↔
    ∀ v e p x v' e' p' x' m, ConfirmedEventAt r v e p x m → ConfirmedEventAt r v' e' p' x' m →
      b < evtTime r e → evtTime r e ≤ z → r.2.point.HonestAt v (evtTime r e) → P x m →
      b < evtTime r e' → evtTime r e' ≤ z → r.2.point.HonestAt v' (evtTime r e') → P x' m →
      NodesComparable r x x' := Iff.rfl

/-- **The regular special case of `ConfirmationCarried`'s carry clause**: a regular confirmation
of slot `m` by a reader honest at its event in `(d, z]` is below every honest ballot of a later
slot cast by `z`. -/
def RegularConfirmationCarried (r : (epbsSystem ep V).Run) (d z : Time)
    (P : Node → Nat → Prop) : Prop :=
  ∀ (v : V) (e p : Nat) (en : LogEntry (Family.params (Reads.atCut r v e))) ℓ,
    (eventLog r v e)[p]? = some en → en.cut = .ac ℓ →
    ∀ q ∈ en.acPost.tallies.take (en.acPost.tallies.length - en.acPre.tallies.length),
      q.kind = .regular → ∀ x, Confirmation.getConfirmation q.frame q.slot q.heads = some x →
      d < evtTime r e → evtTime r e ≤ z → r.2.point.HonestAt v (evtTime r e) → P x q.slot →
      ∀ c j, EmittedAt r c j → q.slot < c.slot → r.2.cutTime (j + 1) ≤ z →
        RunExtends r x c.target

theorem ConfirmationCarried.regular {g z d : Time} {P : Node → Nat → Prop}
    (h : ConfirmationCarried r g z d P) : RegularConfirmationCarried r d z P :=
  fun v e p en ℓ he hc q hq hk x hx hd hz hon hP =>
    (h v e p x q.slot ⟨en, he, ℓ, hc, Or.inl ⟨q, hq, hk, rfl, hx⟩⟩ hd hz hon hP).2.1

set_option backward.isDefEq.respectTransparency false in
/-- **`SourceEventComparable` from `ConfirmationCarried`**, given its premise `P` at every
confirmation of a reader honest at its event in `(d, z]` (`hP`). A reset source of slot at most
the confirmation's slot by the comparison clause; a later one through its counted honest ballot
(`boundedHighSource_counted`), above both the source's target and, by the carry clause, the
confirmation's output. -/
theorem sourceEventComparable_of_carried (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z d : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {P : Node → Nat → Prop} (hCC : ConfirmationCarried r g z d P)
    (hP : ∀ v e p x m, ConfirmedEventAt r v e p x m → d < evtTime r e → evtTime r e ≤ z →
      r.2.point.HonestAt v (evtTime r e) → P x m) :
    SourceEventComparable r g z d := by
  have hΔ := r.1.ΔAC_pos
  have hgσ : g ≤ 4 * r.1.ΔAC * ((g / (4 * r.1.ΔAC)).toNat + 2 : Nat) :=
    (g_lt_slot_start g _ (by positivity)).le.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ _) (by positivity))
  have hF₂ := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ
  intro v e p x hd hz hon hx l n hl
  obtain ⟨m, hxm⟩ := hx.at
  obtain ⟨-, hcarry, hcmp⟩ := hCC v e p x m hxm hd hz hon (hP v e p x m hxm hd hz hon)
  by_cases hlm : l.slot ≤ m
  · exact hcmp l n hl hlm
  obtain ⟨-, c, j, hjn, hc, hcs, hlc, -⟩ :=
    boundedHighSource_counted hv hnc hD hF₂ hl.1 hl.2.1 hl.2.2
  have hjz : r.2.cutTime (j + 1) ≤ z := (cutTime_le hv (by omega) hl.2.1).trans hl.2.2
  obtain ⟨R, hR, hRr⟩ := hl.root hv
  exact nodesComparable_of_common hv hnc (runExtends_trans (effTarget_runExtends hR hRr) hlc)
    (hcarry c j hc (by omega) hjz)

/-! ### The widened source family: reset sources and post-base confirmation outputs -/

/-- **A post-base confirmation output**: the output `x` of slot `m` of a confirmation event
(`ConfirmedEventAt`) of a node honest at it, in `(b, z]`, with the premise `P x m`. -/
def ConfRecord (r : (epbsSystem ep V).Run) (b z : Time) (P : Node → Nat → Prop) (x : Node) :
    Prop :=
  ∃ v e p m, ConfirmedEventAt r v e p x m ∧ b < evtTime r e ∧ evtTime r e ≤ z ∧
    r.2.point.HonestAt v (evtTime r e) ∧ P x m

theorem confRecord_iff {b z : Time} {P : Node → Nat → Prop} {x : Node} :
    ConfRecord r b z P x ↔ ∃ v e p m, ConfirmedEventAt r v e p x m ∧ b < evtTime r e ∧
      evtTime r e ≤ z ∧ r.2.point.HonestAt v (evtTime r e) ∧ P x m := Iff.rfl

/-- **The healed readers' source family**: nodes below effective reset sources, post-base
confirmation outputs (in `(b, z]`, with `P`), and pre-base confirmation outputs (in `(b', b]`, with
`P'`). -/
def HealedQ (r : (epbsSystem ep V).Run) (g b z : Time) (P : Node → Nat → Prop) (b' : Time)
    (P' : Node → Nat → Prop) (x : Node) : Prop :=
  EffSourceOf r (ResetSources r g z) x ∨ ConfRecord r b z P x ∨ ConfRecord r b' b P' x

theorem healedQ_iff {g b z b' : Time} {P P' : Node → Nat → Prop} {x : Node} :
    HealedQ r g b z P b' P' x ↔ EffSourceOf r (ResetSources r g z) x ∨ ConfRecord r b z P x ∨
      ConfRecord r b' b P' x :=
  Iff.rfl

/-- **Named input: same-slot pre-base confirmation outputs are comparable.** A pre-base output
`x` (in `(b', b]`, with `P'`) is comparable with every output `x'` of the same slot in `(b', z]`
that has `P'` if it is at or before `b` and `P` if it is after. -/
def PreSameSlotComparable (r : (epbsSystem ep V).Run) (b' b z : Time)
    (P' P : Node → Nat → Prop) : Prop :=
  ∀ v e p x v' e' p' x' m, ConfirmedEventAt r v e p x m → ConfirmedEventAt r v' e' p' x' m →
    b' < evtTime r e → evtTime r e ≤ b → r.2.point.HonestAt v (evtTime r e) → P' x m →
    b' < evtTime r e' → evtTime r e' ≤ z → r.2.point.HonestAt v' (evtTime r e') →
    (evtTime r e' ≤ b → P' x' m) → (b < evtTime r e' → P x' m) → NodesComparable r x x'

theorem preSameSlotComparable_iff {b' b z : Time} {P' P : Node → Nat → Prop} :
    PreSameSlotComparable r b' b z P' P ↔
    ∀ v e p x v' e' p' x' m, ConfirmedEventAt r v e p x m → ConfirmedEventAt r v' e' p' x' m →
      b' < evtTime r e → evtTime r e ≤ b → r.2.point.HonestAt v (evtTime r e) → P' x m →
      b' < evtTime r e' → evtTime r e' ≤ z → r.2.point.HonestAt v' (evtTime r e') →
      (evtTime r e' ≤ b → P' x' m) → (b < evtTime r e' → P x' m) → NodesComparable r x x' :=
  Iff.rfl

/-- The carried facts of a confirmation output of slot `m` (the clauses of `CarriedOn`). -/
private def Carried (r : (epbsSystem ep V).Run) (g z : Time) (x : Node) (m e : Nat) : Prop :=
  (∃ c j, EmittedAt r c j ∧ c.slot = m ∧ r.2.cutTime (j + 1) ≤ evtTime r e ∧
      RunExtends r x c.target) ∧
    (∀ c j, EmittedAt r c j → m < c.slot → r.2.cutTime (j + 1) ≤ z → RunExtends r x c.target) ∧
    (∀ l n, ResetSources r g z l n → l.slot ≤ m →
      NodesComparable r (effTarget r l) x)

private theorem carried_of {g z lo hi : Time} {P : Node → Nat → Prop}
    (hCC : CarriedOn r g z lo hi P) {x : Node} (hx : ConfRecord r lo hi P x) :
    ∃ m e, Carried r g z x m e ∧ evtTime r e ≤ hi := by
  obtain ⟨v, e, p, m, hxm, hb, hz, hon, hP⟩ := hx
  exact ⟨m, e, hCC v e p x m hxm hb hz hon hP, hz⟩

set_option backward.isDefEq.respectTransparency false in
/-- A reset source and a carried confirmation output are comparable (the comparison clause for
sources of slot at most the confirmation's, the carry clause through a later source's counted
ballot otherwise). -/
private theorem source_carried_comparable (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {l : Lock} {n : Nat} (hl : ResetSources r g z l n) {x : Node}
    {m e : Nat} (hx : Carried r g z x m e) : NodesComparable r (effTarget r l) x := by
  have hΔ := r.1.ΔAC_pos
  have hgσ : g ≤ 4 * r.1.ΔAC * ((g / (4 * r.1.ΔAC)).toNat + 2 : Nat) :=
    (g_lt_slot_start g _ (by positivity)).le.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ _) (by positivity))
  have hF₂ := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ
  obtain ⟨-, hcarry, hcmp⟩ := hx
  by_cases hlm : l.slot ≤ m
  · exact hcmp l n hl hlm
  obtain ⟨-, c, j, hjn, hc, hcs, hlc, -⟩ :=
    boundedHighSource_counted hv hnc hD hF₂ hl.1 hl.2.1 hl.2.2
  have hjz : r.2.cutTime (j + 1) ≤ z := (cutTime_le hv (by omega) hl.2.1).trans hl.2.2
  obtain ⟨R, hR, hRr⟩ := hl.root hv
  exact nodesComparable_of_common hv hnc (runExtends_trans (effTarget_runExtends hR hRr) hlc)
    (hcarry c j hc (by omega) hjz)

/-- Two carried confirmation outputs of different slots are comparable, through the later one's
honest supporter, above the earlier one by its carry clause. -/
private theorem carried_carried_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} {x x' : Node} {m e m' e' : Nat}
    (C : Carried r g z x m e) (C' : Carried r g z x' m' e') (hz : evtTime r e ≤ z)
    (hz' : evtTime r e' ≤ z) (hne : m ≠ m') : NodesComparable r x x' := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, j, hc, hcs, hcj, hxc⟩ := C'.1
    exact nodesComparable_of_common hv hnc (C.2.1 c j hc (hcs ▸ hlt) (hcj.trans hz')) hxc
  · obtain ⟨c, j, hc, hcs, hcj, hxc⟩ := C.1
    exact nodesComparable_of_common hv hnc hxc (C'.2.1 c j hc (hcs ▸ hgt) (hcj.trans hz))

/-- **Members of the widened family are compatible** (`resetSources_compatible`,
`source_carried_comparable`, `carried_carried_comparable`, and the same-slot inputs), given the
carry on the post-base window `(b, z]` and on the pre-base window `(b', b]`. -/
theorem healedQ_compatible (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b b' : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) (hSt : EffStatusCarried r (ResetSources r g z) z)
    {P P' : Node → Nat → Prop} (hb'b : b' ≤ b) (hbz : b ≤ z) (hCC : CarriedOn r g z b z P)
    (hS : SameSlotConfirmationsComparable r b z P) (hCC' : CarriedOn r g z b' b P')
    (hS' : PreSameSlotComparable r b' b z P' P) {a a' : Node}
    (ha : HealedQ r g b z P b' P' a) (ha' : HealedQ r g b z P b' P' a') :
    CompatibleNodes r a a' := by
  have symm {x y : Node} (h : NodesComparable r x y) : NodesComparable r y x :=
    nodesComparable_iff.mpr (nodesComparable_iff.mp h).symm
  have below : ∀ {s x : Node}, EffSourceOf r (ResetSources r g z) s →
      (ConfRecord r b z P x ∨ ConfRecord r b' b P' x) → NodesComparable r s x := by
    intro s x hs hx
    have hC : ∃ m e, Carried r g z x m e := by
      rcases hx with hx | hx
      · obtain ⟨m, e, h, -⟩ := carried_of hCC hx; exact ⟨m, e, h⟩
      · obtain ⟨m, e, h, -⟩ := carried_of hCC' hx; exact ⟨m, e, h⟩
    obtain ⟨m, e, hC⟩ := hC
    obtain ⟨L, n, hL, hsL⟩ := effSourceOf_iff.mp hs
    rcases nodesComparable_iff.mp (source_carried_comparable hv hnc hD hL hC) with h | h
    · exact nodesComparable_iff.mpr (Or.inl (runExtends_trans hsL h))
    · exact nodesComparable_of_common hv hnc hsL h
  have two : ∀ {x x' : Node}, (ConfRecord r b z P x ∨ ConfRecord r b' b P' x) →
      (ConfRecord r b z P x' ∨ ConfRecord r b' b P' x') → NodesComparable r x x' := by
    intro x x' hx hx'
    rcases hx with ⟨v, e, p, m, hxm, hb, hz, hon, hP⟩ | ⟨v, e, p, m, hxm, hb, hz, hon, hP⟩ <;>
      rcases hx' with ⟨v', e', p', m', hxm', hb', hz', hon', hP'⟩ |
        ⟨v', e', p', m', hxm', hb', hz', hon', hP'⟩
    · have C := hCC v e p x m hxm hb hz hon hP
      have C' := hCC v' e' p' x' m' hxm' hb' hz' hon' hP'
      by_cases hm : m = m'
      · subst hm
        exact hS v e p x v' e' p' x' m hxm hxm' hb hz hon hP hb' hz' hon' hP'
      · exact carried_carried_comparable hv hnc C C' hz hz' hm
    · have C := hCC v e p x m hxm hb hz hon hP
      have C' := hCC' v' e' p' x' m' hxm' hb' hz' hon' hP'
      by_cases hm : m = m'
      · subst hm
        exact symm (hS' v' e' p' x' v e p x m hxm' hxm hb' hz' hon' hP'
          (lt_of_le_of_lt hb'b hb) hz hon (fun h => absurd hb (not_lt.mpr h)) fun _ => hP)
      · exact carried_carried_comparable hv hnc C C' hz (hz'.trans hbz) hm
    · have C := hCC' v e p x m hxm hb hz hon hP
      have C' := hCC v' e' p' x' m' hxm' hb' hz' hon' hP'
      by_cases hm : m = m'
      · subst hm
        exact hS' v e p x v' e' p' x' m hxm hxm' hb hz hon hP (lt_of_le_of_lt hb'b hb') hz' hon'
          (fun h => absurd hb' (not_lt.mpr h)) fun _ => hP'
      · exact carried_carried_comparable hv hnc C C' (hz.trans hbz) hz' hm
    · have C := hCC' v e p x m hxm hb hz hon hP
      have C' := hCC' v' e' p' x' m' hxm' hb' hz' hon' hP'
      by_cases hm : m = m'
      · subst hm
        exact hS' v e p x v' e' p' x' m hxm hxm' hb hz hon hP hb' (hz'.trans hbz) hon'
          (fun _ => hP') fun h => absurd hz' (not_le.mpr h)
      · exact carried_carried_comparable hv hnc C C' (hz.trans hbz) (hz'.trans hbz) hm
  rcases ha with ha | ha <;> rcases ha' with ha' | ha'
  · exact resetSources_compatible hv hnc hD hSt ha ha'
  · exact nodesComparable_iff.mp (below ha ha')
  · exact (nodesComparable_iff.mp (below ha' ha)).symm
  · exact nodesComparable_iff.mp (two ha ha')

/-- **Named input: a non-floor tip whose record predates the base is covered.** At a ready cut in
`(d, z]` whose confirmed tip is not the floor and whose record is the genesis record or was last
written at an event at or before the base `b`, the tip is below a member of the widened family. -/
def PreBaseTipCovered (r : (epbsSystem ep V).Run) (g b z d : Time) (P : Node → Nat → Prop)
    (b' : Time) (P' : Node → Nat → Prop) : Prop :=
  ∀ v i, ReadyCut r v i → d < r.2.cutTime i → r.2.cutTime i ≤ z →
    confirmedReadAtCut r v i ≠ ⟨(Reads.atCut r v i).node.fg.F.root, .pending⟩ →
    ((Reads.atCut r v i).node.ac.latestConfirmed = ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ a < i, evtTime r a ≤ b ∧ ∃ (p : Nat) (en : LogEntry (Family.params (Reads.atCut r v a))),
        (eventLog r v a)[p]? = some en ∧ ∃ ℓ, en.cut = .ac ℓ ∧
          Compat.RecordWrite en ℓ (evtTime r a) (Reads.atCut r v i).node.ac.latestConfirmed) →
    ∃ q, HealedQ r g b z P b' P' q ∧ RunExtends r (confirmedReadAtCut r v i) q

theorem preBaseTipCovered_iff {g b z d b' : Time} {P P' : Node → Nat → Prop} :
    PreBaseTipCovered r g b z d P b' P' ↔
    ∀ v i, ReadyCut r v i → d < r.2.cutTime i → r.2.cutTime i ≤ z →
      confirmedReadAtCut r v i ≠ ⟨(Reads.atCut r v i).node.fg.F.root, .pending⟩ →
      ((Reads.atCut r v i).node.ac.latestConfirmed = ⟨ep.genesisRoot, .pending⟩ ∨
        ∃ a < i, evtTime r a ≤ b ∧ ∃ (p : Nat) (en : LogEntry (Family.params (Reads.atCut r v a))),
          (eventLog r v a)[p]? = some en ∧ ∃ ℓ, en.cut = .ac ℓ ∧
            Compat.RecordWrite en ℓ (evtTime r a) (Reads.atCut r v i).node.ac.latestConfirmed) →
      ∃ q, HealedQ r g b z P b' P' q ∧ RunExtends r (confirmedReadAtCut r v i) q := Iff.rfl

/-- A record write is a confirmation event of its writer, with its slot. -/
private theorem confirmedEventAt_of_recordWrite {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))} {ℓ} (he : (eventLog r v a)[p]? = some en)
    (hc : en.cut = .ac ℓ) {x : Node} (hw : Compat.RecordWrite en ℓ (evtTime r a) x) :
    ∃ m, ConfirmedEventAt r v a p x m := by
  rcases (Compat.recordWrite_iff.mp hw).2 with ⟨U, hU, hsel, -⟩ | ⟨q, hq, hk, -, hsel, -, -⟩
  · exact ⟨_, en, he, ℓ, hc, Or.inr ⟨rfl, U, hU, hsel⟩⟩
  · exact ⟨q.slot, en, he, ℓ, hc, Or.inl ⟨q, hq, hk, rfl, hsel⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Every confirmed tip of a ready cut in `(d, z]` is below a member of the widened family**:
the floor (`floor_refinedSource`); a non-floor tip below its record
(`confirmedReadAtCut_record_or_floor`),
itself a post-base confirmation output when its last writer is after the base (with `P` there,
`hP`), or covered by `PreBaseTipCovered` otherwise. -/
theorem healedTip_covered (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b d b' : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {P P' : Node → Nat → Prop}
    (hP : ∀ v e p x m, ConfirmedEventAt r v e p x m → b < evtTime r e → evtTime r e ≤ z →
      r.2.point.HonestAt v (evtTime r e) → P x m)
    (hPre : PreBaseTipCovered r g b z d P b' P') {v : V} {i : Nat} (hvi : ReadyCut r v i)
    (hd : d < r.2.cutTime i) (hiz : r.2.cutTime i ≤ z) :
    ∃ q, HealedQ r g b z P b' P' q ∧ RunExtends r (confirmedReadAtCut r v i) q := by
  have hcut : HonestCut r v i := ⟨hvi.1, hvi.2.1⟩
  by_cases hne : confirmedReadAtCut r v i = ⟨(Reads.atCut r v i).node.fg.F.root, .pending⟩
  · refine ⟨_, Or.inl (floor_refinedSource hv hnc hD hvi.1 hvi.2.1 hiz), ?_⟩
    rw [hne]
    exact ⟨_, store_subset_honestBlocks hv hvi.1 hvi.2.1
      ((blockCorrespondence_iff.mp (blockCorrespondence_atCut r v i)).2.2.2), .refl⟩
  have hrec := ((confirmedReadAtCut_record_or_floor r v i).2.resolve_left hne)
  have hx := runExtends_of_honestCut hv hcut hrec
  rcases Compat.latestConfirmed_writer r hv v i with hg | ⟨a, hai, p, en, he, ℓ, hc, hw⟩
  · exact hPre v i hvi hd hiz hne (Or.inl hg)
  by_cases hab : evtTime r a ≤ b
  · exact hPre v i hvi hd hiz hne (Or.inr ⟨a, hai, hab, p, en, he, ℓ, hc, hw⟩)
  push Not at hab
  obtain ⟨m, hm⟩ := confirmedEventAt_of_recordWrite he hc hw
  have ht : evtTime r a ≤ r.2.cutTime i := cutTime_le hv (by omega) hvi.1
  have hon : r.2.point.HonestAt v (evtTime r a) :=
    fun hf => hvi.2.1 (r.2.point.faultyAt_mono ht hf)
  exact ⟨_, Or.inr <| Or.inl ⟨v, a, p, m, hm, hab, ht.trans hiz, hon,
    hP v a p _ m hm hab (ht.trans hiz) hon⟩, hx⟩

/-- **The healed readers agree** (the first conjunct of `HealthyReadPoint.healed`), from
`ConfirmationCarried` on `(d, z]`, its earlier segment `(b, d]` (`CarriedOn`), the same-slot
overlap from `b`, the premise `P` at every post-base confirmation, and `PreBaseTipCovered`. -/
theorem confirmedReads_compatible_of_healedQ (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b d b' : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) (hSt : EffStatusCarried r (ResetSources r g z) z)
    {P P' : Node → Nat → Prop} (hCC : ConfirmationCarried r g z d P)
    (hE : CarriedOn r g z b d P) (hS : SameSlotConfirmationsComparable r b z P)
    (hb'b : b' ≤ b) (hbd : b ≤ d) (hdz : d ≤ z) (hE' : CarriedOn r g z b' b P')
    (hS' : PreSameSlotComparable r b' b z P' P)
    (hP : ∀ v e p x m, ConfirmedEventAt r v e p x m → b < evtTime r e → evtTime r e ≤ z →
      r.2.point.HonestAt v (evtTime r e) → P x m)
    (hPre : PreBaseTipCovered r g b z d P b' P') {y w : V} {j k : Nat} (hyj : ReadyCut r y j)
    (hwk : ReadyCut r w k) (hj : d < r.2.cutTime j) (hk : d < r.2.cutTime k)
    (hjz : r.2.cutTime j ≤ z) (hkz : r.2.cutTime k ≤ z) :
    CompatibleNodes r (confirmedReadAtCut r y j) (confirmedReadAtCut r w k) := by
  obtain ⟨a, ha, hya⟩ := healedTip_covered hv hnc hD hP hPre hyj hj hjz
  obtain ⟨a', ha', hwa'⟩ := healedTip_covered hv hnc hD hP hPre hwk hk hkz
  rcases healedQ_compatible hv hnc hD hSt hb'b (hbd.trans hdz) (hE.append hCC) hS hE' hS' ha
      ha' with h | h
  · exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc (runExtends_trans hya h) hwa')
  · exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc hya (runExtends_trans hwa' h))

set_option backward.isDefEq.respectTransparency false in
/-- **The intervening-writes callback of `confirmed_forward_of_comparable_writes`.** For ready
cuts `j ≤ k` of one reader with `d < cutTime j`, `cutTime k ≤ z` and the base `b ≤ d`, every
confirmation event of the reader at `j ≤ e < k` (vetoed regular selections included) is a
post-base confirmation output, and the earlier tip is below a member of the family
(`healedTip_covered`), so they are comparable (`healedQ_compatible`). -/
theorem confirmedEvents_comparable_of_healedQ (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b d b' : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) (hSt : EffStatusCarried r (ResetSources r g z) z)
    {P P' : Node → Nat → Prop} (hCC : ConfirmationCarried r g z d P)
    (hE : CarriedOn r g z b d P) (hS : SameSlotConfirmationsComparable r b z P)
    (hb'b : b' ≤ b) (hbd : b ≤ d) (hdz : d ≤ z) (hE' : CarriedOn r g z b' b P')
    (hS' : PreSameSlotComparable r b' b z P' P)
    (hP : ∀ v e p x m, ConfirmedEventAt r v e p x m → b < evtTime r e → evtTime r e ≤ z →
      r.2.point.HonestAt v (evtTime r e) → P x m)
    (hPre : PreBaseTipCovered r g b z d P b' P')
    {v : V} {j k : Nat} (hjk : j ≤ k) (hvj : ReadyCut r v j) (hvk : ReadyCut r v k)
    (hd : d < r.2.cutTime j) (hkz : r.2.cutTime k ≤ z) :
    ∀ e, j ≤ e → e < k → ∀ p x, ConfirmedEvent r v e p x →
      NodesComparable r (confirmedReadAtCut r v j) x := by
  intro e hje hek p x hx
  have hjz : r.2.cutTime j ≤ z := (cutTime_le hv hjk hvk.1).trans hkz
  obtain ⟨a, ha, hta⟩ := healedTip_covered hv hnc hD hP hPre hvj hd hjz
  have hek' : r.2.cutTime (e + 1) ≤ r.2.cutTime k := cutTime_le hv (by omega) hvk.1
  have hde : d < evtTime r e := lt_of_lt_of_le hd
    (cutTime_le hv (by omega) (Nat.succ_le_of_lt (hek.trans_le hvk.1)))
  have hon : r.2.point.HonestAt v (evtTime r e) :=
    fun hf => hvk.2.1 (r.2.point.faultyAt_mono hek' hf)
  obtain ⟨m, hm⟩ := hx.at
  have hb : b < evtTime r e := lt_of_le_of_lt hbd hde
  have hxQ : HealedQ r g b z P b' P' x :=
    Or.inr <| Or.inl ⟨v, e, p, m, hm, hb, hek'.trans hkz, hon,
      hP v e p x m hm hb (hek'.trans hkz) hon⟩
  rcases healedQ_compatible hv hnc hD hSt hb'b (hbd.trans hdz) (hE.append hCC) hS hE' hS' ha
      hxQ with h | h
  · exact nodesComparable_iff.mpr (Or.inl (runExtends_trans hta h))
  · exact nodesComparable_of_common hv hnc hta h

end Consensus.EpbsGoldilocks

end
