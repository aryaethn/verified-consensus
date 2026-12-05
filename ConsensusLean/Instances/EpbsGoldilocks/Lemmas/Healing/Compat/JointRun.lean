module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws

/-! # Post-reset high fast locks lie on `P`'s line, in a drained run

The joint induction (`ballotAbove_of_joint`) over the high joint locks (`HighLock`, targets above
the reset height, as stock's high origins), with same-slot comparability from `NetService`
(`jointLocks_sameSlot_of_netService`). The remaining named inputs are the AC carry step under the
fault bounds (`JointCarryStep`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-! ### The FG viability of a protected line, for H's G1/G3 persistence

The consumer form: under a drain to `z`, the line of a protected beacon `P` (G1: the revealed
block; G3: the carrier) is FG-viable at every honest cut no later than `z`, from a vote for `P` and
the persistence of `P`'s line among the honest ballots cast by `z`. Both inputs are bounded by
`z`, as stock bounds its votes (`tr.time i ≤ b`,
Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:43). -/

/-- **`P` is voted by `z`**: some honest ballot of a slot at least `P`'s, emitted by `z`, targets a
descendant of `P`. -/
def LineVotedBy (r : (epbsSystem ep V).Run) (P : Beacon (Fintype.card V)) (z : Time) : Prop :=
  ∃ a j, EmittedAt r a j ∧ r.2.cutTime (j + 1) ≤ z ∧ P.slot ≤ a.slot ∧ BallotAbove r P.root a

theorem lineVotedBy_iff {P : Beacon (Fintype.card V)} {z : Time} : LineVotedBy r P z ↔
    ∃ a j, EmittedAt r a j ∧ r.2.cutTime (j + 1) ≤ z ∧ P.slot ≤ a.slot ∧
      BallotAbove r P.root a := Iff.rfl

/-- **`P`'s line persists by `z`**: every honest ballot of a slot at least `P`'s, emitted by `z`,
targets a beacon comparable with `P`. -/
def LineKeptBy (r : (epbsSystem ep V).Run) (P : Beacon (Fintype.card V)) (z : Time) : Prop :=
  ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → P.slot ≤ a.slot →
    ∀ T ∈ HonestBlocks r, T.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) T P ∨ Goldilocks.Anc (HonestBlocks r) P T

theorem lineKeptBy_iff {P : Beacon (Fintype.card V)} {z : Time} : LineKeptBy r P z ↔
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → P.slot ≤ a.slot →
      ∀ T ∈ HonestBlocks r, T.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) T P ∨ Goldilocks.Anc (HonestBlocks r) P T := Iff.rfl

/-- **`P`'s line persists by `z` among horizon-honest seats**: `LineKeptBy` for the ballots
whose signer is honest through the horizon. -/
def LineKeptByHonest (r : (epbsSystem ep V).Run) (P : Beacon (Fintype.card V)) (z : Time) :
    Prop :=
  ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
    r.2.cutTime (j + 1) ≤ z → P.slot ≤ a.slot →
    ∀ T ∈ HonestBlocks r, T.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) T P ∨ Goldilocks.Anc (HonestBlocks r) P T

theorem lineKeptByHonest_iff {P : Beacon (Fintype.card V)} {z : Time} :
    LineKeptByHonest r P z ↔
      ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
        r.2.cutTime (j + 1) ≤ z → P.slot ≤ a.slot →
        ∀ T ∈ HonestBlocks r, T.root = a.target.root →
          Goldilocks.Anc (HonestBlocks r) T P ∨ Goldilocks.Anc (HonestBlocks r) P T := Iff.rfl

/-- `LineKeptBy` restricts to the horizon-honest seats. -/
theorem LineKeptBy.honest {P : Beacon (Fintype.card V)} {z : Time} (h : LineKeptBy r P z) :
    LineKeptByHonest r P z :=
  fun a j ha _ => h a j ha

/-- **The joint carry in a drained run**: every high joint lock of slot at least `σ = slot(g) + 3`
is carried by every later honest ballot cast by `z`. -/
theorem highCarry_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g) :
    ∀ l n, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      n ≤ r.2.events.length → r.2.cutTime n ≤ z →
      ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → l.slot < b.slot →
        BallotAbove r l.target.root b := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  set σ := (g / (4 * r.1.ΔAC)).toNat + 3
  have hQg : ∀ l n, HighLock r σ (resetHeight r g) l n → g ≤ 4 * r.1.ΔAC * l.slot :=
    fun l n hl => (g_le_floor g _ (by linarith)).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast jointLock_slot_ge (highLock_iff.mp hl).1) (by linarith))
  have hS : SameSlotComparable r (HighLock r σ (resetHeight r g)) z :=
    sameSlotComparable_mono (fun l n hl => (highLock_iff.mp hl).1)
      (sameSlotComparable_iff.mpr (jointLocks_sameSlot_of_netService hv hnc hD.2.2.2.1.1 hF
        (g_le_floor g _ (by linarith))))
  intro l n hl hn hnz
  exact ballotAbove_of_joint_sources (Q := fun l n => HighLock r σ (resetHeight r g) l n ∧
      n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z) hv hnc (headRelay_of_drained hv hD)
    (countedBefore_iff.mpr fun l n hl =>
      countedBefore_iff.mp (countedBefore_high hv hF) l n hl.1) (fun l n hl => hQg l n hl.1)
    (sameSlotComparable_mono (fun l n hl => hl.1) hS)
    (resolvedRelay_of_drained hv hnc hD) (lockLineSampled_of_drained hv hD _)
    (lockCarryCore_of_step hv hnc
      (attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD hF))
      (countedHonest_high hv hF) (fun l n h hn hz => ⟨h, hn, hz⟩)
      (fun l n hl => (highLock_iff.mp hl.1).2)
      (lockCarryStep_mono (fun l n hl => ⟨(highLock_iff.mp hl.1).1, hl.2⟩)
        (jointCarryStep_iff.mp hK aR u z hD hF (g_le_floor g _ (by linarith))))) l n ⟨hl, hn, hnz⟩

/-- **A high joint lock is comparable with `P`**, from its counted ballot when it is not older
than `P` (on `P`'s line), and from a later vote for `P`, which carries it, otherwise. -/
theorem rootsComparable_high (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    (hVoted : LineVotedBy r P z) {l : Lock} {n : Nat}
    (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z)
    (hkept : ∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      jc < n → P.slot ≤ c.slot →
      ∀ T ∈ HonestBlocks r, T.root = c.target.root →
        Goldilocks.Anc (HonestBlocks r) T P ∨ Goldilocks.Anc (HonestBlocks r) P T) :
    RootsComparable r l.target.root P.root := by
  have hcoh := heldBlocks_coherent hv hnc
  have hsub := honestBlocks_subset_held (r := r)
  obtain ⟨c, jc, hjc, hc, hcs, hcl, hcH⟩ := countedBallot_joint hv hF (highLock_iff.mp hl).1
  by_cases hs : P.slot ≤ l.slot
  · obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hcl
    have hcmp := comparable_of_anc_comparable (hcoh.1.mono hsub) hRT
      (hkept c jc hc hcH hjc (hcs ▸ hs) T hT hTr)
    rw [rootsComparable_iff]
    intro X hX hXr Y hY hYr
    obtain rfl : R = X := hcoh.1 (hsub hR) hX (hRr.trans hXr.symm)
    obtain rfl : P = Y := hcoh.1 (hsub hP) hY hYr.symm
    exact hcmp.imp (fun h => h.mono hsub) (fun h => h.mono hsub)
  · obtain ⟨a, ja, ha, haz, haP, haA⟩ := hVoted
    exact rootsComparable_of_common_ballot hcoh
      (highCarry_of_drained hv hnc hD hF hK l n hl hn hnz a ja ha haz (by omega)) haA

/-- **Honest attestations above the reset height name blocks on `P`'s line** before every cut no
later than `z`: each is sourced by a high joint lock held by then (`attSourcedByLock_high`),
comparable with `P` (`rootsComparable_high`; its counted ballot is cast by `z` by a seat honest
through the horizon, so `P`'s line need only be kept among those seats). -/
theorem honestTargetsOnLine_of_drained' (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    (hVoted : LineVotedBy r P z) (hLine : LineKeptByHonest r P z) {k : Nat}
    (hk : k ≤ r.2.events.length) (hkz : r.2.cutTime k ≤ z) :
    HonestTargetsOnLineBefore r (resetHeight r g) P k := by
  refine honestTargetsOnLineBefore_of_lines (heldBlocks_coherent hv hnc)
    (attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD hF))
    fun l n hn hl => ?_
  refine rootsComparable_high hv hnc hD hP hF hK hVoted hl (hn.trans hk)
    ((cutTime_le hv hn hk).trans hkz) fun c jc hc hcH hjc hcs => ?_
  exact hLine c jc hc hcH ((cutTime_le hv (by omega) (hn.trans hk)).trans
    ((cutTime_le hv hn hk).trans hkz)) hcs

/-- `honestTargetsOnLine_of_drained'` with `P`'s line kept among all honest ballots. -/
theorem honestTargetsOnLine_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    (hVoted : LineVotedBy r P z) (hLine : LineKeptBy r P z) {k : Nat}
    (hk : k ≤ r.2.events.length) (hkz : r.2.cutTime k ≤ z) :
    HonestTargetsOnLineBefore r (resetHeight r g) P k :=
  honestTargetsOnLine_of_drained' hv hnc hD hP hF hK hVoted hLine.honest hk hkz

/-- **`P`'s line is FG-viable at every honest cut no later than `z`** (`fg_line_viable_step` with
`honestTargetsOnLine_of_drained`): for H's G1/G3 persistence. -/
theorem lineViable_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    (hVoted : LineVotedBy r P z) (hLine : LineKeptBy r P z) (k : Nat)
    (hk : k ≤ r.2.events.length) (hkz : r.2.cutTime k ≤ z) :
    ∀ v, r.2.point.HonestAt v (r.2.cutTime k) →
      let st := (Reads.atCut r v k).node.fg
      ∀ W ∈ st.tree, st.Anc st.F W → st.Anc W P → resetHeight r g + 1 ≤ (st.σ W.root).h →
        W ∈ st.toFrame.viableTree st.tree :=
  fg_line_viable_step hv hD hP k hk
    (honestTargetsOnLine_of_drained hv hnc hD hP hF hK hVoted hLine hk hkz)

/-- **The committee bound from Healthy**: every HEAD committee from slot `σ` on, with `g ≤ ts σ`,
is observed at `ts s + Δ` inside Healthy's window when that time is before the horizon, and is
then less than half faulty by the horizon (`seatHonestMajority_of_healthy`; size
`min n headSeats` by `SelValid`). -/
theorem committeeHonestHalf_of_healthy (hv : (epbsSystem ep V).Valid r) [Nonempty V] {g : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hg : g ≤ 4 * r.1.ΔAC * σ)
    (hz : ∀ s, σ ≤ s → 4 * r.1.ΔAC * s ≤ r.2.horizon → 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon) :
    CommitteeHonestHalf r σ := by
  rw [committeeHonestHalf_iff]
  intro s hs hsh
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hcard]; exact lt_min Fintype.card_pos ep.headSeats_pos)
  have hσs : 4 * r.1.ΔAC * (σ : Int) ≤ 4 * r.1.ΔAC * s :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by linarith)
  have hs0 : (0 : Int) ≤ 4 * r.1.ΔAC * s := by positivity
  have hM := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hH (s := s)
    (max_le (by linarith) (by linarith)) (hz s hs hsh)) hne
  rw [hcard] at hM
  exact hM

/-- **Every later honest ballot is on the line of an honest fast lock** (for `LineKeptBy` above
the lock): in a drained run, an honest fast lock of slot `q ≥ slot(g) + 3` on `P`'s beacon is
carried by every honest ballot of a later slot cast by `z` (`ballotAbove_of_joint`). -/
theorem lineKept_above_lock (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {L : Lock} {i : Nat} (hL : HonestFastLock r ((g / (4 * r.1.ΔAC)).toNat + 3) L i)
    (hiz : r.2.cutTime i ≤ z) (hLh : HighAt r (resetHeight r g) L.target.root)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = L.target.root) :
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → L.slot < a.slot →
      ∀ T ∈ HonestBlocks r, T.root = a.target.root → Goldilocks.Anc (HonestBlocks r) P T := by
  have hcoh := heldBlocks_coherent hv hnc
  have hsub := honestBlocks_subset_held (r := r)
  intro a j ha haz hlt T hT hTr
  obtain ⟨R, hR, hRr, T', hT', hT'r, hRT⟩ := ballotAbove_iff.mp
    (highCarry_of_drained hv hnc hD hF hK L i
      (highLock_iff.mpr ⟨jointLock_iff.mpr (Or.inl hL), hLh⟩) (honestFastLock_iff.mp hL).1 hiz
      a j ha haz hlt)
  obtain rfl : R = P := hcoh.1 (hsub hR) (hsub hP) (hRr.trans hPr.symm)
  obtain rfl : T' = T := hcoh.1 (hsub hT') (hsub hT) (hT'r.trans hTr.symm)
  exact hRT

/-- **Post-reset high fast locks lie on `P`'s line** (the carrier form `PostResetFastOnCarrier`
over the high fast locks): every honest fast lock of slot at least `σ` whose target names a block
above the reset height is comparable with `P` in every honest store, from a vote for `P` by `z`
and the persistence of `P`'s line among all honest ballots. -/
theorem postResetHighFastOnCarrier_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    (hVoted : LineVotedBy r P z) (hLine : ∀ z', LineKeptBy r P z') :
    ∀ v i w k, i ≤ r.2.events.length → r.2.cutTime i ≤ z → k ≤ r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime i) → r.2.point.HonestAt w (r.2.cutTime k) →
      ∀ l ∈ (Reads.atCut r v i).node.ac.locks, l.fast = true →
      (g / (4 * r.1.ΔAC)).toNat + 3 ≤ l.slot → HighAt r (resetHeight r g) l.target.root →
      let st := (Reads.atCut r w k).node.fg
      ∀ X ∈ st.tree, X.root = l.target.root → ∀ Y ∈ st.tree, Y.root = P.root →
        st.Anc X Y ∨ st.Anc Y X := by
  intro v i w k hi hiz hk hvi hwk l hl hf hσ hlh st X hX hXr Y hY hYr
  have hcoh := heldBlocks_coherent hv hnc
  have hheld : st.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, k, h⟩
  have hc := rootsComparable_high hv hnc hD hP hF hK hVoted
    (highLock_iff.mpr ⟨jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr ⟨hi, v, hvi, hl, hf, hσ⟩)),
      hlh⟩) hi hiz
    fun c jc hc _ _ hcs => hLine _ c jc hc le_rfl hcs
  rcases rootsComparable_iff.mp hc X (hheld hX) hXr Y (hheld hY) hYr with h | h
  · exact Or.inl (store_anc_of_held_anc hcoh h hY)
  · exact Or.inr (store_anc_of_held_anc hcoh h hX)

/-! ### The seed: a high joint lock before the drain slot -/

/-- **A high joint lock of slot below the drain slot** (the seed of H's reduction). The reset
names an honest signature at height `H + 1` at time `a`, its signer honest at the later of the
reset cut and `a` (`IsReset`). It is released at its tick (`signAt_released`) and sourced by a high
joint lock of the attest-time state (`highLock_of_release`). That lock is held at a time before
the start of slot `slot(a) + 1` (`lockSlot_lift`), so its slot is at most `slot(a)`, and
`slot(a) < drainTime a ≤ u`. -/
theorem highSeed_of_drained_held (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3)) :
    ∃ l n, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
      n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z ∧
      l.slot ≤ (aR / (4 * r.1.ΔAC)).toNat ∧ l.slot < u := by
  obtain ⟨y, k, att, hy, hs, hah, hka⟩ := hD.2.2.2.1.2.1.1
  obtain ⟨t, o, hsend, ho, hm⟩ := signAt_released hs
  have hkt {t' : Time} (he : r.2.events[k]? = some (.tick y t')) : evtTime r k = t' := by
    change r.2.cutTime (k + 1) = t'
    simp only [Model.Run.cutTime, he]; rfl
  obtain ⟨pre, post, hds, he, hw, l, hl, hQ, -⟩ :=
    highLock_of_release hv hnc (highSourceFloor_of hv hnc hD hF) hsend ho hm (by omega)
      fun he => hkt he ▸ hy
  have hta : t = aR := (hkt he).symm.trans hka
  have hjl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  refine ⟨l, k + 1, hQ, hjl, ?_, ?_⟩
  · change evtTime r k ≤ z
    rw [hka]; exact hD.2.2.2.1.2.2.1
  suffices h : l.slot ≤ (aR / (4 * r.1.ΔAC)).toNat by
    have hdr : drainTime ep r aR ≤ u := hD.2.2.2.2.1
    unfold drainTime at hdr
    exact ⟨h, by omega⟩
  have hev : r.2.events[k] = .tick y t :=
    Option.some.inj ((List.getElem?_eq_getElem hjl).symm.trans he)
  have h0 : 0 ≤ t := by
    have h := (show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)
    rw [hev] at h
    exact h.1
  have hd : (0 : Int) < 4 * r.1.ΔAC := Int.mul_pos (by decide) r.1.ΔAC_pos
  have hts : t < 4 * r.1.ΔAC * ((aR / (4 * r.1.ΔAC)).toNat + 1 : Nat) := by
    have h1 := Int.lt_ediv_add_one_mul_self aR hd
    have h2 := Int.toNat_of_nonneg (Int.ediv_nonneg (hta ▸ h0) hd.le)
    push_cast
    rw [h2, hta]
    linarith
  -- every earlier event of `y` is no later than its tick at `t`
  have hT : ∀ j < k, ∀ e, r.2.events[j]? = some e → e.node = y → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * ((aR / (4 * r.1.ΔAC)).toNat + 1 : Nat) := by
    intro j hj e hje _ _
    have hv' : r.2.ExecutionValid := hv
    have hjl' : j < r.2.events.length := hj.trans hjl
    have hk := List.pairwise_iff_getElem.mp hv'.sorted j k hjl' hjl hj
    rw [Option.some.inj ((List.getElem?_eq_getElem hjl').symm.trans hje), hev] at hk
    rcases hk with hlt | ⟨heq, -⟩
    · exact lt_trans hlt hts
    · exact heq ▸ hts
  have hLS := (Family.nodeStepOn_tickPre r (Family.lockSlot_lift _ _).toStep y he hw hts hds
    (Family.lockSlot_atCut r hv y hjl.le _ hT)).1
  exact ((AC.lockSlot_iff.mp hLS).2 l hl).1

/-- `highSeed_of_drained_held` without the cut of the seed lock. -/
theorem highSeed_of_drained_le (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3)) :
    ∃ l n, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
      l.slot ≤ (aR / (4 * r.1.ΔAC)).toNat ∧ l.slot < u :=
  let ⟨l, n, hl, _, _, hs, hu⟩ := highSeed_of_drained_held hv hnc hD hF
  ⟨l, n, hl, hs, hu⟩

/-- `highSeed_of_drained_le` without the slot bound at the signature. -/
theorem highSeed_of_drained (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3)) :
    ∃ l n, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧ l.slot < u :=
  let ⟨l, n, hl, _, _, _, hu⟩ := highSeed_of_drained_held hv hnc hD hF
  ⟨l, n, hl, hu⟩

end Consensus.EpbsGoldilocks

end
