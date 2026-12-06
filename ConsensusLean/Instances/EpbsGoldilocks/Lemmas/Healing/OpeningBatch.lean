module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.OpeningProtection
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PreBaseTip
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReadFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarryPrior
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The opening batch's evidence on the healed path

`OpeningBatchInputHeads` is the `input` of `protectedPrefixAt_batch_targets` (Healthy/ReadProtection)
for one ready reader: at the reader's regular call at `d = ts(B.slot) + 6Δ`, each pre-call lock live
at the call has an indexed origin satisfying `BatchOriginRulesHeads`, and the opening's line is
viable in the end-cut frame. `openingBatchInputHeads_of_drained` supplies it in a run drained at
the opening's slot:

* `heads` (the honest next-slot casts extend the opening) is `opening_heads_next`;
* `older` for an origin confirmed after `ts(B.slot)` at an older slot is the confirmation carry
  (`carriedOn_confLock_drained`, clause 2);
* the line's viability is `readFrame_line`, with the opening's HEAD unanimity and next-slot carry;
* the origins themselves, and the comparability of the origins confirmed at or before `ts(B.slot)`,
  are the named input `LiveLockOrigins`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: indexed origins of the reader's live locks at the opening's regular call.**
At the reader's tick at `d = ts(B.slot) + 6Δ`, every pre-call lock live at the call is below a
confirmation `w` made by a node honest at its event, before the call, which was either made after
`ts(B.slot)` at a slot older than the opening's, or is comparable with the opening; or the lock's
target is itself comparable with the opening. -/
def LiveLockOrigins (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) (y : V) : Prop :=
  let t := slotStart r B.slot + 6 * r.1.ΔAC
  ∀ j, r.2.events[j]? = some (.tick y t) →
    ∀ l ∈ (Reads.atCut r y j).node.ac.locks,
      (Family.params (Reads.atCut r y j)).slot t ≤ l.expiry →
      (∃ v i p m w, i < j ∧ r.2.point.HonestAt v (evtTime r i) ∧ ConfirmedEventAt r v i p w m ∧
        RunExtends r l.target w ∧
        ((slotStart r B.slot < evtTime r i ∧ m < B.slot) ∨
          CompatibleNodes r ⟨B.root, .pending⟩ w)) ∨
      CompatibleNodes r ⟨B.root, .pending⟩ l.target

theorem liveLockOrigins_iff {B : Beacon (Fintype.card V)} {y : V} :
    LiveLockOrigins r B y ↔
    let t := slotStart r B.slot + 6 * r.1.ΔAC
    ∀ j, r.2.events[j]? = some (.tick y t) →
      ∀ l ∈ (Reads.atCut r y j).node.ac.locks,
        (Family.params (Reads.atCut r y j)).slot t ≤ l.expiry →
        (∃ v i p m w, i < j ∧ r.2.point.HonestAt v (evtTime r i) ∧
          ConfirmedEventAt r v i p w m ∧ RunExtends r l.target w ∧
          ((slotStart r B.slot < evtTime r i ∧ m < B.slot) ∨
            CompatibleNodes r ⟨B.root, .pending⟩ w)) ∨
        CompatibleNodes r ⟨B.root, .pending⟩ l.target := Iff.rfl

/-- **The opening batch call's evidence, consumer form** (the `input` of
`protectedPrefixAt_batch_targets` for reader `y`): the floor at the deadline's end cut covers the
opening, or at the reader's regular call each live pre-call lock has an indexed origin satisfying
`BatchOriginRulesHeads`, and the opening's line is viable in the end-cut frame. -/
def OpeningBatchInputHeads (r : (epbsSystem ep V).Run) (g z : Time)
    (B : Beacon (Fintype.card V)) (y : V) : Prop :=
  let s := B.slot
  let x : Node := ⟨B.root, .pending⟩
  let t := slotStart r s + 6 * r.1.ΔAC
  let k := ((epbsSystem ep V).trace r).endCut t
  let L := Reads.atCut r y k
  let Ψ := Goldilocks.Node.frame L.node
  RunExtends r x ⟨Ψ.F.root, .pending⟩ ∨
  (∀ j e ℓ, r.2.events[j]? = some (.tick y t) →
    e.acPre = {(Reads.atCut r y j).node.ac with
      input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} →
    ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node →
    evtTime r j = t → (eventLog r y j)[0]? = some e →
    e.cut = .ac ℓ → ℓ.call = .tick →
    (∀ l ∈ (Reads.atCut r y j).node.ac.locks,
      (Family.params (Reads.atCut r y j)).slot t ≤ l.expiry →
      (∃ w, EventWithin r j w ∧ RunExtends r l.target w ∧
        BatchOriginRulesHeads r g z j s x w) ∨ CompatibleNodes r x l.target) ∧
    (B ∈ Ψ.tree ∧ ∀ C ∈ L.node.fg.tree, Ψ.Anc Ψ.F C → Ψ.Anc C B →
      C ∈ Ψ.viableTree L.node.fg.tree))

theorem openingBatchInputHeads_iff {g z : Time} {B : Beacon (Fintype.card V)} {y : V} :
    OpeningBatchInputHeads r g z B y ↔
    let s := B.slot
    let x : Node := ⟨B.root, .pending⟩
    let t := slotStart r s + 6 * r.1.ΔAC
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let Ψ := Goldilocks.Node.frame L.node
    RunExtends r x ⟨Ψ.F.root, .pending⟩ ∨
    (∀ j e ℓ, r.2.events[j]? = some (.tick y t) →
      e.acPre = {(Reads.atCut r y j).node.ac with
        input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} →
      ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node →
      evtTime r j = t → (eventLog r y j)[0]? = some e →
      e.cut = .ac ℓ → ℓ.call = .tick →
      (∀ l ∈ (Reads.atCut r y j).node.ac.locks,
        (Family.params (Reads.atCut r y j)).slot t ≤ l.expiry →
        (∃ w, EventWithin r j w ∧ RunExtends r l.target w ∧
          BatchOriginRulesHeads r g z j s x w) ∨ CompatibleNodes r x l.target) ∧
      (B ∈ Ψ.tree ∧ ∀ C ∈ L.node.fg.tree, Ψ.Anc Ψ.F C → Ψ.Anc C B →
        C ∈ Ψ.viableTree L.node.fg.tree)) := Iff.rfl

/-- **The batch half of opening protection, consumer form** (`healed_opening_batch` with
`protectedPrefixAt_batch_targets`). -/
theorem healed_opening_batch_heads (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z)
    (unanimous : OpeningHeadUnanimous r B z)
    (input : ∀ y, ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC) →
      OpeningBatchInputHeads r g z B y) :
    let d := slotStart r B.slot + 6 * r.1.ΔAC
    let x : Node := ⟨B.root, .pending⟩
    let tr := (epbsSystem ep V).trace r
    ∀ y, ReadyRead ep r y d → ProtectedPrefixAt r y (tr.endCut d) x := by
  intro d x tr y ready
  have htime := proposed_evtTime hB.1
  have hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot := by simpa only [htime] using margin
  have hdz : slotStart r B.slot + 6 * r.1.ΔAC ≤ z := by simpa only [htime] using deadline
  have hP : B ∈ HonestBlocks r :=
    honestProposal_mem_honestBlocks hclean.1 hclean.2 hB (proposed_slot_pos hB.1)
  exact protectedPrefixAt_batch_targets hclean.1 hclean.2 hD.2.2.1 hg ready
    (openingBatchInputHeads_iff.mp (input y ready)) hD.2.2.2.1.1 hdz hD.2.2.2.2.2 hB.1 hP
    ((openingHeadUnanimous_iff r B z).mp unanimous)

/-- A drain to `z` is a drain to any earlier `T` past the reset signature. -/
private theorem drainedAt_le {g aR z T : Time} {u : Nat} (hD : DrainedAt ep r g aR u z)
    (haT : aR ≤ T) (hTz : T ≤ z) : DrainedAt ep r g aR u T := by
  obtain ⟨h1, h2, h3, ⟨hnet, hR, -, -, hcatch, hrs⟩, h5, h6⟩ := hD
  obtain ⟨q, hq, hqc, hqa⟩ := post_snapshot_event_of_reset hR (resetCut_lt_of_isReset hR)
  refine ⟨h1, h2, h3, ⟨?_, hR, haT, ⟨q, hq, hqc, hqa.trans haT⟩, hcatch,
    fun y k hy hk hkT => hrs y k hy hk (hkT.trans hTz)⟩, h5, hTz.trans h6⟩
  exact ⟨hnet.deltaF,
    fun x i m hx hs y j hy hc hjT hd => hnet.message x i m hx hs y j hy hc (hjT.trans hTz) hd,
    fun x i B hx hs y j hy hc hjT hd => hnet.block x i B hx hs y j hy hc (hjT.trans hTz) hd,
    fun x i a hx hs y j hy hc hjT hd => hnet.signedRow x i a hx hs y j hy hc (hjT.trans hTz) hd⟩

/-- A slotted confirmation event is a confirmation event. -/
private theorem ConfirmedEventAt.event {v : V} {i p m : Nat} {w : Node}
    (h : ConfirmedEventAt r v i p w m) : ConfirmedEvent r v i p w := by
  obtain ⟨e, he, ℓ, hℓ, h⟩ := confirmedEventAt_iff.mp h
  refine ⟨e, he, ℓ, hℓ, ?_⟩
  rcases h with ⟨q, hq, hk, -, hs⟩ | ⟨-, U, hU, hs⟩
  · exact Or.inl ⟨q, hq, hk, hs⟩
  · exact Or.inr ⟨U, hU, hs⟩

/-- A drain at `u` gives `max g 0 + 10Δ < ts u` (the drained slot is `2k + 8` past the GST's). -/
private theorem gst_margin_of_drained {g aR z : Time} {u : Nat} (hD : DrainedAt ep r g aR u z) :
    max g 0 + 10 * r.1.ΔAC < slotStart r u := by
  have hΔ := r.1.ΔAC_pos
  have hgk := gstSlot_add_le_of_drained hD
  have hk := ep.two_le_k
  have hq0 : 0 ≤ max g 0 / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right g 0) (by linarith)
  have hmod := Int.emod_lt_of_pos (max g 0) (show (0 : Time) < 4 * r.1.ΔAC by linarith)
  have hdiv := Int.emod_add_mul_ediv (max g 0) (4 * r.1.ΔAC)
  have hslot : (((max g 0 / (4 * r.1.ΔAC)).toNat : Nat) : Time) + 2 * ep.k + 8 ≤ u := by
    exact_mod_cast hgk
  have hto : (((max g 0 / (4 * r.1.ΔAC)).toNat : Nat) : Time) = max g 0 / (4 * r.1.ΔAC) :=
    Int.toNat_of_nonneg hq0
  have hmod0 := Int.emod_nonneg (max g 0) (show (4 * r.1.ΔAC : Time) ≠ 0 by linarith)
  change max g 0 + 10 * r.1.ΔAC < 4 * r.1.ΔAC * (u : Time)
  have hkt : (2 : Time) ≤ ep.k := by exact_mod_cast hk
  nlinarith

/-- A drain at any slot is a drain at the reset's drain time. -/
private theorem drainedAt_drainTime {g aR z : Time} {u : Nat} (hD : DrainedAt ep r g aR u z) :
    DrainedAt ep r g aR (drainTime ep r aR) z := by
  obtain ⟨h1, -, h3, h4, -, h6⟩ := hD
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  have hlt := resetCut_lt_of_isReset h4.2.1
  set q := ((max g 0) / (4 * r.1.ΔAC)).toNat
  change 4 * r.1.ΔAC * ((q + 3 : Nat) : Time) < aR at hlt
  have hq : q + 3 ≤ (aR / (4 * r.1.ΔAC)).toNat := by
    have h1 : ((q + 3 : Nat) : Time) * (4 * r.1.ΔAC) ≤ aR := by
      rw [mul_comm]; exact hlt.le
    have h2 : ((q + 3 : Nat) : Int) ≤ aR / (4 * r.1.ΔAC) := (Int.le_ediv_iff_mul_le hL).mpr h1
    have h3 := Int.toNat_le_toNat h2
    rwa [Int.toNat_natCast] at h3
  have hq0 : 0 ≤ max g 0 / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right g 0) hL.le
  have hmod := Int.emod_lt_of_pos (max g 0) hL
  have hdiv := Int.emod_add_mul_ediv (max g 0) (4 * r.1.ΔAC)
  have hto : ((q : Nat) : Time) = max g 0 / (4 * r.1.ΔAC) := Int.toNat_of_nonneg hq0
  have hdt : ((q : Nat) : Time) + 3 ≤ (drainTime ep r aR : Time) := by
    unfold drainTime; push_cast
    have : ((q + 3 : Nat) : Time) ≤ ((aR / (4 * r.1.ΔAC)).toNat : Time) := by exact_mod_cast hq
    push_cast at this
    have hk : (0 : Time) ≤ ep.k := by positivity
    linarith
  refine ⟨h1, ?_, h3, h4, le_rfl, h6⟩
  have hmod0 := Int.emod_nonneg (max g 0) (show (4 * r.1.ΔAC : Time) ≠ 0 by linarith)
  nlinarith [le_max_left g 0]

/-- An honest opening cast exists, of the opening's slot, targeting the opening, cast by
`ts(B.slot) + Δ`. -/
private theorem opening_cast_of_drained (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot)
    (deadline : slotStart r B.slot + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) (unanimous : OpeningHeadUnanimous r B z) [Nonempty V] :
    ∃ a j, EmittedAt r a j ∧ a.slot = B.slot ∧ a.target = ⟨B.root, .pending⟩ ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC := by
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hs := proposed_slot_pos hB.1
  have hgk := gstSlot_add_le_of_drained hD
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g (4 * r.1.ΔAC)
    (by linarith))
  have hσ : (g / (4 * r.1.ΔAC)).toNat + 3 ≤ B.slot := by
    have h0 : (g / (4 * r.1.ΔAC)).toNat ≤ (max g 0 / (4 * r.1.ΔAC)).toNat :=
      Int.toNat_le_toNat (Int.ediv_le_ediv (by linarith) (le_max_left g 0))
    omega
  have hzH := hD.2.2.2.2.2
  have hsH : 4 * r.1.ΔAC * B.slot ≤ r.2.horizon := by
    change slotStart r B.slot ≤ _; linarith
  obtain ⟨k₀, hk₀, hk₀h⟩ := exists_honest_seat hv hF hσ hsH Fintype.card_pos
  have hmin : slotStart r (B.slot - 1) = slotStart r B.slot - 4 * r.1.ΔAC := by
    have hc : ((B.slot - 1 : Nat) : Int) = (B.slot : Int) - 1 := by omega
    simp only [slotStart, hc, mul_sub, mul_one]
  have hgp : g ≤ slotStart r (B.slot - 1) := by linarith [le_max_left g 0]
  obtain ⟨j₀, ha₀⟩ := openingCasts_of_unanimous hv hD.2.2.1 hzH hs hgp (by linarith)
    ((openingHeadUnanimous_iff r B z).mp unanimous) k₀ hk₀ hk₀h
  exact ⟨_, j₀, ha₀, rfl, rfl, (emittedAt_time hv ha₀).2⟩

/-- A target below a node comparable with `x` is comparable with `x`. -/
private theorem compatible_of_below (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {x a b : Node} (h : CompatibleNodes r x b)
    (hab : RunExtends r a b) : CompatibleNodes r x a := by
  rcases h with hxb | hbx
  · exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc hxb hab)
  · exact Or.inr (hab.trans hbx)

/-- **Named input: the reader's pre-drain lock origins are comparable with the opening.** For an
honest confirmation `w` of slot `m` with `B.slot + 1 ≤ m + k` and `m < B.slot`, made after the
reset cut and by the reset's drain time, every lock `L` of slot `m` held at the end of that event
with `L.target ⪯ w` has a target comparable with `⟨B, PENDING⟩`. (Vacuous when the opening is `k`
slots past the drain time; otherwise these are the post-reset writes of older slots before the
drain that can leave a lock still live at `ts(B.slot) + 6Δ`.) -/
def PreDrainOrigins (r : (epbsSystem ep V).Run) (g aR : Time) (B : Beacon (Fintype.card V)) :
    Prop :=
  ∀ v i p m w, r.2.point.HonestAt v (evtTime r i) → resetCut r g < evtTime r i →
    evtTime r i ≤ slotStart r (drainTime ep r aR) → B.slot + 1 ≤ m + ep.k → m < B.slot →
    SlottedConfirmation r v i p m w →
    ∀ L ∈ (Reads.atCut r v (i + 1)).node.ac.locks, L.slot = m → RunExtends r L.target w →
      CompatibleNodes r ⟨B.root, .pending⟩ L.target

theorem preDrainOrigins_iff {g aR : Time} {B : Beacon (Fintype.card V)} :
    PreDrainOrigins r g aR B ↔
    ∀ v i p m w, r.2.point.HonestAt v (evtTime r i) → resetCut r g < evtTime r i →
      evtTime r i ≤ slotStart r (drainTime ep r aR) → B.slot + 1 ≤ m + ep.k → m < B.slot →
      SlottedConfirmation r v i p m w →
      ∀ L ∈ (Reads.atCut r v (i + 1)).node.ac.locks, L.slot = m → RunExtends r L.target w →
        CompatibleNodes r ⟨B.root, .pending⟩ L.target := Iff.rfl

/-- **`LiveLockOrigins` in a drained run.** Each live lock's origin is its own slotted writer
(`lockOrigin_slotted_atCut`), of a slot `m ≥ B.slot + 1 − k` (`lockExpiry_atCut`). For
`m ≥ B.slot` it has an honest supporter of slot `m` (`confirmation_honestSupporter`), which targets
the opening for `m = B.slot` (unanimity) and extends it for `m = B.slot + 1` (`opening_heads_next`).
For `m < B.slot`, after the drain time the confirmation carry (`carriedOn_confLock_drained`,
clause 2) puts it below the honest opening casts; before the drain time it is `PreDrainOrigins`. -/
theorem liveLockOrigins_of_drained (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) (unanimous : OpeningHeadUnanimous r B z)
    {y : V} (ready : ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC))
    (pre : PreDrainOrigins r g aR B) : LiveLockOrigins r B y := by
  have hv := hclean.1
  have hnc := hclean.2
  have : Nonempty V := ⟨y⟩
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have htime := proposed_evtTime hB.1
  have margin' : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot := htime ▸ margin
  have deadline' : slotStart r B.slot + 6 * r.1.ΔAC ≤ z := htime ▸ deadline
  have hgk := gstSlot_add_le_of_drained hD
  have hDdt := drainedAt_drainTime hD
  have hdt : drainTime ep r aR ≤ B.slot := hD.2.2.2.2.1
  have carried := carriedOn_confLock_drained hv hnc hDdt hAdm (gst_margin_of_drained hDdt).le le_rfl
  obtain ⟨a₀, j₀, ha₀, ha₀s, ha₀t, ha₀z⟩ :=
    opening_cast_of_drained hclean hB margin' deadline' hD unanimous
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  intro j hev l hl hexp
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hjt : evtTime r j = slotStart r B.slot + 6 * r.1.ΔAC := by
    simp only [evtTime, Model.Run.cutTime, hev]; rfl
  have hyt : r.2.point.HonestAt y (slotStart r B.slot + 6 * r.1.ΔAC) := ready.2.2.1
  have hcj : r.2.cutTime j ≤ evtTime r j := by
    have h := cutTime_le hv (Nat.le_succ j) (Nat.succ_le_of_lt hjl)
    simpa only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hjl] using h
  have hjc : HonestCut r y j :=
    ⟨hjl.le, fun hf => hyt (r.2.point.faultyAt_mono (hjt ▸ hcj) hf)⟩
  obtain ⟨i', hi', p, w, hsc, L, hL, hLs, hlL, hLw⟩ := lockOrigin_slotted_held_atCut hv j hjc l hl
  have hil : i' < r.2.events.length := hi'.trans hjl
  have hij : evtTime r i' ≤ evtTime r j := Family.evtTime_le_evtTime hv hi'.le hjl
  have hon : r.2.point.HonestAt y (evtTime r i') :=
    fun hf => hyt (r.2.point.faultyAt_mono (hjt ▸ hij) hf)
  have hconf : ConfirmedEventAt r y i' p w l.slot := by
    obtain ⟨e, he, ℓ, hℓ, h⟩ := slottedConfirmation_iff.mp hsc
    refine confirmedEventAt_iff.mpr ⟨e, he, ℓ, hℓ, ?_⟩
    rcases h with ⟨q, hq, hk, hs, hx⟩ | ⟨hm, U, hU, hx⟩
    · exact Or.inl ⟨q, hq, hk, hs, hx⟩
    · exact Or.inr ⟨hm.symm, U, hU, hx⟩
  refine Or.inr (compatible_of_below hv hnc ?_ hlL)
  -- the lock's slot
  have hsl : l.slot < B.slot + 2 := by
    refine lock_slot_lt_of_cut hv hjl.le ?_ hl
    have hc : ((B.slot + 2 : Nat) : Time) = (B.slot : Time) + 2 := by push_cast; rfl
    change r.2.cutTime j < 4 * r.1.ΔAC * ((B.slot + 2 : Nat) : Time)
    rw [hc, mul_add]
    rw [hjt] at hcj
    change r.2.cutTime j ≤ 4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC at hcj
    linarith
  have hlo : B.slot + 1 ≤ l.slot + ep.k := by
    have h1 := (batch_regularPhase (r := r) y j B.slot).1
    have h2 := Family.lockExpiry_atCut r y j l hl
    change l.expiry ≤ l.slot + ep.k at h2
    rw [h1] at hexp
    omega
  -- the confirmation's time is in or after its slot
  have hts : slotStart r l.slot ≤ evtTime r i' := by
    obtain ⟨-, q, hq, hqm, hc⟩ := hconf.read hv
    have T := tallyRead_timing hv hil hq
    rw [hqm] at T
    change 4 * r.1.ΔAC * (l.slot : Time) ≤ _
    rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
    · linarith [(T.1 hk).1]
    · exact (T.2 hk).1
  have hiz : evtTime r i' ≤ z := hij.trans (hjt ▸ deadline')
  rcases Nat.lt_or_ge l.slot B.slot with hlt | hge
  · rcases le_or_gt (evtTime r i') (slotStart r (drainTime ep r aR)) with hpre | hpost
    · -- before the drain time
      have hrc : resetCut r g < evtTime r i' := by
        have h1 : resetCut r g < slotStart r l.slot := by
          change 4 * r.1.ΔAC * (((max g 0 / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Time) <
            4 * r.1.ΔAC * (l.slot : Time)
          have : (((max g 0 / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Time) < l.slot := by
            exact_mod_cast (show (max g 0 / (4 * r.1.ΔAC)).toNat + 3 < l.slot by omega)
          nlinarith
        linarith
      exact pre y i' p l.slot w hon hrc hpre hlo hlt hsc L hL hLs hLw
    · -- after the drain time: the confirmation carry, below the honest opening casts
      have hC := (carriedOn_iff.mp carried) y i' p w l.slot hconf hpost hiz hon trivial
      have hkz : r.2.cutTime (j₀ + 1) ≤ z := by
        change r.2.cutTime (j₀ + 1) ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC at ha₀z
        change 4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC ≤ z at deadline'
        linarith
      exact Or.inr (hLw.trans (ha₀t ▸ hC.2.1 a₀ j₀ ha₀ (ha₀s ▸ hlt) hkz))
  · -- the honest supporter of slot `l.slot ≥ B.slot`
    have hbe : max g 0 + 10 * r.1.ΔAC < evtTime r i' :=
      (gst_margin_of_drained hD).trans_le ((hmono hge).trans hts)
    obtain ⟨c, jc, -, hc, hcs, hcut, hwc⟩ :=
      confirmation_honestSupporter hv hD le_rfl hconf hbe hiz hon
    have hcz : r.2.cutTime (jc + 1) ≤ z := hcut.trans hiz
    rcases Nat.lt_or_ge l.slot (B.slot + 1) with hlt | hge'
    · have hcsB : c.slot = B.slot := by omega
      have hcl := emittedAt_lt_length hv hc
      have hct : evtTime r jc ≤ z := by
        have : r.2.cutTime (jc + 1) = evtTime r jc := by
          simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hcl]
        rw [← this]; exact hcz
      rw [emitted_opening_target hv unanimous hc hcsB hct] at hwc
      exact Or.inr (hLw.trans hwc)
    · have hcsB : c.slot = B.slot + 1 := by omega
      exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc
        (opening_heads_next hclean hB margin deadline hD hAdm unanimous c jc hc hcsB hcz)
        (hLw.trans hwc))

/-- **`PreDrainOrigins` from its two halves.** A high unvetoed pre-drain origin is below a reset
source of slot at most its own (`writtenSourceLockAt_of_parts`, given SC2's named inputs
`RegularResultMajority` and `OptimisticSelectionInputs` to the drain time), and the source is below
the honest opening cast (`resetSource_below_ballot`); the vetoed or low origins are `low`. -/
theorem preDrainOrigins_of_parts (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) (unanimous : OpeningHeadUnanimous r B z) [Nonempty V]
    (hR : RegularResultMajority r g (slotStart r (drainTime ep r aR)))
    (hO : OptimisticSelectionInputs r g (slotStart r (drainTime ep r aR)))
    (low : ∀ v i p m w, r.2.point.HonestAt v (evtTime r i) → resetCut r g < evtTime r i →
      evtTime r i ≤ slotStart r (drainTime ep r aR) → B.slot + 1 ≤ m + ep.k → m < B.slot →
      SlottedConfirmation r v i p m w →
      ¬ (UnvetoedEventAt r v i p w m ∧ HighAt r (resetHeight r g) w.root) →
      ∀ L ∈ (Reads.atCut r v (i + 1)).node.ac.locks, L.slot = m → RunExtends r L.target w →
        CompatibleNodes r ⟨B.root, .pending⟩ L.target) :
    PreDrainOrigins r g aR B := by
  have hv := hclean.1
  have hnc := hclean.2
  have hΔ := r.1.ΔAC_pos
  have htime := proposed_evtTime hB.1
  have margin' : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot := htime ▸ margin
  have deadline' : slotStart r B.slot + 6 * r.1.ΔAC ≤ z := htime ▸ deadline
  obtain ⟨a₀, j₀, ha₀, ha₀s, ha₀t, ha₀z⟩ :=
    opening_cast_of_drained hclean hB margin' deadline' hD unanimous
  have hdz : slotStart r (drainTime ep r aR) ≤ z := by
    have h : slotStart r (drainTime ep r aR) ≤ slotStart r B.slot :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hD.2.2.2.2.1) (by linarith only [hΔ])
    linarith
  intro v i' p m w hon hrc hpre hlo hlt hsc L hL hLs hLw
  by_cases hhigh : UnvetoedEventAt r v i' p w m ∧ HighAt r (resetHeight r g) w.root
  · obtain ⟨l, n, hl, hwl, hlm⟩ :=
      writtenSourceLockAt_of_parts hv hnc hdz hR hO hon hrc hpre hhigh.1 hhigh.2
    have hkz : r.2.cutTime (j₀ + 1) ≤ z := by
      change r.2.cutTime (j₀ + 1) ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC at ha₀z
      change 4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC ≤ z at deadline'
      linarith
    have hlB := resetSource_below_ballot hv hnc hD hAdm hl ha₀ hkz (by omega)
    exact Or.inr (hLw.trans (ha₀t ▸ hwl.trans hlB))
  · exact low v i' p m w hon hrc hpre hlo hlt hsc hhigh L hL hLs hLw

/-- **The opening batch's evidence in a drained run.** For a ready reader at the opening's regular
deadline, the consumer-form batch evidence holds, given the opening's HEAD unanimity and the
named input `LiveLockOrigins`. -/
theorem openingBatchInputHeads_of_drained (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) (unanimous : OpeningHeadUnanimous r B z)
    {y : V} (ready : ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC))
    (origins : LiveLockOrigins r B y) :
    OpeningBatchInputHeads r g z B y := by
  have hv := hclean.1
  have hnc := hclean.2
  have : Nonempty V := ⟨y⟩
  have hΔ := r.1.ΔAC_pos
  have htime := proposed_evtTime hB.1
  have margin' : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot := htime ▸ margin
  have deadline' : slotStart r B.slot + 6 * r.1.ΔAC ≤ z := htime ▸ deadline
  have hs := proposed_slot_pos hB.1
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hs
  have hgk := gstSlot_add_le_of_drained hD
  -- the confirmation carry from `ts(B.slot)`
  have hb : max g 0 + 10 * r.1.ΔAC ≤ slotStart r B.slot := by
    have h := gst_le_of_drained hD
    have hk := ep.two_le_k
    have hq0 : 0 ≤ max g 0 / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right g 0) (by linarith)
    have hmod := Int.emod_lt_of_pos (max g 0) (show (0 : Time) < 4 * r.1.ΔAC by linarith)
    have hdiv := Int.emod_add_mul_ediv (max g 0) (4 * r.1.ΔAC)
    have hslot : (((max g 0 / (4 * r.1.ΔAC)).toNat : Nat) : Time) + 2 * ep.k + 8 ≤ B.slot := by
      exact_mod_cast hgk
    have hto : (((max g 0 / (4 * r.1.ΔAC)).toNat : Nat) : Time) = max g 0 / (4 * r.1.ΔAC) :=
      Int.toNat_of_nonneg hq0
    change max g 0 + 10 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (B.slot : Time)
    have hkt : (2 : Time) ≤ ep.k := by exact_mod_cast hk
    nlinarith
  have carried := carriedOn_confLock_drained hv hnc hD hAdm hb le_rfl
  refine Or.inr fun j e ℓ hev _ _ hj _ _ _ => ⟨fun l hl hexp => ?_, ?_⟩
  · rcases origins j hev l hl hexp with ⟨v, i', p, m, w, hij, hon, hconf, hLw, halt⟩ | hcmp
    swap
    · exact Or.inr hcmp
    refine Or.inl ⟨w, ⟨v, i', p, hij, hon, hconf.event⟩, hLw, ⟨?_, ?_⟩⟩
    · intro _ _ _ _ _ _ _ _ k a cast slot time target
      rcases halt with ⟨hbase, hm⟩ | hcmp
      · have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
        have hiz : evtTime r i' ≤ z :=
          (Family.evtTime_le_evtTime hv hij.le hjl).trans (hj.trans_le (by linarith))
        have hka := emittedAt_lt_length hv cast
        have hkz : r.2.cutTime (k + 1) ≤ z := by
          have hc : r.2.cutTime (k + 1) = evtTime r k := by
            simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hka]
          rw [hc]; exact time
        exact Or.inr (target ▸ ((carriedOn_iff.mp carried) v i' p w m hconf hbase hiz hon
          trivial).2.1 a k cast (by omega) hkz)
      · exact hcmp
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm k a emitted slot time
      have hka := emittedAt_lt_length hv emitted
      have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
      refine opening_heads_next hclean hB margin deadline hD hAdm unanimous
        a k emitted (slot.trans hm) ?_
      have : r.2.cutTime (k + 1) = evtTime r k := by
        simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hka]
      rw [this]
      linarith
  · -- the opening's line in the end-cut frame (`readFrame_line`)
    set T : Time := slotStart r B.slot + 6 * r.1.ΔAC with hT
    have hR := hD.2.2.2.1.2.1
    obtain ⟨q, -, -, hqa⟩ := post_snapshot_event_of_reset hR (resetCut_lt_of_isReset hR)
    have haR : 0 ≤ aR := (evtTime_nonneg hv q).trans hqa
    have haT : aR ≤ T := by
      have h1 := (slotStart_drain_bounds (r := r) (ep := ep) haR).1
      have h2 : slotStart r (drainTime ep r aR) ≤ slotStart r B.slot :=
        mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hD.2.2.2.2.1) (by linarith)
      linarith
    have hDT : DrainedAt ep r g aR B.slot (4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC) :=
      drainedAt_le hD haT deadline'
    have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g (4 * r.1.ΔAC)
      (by linarith))
    have hK := jointCarryStep_of_rowSources hv hnc (g := g)
      (fun _ _ _ hdr _ => castRowSources_of_drained hv hnc hdr)
    have hσ : (g / (4 * r.1.ΔAC)).toNat + 3 ≤ B.slot := by
      have h0 : (g / (4 * r.1.ΔAC)).toNat ≤ (max g 0 / (4 * r.1.ΔAC)).toNat :=
        Int.toNat_le_toNat (Int.ediv_le_ediv (by linarith) (le_max_left g 0))
      omega
    have hzH := hD.2.2.2.2.2
    have hsH : 4 * r.1.ΔAC * B.slot ≤ r.2.horizon := by
      change slotStart r B.slot ≤ _; linarith
    obtain ⟨k₀, hk₀, hk₀h⟩ := exists_honest_seat hv hF hσ hsH Fintype.card_pos
    have hmin : slotStart r (B.slot - 1) = slotStart r B.slot - 4 * r.1.ΔAC := by
      have hc : ((B.slot - 1 : Nat) : Int) = (B.slot : Int) - 1 := by omega
      simp only [slotStart, hc, mul_sub, mul_one]
    have hgp : g ≤ slotStart r (B.slot - 1) := by linarith [le_max_left g 0]
    obtain ⟨j₀, ha₀⟩ := openingCasts_of_unanimous hv hD.2.2.1 hzH hs hgp (by linarith)
      ((openingHeadUnanimous_iff r B z).mp unanimous) k₀ hk₀ hk₀h
    have ha₀z := (emittedAt_time hv ha₀).2
    have hrefl : RunExtends r ⟨B.root, .pending⟩ ⟨B.root, .pending⟩ := ⟨B, hBH, .refl⟩
    have hNext : ∀ a j', EmittedAt r a j' → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
        a.signer ∈ r.2.sel (.c1 a.slot) → B.slot ≤ a.slot → a.slot ≤ B.slot + 1 →
        RunExtends r ⟨B.root, .pending⟩ a.target := by
      intro a j' ha _ _ hlo hhi
      have hat := (emittedAt_time hv ha).2
      have hjl := emittedAt_lt_length hv ha
      have hcut : r.2.cutTime (j' + 1) = evtTime r j' := by
        simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hjl]
      rcases Nat.lt_or_ge a.slot (B.slot + 1) with hlt | hge
      · have has : a.slot = B.slot := by omega
        rw [emitted_opening_target hv unanimous ha has (by
          rw [← hcut]; rw [has] at hat; change _ ≤ slotStart r B.slot + _ at hat; linarith)]
        exact hrefl
      · have has : a.slot = B.slot + 1 := by omega
        refine opening_heads_next hclean hB margin deadline hD hAdm unanimous a j' ha has ?_
        rw [has] at hat
        push_cast at hat
        rw [mul_add, mul_one] at hat
        change slotStart r B.slot + 6 * r.1.ΔAC ≤ z at deadline'
        change 4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC ≤ z at deadline'
        linarith
    have hVoted : LineVotedBy r B (4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC) :=
      lineVotedBy_iff.mpr ⟨_, j₀, ha₀, by linarith, le_rfl,
        ballotAbove_iff.mpr ⟨B, hBH, rfl, B, hBH, rfl, .refl⟩⟩
    obtain ⟨hFmem, hBmem, -, hline⟩ := readFrame_line hv hnc hDT le_rfl hF hK hBH hs hNext
      hVoted ha₀ ha₀z rfl rfl ready
    refine ⟨hBmem, fun C hC hFC hCB => ?_⟩
    have hCΨ : C ∈ (Goldilocks.Node.frame (localAt ep r y
        (4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC)).node).tree := by
      by_cases hne : (Goldilocks.Node.frame (localAt ep r y
          (4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC)).node).F = C
      · exact hne ▸ hFmem
      · exact (Goldilocks.Anc.mem hFC hne).2
    obtain ⟨-, h2, W, hW, hWv, hCW⟩ := hline C hCΨ hFC hCB
    have hW' : W ∈ (localAt ep r y (4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC)).node.fg.tree := by
      have h := hW
      change W ∈ (localAt ep r y (4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC)).node.fg.toFrame.tree at h
      rw [Goldilocks.Store.toFrame_tree] at h
      exact h.1
    exact ⟨hC, h2, W, hW', hWv, hCW⟩

end Consensus.EpbsGoldilocks

end
