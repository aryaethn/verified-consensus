module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.AcceptTime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FinalWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.FinPair
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Suppliers for the fixed-anchor final height advance

These are proof-side interfaces, not additional correctness premises. The fixed anchor is
always an input, never a proposal reselected by a supplier.
-/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  (r : (epbsSystem ep V).Run)

/-- At an actual zero-gap close, the anchor's pending node remains eligible on a
live fast path and the actual report extends the anchor, or a preceding actual
reset-honest report already advanced its height. An origin HEAD names PENDING,
not an agreement on either same-root status child. Eligibility in `AC.domain`
and the live path are tested with the close's own AC state, not inferred from
equality of beacon roots. -/
def FinalAnchorReportCover (g a z : Time) : Prop :=
  ∀ i B, HealthyRun r g → HonestProposal r i B → 0 < B.slot → B.root ≠ ep.genesisRoot →
    B ∈ HonestBlocks r → DrainedAt ep r g a B.slot z →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot →
    (∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
      e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
      v.slot = B.slot → evtTime r k ≤ z → v.target = ⟨B.root, .pending⟩) →
    ∀ y j q e ℓ,
      j < r.2.events.length → evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC →
      evtTime r j ≤ z → r.2.point.HonestAt y (evtTime r j) →
      (eventLog r y j)[q]? = some e → e.origin = .duty .attest → e.cut = .ac ℓ →
      ℓ.call = .toFG →
      (let sp := Family.params (Reads.atCut r y j)
       let Φ := eraseFrame ℓ.frame
       let A := eraseState e.acPre
       let t := evtTime r j
       let p : Node := ⟨B.root, .pending⟩
       AC.domain sp A Φ Φ.tree p ∧
       (∃ l ∈ AC.live sp A Φ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Φ p l.target) ∧
       ∃ E R, ReportEntry r y j q ℓ.frame E ∧ R ∈ ℓ.frame.tree ∧ eraseBlock R = E ∧
         Goldilocks.Anc (HonestBlocks r) B R) ∨
      ∃ x k p Φ E C,
        (k < j ∨ (x = y ∧ Earlier k p j q)) ∧
        r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) ∧
        ReportEntry r x k p Φ E ∧ C ∈ Φ.tree ∧ eraseBlock C = E ∧
        B ∈ (fgBeforeCall r x k p).tree ∧ C ∈ (fgBeforeCall r x k p).tree ∧
        Goldilocks.Anc (HonestBlocks r) B C ∧
        ((fgBeforeCall r x k p).σ B.root).h < ((fgBeforeCall r x k p).σ C.root).h

theorem finalAnchorReportCover_iff (g a z : Time) : FinalAnchorReportCover r g a z ↔
  ∀ i B, HealthyRun r g → HonestProposal r i B → 0 < B.slot → B.root ≠ ep.genesisRoot →
    B ∈ HonestBlocks r → DrainedAt ep r g a B.slot z →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot →
    (∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
      e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
      v.slot = B.slot → evtTime r k ≤ z → v.target = ⟨B.root, .pending⟩) →
    ∀ y j q e ℓ,
      j < r.2.events.length → evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC →
      evtTime r j ≤ z → r.2.point.HonestAt y (evtTime r j) →
      (eventLog r y j)[q]? = some e → e.origin = .duty .attest → e.cut = .ac ℓ →
      ℓ.call = .toFG →
      (let sp := Family.params (Reads.atCut r y j)
       let Φ := eraseFrame ℓ.frame
       let A := eraseState e.acPre
       let t := evtTime r j
       let p : Node := ⟨B.root, .pending⟩
       AC.domain sp A Φ Φ.tree p ∧
       (∃ l ∈ AC.live sp A Φ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Φ p l.target) ∧
       ∃ E R, ReportEntry r y j q ℓ.frame E ∧ R ∈ ℓ.frame.tree ∧ eraseBlock R = E ∧
         Goldilocks.Anc (HonestBlocks r) B R) ∨
      ∃ x k p Φ E C,
        (k < j ∨ (x = y ∧ Earlier k p j q)) ∧
        r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) ∧
        ReportEntry r x k p Φ E ∧ C ∈ Φ.tree ∧ eraseBlock C = E ∧
        B ∈ (fgBeforeCall r x k p).tree ∧ C ∈ (fgBeforeCall r x k p).tree ∧
        Goldilocks.Anc (HonestBlocks r) B C ∧
        ((fgBeforeCall r x k p).σ B.root).h < ((fgBeforeCall r x k p).σ C.root).h := by
  exact Iff.rfl

/-- Own acceptance at the proposal event, not acceptance by a later relay or
retry. For FULL, the parent and its binding envelope and sample must be present
at this acceptance call. EMPTY does not add a sample condition. -/
def FinalAnchorOwnAccept (g a z : Time) : Prop :=
  ∀ i B, HealthyRun r g → HonestProposal r i B → 0 < B.slot →
    ReadyRead ep r (r.2.key B.proposer) (slotStart r B.slot) →
    DrainedAt ep r g a B.slot z → slotStart r B.slot ≤ z →
    let y := r.2.key B.proposer
    AcceptAt r y i B ∧ ∃ p e o, (eventLog r y i)[p]? = some e ∧
      e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) ∧
      (B.acPayload.parentPayload ≠ none → ∃ P ∈ (fgBeforeCall r y i p).tree,
        ChildBinds P B .full ∧
        ReadyPayload P e.acPre.holds e.acPre.sampled id)

theorem finalAnchorOwnAccept_iff (g a z : Time) : FinalAnchorOwnAccept r g a z ↔
  ∀ i B, HealthyRun r g → HonestProposal r i B → 0 < B.slot →
    ReadyRead ep r (r.2.key B.proposer) (slotStart r B.slot) →
    DrainedAt ep r g a B.slot z → slotStart r B.slot ≤ z →
    let y := r.2.key B.proposer
    AcceptAt r y i B ∧ ∃ p e o, (eventLog r y i)[p]? = some e ∧
      e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) ∧
      (B.acPayload.parentPayload ≠ none → ∃ P ∈ (fgBeforeCall r y i p).tree,
        ChildBinds P B .full ∧
        ReadyPayload P e.acPre.holds e.acPre.sampled id) := by
  exact Iff.rfl

/-- The post-drain opening seeds the fixed first anchor at the reset height plus
two. The gap allows the opening height to mature under the FG timeout; the
height is read after the anchor's own proposal event. The horizon covers the
anchor's close so healed ancestry applies from the opening to the anchor. -/
def FinalAnchorSeed (g a z : Time) : Prop :=
  ∀ j Q i B, HealthyRun r g → DrainedAt ep r g a Q.slot z →
    HonestProposal r j Q → 0 < Q.slot → max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot →
    HonestProposal r i B → Q.slot + ep.timeout ≤ B.slot → slotStart r B.slot + 6 * r.1.ΔAC ≤ z →
    let y := r.2.key B.proposer
    AcceptAt r y i B → resetHeight r g + 2 ≤ ((Reads.atCut r y (i + 1)).node.fg.σ B.root).h

theorem finalAnchorSeed_iff (g a z : Time) : FinalAnchorSeed r g a z ↔
  ∀ j Q i B, HealthyRun r g → DrainedAt ep r g a Q.slot z →
    HonestProposal r j Q → 0 < Q.slot → max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot →
    HonestProposal r i B → Q.slot + ep.timeout ≤ B.slot → slotStart r B.slot + 6 * r.1.ΔAC ≤ z →
    let y := r.2.key B.proposer
    AcceptAt r y i B → resetHeight r g + 2 ≤ ((Reads.atCut r y (i + 1)).node.fg.σ B.root).h := by
  exact Iff.rfl

open Blocks in
/-- The heal budget places an actual drained opening a full FG timeout before
the already selected first anchor. The final window itself is not reselected. -/
theorem final_opening_before_anchor (healing : ACHealing ep V) {X : ℕ+} {g z : Time} {s : Nat}
    (htimeout : 3 * ep.fgSlots ≤ ep.timeout) (run : HealthyRun r g)
    (hp : let S := epbsSystem ep V; let K := epbsContract ep
      S.prog (epbsProgress ep V) K .final X (S.ready K g r) r.2.horizon r)
    (hs : (epbsSystem ep V).heal (epbsContract ep) .final X g r < slotStart r s)
    (hlast : slotStart r (s + 3 * ep.fgSlots) + r.1.ΔAC ≤ z) (hz : z ≤ r.2.horizon) :
    ∃ a j Q, HonestProposal r j Q ∧ 0 < Q.slot ∧
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot ∧ Q.slot + ep.timeout ≤ s ∧
      DrainedAt ep r g a Q.slot z ∧ DrainedAt ep r g a s z := by
  let Δ := r.1.ΔAC
  let L := 4 * Δ
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hL : 0 < L := Int.mul_pos (by decide) hΔ
  have mono {u v : Nat} (h : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) hL.le
  have hsz : slotStart r s + Δ ≤ z :=
    (add_le_add_left (mono (Nat.le_add_right _ _)) Δ).trans hlast
  let S := epbsSystem ep V
  let K := epbsContract ep
  let ready := S.ready K g r
  let heal := S.heal K .available X g r
  have hs' : heal < slotStart r s := hs
  have hzh : heal ≤ r.2.horizon := by linarith only [hs', hsz, hz, hΔ]
  have hprog := finalProg_to_available hp hs (hlast.trans hz)
  obtain ⟨a, ha, hab, _, hdr, _⟩ :=
    healing.reset r g .available X (Or.inl rfl) htimeout run hprog hzh
  have ha0 : 0 ≤ a := by
    obtain ⟨⟨_, i, _, _, ⟨_, hi, _⟩, _, rfl⟩, _⟩ := ha
    exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r run.1.1).cutTime_mono
      0 (i + 1) (Nat.zero_le _) hi
  have hround : slotStart r (drainTime ep r a) ≤ a + (8 * (ep.k : Time) + 20) * Δ := by
    change L * (((a / L).toNat + 2 * ep.k + 5 : Nat) : Time) ≤ _
    push_cast
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg ha0 hL.le)]
    nlinarith only [Int.emod_add_mul_ediv a L, Int.emod_nonneg a hL.ne', show L = 4 * Δ from rfl]
  have hready : ready = max g 0 + 19 * Δ + 1 := rfl
  have hready0 : 0 ≤ ready := by linarith only [hready, le_max_right g 0, hΔ]
  let q := max (max ready 0) (slotStart r (drainTime ep r a) - 1)
  have hbudget : q + ((X : Nat) + ep.timeout : Nat) * L ≤ heal + L := by
    have hcoeff : (resetCoeff ep X : Time) =
        32 * (ep.k : Time) + 24 * ep.timeout + 40 * (X : Nat) + 40 := by
      unfold resetCoeff
      push_cast
      ring
    change a ≤ ready + (resetCoeff ep X : Time) * Δ at hab
    rw [hcoeff] at hab
    have hheal : heal = max g 0 +
        ((40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75 : Nat) : Time) * Δ := rfl
    change max (max ready 0) (slotStart r (drainTime ep r a) - 1) + _ ≤ _
    rw [max_eq_left hready0, ← max_add_add_right, hheal]
    push_cast
    refine max_le ?_ ?_
    · have hΔ1 : (1 : Time) ≤ Δ := hΔ
      nlinarith only [hready, hΔ1, mul_nonneg (Int.natCast_nonneg ep.k) hΔ.le,
        mul_nonneg (Int.natCast_nonneg ep.timeout) hΔ.le,
        mul_nonneg (Int.natCast_nonneg (X : Nat)) hΔ.le, show L = 4 * Δ from rfl]
    · nlinarith only [hround, hab, hready, show L = 4 * Δ from rfl]
  have hfit : q + (X : Time) * L ≤ heal := by
    have hT : (1 : Time) ≤ ep.timeout :=
      Int.ofNat_le.mpr (show (1 : Nat) ≤ ep.timeout by have := ep.two_le_fgSlots; omega)
    push_cast at hbudget
    linarith only [hbudget, mul_le_mul_of_nonneg_right hT hL.le]
  obtain ⟨u, hafter, hup, hdu⟩ := exists_ready_proposer_slot_of_nonfinal_prog
    (Or.inl rfl) hprog (le_max_left _ _) hfit (hfit.trans hzh)
  have hmin : drainTime ep r a ≤ u := by
    by_contra! h
    have htime := Int.le_of_sub_one_lt ((le_max_right (max ready 0) _).trans_lt hafter)
    have hlt : slotStart r u < slotStart r (drainTime ep r a) :=
      mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr h) hL
    exact hlt.not_ge htime
  have hsep : u + ep.timeout ≤ s := by
    have hlt : ((u + ep.timeout : Nat) : Time) * L < (s + 1 : Time) * L := by
      change L * (u : Time) ≤ q + (X : Time) * L at hup
      change heal < L * (s : Time) at hs'
      push_cast at hbudget ⊢
      linarith only [hup, hbudget, hs']
    exact Nat.lt_succ_iff.mp (by exact_mod_cast lt_of_mul_lt_mul_right hlt hL.le)
  have hus : u ≤ s := (Nat.le_add_right _ _).trans hsep
  have hu : max g 0 + 4 * Δ ≤ slotStart r u := by
    have hq : max ready 0 ≤ q := le_max_left _ _
    linarith only [hready, (le_max_left ready 0).trans hq, hafter, hΔ]
  have hu0 : 0 < u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, slotStart, Nat.cast_zero, mul_zero] at hu
    linarith only [hu, le_max_right g 0, hΔ]
  have huz : slotStart r u + Δ ≤ z := (add_le_add_left (mono hus) Δ).trans hsz
  obtain ⟨⟨k, hk⟩, hkeys⟩ := hdu
  obtain ⟨hreadyk, hhonest⟩ := hkeys k hk
  have hlook : slotStart r u + Δ ≤ r.2.horizon := huz.trans hz
  have huH : slotStart r u ≤ r.2.horizon := by linarith only [hlook, hΔ]
  have hut0 : 0 ≤ slotStart r u := by linarith only [hu, le_max_right g 0, hΔ]
  obtain ⟨j, Q, hprop, hkey, hQu⟩ := exists_proposed_of_ready
    hu0 hk run.1.1 ⟨hut0, huH, hreadyk⟩
  have hQ : HonestProposal r j Q := by
    refine ⟨hprop, ?_⟩
    change r.2.point.HonestAt (r.2.key k) (min (slotStart r u + Δ) r.2.horizon) at hhonest
    simpa only [hkey, hQu, min_eq_left hlook] using hhonest
  refine ⟨a, j, Q, hQ, hQu ▸ hu0, hQu ▸ hu, hQu ▸ hsep, ?_, ?_⟩
  · exact hdr _ z (hQu ▸ hmin) (by rw [hQu]; linarith only [huz, hΔ]) hz
  · exact hdr _ z (hmin.trans hus) (by linarith only [hsz, hΔ]) hz

/-- Seed the actual first anchor of the selected final window and retain its
drained reset for the later height-advance steps. -/
theorem final_anchor_seed_of_heal (healing : ACHealing ep V) {X : ℕ+} {g z : Time} {i B}
    (htimeout : 3 * ep.fgSlots ≤ ep.timeout) (run : HealthyRun r g)
    (hp : let S := epbsSystem ep V; let K := epbsContract ep
      S.prog (epbsProgress ep V) K .final X (S.ready K g r) r.2.horizon r)
    (hs : (epbsSystem ep V).heal (epbsContract ep) .final X g r < slotStart r B.slot)
    (hlast : slotStart r (B.slot + 3 * ep.fgSlots) + r.1.ΔAC ≤ z) (hz : z ≤ r.2.horizon)
    (seed : ∀ a, FinalAnchorSeed r g a z)
    (hB : HonestProposal r i B) (haccept : AcceptAt r (r.2.key B.proposer) i B) :
    ∃ a, DrainedAt ep r g a B.slot z ∧
      resetHeight r g + 2 ≤ ((Reads.atCut r (r.2.key B.proposer) (i + 1)).node.fg.σ B.root).h := by
  obtain ⟨a, j, Q, hQ, hpos, hready, hgap, hQdr, hBdr⟩ :=
    final_opening_before_anchor r healing htimeout run hp hs hlast hz
  have hle : slotStart r (B.slot + 2) ≤ slotStart r (B.slot + 3 * ep.fgSlots) :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by have := ep.two_le_fgSlots; omega))
      (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)
  have hBz : slotStart r B.slot + 6 * r.1.ΔAC ≤ z := by
    unfold slotStart at hle hlast ⊢
    push_cast at hle hlast
    linarith only [hle, hlast, r.1.ΔAC_pos]
  exact ⟨a, hBdr, (finalAnchorSeed_iff r g a z).mp (seed a)
    j Q i B run hQdr hQ hpos hready hB hgap hBz haccept⟩

/-- A post-drain report above `h` crosses the actual parent of the later
proposal. Height transfers to every honest holder of that parent. -/
def FinalCrossedParent (g a z : Time) : Prop :=
  ∀ u x j q Φ E C h i B, HealthyRun r g → DrainedAt ep r g a u z →
    r.2.point.HonestAt x (evtTime r j) → ReportEntry r x j q Φ E →
    C ∈ Φ.tree → eraseBlock C = E → C ∈ (fgBeforeCall r x j q).tree →
    slotStart r u ≤ evtTime r j → h < ((fgBeforeCall r x j q).σ C.root).h →
    HonestProposal r i B → evtTime r j + r.1.ΔAC ≤ slotStart r B.slot →
    slotStart r B.slot ≤ z →
    ∃ P ∈ HonestBlocks r, B.parent = some P.root ∧ Goldilocks.Anc (HonestBlocks r) C P ∧
      ∀ y k t, k ≤ r.2.events.length → 0 ≤ t → (∀ n < k, evtTime r n ≤ t) →
        r.2.point.HonestAt y t → P ∈ (Reads.atCut r y k).node.fg.tree →
        h < ((Reads.atCut r y k).node.fg.σ P.root).h

theorem finalCrossedParent_iff (g a z : Time) : FinalCrossedParent r g a z ↔
  ∀ u x j q Φ E C h i B, HealthyRun r g → DrainedAt ep r g a u z →
    r.2.point.HonestAt x (evtTime r j) → ReportEntry r x j q Φ E →
    C ∈ Φ.tree → eraseBlock C = E → C ∈ (fgBeforeCall r x j q).tree →
    slotStart r u ≤ evtTime r j → h < ((fgBeforeCall r x j q).σ C.root).h →
    HonestProposal r i B → evtTime r j + r.1.ΔAC ≤ slotStart r B.slot →
    slotStart r B.slot ≤ z →
    ∃ P ∈ HonestBlocks r, B.parent = some P.root ∧ Goldilocks.Anc (HonestBlocks r) C P ∧
      ∀ y k t, k ≤ r.2.events.length → 0 ≤ t → (∀ n < k, evtTime r n ≤ t) →
        r.2.point.HonestAt y t → P ∈ (Reads.atCut r y k).node.fg.tree →
        h < ((Reads.atCut r y k).node.fg.σ P.root).h := by
  exact Iff.rfl

/-- The post-drain opening fixes the target of all honest HEADs for its slot. -/
structure FinalOpeningHeads (g a z : Time) : Prop where
  supply : ∀ i Q, HealthyRun r g → DrainedAt ep r g a Q.slot z → HonestProposal r i Q →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot → slotStart r Q.slot ≤ z →
    ∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
      e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
      v.slot = Q.slot → evtTime r k ≤ z → v.target = ⟨Q.root, .pending⟩

open Goldilocks in
/-- The old reset origin is below the unanimous opening and bounds its height. -/
structure FinalOpeningOrigin (g a z : Time) : Prop where
  supply : ∀ i Q, HealthyRun r g → DrainedAt ep r g a Q.slot z → HonestProposal r i Q →
    Q ∈ HonestBlocks r →
    (∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
      e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
      v.slot = Q.slot → evtTime r k ≤ z → v.target = ⟨Q.root, .pending⟩) →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot → slotStart r Q.slot + r.1.ΔAC ≤ z →
    ∀ x k att O, r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) →
      SignAt r x k att → evtTime r k = a → evtTime r k < slotStart r Q.slot →
      O ∈ (Reads.atCut r x (k + 1)).node.fg.tree → O.root = att.T →
      ((Reads.atCut r x (k + 1)).node.fg.σ O.root).h = resetHeight r g + 1 →
      Goldilocks.Anc (HonestBlocks r) O Q ∧
      ∀ y j, HonestCut r y j → r.2.cutTime j ≤ z → Q ∈ (Reads.atCut r y j).node.fg.tree →
        resetHeight r g + 1 ≤ ((Reads.atCut r y j).node.fg.σ Q.root).h

/-- The opening line covers high targets through the indexed horizon. -/
structure FinalOpeningLine (g a z : Time) : Prop where
  supply : ∀ j Q, HealthyRun r g → DrainedAt ep r g a Q.slot z → HonestProposal r j Q →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot →
    ∀ K ≤ r.2.events.length, r.2.cutTime K ≤ z → HighTargetsOnLine r (resetHeight r g) Q K

open Goldilocks in
/-- A same-height report yields a signature for the carrier's entry. A refusal
due to an earlier higher signature cannot name a different entry at that height:
its writer is comparable with the carrier and its finality entry is below it. -/
theorem final_report_row {H K : Nat} {Q E S : Beacon (Fintype.card V)}
    {Φ x i p c}
    (cover : HighTargetsOnLine r H Q K)
    (hx : r.2.point.HonestAt x r.2.horizon) (report : ReportEntry r x i p Φ S)
    (hiK : i < K) (hic : i < c) (hc : c ≤ r.2.events.length)
    (hQ : Q ∈ (Reads.atCut r x c).node.fg.tree)
    (hE : E ∈ (Reads.atCut r x c).node.fg.tree) (hEQ : (Reads.atCut r x c).node.fg.Anc E Q) :
    let σ := (Reads.atCut r x c).node.fg.σ E.root
    σ.Th = E.root → H < σ.h →
    let fg := fgBeforeCall r x i p
    (fg.σ (fg.σ S.root).Th).h = σ.h → (fg.σ (fg.σ S.root).Th).Th = E.root →
    ∃ k ≤ i, ∃ row, SignAt r x k row ∧ row.h = σ.h ∧ row.T = E.root := by
  intro σ hroot hhigh fg hheight htarget
  let st := (Reads.atCut r x c).node.fg
  have hr := reachable_atCut (r := r) x c
  have comparable {k row X} (hk : k ≤ i) (hs : SignAt r x k row) (h : H < row.h)
      (hX : X ∈ st.tree) (hXr : X.root = row.T) : st.Anc X Q ∨ st.Anc Q X := by
    obtain ⟨t, o, hsend, hrelease, hmsg⟩ := signAt_released hs
    exact (highTargetsOnLine_iff r H Q K).mp cover k (hk.trans_lt hiK) x t o hsend hrelease
      hx row hmsg h x c hc X hX hXr Q hQ rfl
  rcases report_row_or_higher report with
    ⟨k, hk, row, hs, hh, hT⟩ | ⟨T, hn, k, hk, row, hs, hf, hh⟩
  · exact ⟨k, hk, row, hs, hh.trans hheight, hT.trans htarget⟩
  · obtain ⟨q, J, hJ, X, hX, hXr, _, hJX, hJr, hJh, hJs⟩ := signAt_fin_entry hs hf
    obtain ⟨sub, same⟩ := fgBeforeCall_sub_atCut (r := r) (y := x) (q := q) (hk.trans hic)
    have eq := entry_eq_of_below_comparable hr hE (sub hJ) hQ hEQ (hJX.mono sub) hroot
      ((congrArg FG.ChainState.Th (same J hJ)).trans hJs)
      ((congrArg FG.ChainState.h (same J hJ)).trans (hJh.trans hheight))
      (comparable hk.le hs (hhigh.trans (hheight ▸ hh)) (sub hX) hXr)
    exact (hn (hJr.symm.trans ((congrArg Block.root eq).trans htarget.symm))).elim

open Goldilocks in
/-- The first seed gives height at least `H+2`. If the previous height was
justified, it is therefore above `H` and the real signature includes its pair. -/
theorem final_report_normal {H K : Nat} {Q E S : Beacon (Fintype.card V)}
    {Φ x i p c} (cover : HighTargetsOnLine r H Q K)
    (hx : r.2.point.HonestAt x r.2.horizon) (report : ReportEntry r x i p Φ S)
    (hiK : i < K) (hic : i < c) (hc : c ≤ r.2.events.length)
    (hQ : Q ∈ (Reads.atCut r x c).node.fg.tree)
    (hE : E ∈ (Reads.atCut r x c).node.fg.tree) (hEQ : (Reads.atCut r x c).node.fg.Anc E Q) :
    let σ := (Reads.atCut r x c).node.fg.σ E.root
    σ.Th = E.root → H + 2 ≤ σ.h →
    let fg := fgBeforeCall r x i p
    (fg.σ (fg.σ S.root).Th).h = σ.h → (fg.σ (fg.σ S.root).Th).Th = E.root →
    ∃ k ≤ i, ∃ row, SignAt r x k row ∧ row.h = σ.h ∧ row.T = σ.Th ∧
      row.val = (Reads.atCut r x k).key ∧ row.timeout = false ∧
      (σ.previousHeightJustified → row.fin = some (σ.hj, σ.J)) := by
  intro σ hroot hseed fg hheight htarget
  have hhigh : H < σ.h := by omega
  obtain ⟨k, hk, row, hs, hh, hT⟩ :=
    final_report_row r cover hx report hiK hic hc hQ hE hEQ hroot hhigh hheight htarget
  obtain ⟨hv, htimeout, hfin⟩ := signAt_normal cover hx hs (hk.trans hiK.le)
    (hk.trans_lt hic) hc hQ hE hEQ hT.symm (hh.symm ▸ hhigh)
  refine ⟨k, hk, row, hs, hh, hT.trans hroot.symm, hv, htimeout, fun hp => hfin hp ?_⟩
  change H < σ.hj
  have hp' : σ.hj + 1 = σ.h := hp.2
  omega

open Goldilocks in
/-- A quorum of timely target rows for the actual parent makes the accepted
proposal advance even when the parent's entry is too young for a timeout. -/
theorem final_height_of_served_targets {g z : Time} (hnet : NetService r g z)
    {y i p e B Pr} (he : (eventLog r y i)[p]? = some e) (hcut : e.cut = .fg (.block B true))
    (hPr : Pr ∈ (fgBeforeCall r y i p).tree) (hparent : B.parent = some Pr.root)
    (hy : r.2.point.HonestAt y (evtTime r i)) (hiz : evtTime r i ≤ z)
    (hpayload : ∀ k row, k < i → ProcessAttAt r y k row →
      ((fgBeforeCall r y i p).σ Pr.root).validAtt row →
      row ∈ B.fgPayload ∨ (fgBeforeCall r y i p).OnChain Pr row)
    (S : Finset (Fin (Fintype.card V)))
    (hS : (Family.params (Reads.atCut r y i)).toParams.fg.q ≤ S.card) :
    let σ := (fgBeforeCall r y i p).σ Pr.root
    (∀ v ∈ S, ∃ j row, SignAt r (r.2.key v) j row ∧
      r.2.point.HonestAt (r.2.key v) (evtTime r j) ∧
      deadline r y i (max (evtTime r j) g) r.1.ΔFG ≤ evtTime r i ∧
      row.val = v ∧ row.h = σ.h ∧ row.T = σ.Th ∧ row.timeout = false ∧
      (σ.previousHeightJustified → (σ.hj, σ.J) ∈ σ.pending → row.fin = some (σ.hj, σ.J))) →
    σ.h < ((fgBeforeCall r y i (p+1)).σ B.root).h := by
  intro σ hrows
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hi := isCall_of_log_index (r := r) (y := y) (i := i) (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨parent, σ', _, _, hp, hstep, hblocks, hwrite, _⟩ :=
    Store.onBlock_fields (fgBeforeCall_of_accepted_block he hcut)
  obtain rfl : parent = Pr.root := Option.some.inj (hp.symm.trans hparent)
  obtain ⟨bf, bt, brow⟩ := Store.foldl_bits { σ with s := B.slot } B.fgView.atts
  have credit : ∀ v ∈ S,
      v ∈ (B.fgView.atts.foldl FG.ChainState.processAtt { σ with s := B.slot }).target ∧
      (σ.previousHeightJustified → (σ.hj, σ.J) ∈ σ.pending →
        v ∈ (B.fgView.atts.foldl FG.ChainState.processAtt { σ with s := B.slot }).fin σ.hj) := by
    intro v hv
    obtain ⟨j, row, hs, hx, hd, rfl, hh, hT, hto, hf⟩ := hrows v hv
    obtain ⟨k, hki, hproc, htime⟩ := hnet.signedRow _ j row hx hs y i hy hi hiz hd
    have hlt : k < i := lt_of_le_of_ne hki fun h => (h ▸ htime).not_ge hd
    rcases hpayload k row hlt hproc (Or.inl ⟨hh, hT⟩) with
      hrow | ⟨C, _, hC, hrow⟩
    · obtain ⟨ht, hf'⟩ := brow row hrow hh hT
      exact ⟨ht hto, fun hb hpend => hf' _ (hf hb hpend) hpend⟩
    · obtain ⟨_, hl | ⟨_, _, ht, hf'⟩⟩ := Store.Reachable.rows_at hr hPr C hC row hrow
      · exact (Nat.ne_of_lt hl hh).elim
      · exact ⟨bt (ht hto), fun hb hpend => bf _ (hf' _ (hf hb hpend) hpend)⟩
  obtain ⟨c, _, _, _, hc⟩ := Store.chain_state_of_chain _ _ _ _ hr Pr hPr
  have hj := ((Family.params (Reads.atCut r y i)).toParams.fg.justify_of_target_chain hc hstep
    (hS.trans (Finset.card_le_card fun v hv => (credit v hv).1))
    (fun hb hpend => hS.trans (Finset.card_le_card fun v hv => (credit v hv).2 hb hpend))).1
  have hB : B ∈ (fgBeforeCall r y i (p+1)).tree := by
    change (fgBeforeCall r y i (p+1)).blocks B.root = some B
    rw [hblocks, Function.update_self]
  have hlt := ProtocolBlocks.hj_lt_h (reachable_fgBeforeCall (r := r) y i (p+1)) hB
  rw [hwrite, Function.update_self, hj] at hlt
  rw [hwrite, Function.update_self]
  exact hlt

private theorem drained_restart_le {g a z : Time} {u y j}
    (dr : DrainedAt ep r g a u z) (run : HealthyRun r g) (hj : j < r.2.events.length)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hjz : evtTime r j ≤ z)
    {k : Nat} (hkj : k ≤ j) {w : Time} (hw : lastRestart r y k = some w) : w ≤ max g 0 := by
  classical
  obtain ⟨_, _, _, ⟨_, _, _, _, _, hn⟩, _, _⟩ := dr
  have htime := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r run.1.1).cutTime_mono
  unfold lastRestart at hw
  obtain ⟨n, hn', hnw⟩ := Option.map_eq_some_iff.mp hw
  have hm := List.mem_filter.mp (List.mem_of_getLast? hn')
  have hnk : n ≤ k := by have := List.mem_range.mp hm.1; omega
  have hnt : evtTime r n ≤ evtTime r j := htime (n+1) (j+1) (Nat.succ_le_succ (hnk.trans hkj)) hj
  rw [← hnw]
  exact hn y n (fun h => hy (r.2.faultyAt_mono hnt h)) (of_decide_eq_true hm.2) (hnt.trans hjz)

/-- At an honest reader's deadline, all earlier calls have the same normalized
relay deadline. No honest restart in the drained horizon can postpone it. -/
theorem final_relay_deadline_eq {g a z : Time} {u y j} {t : Time}
    (dr : DrainedAt ep r g a u z) (run : HealthyRun r g) (call : IsCall r y j)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hjz : evtTime r j ≤ z)
    (ht : max g 0 ≤ t) (hdeadline : evtTime r j = t + r.1.ΔAC) :
    ∀ k ≤ j, deadline r y k (max t g) r.1.ΔAC = evtTime r j := by
  intro k hk
  rw [hdeadline, max_eq_left ((le_max_left g 0).trans ht)]
  unfold deadline
  cases hw : lastRestart r y k with
  | none => rfl
  | some w =>
    change max t w + r.1.ΔAC = t + r.1.ΔAC
    rw [max_eq_left ((drained_restart_le r dr run call.1 hy hjz hk hw).trans ht)]

open Goldilocks in
/-- All horizon-honest validators suffice for the target quorum. A signing
bound one FG delay before the proposal is enough after drained restart. -/
theorem final_height_of_drained_targets {g a z v : Time} {u y i p e B Pr}
    (dr : DrainedAt ep r g a u z) (run : HealthyRun r g)
    (he : (eventLog r y i)[p]? = some e) (hcut : e.cut = .fg (.block B true))
    (hPr : Pr ∈ (fgBeforeCall r y i p).tree) (hparent : B.parent = some Pr.root)
    (hy : r.2.point.HonestAt y (evtTime r i)) (hiz : evtTime r i ≤ z)
    (hpayload : ∀ k row, k < i → ProcessAttAt r y k row →
      ((fgBeforeCall r y i p).σ Pr.root).validAtt row →
      row ∈ B.fgPayload ∨ (fgBeforeCall r y i p).OnChain Pr row)
    (hgv : max g 0 ≤ v) (hv : v + r.1.ΔFG ≤ evtTime r i) :
    let σ := (fgBeforeCall r y i p).σ Pr.root
    (∀ k, r.2.point.HonestAt (r.2.key k) r.2.horizon → ∃ j row,
      SignAt r (r.2.key k) j row ∧ evtTime r j ≤ v ∧
      row.val = k ∧ row.h = σ.h ∧ row.T = σ.Th ∧ row.timeout = false ∧
      (σ.previousHeightJustified → (σ.hj, σ.J) ∈ σ.pending → row.fin = some (σ.hj, σ.J))) →
    σ.h < ((fgBeforeCall r y i (p+1)).σ B.root).h := by
  classical
  intro σ hrows
  have ⟨_, _, _, ⟨hnet, _, _, _, _, _⟩, _, hz⟩ := dr
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  let S : Finset (Fin (Fintype.card V)) := H.toFinset
  have hcard : Hᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    have heq : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext k
      simp [H, EnvPoint.HonestAt]
    rw [heq, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hncard : H.ncard + Hᶜ.ncard = Fintype.card V := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V :=
    run.2.2.2.1.1
  have hf : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [hfault])
  have hS : (Family.params (Reads.atCut r y i)).toParams.fg.q ≤ S.card := by
    change (2 * Fintype.card V + 2) / 3 ≤ H.toFinset.card
    rw [← Set.ncard_eq_toFinset_card']
    omega
  have hi := isCall_of_log_index (r := r) (y := y) (i := i) (List.getElem?_eq_some_iff.mp he).1
  have hrestart {w} (hw : lastRestart r y i = some w) : w ≤ max g 0 := by
    exact drained_restart_le r dr run hi.1 hy hiz le_rfl hw
  apply final_height_of_served_targets r hnet he hcut hPr hparent hy hiz hpayload S hS
  intro k hk
  have hH : r.2.point.HonestAt (r.2.key k) r.2.horizon := Set.mem_toFinset.mp hk
  obtain ⟨j, row, hs, hj, hrow⟩ := hrows k hH
  have hx : r.2.point.HonestAt (r.2.key k) (evtTime r j) := by
    intro h
    exact hH (r.2.faultyAt_mono (by linarith only [hj, hv, hnet.deltaF, hiz, hz]) h)
  refine ⟨j, row, hs, hx, ?_, hrow⟩
  have hτ : max (evtTime r j) g ≤ v := max_le hj ((le_max_left g 0).trans hgv)
  unfold deadline
  cases hw : lastRestart r y i with
  | none => exact (add_le_add_left hτ _).trans hv
  | some w => exact (add_le_add_left (max_le hτ ((hrestart hw).trans hgv)) _).trans hv

open Goldilocks FGProjection.RunCuts in
/-- A higher report forces the already selected next anchor above the old
height, through its actual parent, regardless of which rows it carries. Retain
that parent's ancestry for the short final horizon. -/
theorem final_height_of_crossed_parent {g a z : Time} {u x j q Φ E C h i B p e}
    (cross : FinalCrossedParent r g a z) (run : HealthyRun r g) (dr : DrainedAt ep r g a u z)
    (hx : r.2.point.HonestAt x (evtTime r j)) (rep : ReportEntry r x j q Φ E)
    (hC : C ∈ Φ.tree) (hCE : eraseBlock C = E) (held : C ∈ (fgBeforeCall r x j q).tree)
    (huj : slotStart r u ≤ evtTime r j) (high : h < ((fgBeforeCall r x j q).σ C.root).h)
    (prop : HonestProposal r i B) (hji : evtTime r j + r.1.ΔAC ≤ slotStart r B.slot)
    (hiz : slotStart r B.slot ≤ z)
    (he : (eventLog r (r.2.key B.proposer) i)[p]? = some e) (hcut : e.cut = .fg (.block B true)) :
    (∃ P ∈ HonestBlocks r, B.parent = some P.root ∧ Goldilocks.Anc (HonestBlocks r) C P) ∧
      h < ((fgBeforeCall r (r.2.key B.proposer) i (p+1)).σ B.root).h := by
  let y := r.2.key B.proposer
  obtain ⟨P, hPH, hpar, hCP, hh⟩ := (finalCrossedParent_iff r g a z).mp cross
    u x j q Φ E C h i B run dr hx rep hC hCE held huj high prop hji hiz
  refine ⟨⟨P, hPH, hpar, hCP⟩, ?_⟩
  obtain ⟨_, _, _, _, _, _, hblocks, _, _⟩ :=
    Store.onBlock_fields (fgBeforeCall_of_accepted_block he hcut)
  have hB : B ∈ (fgBeforeCall r y i (p+1)).tree := by
    change (fgBeforeCall r (r.2.key B.proposer) i (p+1)).blocks B.root = some B
    exact congrFun hblocks B.root |>.trans (Function.update_self _ _ _)
  have hr := reachable_fgBeforeCall (r := r) y i (p+1)
  obtain ⟨Q, hQ, hQr, _⟩ := hr.step_σ hB hpar
  have postSub : (fgBeforeCall r y i (p+1)).tree ⊆ HeldBlocks r :=
    fun _ hm => mem_heldBlocks.mpr ⟨y, i+1, (fgBeforeCall_tree_bounds y i (p+1)).2 hm⟩
  obtain ⟨v, l, _, _, _, _, _, hPl⟩ := hPH
  have hc := held_coherent r run.1.1 run.1.2 (S := HeldBlocks r) subset_rfl
  have hQP : Q = P := hc.1 (postSub hQ) (mem_heldBlocks.mpr ⟨v, l, hPl⟩) hQr
  subst Q
  have hP' := (fgBeforeCall_tree_bounds y i (p+1)).2 hQ
  have hi := isCall_of_log_index (r := r) (y := y) (i := i) (List.getElem?_eq_some_iff.mp he).1
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r run.1.1
  have ht0 : 0 ≤ evtTime r i := laws.cutTime_mono 0 (i+1) (Nat.zero_le _) hi.1
  have ht : evtTime r i = slotStart r B.slot := proposed_time prop.1
  have hy : r.2.point.HonestAt y (evtTime r i) :=
    fun hf => prop.2 (r.2.faultyAt_mono (by linarith only [ht, r.1.ΔAC_pos]) hf)
  have hb := hh y (i+1) (evtTime r i) hi.1 ht0
    (fun n hn => laws.cutTime_mono (n+1) (i+1) hn hi.1) hy hP'
  have hσ := ProtocolBlocks.σ_eq_of_mem (reachable_atCut (r := r) y (i+1))
    hr hc.1
    (fun _ hm => mem_heldBlocks.mpr ⟨y, i+1, hm⟩) postSub hP' hQ
  rw [hσ] at hb
  exact hb.trans_le (Healing.h_le_of_store_anc hr (.single ⟨hQ, hB, hpar⟩))

open Goldilocks FGProjection.RunCuts in
/-- When the actual parent and the reported descendant are both still at the
anchor's height, they share its entry and justified pair. The report's own
store already holds the anchor, so its post-event cut suffices for normalization. -/
theorem final_rows_of_same_height_reports {g : Time} {K : Nat}
    {Q Pr : Beacon (Fintype.card V)} {y i p}
    (run : HealthyRun r g) (cover : HighTargetsOnLine r (resetHeight r g) Q K)
    (hPr : Pr ∈ (fgBeforeCall r y i p).tree)
    (hQP : Goldilocks.Anc (HonestBlocks r) Q Pr) :
    let pre := fgBeforeCall r y i p
    let σ := pre.σ Pr.root
    (resetHeight r g + 2 ≤ σ.h) → (pre.σ Q.root).h = σ.h →
    ∀ (v : Fin (Fintype.card V)) j q Φ S R,
      let x := r.2.key v
      r.2.point.HonestAt x r.2.horizon → j < K →
      ReportEntry r x j q Φ S → R ∈ (fgBeforeCall r x j q).tree → eraseBlock R = S →
      Goldilocks.Anc (HonestBlocks r) Q R → ((fgBeforeCall r x j q).σ R.root).h = σ.h →
      ∃ k row, SignAt r x k row ∧ evtTime r k ≤ evtTime r j ∧
        row.val = v ∧ row.h = σ.h ∧ row.T = σ.Th ∧ row.timeout = false ∧
        (σ.previousHeightJustified → row.fin = some (σ.hj, σ.J)) := by
  intro pre σ hseed hQh v j q Φ S R x hx hjK report hR hRS hQR hRh
  let rep := fgBeforeCall r x j q
  let post := (Reads.atCut r x (j+1)).node.fg
  have coh := held_coherent r run.1.1 run.1.2 (S := HeldBlocks r) subset_rfl
  have honestSub : HonestBlocks r ⊆ HeldBlocks r := by
    rintro E ⟨v, l, _, _, _, _, _, hE⟩
    exact mem_heldBlocks.mpr ⟨v, l, hE⟩
  have callSub (v : V) (l t : Nat) : (fgBeforeCall r v l t).tree ⊆ HeldBlocks r :=
    fun _ h => mem_heldBlocks.mpr ⟨v, l+1, (fgBeforeCall_tree_bounds v l t).2 h⟩
  have hpre := reachable_fgBeforeCall (r := r) y i p
  have hrep := reachable_fgBeforeCall (r := r) x j q
  have hQP' := ProtocolBlocks.anc_of_anc_universe hpre coh (callSub y i p)
    (hQP.mono honestSub) hPr
  have hQR' := ProtocolBlocks.anc_of_anc_universe hrep coh (callSub x j q)
    (hQR.mono honestSub) hR
  have hQpre : Q ∈ pre.tree := by
    by_cases h : Q = Pr
    · exact h ▸ hPr
    · exact (Anc.mem hQP' h).1
  have hQrep : Q ∈ rep.tree := by
    by_cases h : Q = R
    · exact h ▸ hR
    · exact (Anc.mem hQR' h).1
  have same {B} (hB : B ∈ rep.tree) (hB' : B ∈ pre.tree) : rep.σ B.root = pre.σ B.root :=
    ProtocolBlocks.σ_eq_of_mem hrep hpre coh.1 (callSub x j q) (callSub y i p) hB hB'
  obtain ⟨E, hE, hEr, hEQ, hEh, hET, hEJ, hEj⟩ := ProtocolBlocks.entry_J_hj hrep hQrep
  have hRheight : (rep.σ R.root).h = (rep.σ Q.root).h := by rw [same hQrep hQpre, hQh, hRh]
  have hRT := Healing.Th_eq_of_anc hrep hQR' hRheight
  have hPT := Healing.Th_eq_of_anc hpre hQP' hQh.symm
  obtain ⟨hPJ, hPj⟩ := ProtocolBlocks.J_hj_eq_of_anc hpre hQP' hQh.symm
  obtain ⟨sub, transfer⟩ := fgBeforeCall_sub_atCut (r := r) (y := x) (q := q) (Nat.lt_succ_self j)
  have hsame : post.σ E.root = rep.σ E.root := transfer E hE
  have hh : (post.σ E.root).h = σ.h := by rw [hsame, hEh, same hQrep hQpre, hQh]
  have hT : (post.σ E.root).Th = σ.Th := by rw [hsame, hET, same hQrep hQpre, ← hPT]
  have hJ : (post.σ E.root).J = σ.J := by rw [hsame, hEJ, same hQrep hQpre, ← hPJ]
  have hj : (post.σ E.root).hj = σ.hj := by rw [hsame, hEj, same hQrep hQpre, ← hPj]
  have hs : (post.σ E.root).Th = E.root := by rw [hsame, hET, hEr]
  have hlen : j < r.2.events.length := by
    obtain ⟨e, he, _⟩ := report
    exact (isCall_of_log_index (r := r) (List.getElem?_eq_some_iff.mp he).1).1
  have htarget : (rep.σ S.root).Th = E.root := by
    have hr := congrArg Block.root hRS
    change R.root = S.root at hr
    rw [← hr]
    exact hRT.trans hEr.symm
  obtain ⟨k, hk, row, hsign, hrowh, hrowT, hval, htimeout, hfin⟩ :=
    final_report_normal r cover hx report hjK (Nat.lt_succ_self j) hlen
      (sub hQrep) (sub hE) (hEQ.mono sub) hs (hh.symm ▸ hseed)
      (by rw [htarget, hsame]) (by rw [htarget, hET, hEr])
  have htime := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r run.1.1).cutTime_mono
    (k+1) (j+1) (Nat.succ_le_succ hk) hlen
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
  have hkey : (Reads.atCut r x k).key = v :=
    (key_stateBefore r.2 hn k x).trans (r.2.key.symm_apply_apply v)
  refine ⟨k, row, hsign, htime, hval.trans hkey, hrowh.trans hh, hrowT.trans hT,
    htimeout, fun hp => ?_⟩
  have hp' : (post.σ E.root).previousHeightJustified := by
    unfold FG.ChainState.previousHeightJustified at hp ⊢
    rwa [hh, hj]
  rw [← hj, ← hJ]
  exact hfin hp'

open Goldilocks in
/-- Resolve a step at the actual acceptance. A report above the anchor height
must cross the parent; otherwise all reports must be normalized target rows. -/
theorem final_step_of_reports {g a z v : Time} {u y i p e B Pr h}
    (dr : DrainedAt ep r g a u z) (run : HealthyRun r g)
    (he : (eventLog r y i)[p]? = some e) (hcut : e.cut = .fg (.block B true))
    (hPr : Pr ∈ (fgBeforeCall r y i p).tree) (hparent : B.parent = some Pr.root)
    (hy : r.2.point.HonestAt y (evtTime r i)) (hiz : evtTime r i ≤ z)
    (hpayload : ∀ k row, k < i → ProcessAttAt r y k row →
      ((fgBeforeCall r y i p).σ Pr.root).validAtt row →
      row ∈ B.fgPayload ∨ (fgBeforeCall r y i p).OnChain Pr row)
    (hgv : max g 0 ≤ v) (hv : v + r.1.ΔFG ≤ evtTime r i)
    (hle : h ≤ ((fgBeforeCall r y i p).σ Pr.root).h) :
    let σ := (fgBeforeCall r y i p).σ Pr.root
    let post := fgBeforeCall r y i (p+1)
    (∀ k, r.2.point.HonestAt (r.2.key k) r.2.horizon →
      (∃ j row, SignAt r (r.2.key k) j row ∧ evtTime r j ≤ v ∧
        row.val = k ∧ row.h = σ.h ∧ row.T = σ.Th ∧ row.timeout = false ∧
        (σ.previousHeightJustified → (σ.hj, σ.J) ∈ σ.pending →
          row.fin = some (σ.hj, σ.J))) ∨ h < (post.σ B.root).h) →
    h < (post.σ B.root).h := by
  intro σ post reports
  by_contra hn
  have hrows k hk := (reports k hk).resolve_right hn
  exact hn (hle.trans_lt
    (final_height_of_drained_targets r dr run he hcut hPr hparent hy hiz hpayload hgv hv hrows))

open Goldilocks FGProjection.RunCuts in
/-- A zero-gap close at each honest reporter suffices for the next fixed
anchor's strict step. If a parent or a report has already crossed the anchor
height, keep that advance instead of requiring a quorum at the old height. -/
theorem final_step_of_close_reports {g a z v : Time} {K u y i p e B Pr Q}
    (dr : DrainedAt ep r g a u z) (run : HealthyRun r g)
    (cover : HighTargetsOnLine r (resetHeight r g) Q K)
    (he : (eventLog r y i)[p]? = some e) (hcut : e.cut = .fg (.block B true))
    (hPr : Pr ∈ (fgBeforeCall r y i p).tree) (hparent : B.parent = some Pr.root)
    (hQP : Goldilocks.Anc (HonestBlocks r) Q Pr)
    (hy : r.2.point.HonestAt y (evtTime r i)) (hiz : evtTime r i ≤ z)
    (hpayload : ∀ k row, k < i → ProcessAttAt r y k row →
      ((fgBeforeCall r y i p).σ Pr.root).validAtt row →
      row ∈ B.fgPayload ∨ (fgBeforeCall r y i p).OnChain Pr row)
    (hgv : max g 0 ≤ v) (hv : v + r.1.ΔFG ≤ evtTime r i) :
    let pre := fgBeforeCall r y i p
    let post := fgBeforeCall r y i (p+1)
    let h := (pre.σ Q.root).h
    resetHeight r g + 2 ≤ h →
    (∀ k, let x := r.2.key k
      r.2.point.HonestAt x r.2.horizon →
      (∃ j q Φ S R, j < K ∧ evtTime r j ≤ v ∧ ReportEntry r x j q Φ S ∧
        R ∈ (fgBeforeCall r x j q).tree ∧ eraseBlock R = S ∧
        Goldilocks.Anc (HonestBlocks r) Q R ∧ ((fgBeforeCall r x j q).σ R.root).h = h) ∨
      h < (post.σ B.root).h) → h < (post.σ B.root).h := by
  intro pre post h hseed reports
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hr' := reachable_fgBeforeCall (r := r) y i (p+1)
  have coh := held_coherent r run.1.1 run.1.2 (S := HeldBlocks r) subset_rfl
  have honestSub : HonestBlocks r ⊆ HeldBlocks r := by
    rintro E ⟨x, j, _, _, _, _, _, hE⟩
    exact mem_heldBlocks.mpr ⟨x, j, hE⟩
  have callSub (q : Nat) : (fgBeforeCall r y i q).tree ⊆ HeldBlocks r :=
    fun _ hE => mem_heldBlocks.mpr ⟨y, i+1, (fgBeforeCall_tree_bounds y i q).2 hE⟩
  have hanc := ProtocolBlocks.anc_of_anc_universe hr coh (callSub p) (hQP.mono honestSub) hPr
  have hle : h ≤ (pre.σ Pr.root).h := Healing.h_le_of_store_anc hr hanc
  by_cases hh : h = (pre.σ Pr.root).h
  · apply final_step_of_reports r dr run he hcut hPr hparent hy hiz hpayload hgv hv hle
    intro k hk
    rcases reports k hk with ⟨j, q, Φ, S, R, hjK, hjv, report, hR, hRS, hQR, hRh⟩ | hcross
    · obtain ⟨l, row, hs, ht, hrow⟩ := final_rows_of_same_height_reports r run cover hPr hQP
        (hh ▸ hseed) hh k j q Φ S R hk hjK report hR hRS hQR (hRh.trans hh)
      obtain ⟨hkey, hheight, htarget, htimeout, hfin⟩ := hrow
      exact Or.inl ⟨l, row, hs, ht.trans hjv, hkey, hheight, htarget, htimeout, fun hp _ => hfin hp⟩
    · exact Or.inr hcross
  · obtain ⟨_, _, hfresh, _, _, _, hb, hσ, _⟩ :=
      Store.onBlock_fields (fgBeforeCall_of_accepted_block he hcut)
    have hB : B ∈ post.tree := by
      change post.blocks B.root = some B
      exact congrFun hb B.root |>.trans (Function.update_self _ _ _)
    change pre.blocks Pr.root = some Pr at hPr
    have hne : Pr.root ≠ B.root := by
      intro heq
      rw [heq, hfresh] at hPr
      cases hPr
    have hPr' : Pr ∈ post.tree := by
      change post.blocks Pr.root = some Pr
      rw [hb, Function.update_of_ne hne]
      exact hPr
    have hs : post.σ Pr.root = pre.σ Pr.root :=
      (congrFun hσ Pr.root).trans (Function.update_of_ne hne _ _)
    have hl := Healing.h_le_of_store_anc hr' (.single ⟨hPr', hB, hparent⟩)
    change (post.σ Pr.root).h ≤ (post.σ B.root).h at hl
    rw [hs] at hl
    exact (lt_of_le_of_ne hle hh).trans_le hl

/-- The configured FG delay uses the exact time from a zero-gap close to
the next fixed anchor, including when `fgSlots = 2`. -/
theorem final_close_served_by_next_anchor {g : Time} {s : Nat} (run : HealthyRun r g) :
    slotStart r (s+1) + 2 * r.1.ΔAC + r.1.ΔFG ≤ slotStart r (s+ep.fgSlots) := by
  have hdelay := run.2.2.2.2.1
  change r.1.ΔFG ≤ ((4 * ep.fgSlots - 6 : Nat) : Time) * r.1.ΔAC at hdelay
  have hf := ep.two_le_fgSlots
  rw [Int.natCast_sub (by omega : 6 ≤ 4 * ep.fgSlots)] at hdelay
  unfold slotStart
  push_cast at hdelay ⊢
  linarith only [hdelay]

open Goldilocks FGProjection.RunCuts in
/-- Carry the seed and the strict step between their exact stores. The older
anchor's state is immutable across holders and across the accepting call. -/
theorem final_step_seed_at_cuts {g : Time} {x y i j p e} {A B Pr : Beacon (Fintype.card V)}
    (clean : CleanRun r) (ha : AcceptAt r x i A)
    (he : (eventLog r y j)[p]? = some e) (hcut : e.cut = .fg (.block B true))
    (hPr : Pr ∈ (fgBeforeCall r y j p).tree) (hAP : Goldilocks.Anc (HonestBlocks r) A Pr)
    (seed : resetHeight r g + 2 ≤ ((Reads.atCut r x (i + 1)).node.fg.σ A.root).h) :
    let pre := fgBeforeCall r y j p
    let post := fgBeforeCall r y j (p+1)
    (resetHeight r g + 2 ≤ (pre.σ A.root).h) ∧
    ((pre.σ A.root).h < (post.σ B.root).h → (post.σ A.root).h < (post.σ B.root).h ∧
      resetHeight r g + 2 ≤ ((Reads.atCut r y (j+1)).node.fg.σ B.root).h) := by
  intro pre post
  have hr := reachable_fgBeforeCall (r := r) y j p
  have coh := held_coherent r clean.1 clean.2 (S := HeldBlocks r) subset_rfl
  have hsub : HonestBlocks r ⊆ HeldBlocks r := by
    rintro E ⟨v, l, _, _, _, _, _, hE⟩
    exact mem_heldBlocks.mpr ⟨v, l, hE⟩
  have sub (q : Nat) : (fgBeforeCall r y j q).tree ⊆ HeldBlocks r :=
    fun _ h => mem_heldBlocks.mpr ⟨y, j+1, (fgBeforeCall_tree_bounds y j q).2 h⟩
  have hA : A ∈ pre.tree := by
    have h := ProtocolBlocks.anc_of_anc_universe hr coh (sub p) (hAP.mono hsub) hPr
    by_cases hEq : A = Pr
    · exact hEq ▸ hPr
    · exact (Anc.mem h hEq).1
  have hσ := ProtocolBlocks.σ_eq_of_mem (reachable_atCut (r := r) x (i+1)) hr coh.1
    (fun _ h => mem_heldBlocks.mpr ⟨x, i+1, h⟩) (sub p) (accepted_mem_post ha) hA
  have hs : resetHeight r g + 2 ≤ (pre.σ A.root).h := by rwa [← hσ]
  refine ⟨hs, fun step => ?_⟩
  obtain ⟨_, _, hfree, _, _, _, hblocks, hwrite, _⟩ :=
    Store.onBlock_fields (fgBeforeCall_of_accepted_block he hcut)
  have hne : A.root ≠ B.root := by
    intro eq
    change pre.blocks A.root = some A at hA
    rw [eq, hfree] at hA
    cases hA
  have hAσ : post.σ A.root = pre.σ A.root :=
    (congrFun hwrite A.root).trans (Function.update_of_ne hne _ _)
  have hB : B ∈ post.tree :=
    (congrFun hblocks B.root).trans (Function.update_self _ _ _)
  have ⟨_, transfer⟩ := fgBeforeCall_sub_atCut (r := r) (y := y) (q := p+1) (Nat.lt_succ_self j)
  exact ⟨by rwa [hAσ], by rw [transfer B hB]; exact hs.trans step.le⟩

open Goldilocks in
/-- Turn normalized close evidence into the exact comparison used by the
four-anchor assembly. The payload is checked at the accepting call, not at a
later post-event cut. -/
theorem final_adjacent_step {g a z : Time} {i j p K : Nat} {A B Pr : Beacon (Fintype.card V)}
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key B.proposer) j))}
    (run : HealthyRun r g) (dr : DrainedAt ep r g a A.slot z)
    (cover : HighTargetsOnLine r (resetHeight r g) A K)
    (ha : AcceptAt r (r.2.key A.proposer) i A) (hb : HonestProposal r j B)
    (hgap : B.slot = A.slot + ep.fgSlots) (hbz : slotStart r B.slot ≤ z)
    (he : (eventLog r (r.2.key B.proposer) j)[p]? = some e) (hcut : e.cut = .fg (.block B true))
    (hPr : Pr ∈ (fgBeforeCall r (r.2.key B.proposer) j p).tree) (hparent : B.parent = some Pr.root)
    (hAP : Goldilocks.Anc (HonestBlocks r) A Pr)
    (hpayload : ∀ k row, k < j → ProcessAttAt r (r.2.key B.proposer) k row →
      ((fgBeforeCall r (r.2.key B.proposer) j p).σ Pr.root).validAtt row →
      row ∈ B.fgPayload ∨ (fgBeforeCall r (r.2.key B.proposer) j p).OnChain Pr row)
    (seed : resetHeight r g + 2 ≤
      ((Reads.atCut r (r.2.key A.proposer) (i + 1)).node.fg.σ A.root).h) :
    let pre := fgBeforeCall r (r.2.key B.proposer) j p
    let post := fgBeforeCall r (r.2.key B.proposer) j (p + 1)
    let h := (pre.σ A.root).h
    (∀ k, let x := r.2.key k
      r.2.point.HonestAt x r.2.horizon →
      (∃ l q Φ S R, l < K ∧ evtTime r l ≤ slotStart r (A.slot + 1) + 2 * r.1.ΔAC ∧
        ReportEntry r x l q Φ S ∧ R ∈ (fgBeforeCall r x l q).tree ∧ eraseBlock R = S ∧
        Goldilocks.Anc (HonestBlocks r) A R ∧ ((fgBeforeCall r x l q).σ R.root).h = h) ∨
      h < (post.σ B.root).h) →
    (post.σ A.root).h < (post.σ B.root).h ∧
      resetHeight r g + 2 ≤ ((Reads.atCut r (r.2.key B.proposer) (j + 1)).node.fg.σ B.root).h := by
  intro pre post h reports
  have ht : evtTime r j = slotStart r B.slot := proposed_time hb.1
  have hy : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r j) :=
    fun bad => hb.2 (r.2.faultyAt_mono (by linarith only [ht, r.1.ΔAC_pos]) bad)
  have hτ : max g 0 ≤ slotStart r (A.slot + 1) + 2 * r.1.ΔAC := by
    have hd : g ≤ slotStart r A.slot - r.1.ΔAC := dr.2.1
    have hmono : slotStart r A.slot ≤ slotStart r (A.slot + 1) :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.le_succ _))
        (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)
    have hzero : 0 ≤ slotStart r A.slot :=
      mul_nonneg (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le) (Int.natCast_nonneg _)
    exact max_le (by linarith only [hd, hmono, r.1.ΔAC_pos])
      (by linarith only [hzero, hmono, r.1.ΔAC_pos])
  have hserve : slotStart r (A.slot + 1) + 2 * r.1.ΔAC + r.1.ΔFG ≤ evtTime r j := by
    rw [ht, hgap]
    exact final_close_served_by_next_anchor r run
  obtain ⟨hs, finish⟩ := final_step_seed_at_cuts r run.1 ha he hcut hPr hAP seed
  exact finish (final_step_of_close_reports r dr run cover he hcut hPr hparent hAP hy
    (ht ▸ hbz) hpayload hτ hserve hs reports)

open Goldilocks in
/-- At the logged AC proposal, valid pooled rows are signed into the payload
or already carried by the raw parent's chain. -/
def FinalProposalRows : Prop :=
  ∀ j (B : Beacon (Fintype.card V)), Proposed ep r j B → 0 < B.slot →
    let y := r.2.key B.proposer
    ∃ pp e ℓ Pr, (eventLog r y j)[pp]? = some e ∧ e.cut = .ac ℓ ∧ ℓ.call = .proposal ∧
      Pr ∈ (fgBeforeCall r y j pp).tree ∧ B.parent = some Pr.root ∧
      ∀ row, row ∈ (fgBeforeCall r y j pp).atts →
        ((fgBeforeCall r y j pp).σ Pr.root).validAtt row →
        row ∈ B.fgPayload ∨ (fgBeforeCall r y j pp).OnChain Pr row

open Goldilocks in
/-- The erased-head filter cannot omit a valid row missing from the raw chain. -/
theorem finalProposalRows : FinalProposalRows r := by
  classical
  intro j B hB hpos
  obtain ⟨pp, e, ℓ, _, _, Pr, he, hc, hcall, _, hPr, _, hparent, hpayload⟩ :=
    proposal_parent_logged hB hpos
  refine ⟨pp, e, ℓ, Pr, he, hc, hcall, hPr, hparent, fun row hpool hvalid => ?_⟩
  by_cases hon : (fgBeforeCall r (r.2.key B.proposer) j pp).OnChain Pr row
  · exact Or.inr hon
  have hnot : ¬ (fgBeforeCall r (r.2.key B.proposer) j pp).OnChain (eraseBlock Pr) row := by
    by_cases h : eraseBlock Pr = Pr
    · rwa [h]
    · exact not_onChain_erase_of_ne hPr h
  left
  rw [hpayload]
  exact List.mem_filter.mpr ⟨hpool, decide_eq_true ⟨hvalid, hnot⟩⟩

open Goldilocks in
/-- Transport a row processed before the proposal event to the accepting call.
The parent state and its ancestors are fixed across the two stores; no
equality of their pools is required. -/
private theorem final_rows_at_accept {j p : Nat} {B Pr : Beacon (Fintype.card V)}
    (proposal : FinalProposalRows r) (hB : Proposed ep r j B) (hpos : 0 < B.slot)
    (hPr : Pr ∈ (fgBeforeCall r (r.2.key B.proposer) j p).tree)
    (hparent : B.parent = some Pr.root) :
    let y := r.2.key B.proposer
    ∀ k row, k < j → ProcessAttAt r y k row →
      ((fgBeforeCall r y j p).σ Pr.root).validAtt row →
      row ∈ B.fgPayload ∨ (fgBeforeCall r y j p).OnChain Pr row := by
  intro y k row hk hproc hv
  obtain ⟨pp, _, _, P, _, _, _, hP, hpar, hrows⟩ := proposal j B hB hpos
  let st := (Reads.atCut r y (j + 1)).node.fg
  have hr := reachable_atCut (r := r) y (j + 1)
  have roots : Set.InjOn Block.root st.tree := by
    intro C hC D hD hCD
    change st.blocks C.root = some C at hC
    change st.blocks D.root = some D at hD
    rw [hCD, hD] at hC
    exact (Option.some.inj hC).symm
  have sub (q : Nat) : (fgBeforeCall r y j q).tree ⊆ st.tree := (fgBeforeCall_tree_bounds y j q).2
  have hEq : P = Pr := roots (sub pp hP) (sub p hPr) (Option.some.inj (hpar.symm.trans hparent))
  subst P
  have hrpp := reachable_fgBeforeCall (r := r) y j pp
  have hrp := reachable_fgBeforeCall (r := r) y j p
  have hσ := ProtocolBlocks.σ_eq_of_mem hrpp hrp roots (sub pp) (sub p) hP hPr
  rcases hrows row (mem_atts_of_processed (p := pp) hk hproc) (hσ.symm ▸ hv) with
    hrow | ⟨X, hX, hXP, hx⟩
  · exact Or.inl hrow
  · have hXP' := ProtocolBlocks.anc_of_anc_universe hrp (Store.accepted_tree _ _ _ _ hr).2.1
      (sub p) (hXP.mono (sub pp)) hPr
    have hX' : X ∈ (fgBeforeCall r y j p).tree := by
      by_cases h : X = Pr
      · exact h ▸ hPr
      · exact (Anc.mem hXP' h).1
    exact Or.inr ⟨X, hX', hXP', hx⟩

open Goldilocks in
/-- Each honest reporter supplies a close report at the fixed anchor's height,
unless the later acceptance has already advanced above it. -/
structure FinalCloseRows (g a z : Time) : Prop where
  supply : ∀ i j (A B : Beacon (Fintype.card V)), HealthyRun r g → DrainedAt ep r g a A.slot z →
    HonestProposal r i A → HonestProposal r j B → B.slot = A.slot + ep.fgSlots →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r A.slot →
    AcceptAt r (r.2.key A.proposer) i A → slotStart r B.slot ≤ z →
    ∀ p e, (eventLog r (r.2.key B.proposer) j)[p]? = some e → e.cut = .fg (.block B true) →
    let pre := fgBeforeCall r (r.2.key B.proposer) j p
    let post := fgBeforeCall r (r.2.key B.proposer) j (p + 1)
    let h := (pre.σ A.root).h
    A ∈ pre.tree →
    ∃ K, HighTargetsOnLine r (resetHeight r g) A K ∧
      ∀ k, let x := r.2.key k
        r.2.point.HonestAt x r.2.horizon →
        (∃ l q Φ S R, l < K ∧ evtTime r l ≤ slotStart r (A.slot + 1) + 2 * r.1.ΔAC ∧
          ReportEntry r x l q Φ S ∧ R ∈ (fgBeforeCall r x l q).tree ∧ eraseBlock R = S ∧
          Goldilocks.Anc (HonestBlocks r) A R ∧ ((fgBeforeCall r x l q).σ R.root).h = h) ∨
        h < (post.σ B.root).h

open Goldilocks in
/-- The protocol-side evidence needed before replay: finality already covers the
source, or the exact proposal walk extends a carrier above the source. -/
structure FinalParentLine (g a z : Time) : Prop where
  supply : ∀ u i j (C D : Beacon (Fintype.card V)), HealthyRun r g → DrainedAt ep r g a u z →
    HonestProposal r i C → HonestProposal r j D → u ≤ C.slot → C.slot + 2 ≤ D.slot →
    slotStart r C.slot + 6 * r.1.ΔAC ≤ z → slotStart r D.slot ≤ z →
    ∀ p e, (eventLog r (r.2.key D.proposer) j)[p]? = some e → e.cut = .fg (.block D true) →
    Anc (HonestBlocks r) C (fgBeforeCall r (r.2.key D.proposer) j p).F ∨
    (let L := proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)
     let Φ := Node.frame L.node
     let w := AC.walk (Family.params L) (eraseState L.node.ac) (eraseFrame Φ)
       (slotStart r D.slot) true
     ∃ B ∈ Φ.tree, Φ.tree ⊆ HonestBlocks r ∧ Anc (HonestBlocks r) C B ∧
       w.2.2.head ∈ (eraseFrame Φ).tree ∧ Extends (eraseFrame Φ) ⟨B.root, .pending⟩
         ⟨w.2.2.head.root, w.2.1.status⟩)

/-- Match the signed walk parent to the raw parent at the exact accepting call. -/
theorem finalParentTransfer_of_line {g a z : Time} (line : FinalParentLine r g a z) :
    ShortHorizonParentTransfer r g a z := by
  rw [shortHorizonParentTransfer_iff]
  intro u i j C D run dr hC hD hu hgap hclose hz p e he hcut
  let x := r.2.key D.proposer
  have hr := reachable_fgBeforeCall (r := r) x j p
  have step := fgBeforeCall_of_accepted_block he hcut
  have sub (q : Nat) := (fgBeforeCall_tree_bounds (r := r) x j q).2
  rcases line.supply u i j C D run dr hC hD hu hgap hclose hz p e he hcut with hF | hw
  · exact held_parent_of_finalized_at_accept run.1 hD step hr (sub p) (sub (p+1)) hF
  · exact held_parent_of_proposer_line run.1 hD step hr (sub p) hw

open Goldilocks FGProjection.RunCuts in
/-- Use the actual indexed close unless a report has crossed the fixed anchor's height. -/
theorem finalCloseRows_of_report_cover {g a z : Time} (cover : FinalAnchorReportCover r g a z)
    (cross : FinalCrossedParent r g a z) (heads : FinalOpeningHeads r g a z)
    (line : FinalOpeningLine r g a z) : FinalCloseRows r g a z := by
  refine ⟨?_⟩
  intro i j A B run dr hA hB hgap hready ha hbz p e he hcut pre post h hapre
  have hv := run.1.1
  have hΔ := r.1.ΔAC_pos
  have hzh := dr.2.2.2.2.2
  have hAB : A.slot + 2 ≤ B.slot := by have := ep.two_le_fgSlots; omega
  have relay := close_relay_le_proposal_start (r := r) hAB
  let t := slotStart r (A.slot + 1) + 2 * r.1.ΔAC
  have ht : t = slotStart r A.slot + 6 * r.1.ΔAC := by
    simp only [t, slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]; ring
  have hAz : slotStart r A.slot ≤ z := by linarith only [relay, hbz, hΔ]
  have htz : t ≤ z := by linarith only [ht, relay, hbz, hΔ]
  have hz0 : 0 ≤ z := by linarith only [hAz, hready, hΔ, le_max_right g 0]
  let K := ((epbsSystem ep V).trace r).endCut z
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hzero : r.2.cutTime 0 = 0 := laws.cutTime_zero
  have hK : r.2.cutTime K ≤ z :=
    Nat.findGreatest_spec (P := fun k => r.2.cutTime k ≤ z) (Nat.zero_le _)
      (hzero.symm ▸ hz0)
  refine ⟨K, line.supply i A run dr hA hready K (Nat.findGreatest_le _) hK, ?_⟩
  intro k x hx
  have hx_t : r.2.point.HonestAt x t := fun hf => hx (r.2.faultyAt_mono (htz.trans hzh) hf)
  obtain ⟨l, q, -, f, ℓ, hev, -, hf, ho, hc, hcall, -, hfr⟩ :=
    CallLog.exists_healthy_close_attest run (s := A.slot)
      (by linarith only [hready, hΔ]) (htz.trans hzh) hx_t
  have hl := (List.getElem?_eq_some_iff.mp hev).1
  have hlt : evtTime r l = t := by simp [t, evtTime, Model.Run.cutTime, hev, Model.Event.time]
  have hxl : r.2.point.HonestAt x (evtTime r l) := hlt ▸ hx_t
  have hpos := proposed_slot_pos hA.1
  have hAH := honestBlocks_of_proposal_held hv hA (accepted_mem_post ha)
  have hne : A.root ≠ ep.genesisRoot := by
    intro eq
    have hr := reachable_atCut (r := r) (r.2.key A.proposer) (i+1)
    have heq := (Store.accepted_tree _ _ _ _ hr).2.1.1 (accepted_mem_post ha)
      (ProtocolBlocks.genesis_mem hr) (eq.trans rfl)
    rw [heq] at hpos
    exact (Nat.lt_irrefl 0) hpos
  have coh := held_coherent r hv run.1.2 (S := HeldBlocks r) subset_rfl
  have sub (v : V) (m n : Nat) : (fgBeforeCall r v m n).tree ⊆ HeldBlocks r :=
    fun _ hb => mem_heldBlocks.mpr ⟨v, m+1, (fgBeforeCall_tree_bounds v m n).2 hb⟩
  have same {v m n} (hA' : A ∈ (fgBeforeCall r v m n).tree) :
      ((fgBeforeCall r v m n).σ A.root).h = h :=
    congrArg FG.ChainState.h (ProtocolBlocks.σ_eq_of_mem (reachable_fgBeforeCall (r := r) v m n)
      (reachable_fgBeforeCall (r := r) (r.2.key B.proposer) j p) coh.1
      (sub v m n) (sub _ j p) hA' hapre)
  have crossed {v m n Φ E C} (hv' : r.2.point.HonestAt v (evtTime r m))
      (rep : ReportEntry r v m n Φ E) (hC : C ∈ Φ.tree) (hCE : eraseBlock C = E)
      (held : C ∈ (fgBeforeCall r v m n).tree) (hA' : A ∈ (fgBeforeCall r v m n).tree)
      (hm : m < r.2.events.length) (hmt : evtTime r m ≤ t)
      (higher : ((fgBeforeCall r v m n).σ A.root).h < ((fgBeforeCall r v m n).σ C.root).h) :
      h < (post.σ B.root).h :=
    (final_height_of_crossed_parent r cross run dr hv' rep hC hCE held
      (slotStart_le_of_held hv hm hA') ((same hA') ▸ higher) hB
      (by linarith only [relay, ht, hmt]) hbz he hcut).2
  rcases (finalAnchorReportCover_iff r g a z).mp cover i A run hA hpos hne hAH dr hready
    (heads.supply i A run dr hA hready hAz) x l q f ℓ hl hlt (hlt ▸ htz) hxl hf ho hc hcall with
      horig | hear
  · obtain ⟨-, -, E, R, rep, hR, hRE, hAR⟩ := horig
    have hR' : R ∈ (fgBeforeCall r x l q).tree := by
      rw [hfr, Store.toFrame_tree] at hR
      exact hR.1
    have hr := reachable_fgBeforeCall (r := r) x l q
    have hsub := fgBeforeCall_honestBlocks (p := q) hv hl hxl
    have hcoh := held_coherent r hv run.1.2 (S := HonestBlocks r)
      (fun _ ⟨v, m, _, _, _, _, _, hb⟩ => mem_heldBlocks.mpr ⟨v, m, hb⟩)
    have hAR' := ProtocolBlocks.anc_of_anc_universe hr hcoh hsub hAR hR'
    have hA' : A ∈ (fgBeforeCall r x l q).tree := by
      by_cases eq : A = R
      · exact eq ▸ hR'
      · exact (Anc.mem hAR' eq).1
    have hle := Healing.h_le_of_store_anc hr hAR'
    by_cases eq : ((fgBeforeCall r x l q).σ R.root).h = h
    · exact Or.inl ⟨l, q, ℓ.frame, E, R, event_lt_endCut hl (hlt ▸ htz), hlt.le,
        rep, hR', hRE, hAR, eq⟩
    · exact Or.inr (crossed hxl rep hR hRE hR' hA' hl hlt.le (by have := same hA'; omega))
  · obtain ⟨v, m, n, Φ, E, C, hml, hv', rep, hC, hCE, hA', hC', -, higher⟩ := hear
    have hm : m < r.2.events.length := by
      obtain ⟨f', hf', -⟩ := rep
      exact (isCall_of_log_index (List.getElem?_eq_some_iff.mp hf').1).1
    have hml' : m ≤ l := by rcases hml with h | ⟨-, h | ⟨rfl, -⟩⟩ <;> omega
    exact Or.inr (crossed (fun hfault => hv' (r.2.faultyAt_mono (le_max_right _ _) hfault))
      rep hC hCE hC' hA' hm
      ((laws.cutTime_mono (m+1) (l+1) (by omega) hl).trans hlt.le) higher)

open Goldilocks in
/-- Use short-horizon transfer to seat the later parent, then advance at the
actual accepting call and carry the seed into the later proposal's post-cut. -/
theorem final_adjacent_step_of_suppliers {g a z : Time} {i j p : Nat}
    {A B : Beacon (Fintype.card V)}
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key B.proposer) j))}
    (run : HealthyRun r g) (dr : DrainedAt ep r g a A.slot z)
    (transfer : ShortHorizonParentTransfer r g a z) (proposal : FinalProposalRows r)
    (rows : FinalCloseRows r g a z) (hA : HonestProposal r i A) (hB : HonestProposal r j B)
    (hgap : B.slot = A.slot + ep.fgSlots) (hready : max g 0 + 4 * r.1.ΔAC ≤ slotStart r A.slot)
    (ha : AcceptAt r (r.2.key A.proposer) i A)
    (hbz : slotStart r B.slot ≤ z)
    (seed : resetHeight r g + 2 ≤
      ((Reads.atCut r (r.2.key A.proposer) (i + 1)).node.fg.σ A.root).h)
    (he : (eventLog r (r.2.key B.proposer) j)[p]? = some e)
    (hcut : e.cut = .fg (.block B true)) :
    (let st := fgBeforeCall r (r.2.key B.proposer) j (p + 1)
     (st.σ A.root).h < (st.σ B.root).h) ∧
    resetHeight r g + 2 ≤ ((Reads.atCut r (r.2.key B.proposer) (j + 1)).node.fg.σ B.root).h := by
  have hg : A.slot + 2 ≤ B.slot := by have := ep.two_le_fgSlots; omega
  have hm : slotStart r (A.slot + 2) ≤ slotStart r B.slot :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hg) (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)
  have hclose : slotStart r A.slot + 6 * r.1.ΔAC ≤ z := by
    unfold slotStart at hm hbz ⊢
    push_cast at hm
    linarith only [hm, hbz, r.1.ΔAC_pos]
  obtain ⟨Pr, _, hparent, hAP, hPr⟩ := (shortHorizonParentTransfer_iff r g a z).mp transfer
    A.slot i j A B run dr hA hB le_rfl hg hclose hbz p e he hcut
  have hj := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hx : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r j) := by
    rw [proposed_evtTime hB.1]
    exact fun hf => hB.2 (r.2.faultyAt_mono (le_add_of_nonneg_right r.1.ΔAC_pos.le) hf)
  have hr := reachable_fgBeforeCall (r := r) (r.2.key B.proposer) j p
  have coh := FGProjection.RunCuts.held_coherent r run.1.1 run.1.2 (S := HonestBlocks r)
    (fun _ ⟨x, k, _, _, _, _, _, h⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, k, h⟩)
  have hapre : A ∈ (fgBeforeCall r (r.2.key B.proposer) j p).tree := by
    have h := ProtocolBlocks.anc_of_anc_universe hr coh
      (fgBeforeCall_honestBlocks run.1.1 hj hx) hAP hPr
    by_cases eq : A = Pr
    · exact eq ▸ hPr
    · exact (Anc.mem h eq).1
  obtain ⟨K, hcover, hrows⟩ := rows.supply i j A B run dr hA hB hgap hready ha hbz p e he hcut hapre
  exact final_adjacent_step r run dr hcover ha hB hgap hbz he hcut hPr hparent hAP
    (final_rows_at_accept r proposal hB.1 (by omega) hPr hparent) seed hrows

open Goldilocks FGProjection.RunCuts in
/-- Move the three strict height steps from their accepting calls into the
fourth anchor's post-event store. The first anchor is not reselected. -/
theorem final_window_advance_of_steps (clean : CleanRun r) {x y w : V} {i j k p q s : Nat}
    {A B C D : Beacon (Fintype.card V)}
    (hAB : Goldilocks.Anc (HonestBlocks r) A B)
    (hBC : Goldilocks.Anc (HonestBlocks r) B C)
    (hCD : Goldilocks.Anc (HonestBlocks r) C D)
    (hB : B ∈ (fgBeforeCall r x i p).tree)
    (hC : C ∈ (fgBeforeCall r y j q).tree)
    (hD : D ∈ (fgBeforeCall r w k s).tree)
    (h₁ : ((fgBeforeCall r x i p).σ A.root).h < ((fgBeforeCall r x i p).σ B.root).h)
    (h₂ : ((fgBeforeCall r y j q).σ B.root).h < ((fgBeforeCall r y j q).σ C.root).h)
    (h₃ : ((fgBeforeCall r w k s).σ C.root).h < ((fgBeforeCall r w k s).σ D.root).h) :
    let st := (Reads.atCut r w (k+1)).node.fg
    st.Anc A D ∧ (st.σ A.root).h + 3 ≤ (st.σ D.root).h := by
  intro st
  have coh := held_coherent r clean.1 clean.2 (S := HeldBlocks r) subset_rfl
  have honestSub : HonestBlocks r ⊆ HeldBlocks r := by
    rintro E ⟨v, l, _, _, _, _, _, hE⟩
    exact mem_heldBlocks.mpr ⟨v, l, hE⟩
  have callSub (v : V) (l t : Nat) : (fgBeforeCall r v l t).tree ⊆ HeldBlocks r :=
    fun _ h => mem_heldBlocks.mpr ⟨v, l+1, (fgBeforeCall_tree_bounds v l t).2 h⟩
  have cutSub : st.tree ⊆ HeldBlocks r := fun _ h => mem_heldBlocks.mpr ⟨w, k+1, h⟩
  have hD' : D ∈ st.tree := (fgBeforeCall_tree_bounds w k s).2 hD
  have hr := reachable_atCut (r := r) w (k+1)
  have restrict {E F : Beacon (Fintype.card V)} {v l t}
      (h : Goldilocks.Anc (HonestBlocks r) E F) (hF : F ∈ (fgBeforeCall r v l t).tree) :
      E ∈ (fgBeforeCall r v l t).tree := by
    have ha := ProtocolBlocks.anc_of_anc_universe (reachable_fgBeforeCall (r := r) v l t)
      coh (callSub v l t) (h.mono honestSub) hF
    by_cases he : E = F
    · exact he ▸ hF
    · exact (Anc.mem ha he).1
  have inCut {E : Beacon (Fintype.card V)}
      (h : Goldilocks.Anc (HonestBlocks r) E D) : E ∈ st.tree := by
    have ha := ProtocolBlocks.anc_of_anc_universe hr coh cutSub (h.mono honestSub) hD'
    by_cases he : E = D
    · exact he ▸ hD'
    · exact (Anc.mem ha he).1
  have transfer {E : Beacon (Fintype.card V)} {v l t}
      (hE : E ∈ (fgBeforeCall r v l t).tree) (hE' : E ∈ st.tree) :
      (fgBeforeCall r v l t).σ E.root = st.σ E.root :=
    ProtocolBlocks.σ_eq_of_mem (reachable_fgBeforeCall (r := r) v l t) hr coh.1
      (callSub v l t) cutSub hE hE'
  have hBD := hBC.trans hCD
  have hAD : Goldilocks.Anc (HonestBlocks r) A D := hAB.trans hBD
  have ha := inCut hAD
  have hb := inCut hBD
  have hc := inCut hCD
  rw [transfer (restrict hAB hB) ha, transfer hB hb] at h₁
  rw [transfer (restrict hBC hC) hb, transfer hC hc] at h₂
  rw [transfer (restrict hCD hD) hc, transfer hD hD'] at h₃
  exact ⟨ProtocolBlocks.anc_of_anc_universe hr coh cutSub (hAD.mono honestSub) hD', by omega⟩

open Goldilocks in
/-- Compose the fixed anchors using healed ancestry for the anchors whose
closes fit in the window. At the fourth anchor only the actual parent must
extend the third anchor: the final deadline can precede the fourth close. -/
theorem final_window_of_own_accepts {g a z : Time} {u i j k l p q s : Nat}
    {A B C D : Beacon (Fintype.card V)} (run : HealthyRun r g) (heal : HealedFrom r u z)
    (dr : DrainedAt ep r g a u z) (transfer : ShortHorizonParentTransfer r g a z)
    (hA : HonestProposal r i A) (hB : HonestProposal r j B)
    (hC : HonestProposal r k C) (hD : HonestProposal r l D)
    (hu : u ≤ A.slot) (hAB : A.slot < B.slot) (hBC : B.slot < C.slot)
    (hgap : C.slot + 2 ≤ D.slot) (hz : slotStart r D.slot ≤ z)
    {eB eC eD}
    (heB : (eventLog r (r.2.key B.proposer) j)[p]? = some eB)
    (heC : (eventLog r (r.2.key C.proposer) k)[q]? = some eC)
    (heD : (eventLog r (r.2.key D.proposer) l)[s]? = some eD)
    (hcB : eB.cut = .fg (.block B true)) (hcC : eC.cut = .fg (.block C true))
    (hcD : eD.cut = .fg (.block D true)) :
    let b := fgBeforeCall r (r.2.key B.proposer) j (p+1)
    let c := fgBeforeCall r (r.2.key C.proposer) k (q+1)
    let d := fgBeforeCall r (r.2.key D.proposer) l (s+1)
    (b.σ A.root).h < (b.σ B.root).h → (c.σ B.root).h < (c.σ C.root).h →
    (d.σ C.root).h < (d.σ D.root).h →
    let st := (Reads.atCut r (r.2.key D.proposer) (l+1)).node.fg
    st.Anc A D ∧ (st.σ A.root).h + 3 ≤ (st.σ D.root).h := by
  intro b c d h₁ h₂ h₃ st
  have close {v : Nat} (h : v ≤ C.slot) : slotStart r v + 6 * r.1.ΔAC ≤ z := by
    have hle : slotStart r (v+2) ≤ slotStart r D.slot :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ((Nat.add_le_add_right h 2).trans hgap))
        (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)
    unfold slotStart at hle hz ⊢
    push_cast at hle
    linarith only [hle, hz, r.1.ΔAC_pos]
  obtain ⟨P, hP, hparent, hCP, _⟩ := (shortHorizonParentTransfer_iff r g a z).mp transfer
    u k l C D run dr hC hD (hu.trans (hAB.trans hBC).le) hgap (close le_rfl) hz s eD heD hcD
  have held {y j p e X} (he : (eventLog r y j)[p]? = some e)
      (hc : e.cut = .fg (.block X true)) : X ∈ (fgBeforeCall r y j (p+1)).tree := by
    obtain ⟨_, _, _, _, _, _, hw, _, _⟩ :=
      Store.onBlock_fields (fgBeforeCall_of_accepted_block he hc)
    exact congrFun hw X.root |>.trans (Function.update_self _ _ _)
  have hDm := held heD hcD
  have hl := (isCall_of_log_index (r := r) (List.getElem?_eq_some_iff.mp heD).1).1
  have ht : evtTime r l = slotStart r D.slot := proposed_time hD.1
  have hy : r.2.point.HonestAt (r.2.key D.proposer) (evtTime r l) :=
    fun hf => hD.2 (r.2.faultyAt_mono (by linarith only [ht, r.1.ΔAC_pos]) hf)
  have hm := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r run.1.1).cutTime_mono
  have hDH : D ∈ HonestBlocks r := ⟨r.2.key D.proposer, l+1, evtTime r l,
    hl, hm 0 (l+1) (Nat.zero_le _) hl, fun n hn => hm (n+1) (l+1) hn hl,
    hy, (fgBeforeCall_tree_bounds (r.2.key D.proposer) l (s+1)).2 hDm⟩
  exact final_window_advance_of_steps r run.1
    (heal i j A B hA hB hu hAB (close hBC.le))
    (heal j k B C hB hC (hu.trans hAB.le) hBC (close le_rfl)) (hCP.tail ⟨hP, hDH, hparent⟩)
    (held heB hcB) (held heC hcC) hDm h₁ h₂ h₃

end Consensus.EpbsGoldilocks

end
