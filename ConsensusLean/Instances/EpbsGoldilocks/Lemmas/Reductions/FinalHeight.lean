module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FinalWindow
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

end Consensus.EpbsGoldilocks

end
