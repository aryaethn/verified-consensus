module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusDrained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LowFinalized
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Prefix
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined

/-! # The proposer walk's domain on a source's line, from the honest attestations

The frame-case domain input of `fastLocksComparable_of_drained_reset`. Every honest FG
attestation above the reset height is sourced by a high joint lock `l'` (`AttSourcedByLock`), so
it names a block `T` below `l'`'s target block. For a source `l` with target `⟨P, st⟩`, the source
and `l'` have a common honest block `Y` above both `P` and `l'`'s block, and when `st` is FULL or
EMPTY a node of `Y`'s root refining `⟨P, st⟩`: across slots by the earlier source's carry to the
later source's counted ballot (the status carry `StatusCarried` when `l` is earlier, the beacon
carry `highCarry_at` when `l'` is earlier), within a slot by the refined same-slot comparability.
So `T` is at or below `P`, or at or above `P` (when `st` is PENDING), or at or above a child of
`P` binding `st` (`HeldStatusLine`): the stock comparison of authenticated record sources
(Goldilocks/Lemmas/Growing/Obligations/Healthy/CurrentSources.lean:126-150), where ePBS asks the
status of the child because the PTC and envelope observations can split FULL and EMPTY below the
next block. At the proposer's read this puts `P` on a viable line with a child binding `st`
(`viable_line_local`, the store-level argument of `Healthy/FullDomain.lean` with the attestation
premise asked of the read store only), and the line is in the walk domain
(`proposerDomain_of_viable`). -/

public section

namespace Consensus.EpbsGoldilocks

open Family
open FGProjection.RunCuts (HeldBlocks)

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The honest attestations above `H` released before cut `k` are on `b`'s status line**: each
names a held block `T` at or below `b`, at or above `b` when `st` is PENDING, or at or above a
held child of `b` binding `st`. The held-block form of the `hCst` input of `Healthy/FullDomain`. -/
def HeldStatusLine (r : (epbsSystem ep V).Run) (H : Nat) (b : Beacon (Fintype.card V))
    (st : Status) (k : Nat) : Prop :=
  ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
    r.2.point.HonestAt w r.2.horizon →
    ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → H < a.h →
      ∃ T ∈ HeldBlocks r, T.root = a.T ∧
        (Goldilocks.Anc (HeldBlocks r) T b ∨
          (st = .pending ∧ Goldilocks.Anc (HeldBlocks r) b T) ∨
          ∃ C ∈ HeldBlocks r, ChildBinds b C st ∧ Goldilocks.Anc (HeldBlocks r) C T)

theorem heldStatusLine_iff {H : Nat} {b : Beacon (Fintype.card V)} {st : Status} {k : Nat} :
    HeldStatusLine r H b st k ↔
      ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
        r.2.point.HonestAt w r.2.horizon →
        ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → H < a.h →
          ∃ T ∈ HeldBlocks r, T.root = a.T ∧
            (Goldilocks.Anc (HeldBlocks r) T b ∨
              (st = .pending ∧ Goldilocks.Anc (HeldBlocks r) b T) ∨
              ∃ C ∈ HeldBlocks r, ChildBinds b C st ∧ Goldilocks.Anc (HeldBlocks r) C T) :=
  Iff.rfl

/-! ### The store-level viable line -/

/-- Fewer than `q` validators are faulty at the horizon of a drained run. -/
private theorem faulty_lt_q {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    (L : Family.Local ep (Model.pubOf r.1)) :
    ({x | r.2.point.HonestAt (r.2.key x) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
      (Family.params L).toParams.fg.q := by
  let Hs : Set (Fin (Fintype.card V)) := {x | r.2.point.HonestAt (r.2.key x) r.2.horizon}
  have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
    ext x
    simp [Hs, EnvPoint.HonestAt]
  have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
      Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V :=
    hD.2.2.1.2.1.1
  have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [hf])
  change Hsᶜ.ncard < (2 * Fintype.card V + 2) / 3
  rw [hc]
  omega

/-- The store-level case split of `Healthy/FullDomain.lean` (`viable_or_child`, private there):
in a reachable store with fewer than `q` faulty validators, where every honest attestation above
`H` names a block at or below `b` or at or above a child of `b` binding `st₀`, a held `b` at state
height above `H` is viable or has a held child binding `st₀` with a viable descendant. -/
private theorem viable_or_child {sp : Goldilocks.AC.ACParams}
    {st : Goldilocks.Store sp.toParams (Header sp.n)} {acp₀ : Header sp.n}
    (hr : st.Reachable acp₀) {Hs : Set (Fin sp.n)} (hq : Hsᶜ.ncard < sp.toParams.fg.q) (H : Nat)
    {b : Beacon sp.n} {st₀ : Status}
    (hT : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, a.val ∈ Hs → H < a.h → ∀ E ∈ st.tree,
      E.root = a.T → st.Anc E b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C E)
    (hh : H + 1 ≤ (st.σ b.root).h) :
    st.IsViable b ∨
      ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ ∃ W ∈ st.tree, st.Anc C W ∧ st.IsViable W := by
  have hcoh := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1
  obtain ⟨-, hJt, -, ⟨KJ, hKJt, hKJ, hKj⟩, -, ⟨X, hX, hXh⟩, -⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ st hr
  by_cases hm : st.hmax ≤ (st.σ b.root).h
  · exact Or.inl (Or.inl hm)
  push Not at hm
  obtain ⟨Z, -, hZX, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
    ProtocolBlocks.entry_att_of_lt hr hq hX (st.hmax - 1) (by omega) (by omega)
  obtain ⟨E, hE, hEX, hEh, hET⟩ :=
    ProtocolBlocks.entry_at_height hr hX (h := st.hmax - 1) (by omega) (by omega)
  have hZT : (st.σ Z.root).Th = E.root := by
    rcases Goldilocks.Anc.total hcoh hZX hEX with h | h
    · exact (Goldilocks.Healing.Th_eq_of_anc hr h (hZh.trans hEh.symm).symm).symm.trans hET
    · exact (Goldilocks.Healing.Th_eq_of_anc hr h (hZh.trans hEh.symm)).trans hET
  rcases hT Y hY a ha haH (by omega) E hE (hZT ▸ haT).symm with hEb | ⟨C, hCk, hCB, hCE⟩
  swap
  · exact Or.inr ⟨C, hCk, hCB, X, hX, hCE.trans hEX, Or.inl hXh.ge⟩
  have hbh : (st.σ b.root).h + 1 = st.hmax := by
    have := Goldilocks.Healing.h_le_of_store_anc hr hEb
    omega
  by_cases hj : st.hj + 1 < st.hmax
  · exact Or.inl (Or.inr ⟨hbh, Or.inl hj⟩)
  have hjm := ProtocolBlocks.hj_lt_hmax_of_reachable hr
  obtain ⟨Y', hY', a', ha', haH', hah', haT'⟩ :=
    ProtocolBlocks.J_honest_att hr hq (H := H) (by omega)
  rcases hT Y' hY' a' ha' haH' hah' st.J hJt haT'.symm with hJb | ⟨C, hCk, hCB, hCJ⟩
  · exact Or.inl (Or.inr ⟨hbh, Or.inr hJb⟩)
  obtain ⟨J', hJ', hJr, hJK, -⟩ := Goldilocks.Store.J_entry_hj _ _ hr hKJt
  obtain rfl : J' = st.J := hcoh.1 hJ' hJt (hJr.trans hKJ)
  have hKh := ProtocolBlocks.hj_lt_h hr hKJt
  exact Or.inr ⟨C, hCk, hCB, KJ, hKJt, hCJ.trans hJK, Or.inl (by omega)⟩

/-- **`b` on a viable line at an honest read, in an erased frame of the read store**, with the
attestation premise asked of the read store only (`Healthy/FullDomain.lean`'s
`viable_line_at_read_erase` asks it of every store, which fails at stores not holding `b`):
`b` is in the viable tree, and it is a viable head or has a child binding `st₀` in the viable tree
when `st₀` is FULL or EMPTY. From `HeldStatusLine` at the cut. -/
theorem viable_line_local (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} {st₀ : Status}
    (hL : HeldStatusLine r (resetHeight r g) b st₀ k)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hFb : (Reads.atCut r v k).node.fg.Anc (Reads.atCut r v k).node.fg.F b)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    {L : Family.Local ep (Model.pubOf r.1)} (hfg : L.node.fg = (Reads.atCut r v k).node.fg) :
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    eraseBlock b ∈ Φ.viableTree Φ.tree ∧ (st₀ ≠ .pending → (eraseBlock b ∈ Φ.viableHeads ∨
      ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds (eraseBlock b) C st₀)) := by
  intro Φ
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  set S := (Reads.atCut r v k).node.fg with hS
  have hΦ : Φ = eraseFrame S.toFrame := by
    change eraseFrame L.node.fg.toFrame = _
    rw [hfg]
  rw [hΦ]
  have hrK : S.Reachable (epbsAC (Family.params (Reads.atCut r v k))).genesisPayload :=
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v k)).1
  have hcoh := heldBlocks_coherent hv hnc
  have hheld : S.tree ⊆ HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, k, h⟩
  -- the held status line, read in the store
  have hT : ∀ Y ∈ S.tree, ∀ a ∈ Y.fgPayload,
      a.val ∈ ({x | r.2.point.HonestAt (r.2.key x) r.2.horizon} : Set (Fin (Fintype.card V))) →
      resetHeight r g < a.h → ∀ E ∈ S.tree, E.root = a.T →
        S.Anc E b ∨ (st₀ = .pending ∧ S.Anc b E) ∨
          ∃ C ∈ S.tree, ChildBinds b C st₀ ∧ S.Anc C E := by
    intro Y hY a ha haH hH E hE hEr
    obtain ⟨j, hj, t, o, hs, ho, hom⟩ := held_att_released hv hn hY ha haH
    obtain ⟨T, hT, hTr, h⟩ := heldStatusLine_iff.mp hL j hj _ t o hs ho haH a hom hH
    obtain rfl : T = E := hcoh.1 hT (hheld hE) (hTr.trans hEr.symm)
    rcases h with h | ⟨hp, h⟩ | ⟨C, -, hCB, hCT⟩
    · exact Or.inl (store_anc_of_held_anc hcoh h hbk)
    · exact Or.inr (Or.inl ⟨hp, store_anc_of_held_anc hcoh h hE⟩)
    · have hCE := store_anc_of_held_anc hcoh hCT hE
      exact Or.inr (Or.inr ⟨C, anc_mem_left hCE hE, hCB, hCE⟩)
  have frame_anc : ∀ {B W : Beacon (Fintype.card V)}, S.Anc S.F B → S.Anc B W →
      S.toFrame.Anc B W := by
    intro B W hFB hBW
    induction hBW with
    | refl => exact .refl
    | @tail Y W' hBY hYW ih =>
      exact ih.tail ⟨⟨hYW.1, hFB.trans hBY⟩, ⟨hYW.2.1, (hFB.trans hBY).tail hYW⟩, hYW.2.2⟩
  have inVT : ∀ {B W : Beacon (Fintype.card V)}, B ∈ S.tree → S.Anc S.F B → W ∈ S.tree →
      S.Anc B W → S.IsViable W → B ∈ S.toFrame.viableTree S.toFrame.tree :=
    fun hB hFB hW hBW hWv =>
      ⟨⟨hB, hFB⟩, frame_anc .refl hFB, _, ⟨hW, hFB.trans hBW⟩, ⟨hW, hFB.trans hBW, hWv⟩,
        frame_anc hFB hBW⟩
  have erase_vt : ∀ {B : Beacon (Fintype.card V)},
      B ∈ S.toFrame.viableTree S.toFrame.tree →
      eraseBlock B ∈ (eraseFrame S.toFrame).viableTree (eraseFrame S.toFrame).tree := by
    rintro B ⟨hB, hFB, W, hW, hWv, hBW⟩
    exact ⟨⟨B, hB, rfl⟩, anc_erase hFB, eraseBlock W, ⟨W, hW, rfl⟩, ⟨W, hWv, rfl⟩, anc_erase hBW⟩
  by_cases hp : st₀ = .pending
  · -- PENDING: every honest target is comparable with `b`
    have hvt := ProtocolBlocks.mem_viableTree_of_line hrK (faulty_lt_q hD (Reads.atCut r v k))
      (resetHeight r g) (Pb := b) (fun Y hY a ha haH hH E hE hEr => by
        rcases hT Y hY a ha haH hH E hE hEr with h | ⟨-, h⟩ | ⟨C, -, hCB, -⟩
        · exact Or.inl h
        · exact Or.inr h
        · rw [hp] at hCB; exact hCB.2.2.elim) hbk hFb .refl hh
    obtain ⟨-, hFB, W, hW, hWv, hBW⟩ := hvt
    exact ⟨erase_vt ⟨⟨hbk, hFb⟩, hFB, W, ⟨hW, hWv.2.1⟩, hWv, hBW⟩, fun h => (h hp).elim⟩
  · rcases viable_or_child hrK (faulty_lt_q hD (Reads.atCut r v k)) (resetHeight r g)
        (st₀ := st₀) (fun Y hY a ha haH hH E hE hEr => by
          rcases hT Y hY a ha haH hH E hE hEr with h | ⟨h, -⟩ | h
          · exact Or.inl h
          · exact (hp h).elim
          · exact Or.inr h) hh with
      hbv | ⟨C, hCk, hCB, W, hW, hCW, hWv⟩
    · have h := inVT hbk hFb hbk .refl hbv
      exact ⟨erase_vt h, fun _ => Or.inl ⟨b, ⟨hbk, hFb, hbv⟩, rfl⟩⟩
    · have hbC : S.Anc b C := (show S.Anc b b from .refl).tail ⟨hbk, hCk, hCB.1⟩
      exact ⟨erase_vt (inVT hbk hFb hW (hbC.trans hCW) hWv),
        fun _ => Or.inr ⟨eraseBlock C, erase_vt (inVT hCk (hFb.trans hbC) hW hCW hWv), hCB⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The proposer walk's domain below `x`, from the held status line** (`proposerDomain_of_read`
with `HeldStatusLine` at the proposal event for `hCst`). At the proposal `C`, for `x` on a block
`b` of the proposer's store above its finalized block and above the reset height, with the
honest attestations on `b`'s status line for `x`'s status and an honest slot-`C.slot − 1` ballot
extending `x`: every node at or below `x` is in the walk domain. Applies to any source, fast or
slow. -/
theorem proposerDomain_of_statusLine (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {avail : PayloadId → Time → Prop} (hS : ServiceR r avail) (hSS : SampleSound r avail)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hz : evtTime r i ≤ z)
    (hgw : g ≤ slotStart r (C.slot - 1)) {a : HeadVote (Fintype.card V)} {ja : Nat}
    (ha : EmittedAt r a ja) (has : a.slot = C.slot - 1) {x : Node}
    (hxa : RunExtends r x a.target) {b : Beacon (Fintype.card V)} (hbr : b.root = x.root)
    (hL : HeldStatusLine r (resetHeight r g) b x.status i)
    (hbk : b ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree)
    (hFb : (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
      (Reads.atCut r (r.2.key C.proposer) i).node.fg.F b)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r (r.2.key C.proposer) i).node.fg.σ b.root).h) :
    ∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
        (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) y x →
      AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node)).tree y := by
  set y := r.2.key C.proposer
  have hcall : IsCall r y i := Family.tick_isCall hv hC.1
  have hil : i < r.2.events.length := hcall.1
  have hfg : (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg =
      (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i (C.slot - 1)
    rw [show slotStart r (C.slot - 1 + 1) = 4 * r.1.ΔAC * C.slot by
      rw [show C.slot - 1 + 1 = C.slot by omega]; rfl] at h
    exact h
  obtain ⟨hbV, hTop⟩ := viable_line_local hv hnc hD hL hbk hFb hh hfg
  exact proposerDomain_of_viable hv hnc hS hSS hD.2.2.2.1.1 hD.2.2.1 hC hpos hy hcall hz hgw ha
    has hxa hbV hbr.symm hTop

/-! ### The held status line of a source -/

/-- A node refining-below another, read at an honest block of its root, gives an honest block of
the other's root above it. -/
private theorem anc_of_runExtends (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r)
    {x y : Node} (hxr : X.root = x.root) (h : RunExtends r x y) :
    ∃ Y ∈ HonestBlocks r, Y.root = y.root ∧ Goldilocks.Anc (HonestBlocks r) X Y := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp h
  have hxe : x = ⟨X.root, x.status⟩ := by
    cases x; simp only [Node.mk.injEq, and_true]; exact hxr.symm
  rw [hxe] at hE
  exact anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hX hE

/-- **The status geometry.** If `⟨P, st⟩` (`st` FULL or EMPTY) refines into a node `y` whose
honest block `Y` is above a held block `T`, then `T` is at or below `P` or at or above the child
of `P` on the line to `Y`, which binds `st` (`extends_child`). -/
private theorem below_or_binds (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    {st : Status} (hst : st ≠ .pending) {y : Node} (hy : RunExtends r ⟨P.root, st⟩ y)
    {Y : Beacon (Fintype.card V)} (hY : Y ∈ HonestBlocks r) (hYr : Y.root = y.root)
    {T : Beacon (Fintype.card V)} (hTY : Goldilocks.Anc (HeldBlocks r) T Y) :
    Goldilocks.Anc (HeldBlocks r) T P ∨
      ∃ C ∈ HeldBlocks r, ChildBinds P C st ∧ Goldilocks.Anc (HeldBlocks r) C T := by
  have hcoh := heldBlocks_coherent hv hnc
  have hsub := honestBlocks_subset_held (r := r)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono hsub
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp hy
  by_cases hne : y.root = P.root
  · obtain rfl : Y = P := hinj hY hP (hYr.trans hne)
    exact Or.inl hTY
  obtain ⟨st', C, hC, hCB, hst', hCy⟩ :=
    extends_child (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hP hE hne
  obtain rfl : st' = st := by
    rcases hst' with h | h
    · exact absurd h hst
    · exact h.symm
  obtain ⟨Y', hY', hY'r, hCY'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hC hCy
  obtain rfl : Y' = Y := hinj hY' hY (hY'r.trans hYr.symm)
  have hCY : Goldilocks.Anc (HeldBlocks r) C Y' :=
    (show Goldilocks.Anc (HonestBlocks r) C Y' from hCY').mono hsub
  rcases Goldilocks.Anc.total hcoh hCY hTY with h | h
  · exact Or.inr ⟨C, hsub hC, hCB, h⟩
  · rcases h.cases_tail with rfl | ⟨Z, hTZ, hZC⟩
    · exact Or.inr ⟨C, hsub hC, hCB, .refl⟩
    · obtain rfl : Z = P := hcoh.1 hZC.1 (hsub hP) (Option.some.inj (hZC.2.2.symm.trans hCB.1))
      exact Or.inl hTZ

set_option backward.isDefEq.respectTransparency false in
/-- **The held status line of a source, in a drained run.** Let `l` be a source with target
`⟨P, st⟩` (`P` honest), held by `z`, with: a counted honest ballot of its slot refining its
target, cast by `z` (`hcnt`); its beacon carried to every later ballot cast by `z` (`hBA`); its
target refined-comparable with every high joint lock of its slot held by `z` (`hsame`); and, when
`st` is FULL or EMPTY, membership in the high source family of R's status carry (`hQ`). Then the
honest attestations above the reset height released before a cut `k` held by `z` are on `P`'s
status line for `st`. Fast and slow sources both fit (`heldStatusLine_of_highLock` is the fast
instance). -/
theorem heldStatusLine_of_source (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    {l : Lock} {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hPr : P.root = l.target.root)
    (hcnt : ∃ c jc, EmittedAt r c jc ∧ r.2.cutTime (jc + 1) ≤ z ∧ c.slot = l.slot ∧
      RunExtends r l.target c.target)
    (hBA : ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z → l.slot < c.slot →
      BallotAbove r l.target.root c)
    (hsame : ∀ l' n', HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l' n' →
      n' ≤ r.2.events.length → r.2.cutTime n' ≤ z → l'.slot = l.slot →
      NodesComparable r l.target l'.target)
    (hQ : l.target.status ≠ .pending → ∃ n,
      HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) l n ∧
        n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)
    {k : Nat} (hk : k ≤ r.2.events.length) (hkz : r.2.cutTime k ≤ z) :
    HeldStatusLine r (resetHeight r g) P l.target.status k := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hsub := honestBlocks_subset_held (r := r)
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  set σ := (g / (4 * r.1.ΔAC)).toNat + 3
  have hgσ : g ≤ 4 * r.1.ΔAC * σ := g_le_floor g _ (by positivity)
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ
  have hBA' := highCarry_at hv hnc hD hF (by omega) le_rfl
  have hCnt := refinedCountedBefore_of_run_horizon hv hF
  have hxe : l.target = ⟨P.root, l.target.status⟩ := by
    cases hlt : l.target; rw [hlt] at hPr; simp only [Node.mk.injEq, and_true]; exact hPr.symm
  rw [heldStatusLine_iff]
  intro j hj w t o hs ho hw a hom hH
  obtain ⟨l', hl', T, hT, hTr, L', hL', hL'r, hTL'⟩ :=
    attSourcedByLock_iff.mp (attSourcedByLock_of_drained hv hnc hD) j w t o hs ho hw a hom hH
  have hj1 : j + 1 ≤ r.2.events.length := by omega
  have hj1z : r.2.cutTime (j + 1) ≤ z := (hmono (j + 1) k (by omega) hk).trans hkz
  obtain ⟨⟨R', hR', hR'r⟩, c', jc', hjc', hc', hc's, hext', -, -⟩ :=
    hCnt l' (j + 1) (highLock_iff.mp hl').1
  obtain rfl : R' = L' := hcoh.1 (hsub hR') hL' (hR'r.trans hL'r.symm)
  have hc'z : r.2.cutTime (jc' + 1) ≤ z := (hmono (jc' + 1) (j + 1) (by omega) hj1).trans hj1z
  -- a common honest block above `P` and `l'`'s block, refining `l` when FULL or EMPTY
  obtain ⟨Y, hY, hPY, hLY, hyY⟩ : ∃ Y ∈ HonestBlocks r, Goldilocks.Anc (HonestBlocks r) P Y ∧
      Goldilocks.Anc (HonestBlocks r) R' Y ∧
      (l.target.status ≠ .pending → ∃ y, RunExtends r l.target y ∧ Y.root = y.root) := by
    rcases lt_trichotomy l.slot l'.slot with hlt | heq | hgt
    · -- `l` earlier: `l'`'s counted ballot, above `P` (beacon carry), refining `l` (status carry)
      obtain ⟨Y, hY, hYr, hRY⟩ := anc_of_runExtends hv hnc hR' hR'r hext'
      obtain ⟨R, hR, hRr, Tc, hTc, hTcr, hRTc⟩ :=
        ballotAbove_iff.mp (hBA c' jc' hc' hc'z (hc's ▸ hlt))
      obtain rfl : R = P := hcoh.1 (hsub hR) (hsub hP) (hRr.trans hPr.symm)
      obtain rfl : Tc = Y := hcoh.1 (hsub hTc) (hsub hY) (hTcr.trans hYr.symm)
      refine ⟨Tc, hTc, hRTc, hRY, fun hst => ⟨c'.target, ?_, hYr⟩⟩
      obtain ⟨n, hQn, hn, hnz⟩ := hQ hst
      exact statusCarried_iff.mp (statusCarried_of_drained_resetHigh hv hnc hD hAdm) l n l'
        (j + 1) ⟨hQn, hn, hnz⟩ ⟨(hl'.mono (by omega)).highSource, hj1, hj1z⟩ hlt hst c' jc' hc'
        hc'z hc's hext' (hBA c' jc' hc' hc'z (hc's ▸ hlt))
    · rcases nodesComparable_iff.mp (hsame l' (j + 1) hl' hj1 hj1z heq.symm) with h | h
      · obtain ⟨Y, hY, hYr, hPY⟩ := anc_of_runExtends hv hnc hP hPr h
        obtain rfl : Y = R' := hcoh.1 (hsub hY) (hsub hR') (hYr.trans hR'r.symm)
        exact ⟨Y, hY, hPY, .refl, fun _ => ⟨l'.target, h, hR'r⟩⟩
      · obtain ⟨Y, hY, hYr, hRY⟩ := anc_of_runExtends hv hnc hR' hR'r h
        obtain rfl : Y = P := hcoh.1 (hsub hY) (hsub hP) (hYr.trans hPr.symm)
        exact ⟨Y, hY, .refl, hRY, fun _ => ⟨l.target, ⟨Y, hY, .refl⟩, hPr⟩⟩
    · -- `l'` earlier: `l`'s counted ballot, above `l'`'s block (beacon carry)
      obtain ⟨c, jc, hc, hcz, hcs, hext⟩ := hcnt
      obtain ⟨Y, hY, hYr, hPY⟩ := anc_of_runExtends hv hnc hP hPr hext
      obtain ⟨R, hR, hRr, Tc, hTc, hTcr, hRTc⟩ :=
        ballotAbove_iff.mp (hBA' l' (j + 1) hl' hj1 hj1z c jc hc hcz (hcs ▸ hgt))
      obtain rfl : R = R' := hcoh.1 (hsub hR) (hsub hR') (hRr.trans hR'r.symm)
      obtain rfl : Tc = Y := hcoh.1 (hsub hTc) (hsub hY) (hTcr.trans hYr.symm)
      exact ⟨Tc, hTc, hPY, hRTc, fun _ => ⟨c.target, hext, hYr⟩⟩
  have hTY : Goldilocks.Anc (HeldBlocks r) T Y := hTL'.trans (hLY.mono hsub)
  refine ⟨T, hT, hTr, ?_⟩
  rcases Goldilocks.Anc.total hcoh hTY (hPY.mono hsub) with h | h
  · exact Or.inl h
  by_cases hst : l.target.status = .pending
  · exact Or.inr (Or.inl ⟨hst, h⟩)
  obtain ⟨y, hly, hYy⟩ := hyY hst
  rw [hxe] at hly
  rcases below_or_binds hv hnc hP hst hly hY hYy hTY with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

set_option backward.isDefEq.respectTransparency false in
/-- **The held status line of a high joint lock** (`heldStatusLine_of_source` for
`HighLock (slot(g) + 3) (resetHeight g)`): the counted ballot from
`refinedCountedBefore_of_run_horizon`, the beacon carry from `highCarry_at`, the same-slot
comparability from `jointLocks_sameSlot` (relays from `NetService`), and R's family by
monotonicity in the floor. The lock is held at a cut `n` by `z`, with its slot's same-slot
deadline `ts(l.slot) + 3Δ` by `z`. -/
theorem heldStatusLine_of_highLock (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    {l : Lock} {n : Nat} (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z)
    (hsz : 4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root)
    {k : Nat} (hk : k ≤ r.2.events.length) (hkz : r.2.cutTime k ≤ z) :
    HeldStatusLine r (resetHeight r g) P l.target.status k := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  set σ := (g / (4 * r.1.ΔAC)).toNat + 3
  have hgσ : g ≤ 4 * r.1.ΔAC * σ := g_le_floor g _ (by positivity)
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ
  obtain ⟨-, c, jc, hjc, hc, hcs, hext, -, -⟩ :=
    refinedCountedBefore_of_run_horizon hv hF l n (highLock_iff.mp hl).1
  have hnet := hD.2.2.2.1.1
  refine heldStatusLine_of_source hv hnc hD hAdm hP hPr
    ⟨c, jc, hc, (hmono (jc + 1) n (by omega) hn).trans hnz, hcs, hext⟩
    (highCarry_at hv hnc hD hF (by omega) le_rfl l n hl hn hnz)
    (fun l' n' hl' _ _ heq => jointLocks_sameSlot hv hnc (regularRelayed_of_netService hv hnet)
      (optimisticRelayed_of_netService hv hnet) hF (honestEmitsOnce_of_run hv) hgσ l n l' n'
      (highLock_iff.mp hl).1 (highLock_iff.mp hl').1 heq.symm hsz)
    (fun _ => ⟨n, (hl.mono (by omega)).highSource, hn, hnz⟩) hk hkz

set_option backward.isDefEq.respectTransparency false in
/-- **The frame-case domain of a high fast lock** (the per-lock `hdom` of
`fastLocksComparable_of_drained_reset`). At the proposal `C` of slot `s + 1` in a run drained at
`C.slot`, for a high joint lock `l` of a cut `n` by `z` with `l.slot < C.slot`, every honest
ballot of slot at least `C.slot − 1` cast by `ts(C.slot)` extending its
target (`hcarry`), and a block `b` of its target root in the proposer's store above that store's
finalized block: every node at or below the target is in the proposer walk's domain. The lock may
be of either joint kind (a fast lock held at a cut or an attest-duty lock), of any slot from the
floor `slot(g) + 3` up to `C.slot − 1`, held at any cut by `z`. The status
line is `heldStatusLine_of_highLock` at the proposal event, the height above the reset height is
`l`'s `HighAt` carried into the proposer's store (`σ_eq_of_mem`), and the slot-`s` ballot is a
horizon-honest seat's cast (`honest_seat_casts`). -/
theorem proposerDomain_of_highLock (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    {l : Lock} {n : Nat} (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z) (h1 : l.slot + 1 ≤ C.slot)
    (hcarry : ∀ a j, EmittedAt r a j → C.slot - 1 ≤ a.slot →
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r l.target a.target)
    {b : Beacon (Fintype.card V)} (hbk : b ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree)
    (hbr : b.root = l.target.root)
    (hFb : (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
      (Reads.atCut r (r.2.key C.proposer) i).node.fg.F b) :
    ∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
        (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) y l.target →
      AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node)).tree y := by
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hpos : 0 < C.slot := by omega
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hcoh := heldBlocks_coherent hv hnc
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hC.1).1
  have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := Proposed.evtTime_eq_slotStart hC
  set y := r.2.key C.proposer
  have hyi : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hiz : r.2.cutTime i ≤ z := (hmono i (i + 1) (Nat.le_succ i) hil).trans hz
  have hsz : 4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z := by
    have h1 : (4 * r.1.ΔAC * l.slot : Time) + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * C.slot := by
      have : ((l.slot : Int) + 1) ≤ (C.slot : Int) := by
        exact_mod_cast (by omega : l.slot + 1 ≤ C.slot)
      nlinarith
    linarith
  -- the target block is honest, and above the reset height in the proposer's store
  have hbH : b ∈ HonestBlocks r := store_subset_honestBlocks hv hil.le hyi hbk
  have hreach (w : V) (m : Nat) := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w m)).1
  have hheld (w : V) (m : Nat) : (Reads.atCut r w m).node.fg.tree ⊆ HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, m, h⟩
  have hh : resetHeight r g + 1 ≤ ((Reads.atCut r y i).node.fg.σ b.root).h := by
    obtain ⟨x, i', -, -, X, hX, hXr, hXh⟩ := highAt_iff.mp (highLock_iff.mp hl).2
    obtain rfl : X = b := hcoh.1 (hheld x i' hX) (hheld y i hbk) (hXr.trans hbr.symm)
    rw [ProtocolBlocks.σ_eq_of_mem (hreach x i') (hreach y i) hcoh.1 (hheld x i') (hheld y i) hX
      hbk] at hXh
    omega
  have hL := heldStatusLine_of_highLock hv hnc hD hAdm hl hn hnz hsz hbH hbr hil.le hiz
  -- a horizon-honest seat's slot-`s` ballot, extending the target
  have hgk := gst_le_of_drained hD
  have hk2 := ep.two_le_k
  have hks : C.slot - ep.k ≤ s - 1 := by rw [hs]; omega
  have hg1 : g ≤ 4 * r.1.ΔAC * ((s - 1 : Nat) : Int) := hgk.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hks) (by linarith))
  have hg : g ≤ 4 * r.1.ΔAC * s := hg1.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le s 1) (by linarith))
  have hgw : g ≤ slotStart r (C.slot - 1) := by
    rw [show C.slot - 1 = s by omega]; exact hg
  have hCs : (4 * r.1.ΔAC * C.slot : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    rw [hs]; push_cast; ring
  have hzC : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z := by linarith
  have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hstart : 4 * r.1.ΔAC * s ≤ r.2.horizon := by
    have h2 : (4 * r.1.ΔAC * C.slot : Time) ≤ r.2.horizon :=
      (hv.in_horizon _ (List.mem_of_getElem? hC.1)).2
    linarith
  have hFs : CommitteeHonestHalf r s :=
    (committeeHonestHalf_of_drained hv hD).mono (by omega)
  have hbad := committeeHonestHalf_iff.mp hFs s le_rfl hstart
  obtain ⟨k, hkS, hkh⟩ : ∃ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    by_contra hno
    push Not at hno
    have hsub : r.2.sel (.c1 s) ⊆ (r.2.sel (.c1 s)).filter
        (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) :=
      fun k hk => Finset.mem_filter.mpr ⟨hk, hno k hk⟩
    have h1 := Finset.card_le_card hsub
    have hpos : 0 < min (Fintype.card V) ep.headSeats := lt_min
      (Fintype.card_pos_iff.mpr ⟨y⟩) ep.headSeats_pos
    have hbad' : 2 * ((r.2.sel (.c1 s)).filter
        (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
        min (Fintype.card V) ep.headSeats := by convert hbad using 3
    omega
  have hs1 : 1 ≤ s := by
    have := gstSlot_add_le_of_drained hD
    omega
  obtain ⟨a, ja, ha, -, has⟩ :=
    honest_seat_casts hv hD.2.2.2.2.2 hD.2.2.1.2.1.2 s hs1 hg1 hzC k hkS hkh
  have hjt : r.2.cutTime (ja + 1) ≤ 4 * r.1.ΔAC * C.slot := by
    have h := (emittedAt_time hv ha).2
    rw [has] at h
    rw [hCs]; linarith
  exact proposerDomain_of_statusLine hv hnc hAdm.2.2.1 hAdm.2.2.2 hD hC hpos hy hz hgw ha
    (by omega) (hcarry a ja ha (by omega) hjt) hbr hL hbk hFb hh

set_option backward.isDefEq.respectTransparency false in
/-- **Honest proposals extend the recent fast locks, in a run drained at the proposal's slot,
with the frame-case domain discharged** (`fastLocksComparable_of_drained_reset` with
`proposerDomain_of_highLock`). Per high lock the input left is its carry to the honest ballots
of slot at least `C.slot − 1` cast by `ts(C.slot)`. -/
theorem fastLocksComparable_of_drained_carry (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hW : ∃ a j, EmittedAt r a j ∧ C.slot - 1 ≤ a.slot ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot ∧
      ∃ Z ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree,
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F Z ∧ Z.root = a.target.root)
    (hseed : SeedCarry r (resetHeight r g) (C.slot - ep.k) C) (hnext : NextSlotFastCarry r C)
    (hcarry : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r C.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        C.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ C.slot →
        HighAt r (resetHeight r g) l.target.root →
        ∀ a j, EmittedAt r a j → C.slot - 1 ≤ a.slot →
          r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r l.target a.target) :
    FastLocksComparable r C := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hgst := gstSlot_add_le_of_drained hD
  rw [toNat_max_ediv g _ (by positivity)] at hgst
  refine fastLocksComparable_of_drained_reset_at hv hnc hD hC hs hij hCH hcut hy hz hW hseed hnext
    fun v n hn hvn hts l hl hf hk h2 hH => ⟨hcarry v n hn hvn hts l hl hf hk h2 hH, ?_⟩
  have hkk : (Family.params (Reads.atCut r v n)).k = ep.k := rfl
  have hlH : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n :=
    highLock_iff.mpr ⟨jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr
      ⟨hn, v, hvn, hl, hf, by omega⟩)), hH⟩
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hC.1).1
  have hnz : r.2.cutTime n ≤ z := by
    have h1 : r.2.cutTime n < 4 * r.1.ΔAC * C.slot := hts
    have h2 : evtTime r i = 4 * r.1.ΔAC * C.slot := Proposed.evtTime_eq_slotStart hC
    linarith
  exact fun b hbk hbr hFb => proposerDomain_of_highLock hv hnc hD hAdm hC hs hy hz hlH hn hnz
    (by omega) (hcarry v n hn hvn hts l hl hf hk h2 hH) hbk hbr hFb

set_option backward.isDefEq.respectTransparency false in
/-- **The carry of a high joint lock to the honest ballots of slot at least `C.slot − 1`** (the
per-lock `hcarry` of `fastLocksComparable_of_drained_reset`): `lockCarry_of_statusCarry` with R's
status carry for the high source family (`statusCarry_all` of
`statusCarryStep_of_drained_resetHigh`) and the beacon carry `highCarry_at`. The lock may be of
either joint kind, of any slot from the floor `slot(g) + 3` with `l.slot + 2 ≤ C.slot`, held at
any cut by `z`, with `ts(C.slot) ≤ z`. -/
theorem lockCarry_of_highLock (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    {l : Lock} {n : Nat} (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z) {C : Beacon (Fintype.card V)}
    (h2 : l.slot + 2 ≤ C.slot) (hCz : 4 * r.1.ΔAC * C.slot ≤ z) :
    ∀ a j, EmittedAt r a j → C.slot - 1 ≤ a.slot →
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r l.target a.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hgσ : g ≤ 4 * r.1.ΔAC * ((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) :=
    g_le_floor g _ (by positivity)
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ
  exact lockCarry_of_statusCarry hv hnc
    (statusCarry_all (statusCarryStep_of_drained_resetHigh hv hnc hD hAdm))
    (n := n) ⟨(hl.mono (by omega)).highSource, hn, hnz⟩
    (highCarry_at hv hnc hD hF (by omega) le_rfl l n hl hn hnz) h2 hCz

set_option backward.isDefEq.respectTransparency false in
/-- **Honest proposals extend the recent fast locks, in an admissible run drained at the
proposal's slot** (`fastLocksComparable_of_drained_carry` with `lockCarry_of_highLock`): the
per-lock inputs are discharged; what remains is the seat-target witness `hW`, the reset seed's
carry `hseed` and the next-slot carry `hnext`. -/
theorem fastLocksComparable_of_drained_admissible (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hW : ∃ a j, EmittedAt r a j ∧ C.slot - 1 ≤ a.slot ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot ∧
      ∃ Z ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree,
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F Z ∧ Z.root = a.target.root)
    (hseed : SeedCarry r (resetHeight r g) (C.slot - ep.k) C) (hnext : NextSlotFastCarry r C) :
    FastLocksComparable r C := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hgst := gstSlot_add_le_of_drained hD
  rw [toNat_max_ediv g _ (by positivity)] at hgst
  have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := Proposed.evtTime_eq_slotStart hC
  refine fastLocksComparable_of_drained_carry hv hnc hD hAdm hC hs hij hCH hcut hy hz hW hseed hnext
    fun v n hn hvn hts l hl hf hk h2 hH => ?_
  have hkk : (Family.params (Reads.atCut r v n)).k = ep.k := rfl
  have hlH : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n :=
    highLock_iff.mpr ⟨jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr
      ⟨hn, v, hvn, hl, hf, by omega⟩)), hH⟩
  have hnz : r.2.cutTime n ≤ z := by
    have h1 : r.2.cutTime n < 4 * r.1.ΔAC * C.slot := hts
    linarith
  exact lockCarry_of_highLock hv hnc hD hAdm hlH hn hnz h2 (by linarith)

set_option backward.isDefEq.respectTransparency false in
/-- **A high joint lock's target refines an honest proposal two or more slots later** (no
`atCut`, cut-before-the-slot or `k`-window premise). At the proposal `C` of slot `s + 1` in an
admissible run drained at `C.slot`, for a high joint lock `l` of either kind, of a cut `n` by `z`,
with `l.slot + 2 ≤ C.slot`, given the seat-target witness `hW`: `l`'s target refines
`⟨C, PENDING⟩`. The finalized split of `lockTarget_runExtends_proposal`: the sources' root
comparability is `highLocks_rootsComparable`, the carry `lockCarry_of_highLock`; in the frame
case the frame block is the target's honest block `P` itself, in the proposer's store below a
seat's cast target there (`exists_seatTarget_above_F`), of slot at most `l.slot` (below the
target block of `l`'s counted ballot, `honestTargetSlot_of_run`), with the domain
`proposerDomain_of_highLock`. -/
theorem runExtends_proposal_of_highLock (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hW : ∃ a j, EmittedAt r a j ∧ C.slot - 1 ≤ a.slot ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot ∧
      ∃ Z ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree,
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F Z ∧ Z.root = a.target.root)
    {l : Lock} {n : Nat} (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z) (h2 : l.slot + 2 ≤ C.slot) :
    RunExtends r l.target ⟨C.root, .pending⟩ := by
  have hpos : 0 < C.slot := by omega
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hsubH := honestBlocks_subset_held (r := r)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono hsubH
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hnet := hD.2.2.2.1.1
  have hcall : IsCall r (r.2.key C.proposer) i := Family.tick_isCall hv hC.1
  have hil : i < r.2.events.length := hcall.1
  have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := Proposed.evtTime_eq_slotStart hC
  have hFk := committeeHonestHalf_of_drained hv hD
  have hFs : CommitteeHonestHalf r s := hFk.mono (by have := ep.two_le_k; omega)
  have hgk := gst_le_of_drained hD
  have hk2 := ep.two_le_k
  have hks : C.slot - ep.k ≤ s - 1 := by rw [hs]; omega
  have hg1 : g ≤ 4 * r.1.ΔAC * ((s - 1 : Nat) : Int) := hgk.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hks) (by linarith))
  have hg : g ≤ 4 * r.1.ΔAC * s := hg1.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le s 1) (by linarith))
  have hrs := restarts_le_of_healthy hv hD.2.2.1 hg (r.2.key C.proposer) i
  have hCs : (4 * r.1.ΔAC * C.slot : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    rw [hs]; push_cast; ring
  have hzC : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z := by linarith
  have hcast : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s := by
    intro k hk hkh
    have hs1 : 1 ≤ s := by
      have := gstSlot_add_le_of_drained hD
      omega
    exact honest_seat_casts hv hD.2.2.2.2.2 hD.2.2.1.2.1.2 s hs1 hg1 hzC k hk hkh
  have hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending) :=
    fun a j ha _ _ => honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) a j ha
  have hcarry := lockCarry_of_highLock hv hnc hD hAdm hl hn hnz h2 (by linarith)
  have hsz : 4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z := by
    have h1 : (4 * r.1.ΔAC * l.slot : Time) + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * C.slot := by
      have : ((l.slot : Int) + 1) ≤ (C.slot : Int) := by
        exact_mod_cast (by omega : l.slot + 1 ≤ C.slot)
      nlinarith
    linarith
  obtain ⟨a₀, j₀, ha₀, has₀, hjt₀, Z, hZ, hFZ, hZr⟩ := hW
  obtain ⟨w, kw, hkw, hw, P, hPw, hPr, hPh⟩ := highAt_iff.mp (highLock_iff.mp hl).2
  have hPH : P ∈ HonestBlocks r := store_subset_honestBlocks hv hkw hw hPw
  refine lockTarget_runExtends_proposal hv hnc hD.2.2.1.2.1.1
    (attSourcedByLock_of_drained hv hnc hD) hij hC hpos hCH hcut hPH hPr hkw hw hPw hPh
    (fun l' n' hn' hl' => ?_) (fun hFP => ?_) (hcarry a₀ j₀ ha₀ has₀ hjt₀) hFZ hZr
  · have hn'z : r.2.cutTime n' ≤ z := by
      have h1 := hmono n' (j + 1) (Nat.le_succ_of_le hn') (by rw [← hij]; exact hil.le)
      have h2 : r.2.cutTime (j + 1) ≤ evtTime r i := by
        rw [← hij]; exact hmono i (i + 1) (Nat.le_succ i) hil
      exact h1.trans (h2.trans hz)
    rw [hPr]
    exact highLocks_rootsComparable hv hnc hD hl hn hnz hl' (by omega) hn'z hsz
  -- frame case: the seat targets are above `P`, hence above the proposer's `F`
  have hFB : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B := by
    intro a ja ha has _ B hB hBr
    have hjt : r.2.cutTime (ja + 1) ≤ 4 * r.1.ΔAC * C.slot := by
      have h := (emittedAt_time hv ha).2
      rw [has] at h
      rw [hCs]; linarith
    obtain ⟨T, hT, hTr, hPT⟩ := anc_of_runExtends hv hnc hPH hPr (hcarry a ja ha (by omega) hjt)
    obtain rfl : B = T := hinj hB hT (hBr.trans hTr.symm)
    exact hFP.trans hPT
  -- `P` is in the proposer's store, below a seat's cast target there
  set y := r.2.key C.proposer
  have hyi : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hsub := store_subset_honestBlocks hv hil.le hyi
  obtain ⟨a, ja, ha, has, hjt, Y₀, hY₀, -, hY₀r⟩ := exists_seatTarget_above_F hv hnc hnet hC hs
    hy hcall hz hrs hg hFs hcast hFB hShape
  obtain ⟨T, hT, hTr, hPT⟩ := anc_of_runExtends hv hnc hPH hPr (hcarry a ja ha has hjt)
  obtain rfl : T = Y₀ := hinj hT (hsub hY₀) (hTr.trans hY₀r.symm)
  have hPst := reachable_anc_of_honest_anc hinj hr hsub hPT hY₀
  have hPin : P ∈ (Reads.atCut r y i).node.fg.tree := anc_mem_left hPst hY₀
  have hFP' := reachable_anc_of_honest_anc hinj hr hsub hFP hPin
  -- `P`'s slot is at most `l`'s: below the target block of `l`'s counted ballot
  have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
    (g_le_floor g (4 * r.1.ΔAC) (by positivity))
  obtain ⟨-, c, jc, -, hc, hcs, hext, -, -⟩ :=
    refinedCountedBefore_of_run_horizon hv hF3 l n (highLock_iff.mp hl).1
  obtain ⟨Tc, hTc, hTcr, hPTc⟩ := anc_of_runExtends hv hnc hPH hPr hext
  have hTcs := (honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) c jc hc Tc hTc hTcr).1
  have hPs : P.slot ≤ l.slot :=
    (((show Goldilocks.Anc (HonestBlocks r) P Tc from hPTc).mono hsubH).slot_le hcoh).1.trans
      (hcs ▸ hTcs)
  have hfg : (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg =
      (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  have hΦ : eraseFrame (Goldilocks.Node.frame (proposalRead ep r i y
      (4 * r.1.ΔAC * C.slot)).node) = eraseFrame (Reads.atCut r y i).node.fg.toFrame := by
    change eraseFrame (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg.toFrame = _
    rw [hfg]
  have hx : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i y
      (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = l.target.root ∧ B.slot < C.slot ∧
      (l.target.status ≠ .pending → B.slot + 1 < C.slot) := by
    rw [hΦ]
    exact ⟨eraseBlock P, ⟨P, ⟨hPin, hFP'⟩, rfl⟩, hPr, by
      change P.slot < C.slot; omega, fun _ => by change P.slot + 1 < C.slot; omega⟩
  exact runExtends_of_proposerStatusCover hv hnc hC hpos hCH hcut
    (proposerStatusCover_of_casts hv hnc hnet hC hs hy hcall hz hrs hg hFs hcast hFB hShape hx
      (fun a j ha has hjt => hcarry a j ha (by omega) hjt)
      (proposerDomain_of_highLock hv hnc hD hAdm hC hs hy hz hl hn hnz (by omega) hcarry hPin hPr
        hFP'))

/-! ### The slot bound of the attestation-sourcing locks -/

set_option backward.isDefEq.respectTransparency false in
/-- **A joint lock of a cut before the start of slot `c + 1` has slot at most `c`**: its holder's
events before the cut are before that time (`lockSlot_atCut`), and for an attest-duty lock its
tick is too (`nodeStepOn_tickPre` with `lockSlot_lift`, as in `highSeed_of_drained_held`). -/
theorem jointLock_slot_le_of_cutTime (hv : (epbsSystem ep V).Valid r) {σ : Nat} {l : Lock}
    {n : Nat} (hl : JointLock r σ l n) (hn : n ≤ r.2.events.length) {c : Nat}
    (hnt : r.2.cutTime n < 4 * r.1.ΔAC * (c + 1 : Nat)) : l.slot ≤ c := by
  have hv' : r.2.ExecutionValid := hv
  rcases jointLock_iff.mp hl with h | ⟨v, j, t, pre, post, rfl, he, hw, hds, -, hlk, -, -⟩
  · obtain ⟨-, v, -, hlk, -, -⟩ := honestFastLock_iff.mp h
    have hT : ∀ j < n, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
        e.time < 4 * r.1.ΔAC * (c + 1 : Nat) := by
      intro j hj e hje _ _
      have hte : r.2.cutTime (j + 1) = e.time := by simp only [Model.Run.cutTime, hje]
      exact hte ▸ lt_of_le_of_lt (cutTime_le hv (by omega) hn) hnt
    exact ((AC.lockSlot_iff.mp (Family.lockSlot_atCut r hv v hn c hT)).2 l hlk).1
  · have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
    have hte : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
    have hts : t < 4 * r.1.ΔAC * (c + 1 : Nat) := hte ▸ hnt
    have hev : r.2.events[j] = .tick v t :=
      Option.some.inj ((List.getElem?_eq_getElem hjl).symm.trans he)
    have hT : ∀ k < j, ∀ e, r.2.events[k]? = some e → e.node = v → e.phase ≠ 0 →
        e.time < 4 * r.1.ΔAC * (c + 1 : Nat) := by
      intro k hk e hke _ _
      have hkl : k < r.2.events.length := hk.trans hjl
      have hkk := List.pairwise_iff_getElem.mp hv'.sorted k j hkl hjl hk
      rw [Option.some.inj ((List.getElem?_eq_getElem hkl).symm.trans hke), hev] at hkk
      rcases hkk with hlt | ⟨heq, -⟩
      · exact lt_trans hlt hts
      · exact heq ▸ hts
    have hLS := (Family.nodeStepOn_tickPre r (Family.lockSlot_lift _ _).toStep v he hw hts hds
      (Family.lockSlot_atCut r hv v hjl.le _ hT)).1
    exact ((AC.lockSlot_iff.mp hLS).2 l hlk).1

section Release
open Goldilocks Model Consensus.EpbsGoldilocks.Family FGProjection FGProjection.RunCuts
  FGProjection.Calls

/-- **An honest attestation held before a node's tick at a slot start was released before that
time** (`held_att_released` with the time of its release): it reached the node at one of its own
events before the tick, all before the slot start (`events_before_slotStart`), and was released
no later (`signed_part_released`). -/
theorem held_att_released_before_tick (hv : (epbsSystem ep V).Valid r) (hn : 0 < (pubOf r.1).n)
    {v : V} {k s : Nat} {t : Time} (ht : t = 4 * r.1.ΔAC * (s + 1 : Nat))
    (htick : r.2.events[k]? = some (.tick v t)) {Y : Beacon (Fintype.card V)}
    (hY : Y ∈ (Reads.atCut r v k).node.fg.tree) {a : Goldilocks.FG.Att (Fintype.card V)}
    (ha : a ∈ Y.fgPayload) (hk : r.2.point.HonestAt (r.2.key a.val) r.2.horizon) :
    ∃ j < k, ∃ t' x, r.2.SendsAt (r.2.key a.val) j t' ∧ x ∈ r.2.releasesAt j ∧
      x.msg = .data (.fg a) ∧ r.2.cutTime (j + 1) < 4 * r.1.ΔAC * (s + 1 : Nat) := by
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp htick).1
  obtain ⟨o, ho, x, hx, hxa, hxm⟩ :=
    ((treeFrom_stateBefore r.2 (hn' := hn) k v).prov hY).attestation ha
  have hsrc : Src r.2 v k x :=
    allParts_iff.mp ((held_iff.mp (held_stateBefore r.2 k v)).1 o ho) x hx
  have hon : ∀ e, r.2.key a.val ∉ r.2.faultyAt (evTime r.2 e) := fun e hf =>
    hk (r.2.faultyAt_mono (evTime_le_horizon r.2 hv e) hf)
  have hB := events_before_slotStart r hv ht htick
  obtain ⟨j, hj, τ, O, hc, hxO, hτ, hjt⟩ : ∃ j < k, ∃ τ, ∃ O : Wire.Object (pubOf r.1).n,
      ((r.2.SendsAt v j τ ∧ O ∈ r.2.releasesAt j) ∨ r.2.events[j]? = some (.deliver v O τ)) ∧
        x ∈ O.parts ∧ evTime r.2 j = τ ∧ r.2.cutTime (j + 1) < 4 * r.1.ΔAC * (s + 1 : Nat) := by
    rcases (src_iff r.2).mp hsrc with ⟨j, hj, O, τ, he, hxO⟩ | ⟨j, hj, τ, hs, hxr⟩
    · have hte : r.2.cutTime (j + 1) = τ := by simp only [Model.Run.cutTime, he]; rfl
      exact ⟨j, hj, τ, O, Or.inr he, hxO, evTime_of he,
        hte ▸ hB j hj _ he rfl (by simp [Event.phase])⟩
    · refine ⟨j, hj, τ, x, Or.inl ⟨hs, hxr⟩, Model.Obj.Contains.refl x,
        FGProjection.RunCuts.sendsAt_time r.2 hs, ?_⟩
      rcases hs with he | ⟨o', he⟩
      · have hte : r.2.cutTime (j + 1) = τ := by simp only [Model.Run.cutTime, he]; rfl
        exact hte ▸ hB j hj _ he rfl (by simp [Event.phase])
      · have hte : r.2.cutTime (j + 1) = τ := by simp only [Model.Run.cutTime, he]; rfl
        exact hte ▸ hB j hj _ he rfl (by simp [Event.phase])
  obtain ⟨j', hj', t', hs', hx'⟩ :=
    signed_part_released r.2 hv hc hxO hxa (hτ ▸ hon j)
  exact ⟨j', by omega, t', x, hs', hx', hxm,
    lt_of_le_of_lt (cutTime_le hv (by omega) (by omega)) hjt⟩

end Release

/-! ### The seat-target witness -/

/-- Held ancestry down to an honest block is honest ancestry (the honest block's store holds the
whole line). -/
private theorem honest_anc_of_held_anc (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {X B : Beacon (Fintype.card V)}
    (hB : B ∈ HonestBlocks r) (h : Goldilocks.Anc (HeldBlocks r) X B) :
    Goldilocks.Anc (HonestBlocks r) X B := by
  obtain ⟨y, i, t, hi, ht0, hk, hyt, hBy⟩ := hB
  exact Goldilocks.Anc.mono (fun Y hY => ⟨y, i, t, hi, ht0, hk, hyt, hY⟩)
    (store_anc_of_held_anc (heldBlocks_coherent hv hnc) h hBy)

set_option backward.isDefEq.respectTransparency false in
/-- **The witness from one seat cast above the proposer's finalized block.** A horizon-honest
ballot of slot `s` whose target's honest blocks are above the proposer's finalized block is held
by the proposer above that block (`proposer_view_supports_honest_cast`). -/
private theorem seatWitness_of_FB (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z) {i s : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) {a : HeadVote (Fintype.card V)} {j : Nat}
    (ha : EmittedAt r a j) (haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon)
    (has : a.slot = s)
    (hFB : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B) :
    ∃ a j, EmittedAt r a j ∧ C.slot - 1 ≤ a.slot ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot ∧
      ∃ Z ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree,
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F Z ∧ Z.root = a.target.root := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨-, -, Y, hY, hYr⟩ := proposer_view_supports_honest_cast hv hnc hnet hC hs hy hcall hz hrs
    hg ha haH has hFB (fun B hB hBr =>
      honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) a j ha B hB hBr)
  have hjt : r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot := by
    have h := (emittedAt_time hv ha).2
    rw [has] at h
    have hCs : (4 * r.1.ΔAC * C.slot : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
      rw [hs]; push_cast; ring
    rw [hCs]; linarith
  set y := r.2.key C.proposer
  have hfg : (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg =
      (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  have hΦ : eraseFrame (Goldilocks.Node.frame (proposalRead ep r i y
      (4 * r.1.ΔAC * C.slot)).node) = eraseFrame (Reads.atCut r y i).node.fg.toFrame := by
    change eraseFrame (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg.toFrame = _
    rw [hfg]
  rw [hΦ] at hY
  obtain ⟨Y₀, ⟨hY₀, hFY₀⟩, rfl⟩ := hY
  exact ⟨a, j, ha, by omega, hjt, Y₀, hY₀, hFY₀, hYr⟩

set_option backward.isDefEq.respectTransparency false in
/-- **A horizon-honest slot-`s` seat cast above a high joint lock of slot at most `s`**, at the
proposal `C` of slot `s + 1` in a run drained at `C.slot`: if `l.slot < s`, any horizon-honest
seat's cast (`honest_seat_casts`) is above `l`'s block (`highCarry_at`); if `l.slot = s`, `l`'s
counted ballot is one. -/
private theorem seatCast_above_lock (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hz : evtTime r i ≤ z)
    {l : Lock} {n : Nat} (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z) (hls : l.slot ≤ s)
    {L : Beacon (Fintype.card V)} (hL : L ∈ HeldBlocks r) (hLr : L.root = l.target.root) :
    ∃ c jc, EmittedAt r c jc ∧ r.2.point.HonestAt (r.2.key c.signer) r.2.horizon ∧ c.slot = s ∧
      ∃ Tc ∈ HonestBlocks r, Tc.root = c.target.root ∧ Goldilocks.Anc (HeldBlocks r) L Tc := by
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hsubH := honestBlocks_subset_held (r := r)
  have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := Proposed.evtTime_eq_slotStart hC
  have hCs : (4 * r.1.ΔAC * C.slot : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    rw [hs]; push_cast; ring
  set σ := (g / (4 * r.1.ΔAC)).toNat + 3
  have hgσ : g ≤ 4 * r.1.ΔAC * σ := g_le_floor g _ (by positivity)
  have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ
  rcases Nat.lt_or_ge l.slot s with hlt | hge
  · -- a horizon-honest seat of slot `s` and its cast
    have hgk := gst_le_of_drained hD
    have hk2 := ep.two_le_k
    have hks : C.slot - ep.k ≤ s - 1 := by rw [hs]; omega
    have hg1 : g ≤ 4 * r.1.ΔAC * ((s - 1 : Nat) : Int) := hgk.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hks) (by linarith))
    have hzC : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z := by linarith
    have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
      have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
      change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
      rw [h, min_comm]
    have hstart : 4 * r.1.ΔAC * s ≤ r.2.horizon := by
      have h2 : (4 * r.1.ΔAC * C.slot : Time) ≤ r.2.horizon :=
        (hv.in_horizon _ (List.mem_of_getElem? hC.1)).2
      linarith
    have hFs : CommitteeHonestHalf r s :=
      (committeeHonestHalf_of_drained hv hD).mono (by omega)
    have hbad := committeeHonestHalf_iff.mp hFs s le_rfl hstart
    obtain ⟨k, hkS, hkh⟩ : ∃ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon := by
      by_contra hno
      push Not at hno
      have hsub : r.2.sel (.c1 s) ⊆ (r.2.sel (.c1 s)).filter
          (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) :=
        fun k hk => Finset.mem_filter.mpr ⟨hk, hno k hk⟩
      have h1 := Finset.card_le_card hsub
      have hpos : 0 < min (Fintype.card V) ep.headSeats := lt_min
        (Fintype.card_pos_iff.mpr ⟨r.2.key C.proposer⟩) ep.headSeats_pos
      have hbad' : 2 * ((r.2.sel (.c1 s)).filter
          (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
          min (Fintype.card V) ep.headSeats := by convert hbad using 3
      omega
    have hs1 : 1 ≤ s := by
      have := gstSlot_add_le_of_drained hD
      omega
    obtain ⟨a, ja, ha, hak, has⟩ :=
      honest_seat_casts hv hD.2.2.2.2.2 hD.2.2.1.2.1.2 s hs1 hg1 hzC k hkS hkh
    have hjz : r.2.cutTime (ja + 1) ≤ z := by
      have h := (emittedAt_time hv ha).2
      rw [has] at h
      linarith
    obtain ⟨R, hR', hRr, Tc, hTc, hTcr, hRTc⟩ := ballotAbove_iff.mp
      (highCarry_at hv hnc hD hF3 (by omega) le_rfl l n hl hn hnz a ja ha hjz (has ▸ hlt))
    obtain rfl : R = L := hcoh.1 (hsubH hR') hL (hRr.trans hLr.symm)
    exact ⟨a, ja, ha, hak ▸ hkh, has, Tc, hTc, hTcr, hRTc.mono hsubH⟩
  · obtain ⟨⟨R, hR', hRr⟩, c, jc, -, hc, hcs, hext, hcH, -⟩ :=
      refinedCountedBefore_of_run_horizon hv hF3 l n (highLock_iff.mp hl).1
    obtain ⟨Tc, hTc, hTcr, hRTc⟩ := anc_of_runExtends hv hnc hR' hRr hext
    obtain rfl : R = L := hcoh.1 (hsubH hR') hL (hRr.trans hLr.symm)
    exact ⟨c, jc, hc, hcH, by omega, Tc, hTc, hTcr, hRTc.mono hsubH⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The seat-target witness `hW`** (adv2's §22; stock's `hdomain` split,
Goldilocks/Lemmas/Growing/Healing/Kernel/VoteDomain.lean:33-185, as in `voterFinalized_comparable`).
At the proposal `C` of slot `s + 1` in a run drained at `C.slot`, some horizon-honest ballot of
slot `s`, cast by `ts(C.slot)`, has its target held by the proposer above its finalized block `F`.
Split on the proposer store's justified height:
* above the reset height: the justification `J` carries an honest attestation above it, sourced
  by a high joint lock `l` with `F ⪯ J ⪯ l`'s block (`AttSourcedByLock`);
* at most the reset height: `F` is below every high block (G1.2, `F_anc_of_hj_lt_h_of_safe`), in
  particular below the block of the reset's seed lock `l` (`highSeed_of_drained_held`, of slot
  below `C.slot`).
Either way a horizon-honest slot-`s` seat cast is above `l`'s block (`seatCast_above_lock`), and
the proposer holds its target above `F` (`proposer_view_supports_honest_cast`). In the high case
the attestation was released before the proposer's tick at `ts(C.slot)`
(`held_att_released_before_tick`), so its source lock has slot at most `s`
(`jointLock_slot_le_of_cutTime`). -/
theorem seatTarget_above_F (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z) :
    ∃ a j, EmittedAt r a j ∧ C.slot - 1 ≤ a.slot ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot ∧
      ∃ Z ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree,
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F Z ∧ Z.root = a.target.root := by
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hsubH := honestBlocks_subset_held (r := r)
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hnet := hD.2.2.2.1.1
  have hcall : IsCall r (r.2.key C.proposer) i := Family.tick_isCall hv hC.1
  have hil : i < r.2.events.length := hcall.1
  have hgk := gst_le_of_drained hD
  have hk2 := ep.two_le_k
  have hks : C.slot - ep.k ≤ s - 1 := by rw [hs]; omega
  have hg1 : g ≤ 4 * r.1.ΔAC * ((s - 1 : Nat) : Int) := hgk.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hks) (by linarith))
  have hg : g ≤ 4 * r.1.ΔAC * s := hg1.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le s 1) (by linarith))
  have hrs := restarts_le_of_healthy hv hD.2.2.1 hg (r.2.key C.proposer) i
  set y := r.2.key C.proposer
  have hyi : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hiz : r.2.cutTime i ≤ z := (hmono i (i + 1) (Nat.le_succ i) hil).trans hz
  set S := (Reads.atCut r y i).node.fg with hS
  have hR : S.Reachable (epbsAC (Family.params (Reads.atCut r y i))).genesisPayload :=
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hheld : ∀ (w : V) (k : Nat), (Reads.atCut r w k).node.fg.tree ⊆ HeldBlocks r :=
    fun w k _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, k, h⟩
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  -- it suffices: a high joint lock of slot at most `s` whose block is above `F`
  suffices hlock : ∃ l n, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
      n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z ∧ l.slot ≤ s ∧
      ∃ L ∈ HeldBlocks r, L.root = l.target.root ∧ Goldilocks.Anc (HeldBlocks r) S.F L by
    obtain ⟨l, n, hl, hn', hnz, hls, L, hL, hLr, hFL⟩ := hlock
    obtain ⟨c, jc, hc, hcH, hcs, Tc, hTc, hTcr, hLTc⟩ :=
      seatCast_above_lock hv hnc hD hC hs hz hl hn' hnz hls hL hLr
    refine seatWitness_of_FB hv hnc hnet hC hs hy hcall hz hrs hg hc hcH hcs fun B hB hBr => ?_
    obtain rfl : B = Tc := hcoh.1 (hsubH hB) (hsubH hTc) (hBr.trans hTcr.symm)
    exact honest_anc_of_held_anc hv hnc hB (hFL.trans hLTc)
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
  have hV : Hsᶜ.ncard < 2 * (Family.params (Reads.atCut r y i)).toParams.fg.q -
      (Family.params (Reads.atCut r y i)).toParams.n := by
    rw [hc]
    change r.2.point.faultCount r.2.horizon <
      2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
    omega
  have hq : Hsᶜ.ncard < (Family.params (Reads.atCut r y i)).toParams.fg.q := by
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  by_cases hhighJ : resetHeight r g + 1 ≤ S.hj
  · -- the justification is honestly attested above `H`, by a high joint lock
    obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ := ProtocolBlocks.J_honest_att hR hq hhighJ
    -- released before the proposer's tick at `ts(C.slot)`, so its source lock has slot `≤ s`
    obtain ⟨j', hj', t, o, hso, ho, hom, hjt⟩ := held_att_released_before_tick hv hn
      (show 4 * r.1.ΔAC * (C.slot : Int) = 4 * r.1.ΔAC * (s + 1 : Nat) by rw [hs]) hC.1 hY ha haH
    obtain ⟨l, hl, T, hT, hTr, L, hL, hLr, hTL⟩ :=
      attSourcedByLock_iff.mp (attSourcedByLock_of_drained hv hnc hD) j' _ t o hso ho haH a hom hah
    have hJm : S.J ∈ S.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hR).2.1
    have hTJ : T = S.J := hcoh.1 hT (hheld y i hJm) (hTr.trans haT)
    rw [hTJ] at hTL
    have hFJ : Goldilocks.Anc (HeldBlocks r) S.F S.J :=
      Goldilocks.Anc.mono (hheld y i) (Goldilocks.Store.cache_invariants _ _ _ _ hR).2.2.1
    have hlC : l.slot ≤ s :=
      jointLock_slot_le_of_cutTime hv (highLock_iff.mp hl).1 (by omega) hjt
    exact ⟨l, j' + 1, hl, by omega, (hmono (j' + 1) i (by omega) hil.le).trans hiz, by omega,
      L, hL, hLr, hFJ.trans hTL⟩
  · -- a low justification: `F` is below every high block (G1.2), so below the seed lock's block
    have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
      (g_le_floor g (4 * r.1.ΔAC) (by positivity))
    obtain ⟨l, n, hl, hn', hnz, -, hlu⟩ := highSeed_of_drained_held hv hnc hD hF3
    obtain ⟨x, i', hi', hx, X, hX, hXr, hXh⟩ := highAt_iff.mp (highLock_iff.mp hl).2
    have hR₂ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x i')).1
    have hFX := ProtocolBlocks.F_anc_of_hj_lt_h_of_safe hR hR₂ hcoh (hheld y i) (hheld x i') hV
      (fun a b ha hb hav => FGProjection.RunCuts.held_atts_not_slashable r hv
        (S := HeldBlocks r) (fun _ h => h) (let ⟨Y, hY, h⟩ := ha; ⟨Y, hheld y i hY, h⟩)
        (let ⟨Y, hY, h⟩ := hb; ⟨Y, hheld x i' hY, h⟩) hav) hX (by omega)
    exact ⟨l, n, hl, hn', hnz, by omega, X, hheld x i' hX, hXr,
      Goldilocks.Anc.mono (hheld x i') hFX⟩

/-- `seatTarget_above_F` with the former lock-slot premise, now proved
(`jointLock_slot_le_of_cutTime`). -/
theorem seatTarget_above_F_of_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (_hLs : ∀ l n, n ≤ i →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n → l.slot < C.slot) :
    ∃ a j, EmittedAt r a j ∧ C.slot - 1 ≤ a.slot ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot ∧
      ∃ Z ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree,
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F Z ∧ Z.root = a.target.root :=
  seatTarget_above_F hv hnc hD hC hs hy hz

/-- **Honest proposals extend the recent fast locks, in an admissible run drained at the
proposal's slot, from the run alone** (`fastLocksComparable_of_drained_admissible` with `hW` from
`seatTarget_above_F`). Remaining: the reset seed's carry and the next-slot carry. -/
theorem fastLocksComparable_of_drained_seed (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hseed : SeedCarry r (resetHeight r g) (C.slot - ep.k) C) (hnext : NextSlotFastCarry r C) :
    FastLocksComparable r C :=
  fastLocksComparable_of_drained_admissible hv hnc hD hAdm hC hs hij hCH hcut hy hz
    (seatTarget_above_F hv hnc hD hC hs hy hz) hseed hnext

/-- **Honest proposals extend the recent fast locks, in an admissible run drained at the
proposal's slot** (`fastLocksComparable_of_drained_admissible` with `hW` from
`seatTarget_above_F_of_drained`). Remaining: the slot bound of the attestation-sourcing locks
(`hLs`), the reset seed's carry and the next-slot carry. -/
theorem fastLocksComparable_of_drained_lockSlot (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hLs : ∀ l n, n ≤ i →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n → l.slot < C.slot)
    (hseed : SeedCarry r (resetHeight r g) (C.slot - ep.k) C) (hnext : NextSlotFastCarry r C) :
    FastLocksComparable r C :=
  fastLocksComparable_of_drained_admissible hv hnc hD hAdm hC hs hij hCH hcut hy hz
    (seatTarget_above_F_of_drained hv hnc hD hC hs hy hz hLs) hseed hnext

set_option backward.isDefEq.respectTransparency false in
/-- **The reset seed's carry at an honest proposal** (`SeedCarry` at the floor `C.slot − k`). The
seed is the target of the reset's high joint lock `l` (`highSeed_of_drained_held`, of slot at most
`slot(aR)`, at least `2k + 5` below the drained slot `C.slot`): it is high, it refines
`⟨C, PENDING⟩` (`runExtends_proposal_of_highLock` with `seatTarget_above_F`), and every honest
ballot of a later slot cast by `ts(C.slot)` extends it (R's status carry when FULL or EMPTY, the
beacon carry `highCarry_at` when PENDING). -/
theorem seedCarry_at_proposal (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {i j s : Nat}
    {C : Beacon (Fintype.card V)} (hD : DrainedAt ep r g aR C.slot z)
    {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hC : Proposed ep r i C) (hs : C.slot = s + 1) (hij : i = j + 1)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z) :
    SeedCarry r (resetHeight r g) (C.slot - ep.k) C := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := Proposed.evtTime_eq_slotStart hC
  have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
    (g_le_floor g (4 * r.1.ΔAC) (by positivity))
  obtain ⟨l, n, hl, hn, hnz, hla, -⟩ := highSeed_of_drained_held hv hnc hD hF3
  have hdr : drainTime ep r aR ≤ C.slot := hD.2.2.2.2.1
  unfold drainTime at hdr
  have hk2 := ep.two_le_k
  refine seedCarry_iff.mpr ⟨l.target, (highLock_iff.mp hl).2,
    runExtends_proposal_of_highLock hv hnc hD hAdm hC hs hij hCH hcut hy hz
      (seatTarget_above_F hv hnc hD hC hs hy hz) hl hn hnz (by omega),
    fun a ja ha _ _ has hjt => ?_⟩
  have hjz : r.2.cutTime (ja + 1) ≤ z := by
    have h : r.2.cutTime (ja + 1) < 4 * r.1.ΔAC * C.slot := hjt
    linarith
  have hlt : l.slot < a.slot := by omega
  have hab := highCarry_at hv hnc hD hF3 (by omega) le_rfl l n hl hn hnz a ja ha hjz hlt
  by_cases hst : l.target.status = .pending
  · obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hab
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT a.target.status
    have hx : l.target = ⟨R.root, .pending⟩ := by
      cases hlt' : l.target; rw [hlt'] at hRr hst; simp only [Node.mk.injEq]; exact ⟨hRr.symm, hst⟩
    have ha' : a.target = ⟨T.root, a.target.status⟩ := by
      cases hat : a.target; rw [hat] at hTr; simp only [Node.mk.injEq, and_true]; exact hTr.symm
    rw [hx, ha']; exact h
  · exact statusCarry_all (statusCarryStep_of_drained_resetHigh hv hnc hD hAdm) l n
      ⟨(hl.mono (by omega)).highSource, hn, hnz⟩ hst a ja ha hjz hlt hab

end Consensus.EpbsGoldilocks

end
