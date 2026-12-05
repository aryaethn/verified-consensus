module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.CallLog
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts

/-! # The first-successor cover of a slow source

For a slow (regular) source `L`, the cast of the slot right after `L`'s inherits a strict majority
of unique supporters above `L.target` from `L`'s confirming regular read
(`regularMajority_in_successor`, SuccessorCover.lean), which gives `StatusFirstCount`'s count
form. The confirming read and two of that theorem's premises are a named input
(`SlowFirstRead`): the read's early support (`tick_regular_tally`) and its supporters off genesis
(their blocks' stamps are then acceptance times, `stamp_of_block_entry` from
`block_entry_inserted`). The cast's finalized block is below the confirmation because `L`'s beacon
is in the cast frame (`StatusFirstCount` assumes it) and below the confirmation. The fast
sources' cover is `StatusFirstCountFast`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A cover of unique members, more than half the participants, is a cover in count form. -/
theorem count_of_unique {n : Nat} (P S : Finset (Fin n)) (E : Fin n → Prop) [DecidablePred E]
    (hSP : S ⊆ P) (hE : ∀ k ∈ S, ¬ E k) (h : P.card < 2 * S.card) :
    (P.filter fun k => k ∉ S ∨ E k).card < S.card := by
  have hsub : (P.filter fun k => k ∉ S ∨ E k) ⊆ P \ S := by
    intro k hk
    obtain ⟨hkP, hk⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_sdiff.mpr ⟨hkP, fun hkS => ?_⟩
    rcases hk with hk | hk
    · exact hk hkS
    · exact hE k hkS hk
  have := Finset.card_le_card hsub
  have := Finset.card_sdiff_add_card_eq_card hSP
  omega

/-- A signer with a unique ballot in a set holds at most one there. -/
theorem signer_filter_card_le_one {n : Nat} (H : Finset (HeadVote n)) (k : Fin n)
    (a : HeadVote n) (h : ∀ b ∈ H, b.signer = k → b = a) :
    (H.filter fun v => v.signer = k).card ≤ 1 :=
  Finset.card_le_one.mpr fun b hb b' hb' =>
    (h b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).trans
      (h b' (Finset.mem_filter.mp hb').1 (Finset.mem_filter.mp hb').2).symm

/-- **A held non-genesis block's AC entry carries its acceptance time** (`block_entry_inserted`):
the entry is not the initial genesis entry, so the event that inserted it accepted a block with the
same erasure, which is the held block itself. -/
theorem stamp_of_block_entry (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {w : V} {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r w i).node.fg.tree)
    (hG : B.root ≠ (Family.params (Reads.atCut r w i)).toParams.genesisRoot) {t : Time}
    (ht : (eraseBlock B, t) ∈ (Reads.atCut r w i).node.ac.blocks) :
    ∃ e < i, AcceptAt r w e B ∧ evtTime r e = t := by
  rcases block_entry_inserted r hv w i _ ht with h0 | ⟨k, hk, hte, D, hDe, hacc⟩
  · change (eraseBlock B, t) ∈ [((Family.params (Reads.atCut r w 0)).toParams.genesisBlock
      (epbsAC (Family.params (Reads.atCut r w 0))).genesisPayload, (0 : Time))] at h0
    have he := congrArg Goldilocks.Block.root (Prod.mk.inj (List.mem_singleton.mp h0)).1
    exact (hG he).elim
  · have hcoh := heldBlocks_coherent hv hnc
    have hD := Family.accept_tree hv hacc
    obtain rfl : D = B := hcoh.1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, k + 1, hD⟩)
      (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, i, hB⟩) (root_of_erase hDe)
    exact ⟨k, hk, hacc, hte.symm⟩

/-- **No block high above a height `H ≥ 1` is below a genesis-root block**: heights grow along
store ancestry, and the genesis state has height one. -/
theorem not_highAt_below_genesis (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {H : Nat} (hH1 : 1 ≤ H) {B C : Beacon (Fintype.card V)}
    (hH : HighAt r H B.root) (hB : B ∈ HonestBlocks r) (hC : C ∈ HonestBlocks r)
    (hBC : Goldilocks.Anc (HonestBlocks r) B C) (hCg : C.root = ep.genesisRoot) : False := by
  have hcoh := heldBlocks_coherent hv hnc
  have hsub := honestBlocks_subset_held (r := r)
  have hreach (w : V) (m : Nat) := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w m)).1
  have hheld (w : V) (m : Nat) :
      (Reads.atCut r w m).node.fg.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, m, h⟩
  obtain ⟨x, i, -, -, X, hX, hXr, hXh⟩ := highAt_iff.mp hH
  obtain rfl : X = B := hcoh.1 (hheld x i hX) (hsub hB) hXr
  obtain ⟨z, k, -, -, -, -, -, hCz⟩ := hC
  have hBCz := store_anc_of_held_anc hcoh (Goldilocks.Anc.mono hsub hBC) hCz
  have hBz : X ∈ (Reads.atCut r z k).node.fg.tree := by
    rcases Relation.ReflTransGen.cases_head hBCz with rfl | ⟨_, hp, _⟩
    · exact hCz
    · exact hp.1
  rw [ProtocolBlocks.σ_eq_of_mem (hreach x i) (hreach z k) hcoh.1 (hheld x i) (hheld z k) hX
    hBz] at hXh
  have hle := Goldilocks.Healing.h_le_of_store_anc (hreach z k) hBCz
  have hg := (hreach z k).σ_genesis
  rw [show (Family.params (Reads.atCut r z k)).toParams.genesisRoot = C.root from hCg.symm] at hg
  rw [hg] at hle
  have h1 : (Goldilocks.FG.ChainState.init
      (Family.params (Reads.atCut r z k)).toParams.fg).h = 1 := rfl
  omega

/-- **Named input: the confirming read of a slow source, at its first successor's cast**, with the
premises of `regularMajority_in_successor` that are not the cast's own: a regular read of `L`'s
slot by a node honest after it, by `z`, confirming `x` above `L.target` with an honest block `X`
at `x`'s root; its support early (`hEarly`); and its supporters above `x` off genesis, so their
blocks' stamps are acceptance times (`hStamp`, from `stamp_of_block_entry`). The cast's finalized
block is below `X` (`hLine`) because `L`'s beacon is in the cast frame and below `X`. The read and
the extension come from `slowSource_regularRead_by` (SlowCarry.lean). -/
def SlowFirstRead (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.fast = false → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → c.slot = L.slot + 1 → BallotAbove r L.target.root c →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      ∃ (w : V) (i : Nat) (R : Tally (Fintype.card V)) (x : Node)
        (X : Beacon (Fintype.card V)),
        RegularRead r w i R L.slot x ∧ r.2.cutTime (i + 1) ≤ z ∧ RunExtends r L.target x ∧
        X ∈ HonestBlocks r ∧ X.root = x.root

theorem slowFirstRead_iff {Q : Lock → Nat → Prop} {z : Time} : SlowFirstRead r Q z ↔
    ∀ L n, Q L n → L.fast = false → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → c.slot = L.slot + 1 → BallotAbove r L.target.root c →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        ∃ (w : V) (i : Nat) (R : Tally (Fintype.card V)) (x : Node)
          (X : Beacon (Fintype.card V)),
          RegularRead r w i R L.slot x ∧ r.2.cutTime (i + 1) ≤ z ∧ RunExtends r L.target x ∧
          X ∈ HonestBlocks r ∧ X.root = x.root := Iff.rfl

/-- **Named input: the first-successor cover of a fast source** (`StatusFirstCount` for fast
`L`; the optimistic first transfer). -/
def StatusFirstCountFast (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) :
    Prop :=
  StatusFirstCount r (fun L n => Q L n ∧ L.fast = true) z

theorem statusFirstCountFast_iff {Q : Lock → Nat → Prop} {z : Time} :
    StatusFirstCountFast r Q z ↔ StatusFirstCount r (fun L n => Q L n ∧ L.fast = true) z :=
  Iff.rfl

/-- **`StatusFirstCount` from the slow sources' confirming reads and the fast sources' cover.**
A slow source's first successor inherits a strict majority of unique supporters
(`regularMajority_in_successor`), a cover in count form (`count_of_unique`); the cast's views are
its tally's (`WalkInput`). -/
theorem statusFirstCount_of_parts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop}
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot) {H : Nat} (hH1 : 1 ≤ H)
    (hQh : ∀ l n, Q l n → HighAt r H l.target.root)
    (hSlow : SlowFirstRead r Q z) (hFast : StatusFirstCountFast r Q z) :
    StatusFirstCount r Q z := by
  rw [statusFirstCount_iff]
  intro L n hL hst c j hc hjz h1 hab q hq hqe hBf
  cases hf : L.fast with
  | true =>
    exact statusFirstCount_iff.mp hFast L n ⟨hL, hf⟩ hst c j hc hjz h1 hab q hq hqe hBf
  | false =>
  obtain ⟨w, i, R, x, X, hR, hiz, hyx, hXH, hXr⟩ :=
    hSlow L n hL hf hst c j hc hjz h1 hab q hq hqe
  -- the read's supporters above `x` are above the high `L.target`, so off genesis
  have hGen : ∀ a ∈ R.heads.support, Extends R.frame x a.target →
      a.target.root ≠ (Family.params (Reads.atCut r w i)).toParams.genesisRoot := by
    intro a _ hx hag
    have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
    obtain ⟨hi, hHon, hRq, -⟩ := regularRead_iff.mp hR
    obtain ⟨x', i', hi', hx'i', Y, hY, hYr, -⟩ := highAt_iff.mp (hQh L n hL)
    have hYH : Y ∈ HonestBlocks r := store_subset_honestBlocks hv hi' hx'i' hY
    obtain ⟨F0, -, hE⟩ := runExtends_iff.mp (runExtends_trans hyx
      (runExtends_of_tally hv hi hHon hRq hx))
    obtain ⟨C, hC, hCr, hYC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F0, ∅⟩) hinj hYH
      (i := L.target.status) (y := a.target) (by rw [hYr]; exact hE)
    exact not_highAt_below_genesis hv hnc hH1 (hYr ▸ hQh L n hL) hYH hC hYC (hCr.trans hag)
  -- the read's support is its native tick's early support
  have hEarly : let Lw := Reads.atCut r w i
      let Φ := eraseFrame (Goldilocks.Node.frame Lw.node)
      R.heads.support ⊆ ((eraseState Lw.node.ac).headView Φ L.slot
        (.of (4 * r.1.ΔAC * L.slot + 2 * r.1.ΔAC))).support := by
    obtain ⟨-, -, hRq, hRk, hRs, -⟩ := regularRead_iff.mp hR
    have hIdx := mem_talliesAt_iff (r := r) hv (y := w) (j := i) (q := R)
    simp only [tallyDelta_eq] at hIdx
    obtain ⟨t, s, -, -, hs1, -, hReq⟩ := regularTally_native hIdx
      (fun he _ hℓ => eventLog_ac_step r hv he hℓ) hRq hRk
    have hss : s = L.slot := by rw [← hRs, hReq]
    subst hss
    intro Lw Φ
    rw [hReq]
    exact fun _ h => h
  -- the cast frame's finalized block is below `L`'s beacon, so below `X`
  have hLine : ∀ F ∈ (Reads.atCut r (r.2.key c.signer) (j + 1)).node.fg.tree,
      F.root = q.frame.F.root → Goldilocks.Anc (HonestBlocks r) F X := by
    have hcoh := heldBlocks_coherent hv hnc
    have hinj := hcoh.1.mono (honestBlocks_subset_held (r := r))
    have hi : j < r.2.events.length := emittedAt_lt_length hv hc
    have hvh : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) := by
      obtain ⟨q₀, hq₀, -, hhon⟩ := emittedAt_iff.mp hc
      exact (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hi q₀ hq₀).1 ▸ hhon
    have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hi) hvh
    obtain ⟨st, hr, -, hst, -, hStore, -⟩ := Family.castStore_of_cast hq hqe
    obtain ⟨B', hB', hB'r⟩ := hBf
    rw [hst] at hB'
    obtain ⟨B₀, ⟨hB₀, hFB₀⟩, rfl⟩ := hB'
    have hB₀H := hsub (hStore hB₀)
    have hFB : Goldilocks.Anc (HonestBlocks r) st.F B₀ :=
      Goldilocks.Anc.mono (fun _ h => hsub (hStore h)) hFB₀
    obtain ⟨F0, -, hE⟩ := runExtends_iff.mp hyx
    obtain ⟨C, hC, hCr, hBC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F0, ∅⟩) hinj hB₀H
      (i := L.target.status) (y := x) (by rw [show B₀.root = L.target.root from hB'r]; exact hE)
    obtain rfl : C = X := hinj hC hXH (hCr.trans hXr.symm)
    intro F hF hFr
    have hFm := hStore (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
    obtain rfl : F = st.F := hinj (hsub hF) (hsub hFm) (hFr.trans (by rw [hst]; rfl))
    exact hFB.trans hBC
  obtain ⟨A, ⟨hHeads, hBlocks, hEnv, -⟩, -, hSlot, -, -, -, hWI, hHeads', -, -, hKeyed, -⟩ :=
    walkInput_of_head_cast_locks r hv hq hqe
  have hV : AC.views (Family.params (Reads.atCut r (r.2.key c.signer) j)) A q.frame q.time
      false = q.heads := by
    obtain ⟨q', hq', hq'h, -⟩ := walk_head_fields A q.frame q.time
    rw [hWI] at hq'
    obtain rfl := (Option.some.inj hq').symm
    exact hq'h.symm
  obtain ⟨S, hS, hSm⟩ := regularMajority_in_successor hv hnc hD hR hiz (hQg L n hL) hc
    (by omega) hjz hq hqe hHeads hHeads' hBlocks hEnv hKeyed hSlot hEarly
    (fun a ha hx B hB hBr t ht => stamp_of_block_entry hv hnc hB (hBr ▸ hGen a ha hx) ht)
    hXH hXr hLine
    hyx (by obtain ⟨B, hB, hBr⟩ := hBf; exact ⟨B, hB, hBr⟩)
  rw [hV] at hS hSm
  have hSP : S ⊆ q.heads.participants := by
    intro k hk
    obtain ⟨a, ha, rfl, -⟩ := hSm k hk
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  refine Or.inl ⟨S, fun k hk => ⟨hSP hk, ?_⟩, count_of_unique _ _ _ hSP (fun k hk hlt => ?_) hS⟩
  · obtain ⟨a, ha, hak, has, hext, -⟩ := hSm k hk
    exact Or.inr ⟨a, ha, hak, has, hext⟩
  · obtain ⟨a, -, -, -, -, huniq⟩ := hSm k hk
    exact absurd hlt (not_lt.mpr (signer_filter_card_le_one _ _ _ huniq))

end Consensus.EpbsGoldilocks

end
