module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady

/-! # An honest call's finalized block and the honest HEADs of a frame window, without a seed

Every honest HEAD cast in a frame window has a viable descendant in its cast store
(`emitted_target_viable_descendant`, even when the HEAD fell back to the cast floor), and every
honest call's finalized block of the window is below every viable block of the window
(`floor_anc_of_frameWindow`). So the call's finalized block and the HEAD's target block lie below
one honest block, hence are comparable. This is the comparability half of the seeded
`callFloor_below_votes_of_seed`.

The strict half (the finalized block below the target) holds whenever the target block is
viable in the voter's cast store (`floor_anc_of_frameWindow`), which is the named input
`HonestHeadTargetViable`, or high enough in that store for FG safety
(`close_floor_anc_of_low_justification`, `close_floor_anc_of_low_finalized`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Goldilocks

/-- **An honest call's finalized block and an honest HEAD's target block lie below one honest
block**, in a frame window, with no seed. -/
theorem callFloor_head_common_of_window {lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hclean : CleanRun r)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {w : V} {k p : Nat} (hp : p < (eventLog r w k).length)
    (hw : r.2.point.HonestAt w (evtTime r k)) (hkl : lo ≤ evtTime r k) (hkh : evtTime r k ≤ hi)
    {a : HeadVote (Fintype.card V)} {i : Nat} (ha : EmittedAt r a i)
    (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r i))
    (hil : lo ≤ evtTime r i) (hih : evtTime r i ≤ hi)
    {D : Beacon (Fintype.card V)} (hD : D ∈ HonestBlocks r) (hDr : D.root = a.target.root) :
    ∃ W ∈ HonestBlocks r, Anc (HonestBlocks r) (fgBeforeCall r w k p).F W ∧
      Anc (HonestBlocks r) D W := by
  obtain ⟨q, hq, W, hWt, hWv, hDW⟩ :=
    emitted_target_viable_descendant hW hclean ha hy hil hih hmargin hD hDr
  have hsub := fgBeforeCall_honestBlocks hclean.1 (p := q) (isCall_of_log_index hq).1 hy
  exact ⟨W, hsub hWt,
    floor_anc_of_frameWindow hW hclean hq hp hy hw hil hih hkl hkh hWt hWv hmargin, hDW⟩

/-- **An honest call's finalized block is comparable with every honest HEAD's target block** in
a frame window, with no seed (`callFloor_head_common_of_window`). -/
theorem callFloor_head_comparable_of_window {lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hclean : CleanRun r)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {w : V} {k p : Nat} (hp : p < (eventLog r w k).length)
    (hw : r.2.point.HonestAt w (evtTime r k)) (hkl : lo ≤ evtTime r k) (hkh : evtTime r k ≤ hi)
    {a : HeadVote (Fintype.card V)} {i : Nat} (ha : EmittedAt r a i)
    (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r i))
    (hil : lo ≤ evtTime r i) (hih : evtTime r i ≤ hi)
    {D : Beacon (Fintype.card V)} (hD : D ∈ HonestBlocks r) (hDr : D.root = a.target.root) :
    Anc (HonestBlocks r) (fgBeforeCall r w k p).F D ∨
      Anc (HonestBlocks r) D (fgBeforeCall r w k p).F := by
  obtain ⟨W, -, hFW, hDW⟩ :=
    callFloor_head_common_of_window hW hclean hmargin hp hw hkl hkh ha hy hil hih hD hDr
  have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2 (S := HonestBlocks r)
    fun _ ⟨z, l, _, _, _, _, _, hz⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨z, l, hz⟩
  exact Goldilocks.Anc.total hcoh hFW hDW

/-- **Named input: an honest HEAD's target block is viable in its cast store, or has a viable
child of the HEAD's slot there.** For every HEAD emitted at event `i` in `[lo, hi]` by a node
honest then, its target block is held in one of the event's call stores and is viable there, or
some held child of it of the HEAD's own slot is viable there (an equivocating proposer's current
child may be viable while the target is not). -/
def HonestHeadTargetViable (r : (epbsSystem ep V).Run) (lo hi : Time) : Prop :=
  ∀ a i, EmittedAt r a i → r.2.point.HonestAt (r.2.key a.signer) (evtTime r i) →
    lo ≤ evtTime r i → evtTime r i ≤ hi → ∀ D ∈ HonestBlocks r, D.root = a.target.root →
      ∃ q, q < (eventLog r (r.2.key a.signer) i).length ∧
        D ∈ (fgBeforeCall r (r.2.key a.signer) i q).tree ∧
        ((fgBeforeCall r (r.2.key a.signer) i q).IsViable D ∨
          ∃ C ∈ (fgBeforeCall r (r.2.key a.signer) i q).tree, C.parent = some D.root ∧
            C.slot = a.slot ∧ (fgBeforeCall r (r.2.key a.signer) i q).IsViable C)

theorem honestHeadTargetViable_iff {lo hi : Time} : HonestHeadTargetViable r lo hi ↔
    ∀ a i, EmittedAt r a i → r.2.point.HonestAt (r.2.key a.signer) (evtTime r i) →
      lo ≤ evtTime r i → evtTime r i ≤ hi → ∀ D ∈ HonestBlocks r, D.root = a.target.root →
        ∃ q, q < (eventLog r (r.2.key a.signer) i).length ∧
          D ∈ (fgBeforeCall r (r.2.key a.signer) i q).tree ∧
          ((fgBeforeCall r (r.2.key a.signer) i q).IsViable D ∨
            ∃ C ∈ (fgBeforeCall r (r.2.key a.signer) i q).tree, C.parent = some D.root ∧
              C.slot = a.slot ∧ (fgBeforeCall r (r.2.key a.signer) i q).IsViable C) := Iff.rfl

/-- **An honest call's finalized block is below a HEAD target block held in the voter's cast
store** that is viable there, or above the call's justified height, or above the height its
finalized block was finalized at (FG safety). -/
theorem callFloor_below_head_of_held {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hh : HealthyRun r g)
    {w : V} {k p : Nat} (hp : p < (eventLog r w k).length)
    (hw : r.2.point.HonestAt w (evtTime r k)) (hkl : lo ≤ evtTime r k) (hkh : evtTime r k ≤ hi)
    {x : V} {i q : Nat} (hq : q < (eventLog r x i).length)
    (hx : r.2.point.HonestAt x (evtTime r i)) (hil : lo ≤ evtTime r i) (hih : evtTime r i ≤ hi)
    {D : Beacon (Fintype.card V)} (hD : D ∈ (fgBeforeCall r x i q).tree)
    (hcase : (fgBeforeCall r x i q).IsViable D ∨
      (fgBeforeCall r w k p).hj < ((fgBeforeCall r x i q).σ D.root).h ∨
      ∃ X ∈ (fgBeforeCall r w k p).tree,
        ((fgBeforeCall r w k p).σ X.root).F = (fgBeforeCall r w k p).F.root ∧
        ((fgBeforeCall r w k p).σ X.root).hF < ((fgBeforeCall r x i q).σ D.root).h) :
    Anc (HonestBlocks r) (fgBeforeCall r w k p).F D := by
  have hk := (isCall_of_log_index hp).1
  rcases hcase with hV | hlt | ⟨X, hX, hXF, hlt⟩
  · exact floor_anc_of_frameWindow hW hh.1 hq hp hx hw hil hih hkl hkh hD hV
      (horizon_faults_below_intersection hh.2.2.2.1.1)
  · exact close_floor_anc_of_low_justification hh hq hx hD hk hw hlt
  · exact close_floor_anc_of_low_finalized hh hq hx hD hk hw hX hXF hlt

/-- **H2: an honest call's finalized block is below every honest HEAD's target block** in a
frame window, given `HonestHeadTargetViable`, when the call's finalized block is of a slot below
the HEAD's. A viable target is above the floor (`callFloor_below_head_of_held`); otherwise its
viable child of the HEAD's slot is, and the floor, of an older slot, is not that child. -/
theorem callFloor_below_head_of_viable {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hh : HealthyRun r g)
    (hvia : HonestHeadTargetViable r lo hi)
    {w : V} {k p : Nat} (hp : p < (eventLog r w k).length)
    (hw : r.2.point.HonestAt w (evtTime r k)) (hkl : lo ≤ evtTime r k) (hkh : evtTime r k ≤ hi)
    {a : HeadVote (Fintype.card V)} {i : Nat} (ha : EmittedAt r a i)
    (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r i))
    (hil : lo ≤ evtTime r i) (hih : evtTime r i ≤ hi)
    (hFs : (fgBeforeCall r w k p).F.slot < a.slot)
    {D : Beacon (Fintype.card V)} (hD : D ∈ HonestBlocks r) (hDr : D.root = a.target.root) :
    Anc (HonestBlocks r) (fgBeforeCall r w k p).F D := by
  obtain ⟨q, hq, hDs, hV | ⟨C, hC, hCD, hCs, hCV⟩⟩ := hvia a i ha hy hil hih D hD hDr
  · exact callFloor_below_head_of_held hW hh hp hw hkl hkh hq hy hil hih hDs (Or.inl hV)
  have hFC := callFloor_below_head_of_held hW hh hp hw hkl hkh hq hy hil hih hC (Or.inl hCV)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hh.1.1 hh.1.2).1.mono honestBlocks_subset_held
  rcases hFC.cases_tail with he | ⟨P, hFP, hPC⟩
  · rw [← he] at hFs; omega
  · obtain ⟨hP, -, hpar⟩ := hPC
    obtain rfl : P = D := hinj hP hD (Option.some.inj (hpar.symm.trans hCD))
    exact hFP

/-- **`HonestHeadTargetViable` from OH's walk-head input** (`HonestHeadWalkHead`, for the casts of
the window `[lo, hi]`). The ballot targets `present H` (same root as `H`), `H`'s root names a
frame block (`walk_root_mem`, so `beacon H` is it), and the cast frame is the erased call store
(`cast_call_store`): a viable `beacon H`, or a viable current-slot child of it, is a viable block
of that store, and the target block is `beacon H`'s unerased block. -/
theorem honestHeadTargetViable_of_walkHead (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g lo hi : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (htime : ∀ (a : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r a i →
      lo ≤ evtTime r i → evtTime r i ≤ hi →
      g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) ∧ 0 < a.slot)
    (hwh : HonestHeadWalkHead r g (fun _ j => lo ≤ evtTime r j ∧ evtTime r j ≤ hi)) :
    HonestHeadTargetViable r lo hi := by
  intro a i ha hy hil hih D hD hDr
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  obtain ⟨hg, hs⟩ := htime a i ha hil hih
  set sp := Family.params (Reads.atCut r (r.2.key a.signer) i)
  have hw := honestHeadWalkHead_iff.mp hwh hH _ i q a ⟨hil, hih⟩ hq hqa hqh hg hs
  simp only at hw
  obtain ⟨A₀, -, -, htgt, hvb⟩ := hw
  have hsl : a.slot = (Family.params (Reads.atCut r (r.2.key a.signer) i)).slot q.time := by
    obtain ⟨-, -, -, hsl, -⟩ := walkInput_of_head_cast_lower r hv hq hqa
    exact hsl
  obtain ⟨p, e, ℓ, he, -, -, hfr⟩ := cast_call_store hv hq hqa
  have hil' := emittedAt_lt_length hv ha
  have hsub := fgBeforeCall_honestBlocks hv (p := p) hil' hy
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  set H := (AC.walk sp A₀ q.frame q.time false).2.1
  have hF := cast_frame_F_mem r hv hq hqa
  obtain ⟨B₀, hB₀, hB₀r⟩ := walk_root_mem A₀ q.frame q.time hF false
  obtain ⟨hbt, hbr⟩ := AC.beacon_spec (sp := sp) (Φ := q.frame) ⟨B₀, hB₀, hB₀r⟩
  have hDb : D.root = (AC.beacon sp q.frame H).root := by rw [hDr, htgt, hbr]; rfl
  -- the target block is `beacon H`'s unerased block
  generalize AC.beacon sp q.frame H = b at hbt hbr hDb hvb
  rw [hfr] at hbt
  obtain ⟨Y, hY, hYe⟩ := hbt
  have hYD : Y = D := hinj (hsub hY.1) hD (show Y.root = D.root by rw [hDb, ← hYe]; rfl)
  refine ⟨p, (List.getElem?_eq_some_iff.mp he).1, hYD ▸ hY.1, ?_⟩
  rcases hvb with hV | ⟨C, hC, hCp, hCs⟩
  · rw [hfr] at hV
    obtain ⟨X, ⟨hXt, -, hXV⟩, hXe⟩ := hV
    have hXD : X = D := hinj (hsub hXt) hD (show X.root = D.root by rw [hDb, ← hXe]; rfl)
    exact Or.inl (hXD ▸ hXV)
  · rw [hfr] at hC
    obtain ⟨X, ⟨hXt, -, hXV⟩, rfl⟩ := hC
    refine Or.inr ⟨X, hXt, ?_, ?_, hXV⟩
    · rw [show X.parent = (eraseBlock X).parent from rfl, hCp, ← hDb]
    · rw [show X.slot = (eraseBlock X).slot from rfl, hCs, hsl]

end Consensus.EpbsGoldilocks

end
