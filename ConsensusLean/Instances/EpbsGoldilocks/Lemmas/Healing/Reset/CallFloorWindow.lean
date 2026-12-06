module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore

/-! # An honest call's finalized block and the honest HEADs of a frame window, without a seed

Every honest HEAD cast in a frame window has a viable descendant in its cast store
(`emitted_target_viable_descendant`, even when the HEAD fell back to the cast floor), and every
honest call's finalized block of the window is below every viable block of the window
(`floor_anc_of_frameWindow`). So the call's finalized block and the HEAD's target block lie below
one honest block, hence are comparable. This is the comparability half of the seeded
`callFloor_below_votes_of_seed`; its strict half (the finalized block below the target) needs
more than the window. -/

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
  exact Anc.total (honestBlocks_coherent hclean) hFW hDW

end Consensus.EpbsGoldilocks

end
