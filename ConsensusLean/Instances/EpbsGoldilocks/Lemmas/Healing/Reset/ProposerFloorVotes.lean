module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.GapCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastProposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # An honest call's finalized block is below the votes after a seed

In a frame window with a seed proposal `B` (honest, every HEAD of its slot targeting it), an
honest call in the window has its finalized block below `B` (`proposal_floor_of_window`), and
every emitted HEAD of slot `B.slot` up to `N` is at or above `⟨B, PENDING⟩` (`HeadsTargetProposal`
at `B`'s slot, `emittedGapBallotsAbove_of_frameWindow` after it). So the call's finalized block is
below every such HEAD's target. At a proposal call of slot `s + 1` this is the `hFB` premise of
`proposerCover_committee_of_votes`, for every emitted slot-`s` HEAD. -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Goldilocks

/-- **An honest call's finalized block is below every HEAD after a seed** in a frame window. -/
theorem callFloor_below_votes_of_seed {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hBN : B.slot ≤ N) (hcasts : HeadsTargetProposal r B)
    {w : V} {k p : Nat} (hp : p < (eventLog r w k).length)
    (hw : r.2.point.HonestAt w (evtTime r k)) (hkl : slotStart r s₀ ≤ evtTime r k)
    (hkh : evtTime r k ≤ slotStart r N + 2 * r.1.ΔAC) :
    ∀ a j, EmittedAt r a j → B.slot ≤ a.slot → a.slot ≤ N →
      ∀ D ∈ HonestBlocks r, D.root = a.target.root →
        Anc (HonestBlocks r) (Reads.atCut r w k).node.fg.F D := by
  intro a j ha hBa haN D hD hDr
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hinj : Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hBpos : 0 < B.slot := by
    have h1 := hg
    have h2 : (0 : Time) < slotStart r B.slot := by
      have := hmono hBs₀
      have h3 : (0 : Time) ≤ max g 0 := le_max_right _ _
      linarith only [this, h1, h3, hΔ]
    by_contra h0
    have : B.slot = 0 := by omega
    rw [this] at h2
    simp [slotStart] at h2
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hBpos
  -- the call's finalized block is below `B`
  have hFB0 := proposal_floor_of_window hW hh hB (hmono hBs₀)
    (by have := hmono hBN; linarith only [this, hΔ]) hp hw hkl hkh
  obtain ⟨-, hF0⟩ := fgBeforeCall_mono (r := r) w k (Nat.zero_le p)
  have hk := (isCall_of_log_index hp).1
  have hsubH := fgBeforeCall_honestBlocks hv (p := p) hk hw
  have hFB : Anc (HonestBlocks r) (Reads.atCut r w k).node.fg.F B :=
    (Anc.mono hsubH hF0).trans hFB0
  -- `B` is below the HEAD's target block
  have hBD : Anc (HonestBlocks r) B D := by
    rcases Nat.lt_or_ge B.slot a.slot with hlt | hge
    · obtain ⟨C₀, -, hext⟩ := runExtends_iff.mp
        (emittedGapBallotsAbove_of_frameWindow hh hnet hb hW hg hNb hB hBs₀ hcasts a j ha hlt
          haN)
      obtain ⟨C, hC, hCr, hBC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, C₀, ∅⟩) hinj hBH hext
      obtain rfl : C = D := hinj hC hD (hCr.trans hDr.symm)
      exact hBC
    · have hat := headsTargetProposal_iff.mp hcasts a j ha (by omega)
      obtain rfl : D = B := hinj hD hBH (show D.root = B.root by rw [hDr, hat])
      exact .refl
  exact hFB.trans hBD

/-- **`hFB` at a proposal call**: at an honest call `p` of event `k` in the window, with a seed
`B` of slot at most `s ≤ N`, the call's finalized block at the cut before the event is below the
target block of every emitted slot-`s` HEAD (`callFloor_below_votes_of_seed`). -/
theorem proposerFloor_below_prevSlot_votes {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B) {s : Nat} (hBs : B.slot ≤ s) (hsN : s ≤ N)
    {w : V} {k p : Nat} (hp : p < (eventLog r w k).length)
    (hw : r.2.point.HonestAt w (evtTime r k)) (hkl : slotStart r s₀ ≤ evtTime r k)
    (hkh : evtTime r k ≤ slotStart r N + 2 * r.1.ΔAC) :
    ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ D ∈ HonestBlocks r, D.root = a.target.root →
        Anc (HonestBlocks r) (Reads.atCut r w k).node.fg.F D :=
  fun a j ha has _ => callFloor_below_votes_of_seed hh hnet hb hW hg hNb hB hBs₀ (hBs.trans hsN)
    hcasts hp hw hkl hkh a j ha (has ▸ hBs) (has ▸ hsN)

end Consensus.EpbsGoldilocks

end
