module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastProposal
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Round
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomainFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws

/-! # The walk domain on a written fast lock's line, in a frame window

`ConfWalkDomainBefore` for the written fast-lock family (`WrittenLock r σ z`) inside a frame
window, from an honest proposal `B` of slot in `[s₀, σ]` whose honest deadline casts target it
(the seed). The lock's counted honest ballot extends both the lock's target and `⟨B, PENDING⟩`
(`seed_below_ballot`), so the two are comparable. Below `⟨B, PENDING⟩`, the caster's walk domain
holds `B`'s line, `B` being held before the freeze at its line height
(`slowCarry_domain_of_frameWindow`). At or above it, the target's block `X` is above `B`, hence at
the window's line height too (`lineHeight_of_anc`), and the line up to `X`, to `X`'s status child
on the counted ballot's line, or to the status node itself, is in the domain. Only the counted
ballot, the seed and the window are used; no carry of the current ballot. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- An edge into a FULL or EMPTY node comes from its PENDING node. -/
theorem extends_status_cases {n : Nat} {Φ : Frame n} {a : Node} {R : Nat} {st : Status}
    (hst : st ≠ .pending) (h : Extends Φ a ⟨R, st⟩) :
    a = ⟨R, st⟩ ∨ Extends Φ a ⟨R, .pending⟩ := by
  rcases h.cases_tail with h | ⟨c, hac, hc⟩
  · exact Or.inl h.symm
  obtain ⟨A, hA, hAr, hc⟩ := hc
  rcases hc with ⟨hi, hcr, -⟩ | ⟨hcp, -⟩
  · right
    have : c = ⟨R, .pending⟩ := by
      cases c
      simp only [Node.mk.injEq]
      exact ⟨(hcr.trans hAr).symm, hi⟩
    exact this ▸ hac
  · exact absurd hcp hst

/-- **The window's line height passes up honest ancestry**: heights grow along a store's
ancestry, and a tight cut's justification below the lower block is below the higher. -/
theorem lineHeight_of_anc (hclean : CleanRun r) {lo hi : Time} {M : Nat} {top : Prop}
    {J B X : Beacon (Fintype.card V)} (hL : LineHeight r lo hi M top J B)
    (hBX : Goldilocks.Anc (HonestBlocks r) B X) : LineHeight r lo hi M top J X := by
  rw [lineHeight_iff] at hL ⊢
  intro y i p hp hy hlo hhi hX
  have hcoh := honestBlocks_coherent hclean
  have hreach := reachable_fgBeforeCall (r := r) y i p
  have hsub := fgBeforeCall_honestBlocks hclean.1 (p := p) (isCall_of_log_index hp).1 hy
  have hBXs := ProtocolBlocks.anc_of_anc_universe hreach hcoh hsub hBX hX
  have hB : B ∈ (fgBeforeCall r y i p).tree := anc_mem_left hBXs hX
  obtain ⟨h1, h2⟩ := hL y i p hp hy hlo hhi hB
  have hle := Goldilocks.Healing.h_le_of_store_anc hreach hBXs
  refine ⟨h1.trans hle, fun ht hEq => ?_⟩
  have hBeq : ((fgBeforeCall r y i p).σ B.root).h = M - 1 := by omega
  exact (h2 ht hBeq).trans hBX

end Consensus.EpbsGoldilocks

end
