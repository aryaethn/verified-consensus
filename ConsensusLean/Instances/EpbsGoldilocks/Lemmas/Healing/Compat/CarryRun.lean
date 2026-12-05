module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay

public section

/-! # Run-level inputs of the carry step

The two branches of the vote-domain disjunction of `LockCarryStep` (stock's `hdomain`,
Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:43), at an honest cast of `a` at event `j`
with the voter's finalized block `F` at cut `j`:
* `P ⪯ F`: the cast is above `P`, since its target extends the cast frame's finalized block,
  which descends from `F` (`ballotAbove_of_le_F`; stock's first branch, FastVotes.lean:83-85);
* `F ⪯ P`: every block above `P` is above `F`, which supplies the ancestry premises of
  `RelayedResolved` and `LineSampled` (`above_F_of_F_le`). -/

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A cast above the voter's finalized block.** If `P` is an ancestor, among the honest
blocks, of the finalized block of `a`'s signer at the cut of `a`'s emission, then `a` is above
`P`: its target names a block of the cast frame, which descends from that finalized block. -/
theorem ballotAbove_of_le_F (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (ha : EmittedAt r a j) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hPF : Goldilocks.Anc (HonestBlocks r) P (Reads.atCut r (r.2.key a.signer) j).node.fg.F) :
    BallotAbove r P.root a := by
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  obtain ⟨-, -, -, hfa⟩ := mem_talliesAt hv hq hqa
  obtain ⟨st, hst, hT, hA⟩ := frameAbove_iff.mp hfa
  have hF := cast_frame_F_mem r hv hq hqa
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hqa
  obtain ⟨B, hB, hBr⟩ := tryHead_target_root A q.frame q.time self hF e he a hm
  rw [hst] at hB
  obtain ⟨D, ⟨hD, hFD⟩, rfl⟩ := hB
  have hjl := emittedAt_lt_length hv ha
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hsub := store_subset_honestBlocks hv (z := r.2.key a.signer) (k := j + 1) hjl
    (hcut ▸ hqh)
  have hDU := hT D hD
  refine ballotAbove_iff.mpr ⟨P, hP, rfl, D, hsub hDU, hBr, hPF.trans ?_⟩
  exact Goldilocks.Anc.mono hsub (hA.trans (Goldilocks.Anc.mono hT hFD))

/-- **Blocks above `P` are above the voter's finalized block** when it is below `P`. -/
theorem above_F_of_F_le {y : V} {j : Nat} {P : Beacon (Fintype.card V)}
    (hFP : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F P)
    {B : Beacon (Fintype.card V)} (hPB : Goldilocks.Anc (HonestBlocks r) P B) :
    Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B :=
  hFP.trans hPB

end Consensus.EpbsGoldilocks

end
