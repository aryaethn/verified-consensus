module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.LiftFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.FamilyMembers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC

public section

/-! # Goldilocks under `Sleepy` with growing faults: members of the healed family

Every member of the healed family sits below an origin of its label written at the member's cut
(`HealedOrigin.below_origin`): an origin is itself, a lock write keeps a prefix of its update's
confirmation or is an optimistic selection (`lock_below_origin_at`), and a high origin is the
viable ancestor of a fast lock write. So members are held while honest (`HealedOrigin.mem`), a
vote extending the origin extends the member, and compatibility with every origin passes to every
member (`HealedOrigin.compatible_of_origins`). A block below one member is compatible with every
member once the members are pairwise compatible (`OnHealedChain.compatible`). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- Compatibility with `B` passes to ancestors. -/
theorem compatible_of_anc_left {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))} (hU : Coherent U)
    {X Y B : AC.Blk sp.n (List (FG.Att sp.n))} (hXY : Anc U X Y) (h : Compatible U Y B) :
    Compatible U X B := by
  rcases h with h | h
  · exact Or.inl (hXY.trans h)
  · exact AC.anc_total hU hXY h

/-- A vote extending a block extends each of its ancestors. -/
theorem voteExtends_of_anc {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))} {v : Vote sp.n}
    {C O : AC.Blk sp.n (List (FG.Att sp.n))} (h : AC.VoteExtends U v O) (hCO : Anc U C O) :
    AC.VoteExtends U v C :=
  let ⟨Hd, hHd, hHdr, hOHd⟩ := h
  ⟨Hd, hHd, hHdr, hCO.trans hOHd⟩

/-- An origin within `b` is held while honest. -/
theorem OriginWithin.mem {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} {b : Time} (h : OriginWithin tr H C s b) :
    C ∈ tr.HonestBlocksAt H :=
  SleepyKernel.originWithin_mem hrun h

/-- **Every member of the healed family is below an origin of its label within `b`**. -/
theorem HealedOrigin.below_origin {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {g : Time} {rL rO : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    {s : Nat} {b : Time} (hC : HealedOrigin tr H g rL rO C s b) :
    ∃ O, OriginWithin tr H O s b ∧ Anc (tr.HonestBlocksAt H) C O :=
  SleepyKernel.healed_below_origin_at hrun (goldilocks_ac_projection_from hrun hnc) hC

/-- A member of the healed family is held while honest. -/
theorem HealedOrigin.mem {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {g : Time} {rL rO : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} {b : Time}
    (hC : HealedOrigin tr H g rL rO C s b) : C ∈ tr.HonestBlocksAt H :=
  SleepyKernel.healed_mem hrun (goldilocks_ac_projection_from hrun hnc) hC

/-- **Compatibility with the origins gives compatibility with the family**: a block compatible
with every origin within `b` of label `≤ s` is compatible with every member of label `≤ s`. -/
theorem HealedOrigin.compatible_of_origins {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {g : Time} {rL rO s : Nat} {b : Time}
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : ∀ C j, OriginWithin tr H C j b → j ≤ s → Compatible (tr.HonestBlocksAt H) B C) :
    ∀ C j, HealedOrigin tr H g rL rO C j b → j ≤ s → Compatible (tr.HonestBlocksAt H) B C :=
  SleepyKernel.healed_compatible_of_origins hrun (goldilocks_ac_projection_from hrun hnc)
    (honestBlocksAt_coherent hrun hnc) h

/-- Two blocks below two compatible blocks are compatible. -/
theorem compatible_of_anc_both {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))} (hU : Coherent U)
    {C C' O O' : AC.Blk sp.n (List (FG.Att sp.n))} (hCO : Anc U C O) (hC'O' : Anc U C' O')
    (h : Compatible U O O') : Compatible U C C' := by
  rcases h with h | h
  · exact AC.anc_total hU (hCO.trans h) hC'O'
  · exact AC.anc_total hU hCO (hC'O'.trans h)

/-- **A block on the healed chain is compatible with every member** when the members are
pairwise compatible: it is below one member `C₀`, and every member is compatible with `C₀`. -/
theorem OnHealedChain.compatible {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {g : Time} {rL rO : Nat} {b : Time}
    (hP : ∀ C s C' s', HealedOrigin tr H g rL rO C s b → HealedOrigin tr H g rL rO C' s' b →
      Compatible (tr.HonestBlocksAt H) C C')
    {X D : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hX : OnHealedChain tr H g rL rO X b)
    (hD : HealedOrigin tr H g rL rO D s b) : Compatible (tr.HonestBlocksAt H) X D :=
  SleepyKernel.onHealedChain_compatible (honestBlocksAt_coherent hrun hnc) hP hX hD

end Consensus.Goldilocks.Compose.Growing

end
