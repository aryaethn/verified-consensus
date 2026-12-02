module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LocksWF
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation

public section

/-! # Deep FG sources: membership of the healed family

With deep FG sources on, the source of an honest `ac_to_fg` call need not sit below a *fast* lock:
without a fast candidate it is a deep candidate below `getAnchor`, the deepest live lock block,
fast or slow, or the finalized block when no live lock exists. After the drain of the reset `a`,
every live lock has label
`≥ cleanLabel a + k + 2` (`drain_live_locks`), and a live lock block is below its holder's own lock
write of the lock's slot (`lock_write_at`). So the lock write is a member of the healed family from
the lock floor `rL = cleanLabel a + k + 2`. A source is on the healed chain when the finalized
block is: cache provenance handles the no-live-lock branch (`deep_source_on_healed_chain_at`).

The two frontier facts then give compatibility and votes for a source: S1 (members are pairwise
compatible) makes a source compatible with every member, a high origin included
(`healed_source_compatible_highOrigin_at`, `healed_sources_compatible_at`); S2 (honest votes of a
slot after a member's label extend it) makes such a vote extend every block below the member
(`healed_source_votes_at`). S1 and S2 are hypotheses here, in the forms of
`SeededInvariant.origins_compatible` and `SeededInvariant.vote_extends`. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
variable {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State} {g : Time}

/-- **After the drain, a source is on the healed chain, fast or deep.** For the reset `a`, an
honest `ac_to_fg` source `C` at a cut `i` at or after the drain `t_{clean(a)+k+3}` (`drainTime`),
written at a time `≤ b`, is on the healed chain with the lock floor `cleanLabel a + k + 2` (any
origin floor `rO`). A source below a live lock is below its holder's own lock write of a label
past the drain, a `LockWithin` member of the healed family. Without a live lock, the supplied
finalized-cache provenance gives membership instead. -/
theorem deep_source_on_healed_chain_at (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a : Time} {rO : Nat} {b : Time}
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i)) (hdt : Healing.drainTime sp a ≤ tr.time i)
    (hib : tr.time i ≤ b) {ℓ : ACLabel (goldilocksNode sp)}
    {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hfinal : OnHealedChain tr H g (Healing.cleanLabel sp a + sp.k + 2) rO
      (tr.state y i).fg.F b) (h : AC.ToFGAt tr.projAC y i ℓ C) :
    OnHealedChain tr H g (Healing.cleanLabel sp a + sp.k + 2) rO C b := by
  have hd := hrun.time_nonneg i
  have hU := honestBlocksAt_coherent hrun hnc
  obtain ⟨hpc, -, hC⟩ := h
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun hnc hy hpc
  rw [projAC_state_at hrun hy] at hC
  have hwf : AC.LocksWF sp (tr.state y i).ac.locks := by
    have h := Compose.locksWF_state (hrun.upTo hd) (hnc.upTo _) hy i
    rwa [RunTrace.upTo_state_of_le hrun.time_mono le_rfl] at h
  -- a live lock block is below its holder's own lock write of a label past the drain
  have hlock : ∀ L ∈ AC.liveLockBlocks sp (tr.state y i).ac.locks ℓ.frame (tr.time i),
      ∃ D s, HealedOrigin tr H g (Healing.cleanLabel sp a + sp.k + 2) rO D s b ∧
        Anc (tr.HonestBlocksAt H) L D := by
    rintro L ⟨hL, l, hlm, hlL⟩
    have hlab : Healing.cleanLabel sp a + sp.k + 2 ≤ l.slot :=
      Healing.drain_live_locks (a := a) hwf hdt l hlm
    obtain ⟨l₀, hl₀, B₀, hB₀, hB₀r, -, rfl⟩ := hlm
    obtain rfl : L = ℓ.frame.viableAncestor B₀ :=
      hΦ.coherent.1 hL (AC.viableAncestor_anc hΦ hB₀).1 hlL.symm
    obtain ⟨L₀, hL₀, hL₀r, D, hD, hL₀D⟩ :=
      lock_write_at hrun hnc hd (fun _ hk => hrun.time_mono hk.le) hy l₀ hl₀
    obtain rfl : B₀ = L₀ := hU.1 (hΦU hB₀) (mem_honestBlocksAt hrun hy hL₀) (hB₀r.trans hL₀r.symm)
    exact ⟨D, l₀.slot, .of_lock hlab (hD.mono hib),
      ((AC.anc_viableAncestor _ B₀).mono hΦU).trans hL₀D⟩
  obtain ⟨-, hs⟩ := AC.toFG_source_below_lock_or_finalized hΦ hC
  rcases hs with ⟨anchor, ha, hCa⟩ | ⟨-, _, _, hdeep⟩
  · obtain ⟨D, s, hD, hAD⟩ := hlock anchor ha
    exact onHealedChain_iff.2 ⟨D, s, hD, (hCa.mono hΦU).trans hAD⟩
  · obtain ⟨D, s, hD, hFD⟩ := onHealedChain_iff.1 hfinal
    have hCF := hdeep.2.1.mono hΦU
    rw [(hrun.cutLaw y i _ (projAC_callAt.mp hpc) hy).1] at hCF
    exact onHealedChain_iff.2 ⟨D, s, hD, hCF.trans hFD⟩

/-- **S1 for a source and a high origin.** On the healed chain with S1 (members of the healed
family within `b` are pairwise compatible), a source is compatible with every high origin written
at a time `≤ b`. -/
theorem healed_source_compatible_highOrigin_at
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {rL rO : Nat} {b : Time}
    (hS1 : ∀ C s C' s', HealedOrigin tr H g rL rO C s b → HealedOrigin tr H g rL rO C' s' b →
      Compatible (tr.HonestBlocksAt H) C C')
    {C : AC.Blk sp.n (List (FG.Att sp.n))} (hC : OnHealedChain tr H g rL rO C b)
    {x : Fin sp.n} {i j : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} (hib : tr.time i ≤ b)
    (hO : Healing.Growing.HighOrigin tr H g x i j O) :
    Compatible (tr.HonestBlocksAt H) C O :=
  OnHealedChain.compatible hrun hnc hS1 hC (HealedOrigin.of_high hib hO)

/-- **S1 for two sources.** Two blocks on the healed chain are compatible, given S1. -/
theorem healed_sources_compatible_at
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {rL rO : Nat} {b : Time}
    (hS1 : ∀ C s C' s', HealedOrigin tr H g rL rO C s b → HealedOrigin tr H g rL rO C' s' b →
      Compatible (tr.HonestBlocksAt H) C C')
    {C C' : AC.Blk sp.n (List (FG.Att sp.n))} (hC : OnHealedChain tr H g rL rO C b)
    (hC' : OnHealedChain tr H g rL rO C' b) : Compatible (tr.HonestBlocksAt H) C C' := by
  obtain ⟨D', s', hD', hC'D'⟩ := onHealedChain_iff.1 hC'
  exact (compatible_of_anc_left (honestBlocksAt_coherent hrun hnc) hC'D'
    (OnHealedChain.compatible hrun hnc hS1 hC hD').symm).symm

/-- **S2 for a block below a member.** A block `B` below a member `C` of the healed family of
label `s` is extended by every honest vote at a time `≤ b` of a slot after `s`, given S2. -/
theorem healed_source_votes_at {rL rO : Nat} {b : Time}
    (hS2 : ∀ C s, HealedOrigin tr H g rL rO C s b → ∀ y i e, HVoteAt tr H y i e →
      tr.time i ≤ b → s < e.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e.msg C)
    {B C : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hC : HealedOrigin tr H g rL rO C s b)
    (hBC : Anc (tr.HonestBlocksAt H) B C) {y : Fin sp.n} {i : Nat}
    {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H y i e) (hib : tr.time i ≤ b) (hs : s < e.msg.slot) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  obtain ⟨W, hWU, hWr, hCW⟩ := hS2 C s hC y i e hv hib hs
  exact ⟨W, hWU, hWr, hBC.trans hCW⟩

end Consensus.Goldilocks.Compose.Growing

end
