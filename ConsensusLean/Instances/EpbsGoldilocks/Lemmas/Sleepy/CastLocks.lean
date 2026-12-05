module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry

/-! # The walk-input locks of a Sleepy cast are compatible with an origin

Piece (b) of the Sleepy directed carry (`prefixKernel_of_steps`' `carry`): at an honest HEAD cast
of event `j`, every lock of the state the emitting `tryHead` reads is compatible with an origin
`x` (`castLocks_compatible`), given

* `x` compatible with every honest confirmation before the event (`hEv`: the strict-cut event
  safety, with `x` in it, supplied by the slot induction for labels up to `s` and by the earlier
  casts of the slot for an optimistic confirmation of the cast's own slot);
* `x` compatible with every confirmation of a tally the event appended before the cast's tally
  (`hSame`: the same-event writers);
* every lock of the cut before the event anchored (`hAnch`, the Sleepy invariant's
  `locksAnchored`), and genesis below `x`.

The walk-input locks are those of the cut moved down, or written by an earlier tally of the event
below its confirmation (`walkInput_of_head_cast_lock_order`). Stock's Sleepy transfer takes the
same input as `hlocks` (Goldilocks/Lemmas/Growing/Sleepy/Node/Transfer.lean). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- Compatibility with `x` passes down a refined extension. -/
theorem CompatibleNodes.below (clean : CleanRun r) {x c d : Node} (h : CompatibleNodes r x c)
    (hdc : RunExtends r d c) : CompatibleNodes r x d := by
  rcases h with h | h
  · exact run_extends_total clean h hdc
  · exact Or.inr (RunExtends.trans' hdc h)
where
  RunExtends.trans' {a b c : Node} (hab : RunExtends r a b) (hbc : RunExtends r b c) :
      RunExtends r a c := by
    obtain ⟨B, hB, hab⟩ := hab
    obtain ⟨_, _, hbc⟩ := hbc
    exact ⟨B, hB, hab.trans hbc⟩

/-- **The walk-input locks of an honest cast are compatible with an origin `x`.** -/
theorem castLocks_compatible (clean : CleanRun r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) {x : Node}
    (hgx : RunExtends r ⟨ep.genesisRoot, .pending⟩ x)
    (hAnch : ∀ l ∈ (Reads.atCut r v j).node.ac.locks, Anchored r j l.target)
    (hEv : ∀ c, EventWithin r j c → CompatibleNodes r x c)
    (hSame : ∀ (i i' : Nat) q' c, (Reads.talliesAt r v j)[i]? = some q →
      (Reads.talliesAt r v j)[i']? = some q' → i' < i →
      Compat.Confirms (Family.params (Reads.atCut r v j)) q' c → CompatibleNodes r x c) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    ∃ A, WalkInput sp q false A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      (∀ l ∈ A.locks, CompatibleNodes r x l.target) ∧
      (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
      (∀ e ∈ L.envelopes, e ∈ A.envelopes) ∧ ∀ e ∈ L.observations, e ∈ A.observations := by
  intro sp L
  have hv := clean.1
  obtain ⟨A, i, hi, hWI, hem, hlocks, _, _, _, _, _, hblocks, henv, hobs⟩ :=
    walkInput_of_head_cast_emit_order_retained r hv hq hh
  refine ⟨A, hWI, hem, (fun l hl => ?_), hblocks, henv, hobs⟩
  have hsubH := store_subset_honestBlocks hv (by omega : j + 1 ≤ r.2.events.length) hvh
  have hRF : (Reads.atCut r v (j + 1)).node.fg.F ∈ HonestBlocks r :=
    hsubH (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1).1
  have toRun : ∀ {a b : Node}, LocalExtends (Reads.atCut r v (j + 1)) a b → RunExtends r a b :=
    fun hab => runExtends_of_local hsubH hRF hab
  rcases hlocks l hl with ⟨l₀, hl₀, -, -, -, hx₀⟩ | ⟨i', q', hi', hlt, -, -, ⟨c, hc, hlc⟩, -⟩
  · -- a lock of the cut moved down: below an anchored target
    refine CompatibleNodes.below clean ?_ (toRun hx₀)
    rcases hAnch l₀ hl₀ with hg | ⟨c, hcE, hlc⟩
    · rw [hg]; exact Or.inr hgx
    · exact CompatibleNodes.below clean (hEv c hcE) hlc
  · -- a lock written by an earlier tally of the event: below its confirmation
    exact CompatibleNodes.below clean (hSame i i' q' c hi hi' hlt hc) (toRun hlc)

end Consensus.EpbsGoldilocks

end
