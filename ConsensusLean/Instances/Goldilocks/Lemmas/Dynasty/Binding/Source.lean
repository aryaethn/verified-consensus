module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Decoder
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.PolicyReplay
public import ConsensusLean.Lemmas.Problem.Valset.Basic

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape

/-- Root selection always selects a prefix, including the missing-root case. -/
theorem prefixThrough_prefix {n : Nat} (g root : Nat) (c : List (FGBlock n)) :
    AsChainShape.prefixThrough g root c <+: c := by
  unfold AsChainShape.prefixThrough
  split
  · exact List.nil_prefix
  · split
    · exact List.nil_prefix
    · exact List.take_prefix _ _

/-- Capture logs agree with the fixed decoder on an authenticated honest store.
The candidate is concrete, not reconstructed by a possibly colliding root lookup. -/
theorem source_log (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {chain : List (FGBlock (Fintype.card V))}
    {s : ChainState (Fintype.card V) CanonApp}
    (hr : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } chain = some s)
    (hl : ParentLinked S.genesisRoot chain)
    (hg : ∀ b ∈ chain, b.root ≠ S.genesisRoot)
    (hm : ∀ x ∈ chain, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = x)
    (p : Snapshot (Fin (Fintype.card V))) :
    let src := AsChainShape.source (S.params (Model.pubOf r.1) hn).toParams.fg
      epochOf chain p
    src.log = (src.ledger).flatMap (AsChainShape.decoder S epochOf r).entries := by
  let pre := AsChainShape.prefixThrough S.genesisRoot p.captureRoot chain
  have hp := prefixThrough_prefix S.genesisRoot p.captureRoot chain
  obtain ⟨t, ht⟩ := replay_prefix_success _ hr hp
  have hlinked : ParentLinked S.genesisRoot pre := by
    obtain ⟨suf, he⟩ := hp
    exact (parentLinked_append _ _ _).mp (he ▸ hl) |>.1
  have he := held_replay_log S epochOf r hn hv hcol v i hi hh ht hlinked
    (fun b hb => hg b (hp.subset hb)) (fun b hb => hm b (hp.subset hb))
  dsimp only [AsChainShape.source, AsChainShape.committedLog]
  dsimp only [Params.fg] at ht he ⊢
  rw [ht]
  exact he

/-- A captured source held at a bounded honest cut has exact log and identity, applies
its whole log, and carries canonical membership of that log. -/
theorem source_bound (S : Setup) (epochOf : Nat → Nat)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {chain : List (FGBlock (Fintype.card V))}
    {s : ChainState (Fintype.card V) CanonApp}
    (hr : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } chain = some s)
    (hl : ParentLinked S.genesisRoot chain)
    (hg : ∀ b ∈ chain, b.root ≠ S.genesisRoot) (hu : (chain.map (·.root)).Nodup)
    (hm : ∀ x ∈ chain, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = x)
    (p : Snapshot (Fin (Fintype.card V)))
    (hp : Captured { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } chain p)
    (ha : (AsChainShape.interface S epochOf).authentic r
      (AsChainShape.reindexSource r.2.key
        (AsChainShape.source (S.params (Model.pubOf r.1) hn).toParams.fg
          epochOf chain p))) :
    Valset.Bound (AsChainShape.interface S epochOf) r
      (AsChainShape.reindexSource r.2.key
        (AsChainShape.source (S.params (Model.pubOf r.1) hn).toParams.fg
          epochOf chain p)) := by
  have hlog := source_log S epochOf r hn hv hcol v i hi hh hr hl hg hm p
  let gp := (S.params (Model.pubOf r.1) hn).toParams.fg
  have hid := captured_source_ledger gp epochOf hp hg hu
  obtain ⟨happ, hw⟩ := captured_source_members gp epochOf hp hg hu
  refine ⟨⟨ha, hlog, hid.1⟩, hid.2, ?_, ?_⟩
  · change Valset.AppliedSet _ (AsChainShape.source gp epochOf chain p).log
      (AsChainShape.source gp epochOf chain p).applied
    rw [happ]
    exact appliedSet_range _ _
  · exact congrArg (Valset.pull r.2.key) hw

end Consensus.Goldilocks.Dynasty.Binding
end
