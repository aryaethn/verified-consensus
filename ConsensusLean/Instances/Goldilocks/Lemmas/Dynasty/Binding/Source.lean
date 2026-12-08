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
theorem source_log (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {chain : List (FGBlock (Fintype.card V))}
    {s : ChainState (Fintype.card V) (PolicyApp (P _).toFGPolicy)}
    (hr : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } chain = some s)
    (hl : ParentLinked S.genesisRoot chain)
    (hg : ∀ b ∈ chain, b.root ≠ S.genesisRoot)
    (hm : ∀ x ∈ chain, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = x)
    (p : Snapshot (Fin (Fintype.card V))) :
    let src := AsChainShape.source (S.params (Model.pubOf r.1) hn).toParams.fg
      (P _).toFGPolicy chain p
    src.log = (src.ledger).flatMap (AsChainShape.decoder S P r).entries := by
  let pre := AsChainShape.prefixThrough S.genesisRoot p.captureRoot chain
  have hp := prefixThrough_prefix S.genesisRoot p.captureRoot chain
  obtain ⟨t, ht⟩ := replay_prefix_success _ hr hp
  have hlinked : ParentLinked S.genesisRoot pre := by
    obtain ⟨suf, he⟩ := hp
    exact (parentLinked_append _ _ _).mp (he ▸ hl) |>.1
  have he := held_replay_log S P r hn hv hcol v i hi hh ht hlinked
    (fun b hb => hg b (hp.subset hb)) (fun b hb => hm b (hp.subset hb))
  dsimp only [AsChainShape.source, AsChainShape.committedLog]
  dsimp only [Params.fg] at ht he ⊢
  rw [ht]
  exact he

/-- A captured source held at a bounded honest cut has exact log, identity,
policy weights and positive mass. Service laws justify capture before activation. -/
theorem source_bound (S : Setup) (P : ∀ n, PolicyConfig n)
    {V : Type} [Fintype V] [DecidableEq V]
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    (Q : (P (Fintype.card V)).policy.Serves) {Idx : Type} (D : Valset.Service Idx)
    (binding : Valset.ServiceBinding (P _).policy Q D)
    (adm : (P (Fintype.card V)).policy.Admissible)
    {chain : List (FGBlock (Fintype.card V))}
    {s : ChainState (Fintype.card V) (PolicyApp (P _).toFGPolicy)}
    (hr : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } chain = some s)
    (hl : ParentLinked S.genesisRoot chain)
    (hg : ∀ b ∈ chain, b.root ≠ S.genesisRoot) (hu : (chain.map (·.root)).Nodup)
    (hm : ∀ x ∈ chain, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = x)
    (p : Snapshot (Fin (Fintype.card V)))
    (hp : Captured { (S.params (Model.pubOf r.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } chain p)
    (ha : (AsChainShape.interface S P).authentic r
      (AsChainShape.reindexSource r.2.key
        (AsChainShape.source (S.params (Model.pubOf r.1) hn).toParams.fg
          (P _).toFGPolicy chain p))) :
    Valset.Bound (P _).policy (AsChainShape.interface S P) r
      (AsChainShape.reindexSource r.2.key
        (AsChainShape.source (S.params (Model.pubOf r.1) hn).toParams.fg
          (P _).toFGPolicy chain p)) := by
  have hlog := source_log S P r hn hv hcol v i hi hh hr hl hg hm p
  let gp := (S.params (Model.pubOf r.1) hn).toParams.fg
  have hid := captured_source_ledger gp (P _).toFGPolicy hp hg hu
  have hpolicy := captured_source_policy gp (P _).toFGPolicy Q D binding hp hg hu
  have positive := adm.positive
  have hn' : 0 < Fintype.card (Fin (Fintype.card V)) := by
    rw [Fintype.card_fin]
    omega
  change (( _ ∧ _ ∧ _) ∧ _ ∧ _ ∧ _)
  refine ⟨⟨ha, hlog, hid.1⟩, hid.2, ?_, ?_⟩
  · rcases hpolicy with ⟨hi, hl, he, hw⟩ | ⟨hi, hw⟩
    · exact Or.inl ⟨hi, hl, he, congrArg (Valset.pull r.2.key) hw⟩
    · exact Or.inr ⟨hi, congrArg (Valset.pull r.2.key) hw⟩
  · change 0 < total (Valset.pull r.2.key p.weights)
    rw [Valset.total_pull]
    rcases hpolicy with ⟨_, _, _, hw⟩ | ⟨_, hw⟩
    · rw [hw]
      exact positive [] hn'
    · rw [hw]
      exact positive _ hn'

end Consensus.Goldilocks.Dynasty.Binding
end
