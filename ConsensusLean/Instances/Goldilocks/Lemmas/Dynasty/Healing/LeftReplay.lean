module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Compatibility
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section

/-! # Native left-replay prefixes

The cached views of an ancestor and descendant use prefixes of the same actual
held ancestry. Prefix quorum honesty is charged only at actual step pre-states.
-/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open ProtocolBlocks

/-- A reachable store's ancestor cache is the view of a prefix of its
descendant's actual replay. Every replay block retains its held payload. -/
theorem store_left_replay {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Store.Reachable encode acp₀ st) {E C : NodeBlock P ACP}
    (hC : C ∈ st.toStore.tree)
    (hEC : st.toStore.Anc E C) :
    let exe := FGExecution.dynasty { P.fg with registry := R }
    ∃ chain pre sc se, exe.replay chain = some sc ∧ pre <+: chain ∧
      exe.replay pre = some se ∧ exe.view sc = st.σ C.root ∧
      exe.view se = st.σ E.root ∧
      (∀ b ∈ chain, ∃ W ∈ st.toStore.tree, Store.blockView encode W = b) ∧
      ParentLinked P.genesisRoot chain := by
  intro exe
  have hp : st.chains E.root <+: st.chains C.root := by
    clear hC
    induction hEC with
    | refl => exact List.prefix_refl _
    | @tail Y Z hXY edge ih =>
      obtain ⟨pr, hz, _, hc, _⟩ := (Store.block_origin hs edge.2.1).resolve_left (by
        rintro ⟨rfl, _⟩; cases edge.2.2)
      have he := Option.some.inj (hz.symm.trans edge.2.2)
      rw [he] at hc
      rw [hc]
      exact ih.trans (List.prefix_append _ _)
  refine ⟨(st.chains C.root).map (Store.blockView encode),
    (st.chains E.root).map (Store.blockView encode), st.chainState C.root,
    st.chainState E.root, ?_, hp.map _, ?_, rfl, rfl, ?_, (Store.chain_local hs hC).2.1⟩
  · exact (FGExecution.dynasty_replay _ _).trans (Store.chains_replay hs C.root)
  · exact (FGExecution.dynasty_replay _ _).trans (Store.chains_replay hs E.root)
  · intro b hb
    obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hb
    exact ⟨W, (Store.chain_local hs hC).1 W hW, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A bounded honest observation supplies the replay-prefix primitive and
horizon-honest signers for every selected quorum at an actual step pre-index.
No budget is assumed for an unused terminal post-state. -/
theorem native_left_replay {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (y : Fin (Fintype.card V)) (k : Nat) (t : Time) (ht : 0 ≤ t)
    (hk : ∀ q < k, (Simulation.nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {E C : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hC : C ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree)
    (hEC : ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.Anc E C) :
    let gp := { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P (Fintype.card V)).toFGPolicy }
    let exe := FGExecution.dynasty gp
    let st := ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg
    ∃ chain pre sc se, exe.replay chain = some sc ∧ pre <+: chain ∧
      exe.replay pre = some se ∧ exe.view sc = st.σ C.root ∧
      exe.view se = st.σ E.root ∧
      (∀ b ∈ chain, ∃ W ∈ st.tree, Store.blockView AsChainShape.encodeAC W = b) ∧
      (∀ p b s, p ++ [b] <+: chain → exe.replay p = some s →
        ∀ Q, ((QuorumFamily.installed _).model (exe.index s)).Q Q →
          ∃ v ∈ Q, run.2.key v ∉ run.2.faultyAt run.2.horizon) := by
  intro gp exe st
  dsimp only [st]
  rw [projectedTrace_state, Simulation.project_eq]
  have hr := Simulation.nativeTrace_store_reachable S (fun n => (P n).toFGPolicy) run.2 hn y k
  rw [projectedTrace_state, Simulation.project_eq] at hC hEC
  obtain ⟨chain, pre, sc, se, hc, hp, he, hvc, hve, held, linked⟩ :=
    store_left_replay hr hC hEC
  refine ⟨chain, pre, sc, se, hc, hp, he, hvc, hve, held, ?_⟩
  intro p b s hprefix hs Q hQ
  apply native_step_prefix_honest S P run hn hv hb y k t ht hk hy
    (chain := chain) (pre := p) (b := b) ?_ ?_ hprefix linked ?_ Q hQ
  · rw (config := { transparency := .default }) [← FGExecution.dynasty_replay gp chain, hc]
    rfl
  · exact (FGExecution.dynasty_replay gp p).symm.trans hs
  · rw [projectedTrace_state, Simulation.project_eq]
    exact held
end Consensus.Goldilocks.Dynasty
end
