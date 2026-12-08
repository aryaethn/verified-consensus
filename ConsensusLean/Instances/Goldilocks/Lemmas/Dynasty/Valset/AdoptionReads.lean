module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SelectedSafety
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Acceptance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Head
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks

public section

/-! # Final reads for adoption

* `final_reads_comparable`: under the FG observation budget, the final read chains of two
  honest readers at any two engine cuts are comparable (one is a prefix of the other).
* `readChain_final_prefix_adopted`: a reader's final read chain is a prefix of the chain of
  every source it governs with, which is read from its fork-choice head. -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open Consensus.Goldilocks.Dynasty.Simulation (stateAt)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A stored ancestor's ancestry is a prefix of its descendant's. -/
private theorem chains_prefix_of_anc {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Store.Reachable encode acp₀ st) {X Y : NodeBlock P ACP}
    (h : st.toStore.Anc X Y) : (st.chains X.root).IsPrefix (st.chains Y.root) := by
  induction h with
  | refl => exact List.prefix_refl _
  | @tail Z Y _ edge ih =>
    have hYne : Y ≠ P.genesisBlock acp₀ := by
      intro he
      have hlt := (Store.tree_coherent hs).2.1.2 Z edge.1 Y edge.2.1 edge.2.2
      rw [he] at hlt
      exact Nat.not_lt_zero _ hlt
    obtain ⟨pr, hp, hc, _⟩ := (Store.chain_local hs edge.2.1).2.2.2.2.2 hYne
    have he : pr = Z.root := Option.some.inj (hp.symm.trans edge.2.2)
    rw [hc, he]
    exact ih.trans (List.prefix_append _ _)

variable (S : Setup) (P : ∀ n, PolicyConfig n)
  (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)

/-- One side of comparability: when the first reader's finalized height is at most the
second's, the first reader's final ancestry is comparable with the second's. -/
private theorem final_chains_comparable_of_le (hn : 1 ≤ Fintype.card V) (u v : V) (k i : Nat)
    (hk : k ≤ run.2.events.length) (hi : i ≤ run.2.events.length)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hu : run.2.point.HonestAt u (run.2.cutTime k))
    (hw : run.2.point.HonestAt v (run.2.cutTime i))
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    {Da Db : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hDa : Da ∈ (stateAt S (fun n => (P n).toFGPolicy) run.2 hn u k).fg.tree)
    (hDb : Db ∈ (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.tree)
    (hDaF : ((stateAt S (fun n => (P n).toFGPolicy) run.2 hn u k).fg.σ Da.root).F =
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn u k).fg.F.root)
    (hDbF : ((stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.σ Db.root).F =
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.F.root)
    (hle : ((stateAt S (fun n => (P n).toFGPolicy) run.2 hn u k).fg.σ Da.root).hF ≤
      ((stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.σ Db.root).hF) :
    Consensus.Compatible
      ((stateAt S (fun n => (P n).toFGPolicy) run.2 hn u k).fg.chains
        (stateAt S (fun n => (P n).toFGPolicy) run.2 hn u k).fg.F.root)
      ((stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.chains
        (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.F.root) := by
  let a := (stateAt S (fun n => (P n).toFGPolicy) run.2 hn u k).fg
  let b := (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg
  have ha := Simulation.engine_reachable S (fun n => (P n).toFGPolicy) run.2 hn u k
  have hb' := Simulation.engine_reachable S (fun n => (P n).toFGPolicy) run.2 hn v i
  have haF := (Store.cache_invariants ha).1
  have hbF := (Store.cache_invariants hb').1
  have bOrder := replay_ordered _ (Store.chains_replay hb' Db.root)
  have hlt : (a.σ Da.root).hF < (b.σ Db.root).h :=
    lt_of_le_of_lt (hle.trans bOrder.hF_le_hj) bOrder.hj_lt_h
  have hcover : b.toStore.Anc a.F Db :=
    selected_finalized_cover S P run hn u v k i hk hi hv hcol hu hw hb hDa haF hDb hDaF.symm hlt
  have hFb : b.toStore.Anc b.F Db := by
    obtain ⟨X, hX, he, hh⟩ := (Store.checkpoint_anc hb' hDb).2.2
    exact (Store.tree_coherent hb').2.1.1 hX hbF (he.trans hDbF) ▸ hh
  have haFb : a.F ∈ b.toStore.tree := by
    by_cases he : a.F = Db
    · exact he ▸ hDb
    · exact (Goldilocks.Anc.mem hcover he).1
  have heq : a.chains a.F.root = b.chains a.F.root :=
    Simulation.chains_eq_of_shared ha hb' (fun X hX Y hY hr =>
      Simulation.held_root_injective S (fun n => (P n).toFGPolicy) run.2 hn hv hcol u v k i hk hi
        hu hw hX hY hr) haF haFb
  change Consensus.Compatible (a.chains a.F.root) (b.chains b.F.root)
  rw [heq]
  rcases Goldilocks.Anc.total (Store.tree_coherent hb').2.1 hcover hFb with h | h
  · exact Or.inl (chains_prefix_of_anc hb' h)
  · exact Or.inr (chains_prefix_of_anc hb' h)

/-- **Final reads are comparable** under the FG observation budget: the final read chains of
two honest readers at any two engine cuts are comparable. -/
theorem final_reads_comparable (u v : V) (k i : Nat)
    (hk : k ≤ run.2.events.length) (hi : i ≤ run.2.events.length)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hu : run.2.point.HonestAt u (run.2.cutTime k))
    (hw : run.2.point.HonestAt v (run.2.cutTime i))
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run) :
    Consensus.Compatible
      (AsChainShape.readChain S (fun n => (P n).toFGPolicy) run .finalized u k)
      (AsChainShape.readChain S (fun n => (P n).toFGPolicy) run .finalized v i) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  simp only [AsChainShape.readChain, dite_eq_left hn]
  have ha := Simulation.engine_reachable S (fun n => (P n).toFGPolicy) run.2 hn u k
  have hb' := Simulation.engine_reachable S (fun n => (P n).toFGPolicy) run.2 hn v i
  obtain ⟨-, -, -, -, -, -, Da, hDa, hDaF⟩ := Store.cache_invariants ha
  obtain ⟨-, -, -, -, -, -, Db, hDb, hDbF⟩ := Store.cache_invariants hb'
  have hmap : ∀ {c d : List (AsChainShape.Blk (S.params (Model.pubOf run.1) hn))},
      Consensus.Compatible c d →
        Consensus.Compatible (c.map (·.root)) (d.map (·.root)) := fun h =>
    h.imp (fun h => h.map _) (fun h => h.map _)
  apply hmap
  by_cases hle : ((stateAt S (fun n => (P n).toFGPolicy) run.2 hn u k).fg.σ Da.root).hF ≤
      ((stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.σ Db.root).hF
  · exact final_chains_comparable_of_le S P run hn u v k i hk hi hv hcol hu hw hb hDa hDb hDaF
      hDbF hle
  · exact (final_chains_comparable_of_le S P run hn v u i k hi hk hv hcol hw hu hb hDb hDa hDbF
      hDaF (by omega)).symm

/-- **The final read is a prefix of every governing chain.** A reader's governing sources are
read from its fork-choice head, which extends its finalized checkpoint. -/
theorem readChain_final_prefix_adopted (v : V) (i : Nat) :
    ∀ s ∈ (AsChainShape.interface S P).governing run v i,
      (AsChainShape.readChain S (fun n => (P n).toFGPolicy) run .finalized v i).IsPrefix
        s.chain := by
  intro s hs
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  change s ∈ AsChainShape.governing S (fun n => (P n).toFGPolicy) run v i at hs
  simp only [AsChainShape.governing, dite_eq_left hn] at hs
  obtain ⟨p, -, rfl⟩ := hs
  simp only [AsChainShape.readChain, dite_eq_left hn]
  let st := (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg
  have hr := Simulation.engine_reachable S (fun n => (P n).toFGPolicy) run.2 hn v i
  have hΦ := Store.frame_ok hr
  let sp := S.params (Model.pubOf run.1) hn
  let A := (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).envelope.node.ac
  let t := (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).envelope.now
  have hF : st.toStore.toFrame.F ∈ st.toStore.toFrame.tree :=
    ⟨(Store.cache_invariants hr).1, .refl⟩
  have hanchor := AC.finalized_anc_getAnchor hΦ A t
  have hhead : st.toStore.toFrame.Anc st.toStore.toFrame.F (AC.acHead sp A st.toStore.toFrame t) :=
    AC.anc_acHead hΦ hF (Or.inr hanchor) (Or.inl hanchor)
  have hanc : st.toStore.Anc st.F (AC.acHead sp A st.toStore.toFrame t) := by
    by_cases he : st.toStore.toFrame.F = AC.acHead sp A st.toStore.toFrame t
    · rw [← he]; exact .refl
    · exact ((Goldilocks.Anc.mem hhead he).2).2
  change ((st.chains st.F.root).map (·.root)).IsPrefix
    (((st.chains (AC.acHead sp A st.toStore.toFrame t).root).map
      (Store.blockView AsChainShape.encodeAC)).map (·.root))
  rw [List.map_map]
  exact (chains_prefix_of_anc hr hanc).map _

end Consensus.Goldilocks.Dynasty

end
