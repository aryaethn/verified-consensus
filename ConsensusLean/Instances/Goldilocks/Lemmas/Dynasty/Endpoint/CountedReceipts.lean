module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.HeldReceipts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Replay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Tree
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Engine

public section
namespace Consensus.Goldilocks.Dynasty.AsChainShape

open Goldilocks.AsChainShape

/-- A replayed, parent-linked held history is the store's exact ancestry at its tip.
The empty history is the implicit genesis entry. -/
theorem held_replay_ancestry {sp : AC.ACParams} {R : Registry sp.n}
    {st : Store sp.toParams (AC.Payload sp.n) R}
    (hs : Store.Reachable encodeAC (goldilocksNode sp).genesisPayload st)
    {c : List (FGBlock sp.n)} {s : ChainState sp.n R.App}
    (hr : replay { sp.toParams.fg with registry := R } c = some s)
    (hl : ParentLinked sp.genesisRoot c)
    (hm : ∀ b ∈ c, ∃ B ∈ st.toStore.tree, Store.blockView encodeAC B = b) :
    c = (st.chains s.L).map (Store.blockView encodeAC) := by
  let gp : FGParams := { sp.toParams.fg with registry := R }
  apply replay_induction gp (P := fun c s => ParentLinked sp.genesisRoot c →
    (∀ b ∈ c, ∃ B ∈ st.toStore.tree, Store.blockView encodeAC B = b) →
    c = (st.chains s.L).map (Store.blockView encodeAC)) ?_ ?_ hr hl hm
  · intro _ _
    exact (congrArg (List.map (Store.blockView encodeAC)) (Store.genesis_tables hs).1).symm
  · intro pre u b t hp ih ht hlinked hmem
    obtain ⟨B, hB, hview⟩ := hmem b (by simp)
    have hpar := replay_parent gp hp hlinked
    have hpre := ih hpar.1 (fun x hx => hmem x (List.mem_append_left _ hx))
    have latest := (stateTransition_latest gp ht).1
    have slot := (Store.stateTransition_slot ht).2.2
    have hnon : B ≠ sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload := by
      intro he
      have hbslot : b.slot = 0 := by rw [← hview, he]; rfl
      omega
    rcases Store.block_origin hs hB with ⟨he, _⟩ | ⟨pr, hparent, _, hchain, _⟩
    · exact (hnon he).elim
    · have hpr : pr = u.L := by
        have e : b.parent = pr := by rw [← hview]; simp [Store.blockView, Block.fgView, hparent]
        exact e.symm.trans hpar.2
      have hroot : b.root = B.root := by rw [← hview]; rfl
      rw [latest, hroot, hchain, List.map_append, List.map_singleton, hpr, ← hpre, hview]
      rfl

/-- Every counted prefix of a held, linked history is itself an archived ancestry. -/
theorem countedAt_ancestry {sp : AC.ACParams} {R : Registry sp.n}
    {st : Store sp.toParams (AC.Payload sp.n) R}
    (hs : Store.Reachable encodeAC (goldilocksNode sp).genesisPayload st)
    {chain candidate : List (FGBlock sp.n)} {j : Nat} {cfg : Cfg sp.n R.App}
    {votes : Finset (Fin sp.n)}
    (hc : CountedAt { sp.toParams.fg with registry := R } chain j cfg votes candidate)
    (hl : ParentLinked sp.genesisRoot chain)
    (hm : ∀ b ∈ chain, ∃ B ∈ st.toStore.tree, Store.blockView encodeAC B = b) :
    ∃ B ∈ st.toStore.tree,
      candidate = (st.chains B.root).map (Store.blockView encodeAC) := by
  obtain ⟨(pre : List (FGBlock sp.n)), (b : FGBlock sp.n), (suf : List (FGBlock sp.n)),
    (s : ChainState sp.n R.App), (t : ChainState sp.n R.App), he, hcan, hp, ht, _⟩ := hc
  dsimp only [Params.fg] at hp ht
  obtain ⟨B, hB, hview⟩ := hm b (by
    rw [he]; exact List.mem_append_right _ (List.mem_cons_self))
  have hprefix : (pre ++ [b]).IsPrefix chain :=
    ⟨suf, by rw [he, List.append_assoc]; rfl⟩
  have hpReplay : replay { sp.toParams.fg with registry := R } (pre ++ [b]) = some t := by
    dsimp only [Params.fg]
    rw [replay_append, hp, Option.bind_some, ht]
  have hlinked : ParentLinked sp.genesisRoot (pre ++ [b]) := by
    apply ((parentLinked_append sp.genesisRoot (pre ++ [b]) suf).mp _).1
    rw [List.append_assoc]
    exact he ▸ hl
  have hsame := held_replay_ancestry hs hpReplay hlinked
    (fun x hx => hm x (hprefix.subset hx))
  have hlast : t.L = B.root := (stateTransition_latest _ ht).1.trans
    (by rw [← hview]; rfl)
  exact ⟨B, hB, hcan.trans (hsame.trans (by rw [hlast]))⟩

/-- A counted certificate on an archived candidate has its actual consumed receipt,
with the exact snapshots and signer set, rather than a reconstructed observation. -/
theorem countedAt_receipt {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (st : State sp R binding) (hr : HeldReceipts st)
    (hs : Store.Reachable encodeAC (goldilocksNode sp).genesisPayload st.fg)
    {chain candidate : List (FGBlock sp.n)} {j : Nat} {cfg : Cfg sp.n R.App}
    {votes : Finset (Fin sp.n)}
    (hc : CountedAt { sp.toParams.fg with registry := R } chain j cfg votes candidate)
    {B : Blk sp} (hb : B ∈ st.fg.toStore.tree)
    (he : candidate = (st.fg.chains B.root).map (Store.blockView encodeAC)) :
    ∃ r ∈ st.consumed, r.candidate = candidate ∧ r.test.height = j ∧
      r.test.previous = cfg.previous ∧ r.test.current = cfg.current ∧
      r.test.signers = votes ∧ r.test.passed = true := by
  obtain ⟨(pre : List (FGBlock sp.n)), (b : FGBlock sp.n), suf,
      (s : ChainState sp.n R.App), t, (test : QuorumTest sp.n),
      _, hcan, hp, _, hcfg, ht, hj, hprev, hcur, hv, hpass⟩ :=
    countedAt_test hc
  rcases Store.block_origin hs hb with ⟨hg, hnil⟩ | ⟨pr, hpar, _, hchain, htests⟩
  · have hgen : B.root = sp.genesisRoot := congrArg (·.root) hg
    have empty := (Store.genesis_tables hs).1
    have hempty : candidate = [] := by simpa only [hgen, empty, List.map_nil] using he
    have impossible : pre ++ [b] = [] := hcan.symm.trans hempty
    exact False.elim (List.append_ne_nil_of_right_ne_nil pre (List.cons_ne_nil b []) impossible)
  · have eq : pre ++ [b] = (st.fg.chains pr).map (Store.blockView encodeAC) ++
        [Store.blockView encodeAC B] := by
      exact hcan.symm.trans (he.trans (by rw [hchain, List.map_append, List.map_singleton]))
    obtain ⟨hpre, hlast⟩ := List.append_inj' eq (by rfl)
    have hblock : b = Store.blockView encodeAC B := List.singleton_inj.mp hlast
    have hstate : s = st.fg.chainState pr := by
      have replay := Store.chains_replay hs pr
      rw [hpre] at hp
      exact Option.some.inj (hp.symm.trans replay)
    have htest : test ∈ st.fg.tests B.root := by
      rw [htests]
      cases hstate
      cases hblock
      exact ht
    obtain ⟨r, hm, hrc, hrt⟩ := (heldReceipts_iff st).mp hr B.root test htest
    exact ⟨r, hm, hrc.trans he.symm, hrt ▸ hj, hrt ▸ hprev,
      hrt ▸ hcur, hrt ▸ hv, hrt ▸ hpass⟩

end Consensus.Goldilocks.Dynasty.AsChainShape

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Model (pubOf)

/-- An archived counting candidate yields its passing receipt at an actual earlier
reader transition, with no validity, honesty or collision premise needed for extraction. -/
theorem countedAt_consumed {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat)
    {chain candidate : List (FGBlock (Fintype.card V))} {j : Nat}
    {cfg : Cfg (Fintype.card V) (canonicalRegistry (Fintype.card V) epochOf).App}
    {votes : Finset (Fin (Fintype.card V))}
    (hc : CountedAt { (S.params (pubOf E) hn).toParams.fg with
      registry := canonicalRegistry (Fintype.card V) epochOf } chain j cfg votes candidate)
    (hl : ParentLinked (S.params (pubOf E) hn).genesisRoot chain)
    (hm : ∀ b ∈ chain, ∃ B ∈ (stateAt S epochOf rho hn v i).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = b) :
    ∃ k, k < i ∧ ∃ r ∈ (stateAt S epochOf rho hn v (k + 1)).consumed.drop
      (stateAt S epochOf rho hn v k).consumed.length,
      r.candidate = candidate ∧ r.test.height = j ∧
      r.test.previous = cfg.previous ∧ r.test.current = cfg.current ∧
      r.test.signers = votes ∧ r.test.passed = true := by
  obtain ⟨B, hb, he⟩ := AsChainShape.countedAt_ancestry
    (engine_reachable S epochOf rho hn v i) hc hl hm
  obtain ⟨r, hr, hrc, hj, hp, hq, hv, hpass⟩ :=
    AsChainShape.countedAt_receipt (stateAt S epochOf rho hn v i)
      (engine_heldReceipts S epochOf rho hn v i) (engine_reachable S epochOf rho hn v i) hc hb he
  obtain ⟨k, hk, hkr⟩ := consumed_at_transition S epochOf rho hn v i r hr
  exact ⟨k, hk, r, hkr, hrc, hj, hp, hq, hv, hpass⟩

/-- Consumed receipt segments are exactly observations of the fixed engine reader. -/
theorem receipt_engine_event {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (Shape.WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (v : V) (k : Nat)
    (r : AsChainShape.Receipt (S.params (pubOf run.1) hn)
      (canonicalRegistry (Fintype.card V) epochOf))
    (hr : r ∈ (stateAt S epochOf run.2 hn v (k + 1)).consumed.drop
      (stateAt S epochOf run.2 hn v k).consumed.length) :
    AsChainShape.reindexEvent run.2.key (AsChainShape.testEvent _ epochOf r) ∈
      (AsChainShape.engineReadouts S epochOf V).consumed run v (k + 1) := by
  obtain ⟨e, he, hv⟩ := consumed_transition_event S epochOf run.2 hn v k r hr
  simp only [Valset.EngineReadouts.consumed]
  split
  · rename_i h0
    exact absurd (h0.symm.trans he) nofun
  · rename_i e' h0
    obtain rfl : e' = e := Option.some.inj (h0.symm.trans he)
    split
    · dsimp only [AsChainShape.engineReadouts]
      rw [dite_eq_left hn]
      exact ⟨r, hr, rfl⟩
    · contradiction

end Consensus.Goldilocks.Dynasty.Simulation
end
