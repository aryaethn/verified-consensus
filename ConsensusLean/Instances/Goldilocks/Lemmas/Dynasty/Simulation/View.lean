module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Publication
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.Lemmas.Model.View

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private abbrev Inventory
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) :=
  Published (sp := S.params (pubOf E) hn) (binding := S.vote)
    (fun o => o ∈ Model.closure nd.seen) (nd.st.1 hn).fg

omit [DecidableEq V] in
private theorem release_inventory (k : Fin (Fintype.card V))
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) cs
    (h : Inventory S epochOf hn nd) (hc : ∀ o ∈ cs, CanonicalOwn (sp := S.params (pubOf E) hn) o) :
    Inventory S epochOf hn (Model.releaseAll _ rho.hash k nd cs).1 := by
  apply Model.releaseAll_pres_node rho.hash k (Inventory S epochOf hn) nd cs _ h
  intro n c hc' hn'
  apply published_recordOwn _ c _ (published_mono hn' ?_) ?_ (hc c hc')
  · intro o ho
    exact List.mem_flatMap.mpr (by
      obtain ⟨w, hw, ho⟩ := List.mem_flatMap.mp ho
      exact ⟨w, List.mem_append_left _ hw, ho⟩)
  · exact List.mem_flatMap.mpr
      ⟨c, List.mem_append_right _ List.mem_cons_self, Model.Obj.Contains.refl _⟩

omit [DecidableEq V] in
theorem candidate_canonical (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) o
    (ho : o ∈ rho.signedCandidate v d
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
          d).2) :
    CanonicalOwn (sp := S.params (pubOf E) hn) o := by
  obtain ⟨m, cs, hm, _, _, rfl⟩ := rho.mem_signedCandidate.mp ho
  rw (config := { transparency := .default }) [canonicalOwn_iff]
  cases d with
  | act s k => exact False.elim (List.not_mem_nil hm)
  | pollPropose t =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps] at hm
    simp only [dite_eq_left hn, Option.map_none, Option.toList_none] at hm
    exact False.elim (List.not_mem_nil hm)
  | poll t =>
    obtain ⟨⟨b, children⟩, _, he⟩ := List.mem_map.mp hm
    injection he with hm hcs
    subst m cs
    intro k s hd cs he
    have bad : Model.Msg.data b = Model.Msg.item hd := congrArg Model.Obj.msg he
    cases bad
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps] at hm
    rw [dite_eq_left hn] at hm
    obtain ⟨q, hq, he⟩ := Option.mem_map.mp (Option.mem_toList.mp hm)
    cases he
    intro k s' hd cs' he atts p d hdec
    injection he with hauth hmsg hcs
    injection hauth with hk _
    injection hmsg with hhd
    subst hk hhd hcs
    have hr : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).candidateRole
        (.propose s hs)
        (.item ⟨q.1, s, Blocks.encodeTxs nd.st.2, q.2.1⟩) = .proposer s := by
      change (S.vote.candidateRole (Fintype.card V) (.propose s hs) (.item _)).getD
        (.proposer s) = _
      rw [Goldilocks.Simulation.candidateRole_item]
      rfl
    rw (config := { transparency := .default }) [hr]
    exact proposal_canonical (nd.st.1 hn) _ _ s q.1 q.2.1 q.2.2 hq _ _ d atts p hdec

omit [DecidableEq V] in
private theorem act_inventory
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : Inventory S epochOf hn nd) :
    Inventory S epochOf hn
      ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
          d).1,
          nd.seen⟩ := by
  cases d with
  | act s k => exact h
  | propose s hs =>
    dsimp only [Inventory, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    simp only [AsChainShape.nodeOps, propose_fg]
    exact h
  | pollPropose t =>
    dsimp only [Inventory, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    simp only [AsChainShape.nodeOps, nodeTick_fg]
    exact h
  | poll t =>
    dsimp only [Inventory, protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact published_pollBatch _ _ (t : Time) h

omit [DecidableEq V] in
private theorem duty_inventory (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) d
    (h : Inventory S epochOf hn nd) : Inventory S epochOf hn (rho.dutyStep v nd d).1 := by
  unfold Model.Run.dutyStep
  split
  · exact release_inventory S epochOf rho hn _ _ _ (act_inventory S epochOf hn nd d h)
      (candidate_canonical S epochOf rho hn v nd d)
  · exact h

omit [DecidableEq V] in
private theorem duties_inventory (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) ds
    (h : Inventory S epochOf hn nd) : Inventory S epochOf hn (rho.runDuties v nd ds).1 := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    rw [rho.runDuties_cons]
    exact ih _ (duty_inventory S epochOf rho hn v nd d h)

omit [DecidableEq V] in
private theorem gossip_inventory (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (h : Inventory S epochOf hn nd) : Inventory S epochOf hn
      (Model.releaseAll _ rho.hash (rho.ownKey v) nd (Model.gossipCandidates _ nd.st t)).1 := by
  apply release_inventory S epochOf rho hn _ nd _ h
  intro o ho
  obtain ⟨mc, _, rfl⟩ := Model.mem_gossipCandidates.mp ho
  rw (config := { transparency := .default }) [canonicalOwn_iff]
  intro k s hd cs he
  cases he

/-- Every held non-genesis block is in the actual engine reader's view. This is native
store provenance and does not assume a stock FG replay, validity or honesty. -/
theorem held_in_view_at (v : V) (i : Nat) {B : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ (stateAt S epochOf rho hn v i).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    blockObj (S.params (pubOf E) hn) B ∈ rho.ViewIdx v i := by
  have inv : ∀ i, Inventory S epochOf hn (rho.stateBefore i v) := by
    intro i
    induction i with
    | zero =>
      rw [Inventory, published_iff]
      intro b hb hgen
      change (if b.root = (S.params (pubOf E) hn).genesisRoot then _ else none) = some b at hb
      rw [ite_eq_right hgen] at hb
      cases hb
    | succ i ih =>
      cases he : rho.events[i]? with
      | none =>
        simpa only [Model.Run.stateBefore, List.take_add_one, he,
          Option.toList_none, List.append_nil] using ih
      | some ev =>
        rw [rho.stateBefore_succ he]
        cases ev with
        | tick u t =>
          by_cases huv : u = v
          · subst u
            simp only [Model.Run.step, Function.update_self, Model.Run.tick]
            split
            · exact gossip_inventory S epochOf rho hn v _ t (duties_inventory S epochOf rho hn v _
                _ ih)
            · exact ih
          · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
        | deliver u o t =>
          by_cases huv : u = v
          · subst u
            simp only [Model.Run.step, Function.update_self, Model.Run.deliver]
            apply gossip_inventory S epochOf rho hn v _ t
            apply duties_inventory S epochOf rho hn v
            apply published_process _ o _ (published_mono ih ?_) ?_
            · intro c hc
              obtain ⟨w, hw, hc⟩ := List.mem_flatMap.mp hc
              exact List.mem_flatMap.mpr ⟨w, List.mem_append_left _ hw, hc⟩
            · intro w hw
              exact List.mem_flatMap.mpr ⟨o, List.mem_append_right _ List.mem_cons_self, hw⟩
          · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
        | restart u t =>
          by_cases huv : u = v
          · subst u
            simp only [Model.Run.step, Function.update_self]
            change Published (sp := S.params (pubOf E) hn) (binding := S.vote)
              (fun o => o ∈ Model.closure (rho.stateBefore i v).seen)
              (NodeAsChainShape.restore
                (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E)))
                (rho.ownKey v) ((rho.stateBefore i v).st.1 hn) t).fg
            rw [restore_fg]
            exact ih
          · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
  exact (published_iff _ _).mp (inv i) B hB hg

end Consensus.Goldilocks.Dynasty.Simulation

end
