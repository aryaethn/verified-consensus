module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierTiming
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierDecode
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierEngineDecode
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ScheduledCuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationDecode

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
  (hn : 1 ≤ Fintype.card V)

/-- The native post-proposal duty tree is contained in the actual post-tick
source tree, including any subsequent polls and gossip releases. -/
theorem proposalDuty_tree_post_tick (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s))) :
    (((rho.dutyStep v (proposalPrefix S P rho v i ((S.params (pubOf E) hn).ts s))
      (.propose s hs)).1.st.1 hn).fg.tree) ⊆
        (stateAt S P rho hn v (i + 1)).fg.tree := by
  let t := (S.params (pubOf E) hn).ts s
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  let ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty :=
    [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]
  let xs := dutiesCuts S P rho hn v clk ds
  let pre := proposalPrefix S P rho v i t
  let dc := dutyCuts S P rho hn v pre (.propose s hs)
  obtain ⟨ys, hsplit⟩ := scheduled_proposal_cuts_split S P rho hn hv hs he
  change engineTickCuts S P rho hn v t (rho.stateBefore i v) = xs ++ dc ++ ys at hsplit
  have hcuts : timedCutsAt S P rho hn v i = ((xs ++ dc) ++ ys).map (t, ·) := by
    rw [timedCutsAt_tick S P rho hn v i t he, hsplit]
  have hk : (clk.st.1 hn).envelope.self = rho.ownKey v := self_eq_ownKey S P rho hn v i
  have ht : (clk.st.1 hn).envelope.now = t := rfl
  have hf := foldl_dutiesCuts S P rho hn v clk ds
  have hpre : (rho.runDuties v clk ds).1 = pre := (proposalPrefix_eq S P rho v i t).symm
  rw [hpre, hk, ht] at hf
  have hkey : (pre.st.1 hn).envelope.self = rho.ownKey v := by
    rw [← hpre, duties_self]
    exact hk
  have hnow : (pre.st.1 hn).envelope.now = t := proposalPrefix_now S P rho hn v i t
  have hstate : timedMicroState S P rho hn v i (xs ++ dc).length =
      ((rho.dutyStep v pre (.propose s hs)).1.st.1 hn).node := by
    rw [timedMicroState_eq, hcuts, List.map_append,
      ← List.length_map (f := fun c => (t, c)) (as := xs ++ dc), List.take_left,
      List.foldl_map, List.foldl_append, timedNativeState_eq]
    have hstart : (stateAt S P rho hn v i).node = (clk.st.1 hn).node := rfl
    rw [hstart]
    change dc.foldl (Node.cutPost AsChainShape.encodeAC (rho.ownKey v) t)
      (xs.foldl (Node.cutPost AsChainShape.encodeAC (rho.ownKey v) t)
        (clk.st.1 hn).node) = _
    rw (config := { transparency := .default }) [hf]
    have hd := foldl_dutyCuts S P rho hn v pre (.propose s hs)
    rw [hkey, hnow] at hd
    exact hd
  have hlen : (xs ++ dc).length ≤ (timedCutsAt S P rho hn v i).length := by
    simp only [hcuts, List.length_map, List.length_append]
    omega
  have hm := timedMicroState_tree_mono S P rho hn v i hlen
  rw [hstate, timedMicroState_end] at hm
  exact hm

omit [DecidableEq V] in
/-- Proposal duties and their own-recording phase keep the source key and clock. -/
theorem proposalDuty_identity (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (s : Nat) (hs : 0 < s) :
    let post := (rho.dutyStep v nd (.propose s hs)).1.st.1 hn
    (post.envelope.self, post.envelope.now) =
      ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now) := by
  classical
  unfold Model.Run.dutyStep
  split
  · apply Model.releaseAll_invariant
      (P := protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
      (fun st => ((st.1 hn).envelope.self, (st.1 hn).envelope.now) =
        ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now))
      rho.hash (rho.ownKey v)
    · intro st o hd _ h
      exact (recordOwn_identity (st.1 hn) o hd).trans h
    · dsimp only [protoOf, compiled, compile, withMempool,
        Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
        Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      exact propose_identity _ _ _ _
  · rfl

/-- A decodable constructed carrier identifies its exact accepted child, not
merely another block with the same wire representation. -/
theorem own_carrier_decode_exact {sp : AC.ACParams} {binding : VoteBinding}
    (hash : Blocks.Header Info → Nat) (x : Fin sp.n) (t : Time)
    (p : Option (Wire sp.n binding)) (B : Blk sp)
    (hb : decodeBlock sp (binding := binding)
      (digestsOf (binding := binding) hash (blockObj sp B))
      (blockObj sp B) = some B)
    {u : Time} {q : Option (Wire sp.n binding)} {C : Blk sp}
    (hd : decodeForward sp (digestsOf hash (forwardObj sp x t p B))
      (forwardObj sp x t p B) = some (x, u, q, C)) :
    decodeForward sp (digestsOf hash (forwardObj sp x t p B))
      (forwardObj sp x t p B) = some (x, t, p, B) := by
  have hc : Model.Obj.Contains (forwardObj sp x t p B) (blockObj sp B) :=
    Model.Obj.Contains.step
      (List.mem_append_right _ (List.mem_singleton_self _)) (.refl _)
  have hb' := decodeBlock_transport hb (show
      rootOf (digestsOf hash (forwardObj sp x t p B)) (headerOf sp B) =
        rootOf (digestsOf hash (blockObj sp B)) (headerOf sp B) by
    exact (find?_map_pair hash _ _ (List.mem_filterMap.mpr ⟨_, hc, rfl⟩)).trans
      (find?_map_pair hash _ _ (List.mem_filterMap.mpr
        ⟨_, Model.Obj.Contains.refl _, rfl⟩)).symm)
  have heq := decoded_forward_fields _ x t p B hb' hd
  cases heq
  exact hd

/-- Pending own-proposal carriers use the actual post-tick source universe and
decode to the exact accepted block before network service is invoked. -/
theorem scheduled_pending_carrier_source (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (B : Blk (S.params (pubOf E) hn)) (hpB : B.parent ≠ none)
    (hb : B ∈ (stateAt S P rho hn v (i + 1)).fg.tree)
    (p : Option (Wire (Fintype.card V) S.vote))
    (hm : forwardObj (S.params (pubOf E) hn) (rho.ownKey v)
      ((S.params (pubOf E) hn).ts s) p B ∈ pendingWrappers
        ((rho.dutyStep v (proposalPrefix S P rho v i ((S.params (pubOf E) hn).ts s))
          (.propose s hs)).1.st.1 hn).envelope) :
    let c := forwardObj (S.params (pubOf E) hn) (rho.ownKey v)
      ((S.params (pubOf E) hn).ts s) p B
    rho.releases v c ((S.params (pubOf E) hn).ts s) ∧
      CarrierBlocks (stateAt S P rho hn v (i + 1)).fg.tree c ∧
      decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash c) c =
        some (rho.ownKey v, (S.params (pubOf E) hn).ts s, p, B) := by
  let pre := proposalPrefix S P rho v i ((S.params (pubOf E) hn).ts s)
  let post := (rho.dutyStep v pre (.propose s hs)).1.st.1 hn
  let c := forwardObj (S.params (pubOf E) hn) (rho.ownKey v)
    ((S.params (pubOf E) hn).ts s) p B
  have hi := duties_inventory S P rho hn v pre [.propose s hs]
    (proposalPrefix_inventory S P rho hn hv he)
  rw (config := { transparency := .default }) [rho.runDuties_cons, rho.runDuties_nil] at hi
  have hinv := (inventory_iff S P rho hn _).mp hi
  have hsub := proposalDuty_tree_post_tick S P rho hn hv hs he
  have hdecode : ∀ C ∈ post.fg.tree, C.parent ≠ none →
      decodeBlock (S.params (pubOf E) hn) (binding := S.vote)
        (digestsOf (binding := S.vote) rho.hash (blockObj _ C)) (blockObj _ C) = some C := by
    intro C hC hp
    exact held_block_decodes S P rho hn hv v (i + 1) (hsub hC)
      (fun hg => hp (held_genesis_eq S P rho hn v (i + 1) (hsub hC) hg ▸ rfl))
  have hd := (decodesFromHeld_iff rho.hash post).mp hinv.1 hdecode
  obtain ⟨u, q, C, hdc, _⟩ := hd.pending c hm
  have hk : post.envelope.self = rho.ownKey v := by
    have h := congrArg Prod.fst (proposalDuty_identity S P rho hn v pre s hs)
    dsimp only at h
    rw [h]
    dsimp only [pre]
    rw [proposalPrefix_eq, duties_self]
    exact self_eq_ownKey S P rho hn v i
  rw [hk] at hdc
  have hB := held_block_decodes S P rho hn hv v (i + 1) hb
    (fun hg => hpB (held_genesis_eq S P rho hn v (i + 1) hb hg ▸ rfl))
  refine ⟨scheduled_proposal_carrier_released S P rho hn hv hs he hm,
    (hinv.2.2.1.pending c hm).mono hsub, ?_⟩
  change decodeForward _ (digestsOf rho.hash c) c = _
  exact own_carrier_decode_exact rho.hash (rho.ownKey v) _ p B hB hdc

/-- Actual singleton proposal recording supplies the source holdings and exact
decoder attachment as well as same-tick carrier publication. -/
theorem scheduled_recording_carrier_source (hv : rho.ExecutionValid)
    {v : V} {i s : Nat} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (o : Wire (Fintype.card V) S.vote) (B : Blk (S.params (pubOf E) hn))
    (hcand : rho.signedCandidate v (.propose s hs)
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).act
        (proposalPrefix S P rho v i ((S.params (pubOf E) hn).ts s)).st
        (.propose s hs)).2 = [o])
    (hr : Model.releasable
      (proposalPrefix S P rho v i ((S.params (pubOf E) hn).ts s)).seen o = true)
    (hd : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).dependencies.ready
      (Model.closure (proposalPrefix S P rho v i ((S.params (pubOf E) hn).ts s)).seen)
        o = true)
    (hc : let acted := ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).act
        (proposalPrefix S P rho v i ((S.params (pubOf E) hn).ts s)).st
        (.propose s hs)).1.1 hn
      .fg (.block B true) ∈ recordOwnCuts acted o (Model.digests rho.hash o)) :
    ∃ p : Option (Wire (Fintype.card V) S.vote),
      let c := forwardObj (S.params (pubOf E) hn) (rho.ownKey v)
        ((S.params (pubOf E) hn).ts s) p B
      rho.releases v c ((S.params (pubOf E) hn).ts s) ∧
        CarrierBlocks (stateAt S P rho hn v (i + 1)).fg.tree c ∧
        decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash c) c =
          some (rho.ownKey v, (S.params (pubOf E) hn).ts s, p, B) := by
  have hcut : .fg (.block B true) ∈ dutyCuts S P rho hn v
      (proposalPrefix S P rho v i ((S.params (pubOf E) hn).ts s)) (.propose s hs) := by
    rw (config := { transparency := .default }) [dutyCuts_eq,
      ite_eq_left (show rho.ownKey v ∈ rho.sel
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).role (.propose s hs))
          from hsel)]
    dsimp only
    apply List.mem_append_right
    rw (config := { transparency := .default }) [hcand, releaseCuts_cons]
    simp only [hr, hd, Bool.and_self, ↓reduceIte]
    exact List.mem_append_left _ hc
  have hmem : ((S.params (pubOf E) hn).ts s, .fg (.block B true)) ∈
      timedCutsAt S P rho hn v i := by
    rw [timedCutsAt_tick S P rho hn v i _ he]
    obtain ⟨ys, hsplit⟩ := scheduled_proposal_cuts_split S P rho hn hv hs he
    rw [hsplit]
    apply List.mem_map.mpr
    exact ⟨_, List.mem_append_left _ (List.mem_append_right _ hcut), rfl⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  have hb := accepted_mem_stateAt S P rho hn v i k _ B hk
  have hpB : B.parent ≠ none := by
    obtain ⟨next, ha, _, _⟩ := timedMicroState_accept_next S P rho hn v i k _ B hk
    obtain ⟨root, _, hp, _, _, _, _, _⟩ := Store.onBlock_eq_some ha
    rw [hp]
    exact Option.some_ne_none _
  obtain ⟨p, hp⟩ := proposal_duty_acceptance_pending S P rho hn v _ s hs hsel o B
    hcand (proposalPrefix_wrappersCover S P rho hn v i _) hr hd hc
  have hkey : ((proposalPrefix S P rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).envelope.self =
      rho.ownKey v := by
    rw [proposalPrefix_eq, duties_self]
    exact self_eq_ownKey S P rho hn v i
  rw [hkey, proposalPrefix_now S P rho hn] at hp
  exact ⟨p, scheduled_pending_carrier_source S P rho hn hv hs he B hpB hb p hp⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
