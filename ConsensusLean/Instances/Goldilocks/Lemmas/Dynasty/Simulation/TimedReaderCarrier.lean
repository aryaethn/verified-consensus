module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierReceipt
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroProposer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRetention

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- The native finalized tip advances along ancestry at every cut. -/
theorem nativeTrace_finalized_anc (y : Fin (Fintype.card V)) {i j : Nat} (hij : i ≤ j) :
    Goldilocks.Anc ((nativeTrace S epochOf rho hn).state y j).fg.tree
      ((nativeTrace S epochOf rho hn).state y i).fg.F
      ((nativeTrace S epochOf rho hn).state y j).fg.F := by
  induction j, hij using Nat.le_induction with
  | base => exact .refl
  | succ j hij ih =>
    have ih' := ih.mono (nativeTrace_tree_mono S epochOf rho hn y (Nat.le_succ j))
    apply ih'.trans
    rw [Trace.state]
    split
    · rename_i h
      obtain ⟨hy, hl⟩ := h
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hl
      rw [nativeTrace_post_cut S epochOf rho hn hc, hy]
      exact cutPost_finalized_anc _ _ _ c (nativeTrace_store_reachable S epochOf rho hn y j)
    · exact .refl

/-- A delivered object's complete traversal is a prefix of its actual native
event, before any delivery duties or trailing publications. -/
theorem nativeTrace_delivery_visit {v : V} {i : Nat} {u : Time}
    {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o u)) :
    let st := stateAt S epochOf rho hn v i
    let cs := visitCuts st.envelope.voteIO (Model.digests rho.hash o) st o
    (nativeTrace S epochOf rho hn).state (rho.ownKey v)
        (nativeCutMap S epochOf rho hn i + cs.length) =
      (NodeAsChainShape.visit (wireCodec (S.params (pubOf E) hn) S.vote st.envelope.voteIO)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true))
        (Model.digests rho.hash o) st o).node := by
  dsimp only
  rw (config := { transparency := .default }) [nativeTrace_state_at S epochOf rho hn he (by
    simp only [Model.Event.node]
    rw [timedCutsAt_deliver S epochOf rho hn v i u o he, List.length_map, List.length_append]
    omega)]
  simp only [Model.Event.node]
  rw [timedMicroState_eq, timedNativeState_eq,
    timedCutsAt_deliver S epochOf rho hn v i u o he, ← List.map_take,
    List.take_append, List.take_length, Nat.sub_self, List.take_zero, List.append_nil,
    List.foldl_map]
  have hself := self_eq_ownKey S epochOf rho hn v i
  rw [← hself]
  exact foldl_visitCuts _ _ _ _

/-- Actual parent-first delivery gives held membership at a later native
reader. The ancestry premise is at the reader, not a fabricated stock replay.
The source stores and decoder remain explicit; refusal alone is not delivery. -/
theorem delivered_parent_first_reader_held
    {y : Fin (Fintype.card V)} {i j : Nat} {u : Time}
    {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver (rho.key y) o u))
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (B : Blk (S.params (pubOf E) hn)) (x : Fin (Fintype.card V)) (t : Time)
    (p : Option (Wire (Fintype.card V) S.vote))
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B))
    (ht : t ≤ (stateAt S epochOf rho hn (rho.key y) i).envelope.now)
    (hbefore : nativeCutMap S epochOf rho hn i +
      (visitCuts (stateAt S epochOf rho hn (rho.key y) i).envelope.voteIO
        (Model.digests rho.hash o) (stateAt S epochOf rho hn (rho.key y) i) o).length ≤ j)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hsource : ∀ q tq pq C, Model.Obj.Contains o q →
      decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) q =
        some (x, tq, pq, C) →
      ∃ src : Store (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))
          (canonicalRegistry (Fintype.card V) epochOf),
        Store.Reachable AsChainShape.encodeAC
          (goldilocksNode (S.params (pubOf E) hn)).genesisPayload src ∧
        src.tree ⊆ U ∧ C ∈ src.tree)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    B ∈ ((nativeTrace S epochOf rho hn).state y j).fg.tree := by
  let st := stateAt S epochOf rho hn (rho.key y) i
  let post := NodeAsChainShape.visit
    (wireCodec (S.params (pubOf E) hn) S.vote st.envelope.voteIO)
    (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true))
    (Model.digests rho.hash o) st o
  let k := nativeCutMap S epochOf rho hn i +
    (visitCuts st.envelope.voteIO (Model.digests rho.hash o) st o).length
  have heq : (nativeTrace S epochOf rho hn).state y k = post.node := by
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using
      nativeTrace_delivery_visit S epochOf rho hn he
  have hm := nativeTrace_tree_mono S epochOf rho hn y hbefore
  have hsub : post.fg.tree ⊆ U := by
    change post.node.fg.tree ⊆ U
    rw [← heq]
    exact hm.trans hreader
  have hanc : Goldilocks.Anc U post.fg.F B := by
    have h := (nativeTrace_finalized_anc S epochOf rho hn y hbefore).mono hreader
    rw [heq] at h
    exact h.trans hFB
  have hb := forward_visit_held st.envelope.voteIO (Model.digests rho.hash o)
    hU B B o st x t p hd (engine_reachable S epochOf rho hn (rho.key y) i)
    hsub hanc ht .refl hsource
  apply hm
  rwa [heq]

/-- Acceptance provenance in the exact implication form needed by reader
cache adoption. Both fresh and already-held carriers use actual native cuts. -/
theorem delivered_parent_first_reader_accepts
    {y : Fin (Fintype.card V)} {i j : Nat} {u : Time}
    {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver (rho.key y) o u))
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (B : Blk (S.params (pubOf E) hn)) (x : Fin (Fintype.card V)) (t : Time)
    (p : Option (Wire (Fintype.card V) S.vote))
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B))
    (ht : t ≤ (stateAt S epochOf rho hn (rho.key y) i).envelope.now)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot)
    (hbefore : nativeCutMap S epochOf rho hn i +
      (visitCuts (stateAt S epochOf rho hn (rho.key y) i).envelope.voteIO
        (Model.digests rho.hash o) (stateAt S epochOf rho hn (rho.key y) i) o).length ≤ j)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hsource : ∀ q tq pq C, Model.Obj.Contains o q →
      decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) q =
        some (x, tq, pq, C) →
      ∃ src : Store (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))
          (canonicalRegistry (Fintype.card V) epochOf),
        Store.Reachable AsChainShape.encodeAC
          (goldilocksNode (S.params (pubOf E) hn)).genesisPayload src ∧
        src.tree ⊆ U ∧ C ∈ src.tree) :
    Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B →
      ∃ k < j, (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true)) := by
  intro hFB
  exact nativeTrace_held_origin S epochOf rho hn y j
    (delivered_parent_first_reader_held S epochOf rho hn he hU B x t p hd ht
      hbefore hreader hsource hFB) hg

end Consensus.Goldilocks.Dynasty.Simulation

end
