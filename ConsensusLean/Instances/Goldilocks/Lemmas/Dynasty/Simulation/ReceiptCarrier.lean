module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReaderCarrierFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierInventory
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierPending
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationDecode

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Receipt acceptance supplies a released receiver carrier and its native
post-delivery source universe, without any proposer honesty assumption. -/
theorem receipt_acceptance_carrier (hv : rho.ExecutionValid) (v : V) (i : Nat)
    (o : Wire (Fintype.card V) S.vote) (t : Time)
    (he : rho.events[i]? = some (.deliver v o t))
    (B : Blk (S.params (pubOf E) hn))
    (hc : .fg (.block B true) ∈ visitCuts (stateAt S epochOf rho hn v i).envelope.voteIO
      (Model.digests rho.hash o) (stateAt S epochOf rho hn v i) o) :
    ∃ p : Option (Wire (Fintype.card V) S.vote),
      let c := forwardObj (S.params (pubOf E) hn) (rho.ownKey v)
        (stateAt S epochOf rho hn v i).envelope.now p B
      c ∈ rho.releasesAt i ∧
      CarrierBlocks (stateAt S epochOf rho hn v (i + 1)).fg.tree c ∧
      decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash c) c =
        some (rho.ownKey v, (stateAt S epochOf rho hn v i).envelope.now, p, B) := by
  let st := stateAt S epochOf rho hn v i
  let post := NodeAsChainShape.visit
    (wireCodec (S.params (pubOf E) hn) S.vote st.envelope.voteIO)
    (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true))
    (Model.digests rho.hash o) st o
  have hsub : post.fg.tree ⊆ (stateAt S epochOf rho hn v (i + 1)).fg.tree := by
    have h := nativeTrace_tree_mono S epochOf rho hn (rho.ownKey v)
      (delivery_visit_before_reader S epochOf rho hn he (Nat.lt_succ_self i) le_rfl)
    rw [nativeTrace_delivery_visit S epochOf rho hn he,
      nativeTrace_state_boundary S epochOf rho hn] at h
    simpa only [Model.Run.ownKey, rho.key.apply_symm_apply,
      AsChainShape.State.node] using h
  have hdecode : ∀ C ∈ (stateAt S epochOf rho hn v (i + 1)).fg.tree, C.parent ≠ none →
      decodeBlock (S.params (pubOf E) hn) (binding := S.vote)
        (digestsOf (binding := S.vote) rho.hash (blockObj _ C)) (blockObj _ C) = some C := by
    intro C hC hp
    exact held_block_decodes S epochOf rho hn hv v (i + 1) hC
      (fun hg => hp (held_genesis_eq S epochOf rho hn v (i + 1) hC hg ▸ rfl))
  have hd := wrappersDecoded_visit rho.hash st.envelope.voteIO (Model.digests rho.hash o)
    st o (stateAt S epochOf rho hn v (i + 1)).fg.tree
    (stateAt_wrappersDecoded S epochOf rho hn hv v i)
    (stateAt_wrappersHeld S epochOf rho hn v i) (stateAt_wrappersCover S epochOf rho hn v i)
    (engine_reachable S epochOf rho hn v i) hsub hdecode (now_nonneg S epochOf rho hn hv v i)
  obtain ⟨p, hp⟩ := visitCuts_acceptance_pending _ _ st o B
    (stateAt_wrappersCover S epochOf rho hn v i) hc
  have hkey : post.envelope.self = rho.ownKey v :=
    (congrArg Prod.fst (process_identity st o (Model.digests rho.hash o))).trans
      (self_eq_ownKey S epochOf rho hn v i)
  let c := forwardObj (S.params (pubOf E) hn) (rho.ownKey v) st.envelope.now p B
  have hm : c ∈ pendingWrappers post.envelope := by
    rw [pendingWrappers_eq, hkey]
    exact List.mem_map.mpr ⟨_, hp, rfl⟩
  have hheld := ((wrappersHeld_visit st.envelope.voteIO (Model.digests rho.hash o)
    st o (stateAt_wrappersHeld S epochOf rho hn v i)).pending c hm).mono hsub
  obtain ⟨u, q, C, hdc, _⟩ := hd.pending c hm
  rw [hkey] at hdc
  have heq := forwardObj_of_decodeForward _ _ _ _ _ _ hdc
  have hshape : u = st.envelope.now ∧ q = p ∧ blockObj (S.params (pubOf E) hn) C =
      blockObj (S.params (pubOf E) hn) (binding := S.vote) B := by
    change forwardObj _ _ _ p B = forwardObj _ _ u q C at heq
    cases p <;> cases q <;>
      simp only [forwardObj, Option.toList_none, Option.toList_some,
        List.nil_append, List.cons_append, Model.Obj.mk.injEq, List.cons.injEq,
        List.cons_ne_nil, and_true] at heq
    · exact ⟨by simpa only [Model.Msg.data.injEq, Body.forward.injEq] using heq.2.1.symm,
        rfl, heq.2.2.symm⟩
    · cases heq.2.2.2
    · cases heq.2.2.2
    · exact ⟨by simpa only [Model.Msg.data.injEq, Body.forward.injEq] using heq.2.1.symm,
        congrArg some heq.2.2.1.symm, heq.2.2.2.symm⟩
  obtain ⟨hu, hq, hw⟩ := hshape
  subst u
  subst q
  have hCB : C = B := by
    have hmem : (st.envelope.now, .fg (.block B true)) ∈ timedCutsAt S epochOf rho hn v i := by
      rw [timedCutsAt_deliver S epochOf rho hn v i t o he]
      exact List.mem_map.mpr ⟨_, List.mem_append_left _ hc, rfl⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
    have hb := accepted_mem_stateAt S epochOf rho hn v i k st.envelope.now B hk
    have hpB : B.parent ≠ none := by
      obtain ⟨next, ha, _, _⟩ := timedMicroState_accept_next S epochOf rho hn v i k _ B hk
      obtain ⟨root, _, hp, _, _, _, _, _⟩ := Store.onBlock_eq_some ha
      rw [hp]
      exact Option.some_ne_none _
    have hB := hdecode B hb hpB
    have hchild := (decodeForward_child hdc).1
    have hcontains : Model.Obj.Contains c (blockObj (S.params (pubOf E) hn) B) := by
      exact Model.Obj.Contains.step
        (List.mem_append_right _ (List.mem_singleton_self _)) (.refl _)
    have hB' := decodeBlock_transport hB (show
        rootOf (Model.digests rho.hash c) (headerOf (S.params (pubOf E) hn) B) =
          rootOf (Model.digests rho.hash (blockObj _ B)) (headerOf _ B) by
      exact (find?_map_pair rho.hash _ _ (List.mem_filterMap.mpr
        ⟨_, hcontains, rfl⟩)).trans
          (find?_map_pair rho.hash _ _ (List.mem_filterMap.mpr
            ⟨_, Model.Obj.Contains.refl _, rfl⟩)).symm)
    change decodeBlock _ (Model.digests rho.hash c) (blockObj _ C) = some C at hchild
    rw [hw, hB'] at hchild
    exact (Option.some.inj hchild).symm
  subst C
  exact ⟨p, receipt_pending_released S epochOf rho hn hv v i o t he c hm, hheld, hdc⟩

end Consensus.Goldilocks.Dynasty.Simulation
