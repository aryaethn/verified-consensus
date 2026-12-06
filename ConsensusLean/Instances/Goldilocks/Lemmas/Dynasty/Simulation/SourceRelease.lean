module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroProposer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Outbox
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierInventory
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockInput
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EngineQueue
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.PublicationInventory
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule

public section

/-! # Ordered publication sources

Honest signatures observed at a native cut have real sending events no later
than that cut's clock. This is signature provenance, not local admission by
the observer and not a claim that the observer forwarded the object.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Source release is ordered before the observation cut, including its
clock. An arbitrary signed object can be a proposal, vote or signed row. -/
theorem signed_view_released_before (hv : rho.ExecutionValid)
    {v u : V} {i : Nat} {o : Wire (Fintype.card V) S.vote}
    (hi : i ≤ rho.events.length) (ho : o ∈ rho.ViewIdx v i)
    (hu : u ∉ rho.faultyAt (rho.cutTime i)) (hs : rho.signerOf o = some u) :
    ∃ j < i, ∃ t ≤ rho.cutTime i,
      rho.SendsAt u j t ∧ o ∈ rho.releasesAt j := by
  obtain ⟨j, hj, t, he, hr⟩ :=
    rho.signed_seen_released hv hi (rho.viewIdx_closure ho) hu hs
  have htime : t ≤ rho.cutTime i := by
    cases i with
    | zero => omega
    | succ r =>
      have hlen : r < rho.events.length := by omega
      let e := rho.events[r]
      have he' : rho.events[r]? = some e := List.getElem?_eq_getElem hlen
      have hcut : rho.cutTime (r + 1) = e.time := by
        simp only [Model.Run.cutTime, he']
      rw [hcut]
      have before {f} (hf : rho.events[j]? = some f) (ht : f.time = t) :
          t ≤ e.time := by
        by_cases h : j = r
        · subst j
          rw [he'] at hf
          cases hf
          exact ht.symm.le
        · have hord := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt
            rho hv hf he' (show j < r by omega)
          rw [← ht]
          exact hord.elim le_of_lt (fun h => h.1.le)
      rcases he with he | ⟨q, he⟩ <;> exact before he rfl
  exact ⟨j, hj, t, htime, he, hr⟩

/-- At an engine boundary every admitted row is already published in the
reader's view: the ordinary publication queue has been drained. -/
theorem pooled_attestation_in_view (hv : rho.ExecutionValid) (v : V) (i : Nat)
    {a : FG.Att (Fintype.card V)} (ha : a ∈ (stateAt S P rho hn v i).fg.atts) :
    attObj (binding := S.vote) a ∈ rho.ViewIdx v i := by
  have hi := (attInventory_iff _ _).mp (engine_attInventory S P rho hn v i) a ha
  rw (config := { transparency := .default }) [attAvailable_iff] at hi
  rcases hi with hi | ⟨b, _, hb⟩
  · exact hi
  · rw [(engine_outbox_due S P rho hn hv v i).1] at hb
    cases hb

/-- An honestly signed pooled row has a real source release strictly before
the boundary that holds it, with the corresponding clock upper bound. -/
theorem pooled_attestation_released_before (hv : rho.ExecutionValid)
    (v : V) {i : Nat} (hi : i ≤ rho.events.length)
    {a : FG.Att (Fintype.card V)} (ha : a ∈ (stateAt S P rho hn v i).fg.atts)
    (hh : rho.key a.val ∉ rho.faultyAt (rho.cutTime i)) :
    ∃ j < i, ∃ t ≤ rho.cutTime i, rho.SendsAt (rho.key a.val) j t ∧
      attObj (binding := S.vote) a ∈ rho.releasesAt j := by
  apply signed_view_released_before S P rho hv hi
    (pooled_attestation_in_view S P rho hn hv v i ha) hh
  simp only [Model.Run.signerOf, attObj, Model.Obj.signer?, Model.Obj.auth,
    Option.map_some]

/-- Any native acceptance of an honestly signed block has a real proposer
publication at or before its acceptance clock. No collision premise is used. -/
theorem nativeTrace_block_released_before (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S P rho hn).CallAt y k (.fg (.block B true)))
    (hh : rho.key B.proposer ∉ rho.faultyAt ((nativeTrace S P rho hn).time k)) :
    ∃ j t, t ≤ (nativeTrace S P rho hn).time k ∧
      rho.SendsAt (rho.key B.proposer) j t ∧
      blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt j := by
  obtain ⟨v, i, hi, ht, ho⟩ := nativeTrace_block_in_view S P rho hn hv hc
  have hs : rho.signerOf (blockObj (S.params (pubOf E) hn) B) =
      some (rho.key B.proposer) := by
    simp only [Model.Run.signerOf, blockObj_eq, Model.Obj.signer?, Model.Obj.auth,
      Option.map_some]
  obtain ⟨j, _, t, htime, he, hr⟩ :=
    signed_view_released_before S P rho hv hi ho (ht.symm ▸ hh) hs
  exact ⟨j, t, ht ▸ htime, he, hr⟩

/-- A signed row emitted at an actual scheduled poll is released by that
tick, rather than merely appearing among its abstract candidates. -/
theorem tick_poll_attestation_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) (n : Nat)
    (pre post : List (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty)
    (hschedule : (protoOf (compiled (AsChainShape.goldilocks S P)) E).duties t =
      pre ++ .poll n :: post)
    (a : FG.Att (Fintype.card V)) (ha : a.val = rho.ownKey v)
    (hemit : let nd := (rho.runDuties v
        ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1
      (.att (encodeAtt a), []) ∈
        (AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) (n : Time)).2) :
    attObj (binding := S.vote) a ∈ rho.releasesAt i := by
  let clk : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E) :=
    ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  have hrel := poll_att_released S P rho hn v (rho.runDuties v clk pre).1 n
    (engine_poll_selected S P rho hv v) a ha hemit
  simp only [Model.Run.releasesAt, he]
  rw (config := { transparency := .default })
    [rho.tick_of_awake _ v t (hv.tick_awake v t (List.mem_of_getElem? he))]
  change _ ∈ (rho.runDuties v clk _).2 ++ _
  apply List.mem_append_left
  rw [hschedule, rho.runDuties_append]
  apply List.mem_append_right
  rw (config := { transparency := .default }) [rho.runDuties_cons]
  exact List.mem_append_left _ hrel

/-- Delivery's trailing poll also publishes its own emitted row. Receipt
processing may queue it, but the release witness is the delivery event itself. -/
theorem delivery_poll_attestation_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time} {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o t))
    (a : FG.Att (Fintype.card V)) (ha : a.val = rho.ownKey v)
    (hemit : let nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E) :=
        ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).process
          (rho.stateBefore i v).st o (Model.digests rho.hash o),
          List.append (α := Wire (Fintype.card V) S.vote) (rho.stateBefore i v).seen [o]⟩
      (.att (encodeAtt a), []) ∈
        (AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) (t.toNat : Time)).2) :
    attObj (binding := S.vote) a ∈ rho.releasesAt i := by
  let nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E) :=
    ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).process
      (rho.stateBefore i v).st o (Model.digests rho.hash o),
      List.append (α := Wire (Fintype.card V) S.vote) (rho.stateBefore i v).seen [o]⟩
  have hrel := poll_att_released S P rho hn v nd t.toNat
    (engine_poll_selected S P rho hv v) a ha hemit
  simp only [Model.Run.releasesAt, he]
  unfold Model.Run.deliver
  rw (config := { transparency := .default })
    [show (protoOf (compiled (AsChainShape.goldilocks S P)) E).deliverDuties t =
      [.poll t.toNat] from Goldilocks.Simulation.deliverDuties_eq S t
        (hv.in_horizon _ (List.mem_of_getElem? he)).1]
  apply List.mem_append_left
  rw (config := { transparency := .default })
    [rho.runDuties_cons, rho.runDuties_nil, List.append_nil]
  exact hrel

/-- Every actual acceptance publishes either its own canonical proposal or
a forwarding wrapper in that same engine event. The accepting node, not an
honest proposer assumption, supplies this publication witness. -/
theorem nativeTrace_acceptance_released (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S P rho hn).CallAt y k (.fg (.block B true))) :
    ∃ i t, rho.SendsAt (rho.key y) i t ∧
      (nativeTrace S P rho hn).time k = t ∧
      (blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt i ∨
        ∃ p : Option (Wire (Fintype.card V) S.vote),
          forwardObj (S.params (pubOf E) hn) y t p B ∈ rho.releasesAt i) := by
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S P rho hn hc.2
  have ht := nativeTrace_at S P rho hn he hg
  have htime : (nativeTrace S P rho hn).time k = e.time := by
    rw [hk, ht.2.1]
    exact timedCutsAt_clock S P rho hn hv he rfl (List.mem_of_getElem? hg)
  have hy : rho.key y = e.node := by
    rw [← hc.1, hnode]
    exact rho.key.apply_symm_apply _
  have hkey : rho.ownKey e.node = y := by rw [← hy]; exact rho.key.symm_apply_apply _
  obtain ⟨_, _, hs⟩ := timedCutsAt_block_source S P rho hn he B hg
  refine ⟨i, e.time, ?_, htime, ?_⟩
  · rw [hy]
    rcases hs with hs | ⟨o, ho, _⟩
    · exact hs.1
    · exact Or.inr ⟨o, ho ▸ he⟩
  · rcases hs with hs | ⟨o, ho, _⟩
    · exact Or.inl hs.2
    · have he' : rho.events[i]? = some (.deliver e.node o e.time) := ho ▸ he
      have hm := List.mem_of_getElem? hg
      rw [timedCutsAt_deliver S P rho hn e.node i e.time o he'] at hm
      obtain ⟨c, hm, heq⟩ := List.mem_map.mp hm
      cases Prod.mk.inj heq |>.2
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨p, hp⟩ := receipt_acceptance_released S P rho hn hv e.node i o e.time he' B hm
        rw [receipt_clock_eq S P rho hn hv he', hkey] at hp
        exact Or.inr ⟨p, hp⟩
      · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hm
        obtain ⟨fg, _, _, hnext⟩ := Node.blockLaws_accept_next _ _ _ _ _
          (blockLaws_dutiesGossipCuts S P rho hn e.node e.time _ _) q B hq
        exact (dutiesGossipCuts_nonproposal_no_block S P rho hn e.node e.time _ _
          (by
            intro s hs hm
            rw (config := { transparency := .default })
              [show (protoOf (compiled (AsChainShape.goldilocks S P)) E).deliverDuties
                e.time = [.poll e.time.toNat] from Goldilocks.Simulation.deliverDuties_eq
                  S e.time (hv.in_horizon _ (List.mem_of_getElem? he)).1] at hm
            cases List.mem_singleton.mp hm)
          _ (List.mem_of_getElem? hnext) B rfl).elim

end Consensus.Goldilocks.Dynasty.Simulation
