module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierShape
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Clock
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierDecode
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationDecode

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape Goldilocks.Simulation

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Pending native block carriers never claim a time after the local clock.
Unlike an equality invariant, this survives a later clock write and restart. -/
def ForwardStampsBounded (st : Goldilocks.AsChainShape.State sp binding) : Prop :=
  ∀ q ∈ st.forwards, q.1 ≤ st.now

theorem forwardStampsBounded_iff (st : Goldilocks.AsChainShape.State sp binding) :
    ForwardStampsBounded st ↔ ∀ q ∈ st.forwards, q.1 ≤ st.now := by rfl

theorem apply_forwardStampsBounded (st : AsChainShape.State sp R binding) origin r
    (h : ForwardStampsBounded st.envelope) :
    ForwardStampsBounded (AsChainShape.apply st origin r).envelope := by
  rw [forwardStampsBounded_iff] at h ⊢
  intro q hq
  have ht := congrArg Prod.snd (apply_identity st origin r)
  dsimp only [Prod.snd] at ht
  rw [ht]
  rcases apply_forward_origin st.envelope origin
      (⟨r.1.fg.toStore, r.1.ac, r.1.record⟩, r.2) q hq with hq | ⟨B, p, _, he⟩
  · exact h q hq
  · exact he ▸ le_refl _

theorem processOne_forwardStampsBounded (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o
    (h : ForwardStampsBounded st.envelope) :
    ForwardStampsBounded (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  have relay (e : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      ForwardStampsBounded (relayIf e c o) ↔ ForwardStampsBounded e := by
    unfold relayIf
    split <;> simp only [forwardStampsBounded_iff]
  unfold NodeAsChainShape.processOne
  split
  · dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [relay]
    exact apply_forwardStampsBounded _ _ _ h
  · exact apply_forwardStampsBounded _ _ _ h
  · dsimp only [AsChainShape.adapter]
    rw [relay]
    exact apply_forwardStampsBounded _ _ _ h
  · exact h

mutual
theorem visit_forwardStampsBounded (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (h : ForwardStampsBounded st.envelope) :
    ForwardStampsBounded (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_forwardStampsBounded io hs st _ h
    · exact visitList_forwardStampsBounded io hs _ cs
        (processOne_forwardStampsBounded io hs st _ h)

theorem visitList_forwardStampsBounded (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding))
    (h : ForwardStampsBounded st.envelope) :
    ForwardStampsBounded (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact visitList_forwardStampsBounded io hs _ os (visit_forwardStampsBounded io hs st o h)
end

theorem recordOwn_forwardStampsBounded (st : AsChainShape.State sp R binding) o hs
    (h : ForwardStampsBounded st.envelope) :
    ForwardStampsBounded (AsChainShape.recordOwn st o hs).envelope := by
  classical
  unfold AsChainShape.recordOwn
  split
  · exact h
  · unfold NodeAsChainShape.recordBlock
    split
    · exact apply_forwardStampsBounded _ _ _ h
    · exact h
  · exact h

theorem nodeTick_forwardStampsBounded (st : AsChainShape.State sp R binding) sign release
    (h : ForwardStampsBounded st.envelope) :
    ForwardStampsBounded (NodeAsChainShape.nodeTick
      (AsChainShape.adapter sign release) st).envelope := by
  classical
  unfold NodeAsChainShape.nodeTick
  split
  · simpa only [forwardStampsBounded_iff, Node.acCall, AsChainShape.apply,
      AsChainShape.adapter, AsChainShape.State.node,
      Goldilocks.AsChainShape.apply, List.foldl_cons, List.foldl_nil] using h
  · exact h

theorem propose_forwardStampsBounded (st : AsChainShape.State sp R binding) sign release s
    (h : ForwardStampsBounded st.envelope) :
    ForwardStampsBounded (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st s).1.envelope := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> simpa only [forwardStampsBounded_iff,
    AsChainShape.adapter, AsChainShape.State.setNode] using h

theorem pollBatch_forwardStampsBounded (st : AsChainShape.State sp R binding) release t :
    ForwardStampsBounded (AsChainShape.pollBatch release st t).1.envelope := by
  rw [forwardStampsBounded_iff, (pollBatch_wrappers _ _ _).2]
  exact fun q h => False.elim (List.not_mem_nil h)

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
theorem act_forwardStampsBounded
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : ForwardStampsBounded (st.1 hn).envelope) :
    ForwardStampsBounded
      (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st d).1.1
          hn).envelope := by
  cases d with
  | act s k => exact h
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact propose_forwardStampsBounded _ _ _ s h
  | pollPropose t =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    simpa only [forwardStampsBounded_iff, AsChainShape.nodeOps] using
      nodeTick_forwardStampsBounded (st.1 hn) (S.sign (pubOf E)) (S.release (pubOf E)) h
  | poll t =>
    dsimp only [protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact pollBatch_forwardStampsBounded _ _ (t : Time)

/-- Pending stamps remain bounded across the actual native engine, including
asleep clock writes and restarts. No stock FG replay is used. -/
theorem stateAt_forwardStampsBounded (hv : rho.ExecutionValid) (v : V) (i : Nat) :
    ForwardStampsBounded (stateAt S epochOf rho hn v i).envelope := by
  have hr : ∀ st o hs, ForwardStampsBounded (st.1 hn).envelope →
      ForwardStampsBounded
        (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
          st o hs).1 hn).envelope := by
    intro st o hs h
    exact recordOwn_forwardStampsBounded (st.1 hn) o hs h
  induction i with
  | zero =>
    rw [forwardStampsBounded_iff]
    exact fun q h => False.elim (List.not_mem_nil h)
  | succ i ih =>
    cases he : rho.events[i]? with
    | none =>
      simpa only [stateAt, Model.Run.stateBefore, List.take_add_one, he,
        Option.toList_none, List.append_nil] using ih
    | some e =>
      rw [show stateAt S epochOf rho hn v (i + 1) = (rho.step (rho.stateBefore i) e v).st.1 hn
        from congrArg (fun w => (w v).st.1 hn) (rho.stateBefore_succ he)]
      cases e with
      | tick u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          apply rho.tick_invariant (fun st => ForwardStampsBounded (st.1 hn).envelope)
            _ v t (fun st d _ h => act_forwardStampsBounded S epochOf hn st d h)
            (fun st o hs _ h => hr st o hs h)
          rw [forwardStampsBounded_iff] at ih ⊢
          exact fun q hq => (ih q hq).trans (now_le_event S epochOf rho hn hv v he)
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
      | deliver u o t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          exact rho.deliver_invariant (fun st => ForwardStampsBounded (st.1 hn).envelope)
            _ v o t (fun st d _ h => act_forwardStampsBounded S epochOf hn st d h)
            (fun st o hs _ h => hr st o hs h)
            (visit_forwardStampsBounded (stateAt S epochOf rho hn v i).envelope.voteIO
              (Model.digests rho.hash o) (stateAt S epochOf rho hn v i) o ih)
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
      | restart u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          rw [forwardStampsBounded_iff] at ih ⊢
          exact fun q hq => (ih q hq).trans (now_le_event S epochOf rho hn hv v he)
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih

omit [DecidableEq V] in
private theorem act_clock
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    ((((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st d).1.1
        hn).envelope.now) =
      (st.1 hn).envelope.now := by
  cases d with
  | act s k => rfl
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact congrArg Prod.snd (propose_identity _ _ _ s)
  | pollPropose t =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact congrArg Prod.snd (nodeTick_identity _ _ _)
  | poll t =>
    dsimp only [protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact congrArg Prod.snd (pollBatch_identity _ _ (t : Time))

omit [DecidableEq V] in
private theorem reached_stamps {ds}
    {initial st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).State}
    (hr : Model.TickReach _ ds initial st)
    (h : ForwardStampsBounded (initial.1 hn).envelope) :
    ForwardStampsBounded (st.1 hn).envelope ∧
      (st.1 hn).envelope.now = (initial.1 hn).envelope.now := by
  apply hr.invariant (fun st => ForwardStampsBounded (st.1 hn).envelope ∧
    (st.1 hn).envelope.now = (initial.1 hn).envelope.now) ⟨h, rfl⟩
  · intro st d _ hi
    exact ⟨act_forwardStampsBounded S epochOf hn st d hi.1,
      (act_clock S epochOf hn st d).trans hi.2⟩
  · intro st o hs hi
    exact ⟨recordOwn_forwardStampsBounded (st.1 hn) o hs hi.1,
      (congrArg Prod.snd (recordOwn_identity (st.1 hn) o hs)).trans hi.2⟩

omit [DecidableEq V] in
/-- A decodable block-forward candidate comes from the pending native queue.
Ordinary outbox bodies have no carried child and votes have a different tag. -/
private theorem poll_candidate_stamp (v : V)
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
        (u : Nat)
    {o : Wire (Fintype.card V) S.vote} {t : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (pubOf E) hn)}
    (ho : o ∈ rho.signedCandidate v (.poll u)
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
          (.poll u)).2)
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (h : ForwardStampsBounded (st.1 hn).envelope) : t ≤ (st.1 hn).envelope.now := by
  obtain ⟨m, cs, hm, _, _, rfl⟩ := rho.mem_signedCandidate.mp ho
  have ha :
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
          (.poll u)).2 =
      (AsChainShape.pollBatch (S.release (pubOf E)) (st.1 hn) (u : Time)).2.map
        (fun q => (Model.Msg.data q.1, q.2)) := by
    dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    rfl
  rw [ha] at hm
  obtain ⟨⟨body, children⟩, hm, he⟩ := List.mem_map.mp hm
  cases he
  obtain ⟨⟨body', children'⟩, hm, he⟩ := List.mem_map.mp hm
  cases he
  unfold AsChainShape.pollBatch at hm
  dsimp only at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at hm
        obtain ⟨b, _, he⟩ := hm
        cases he
        have hc := congrArg Model.Obj.carried
          (forwardObj_of_decodeForward _ _ _ _ _ _ hd)
        change [] = p.toList ++ [blockObj _ B] at hc
        cases p <;> simp at hc
      · obtain ⟨⟨stamp, children⟩, hq, he⟩ := List.mem_map.mp hm
        cases he
        have heq := forwardObj_of_decodeForward _ _ _ _ _ _ hd
        injection heq with _ hmsg hcs
        injection hmsg with hb
        injection hb with ht
        subst hcs ht
        exact h _ hq
    · obtain ⟨q, _, he⟩ := List.mem_map.mp hm
      cases he
      have heq := congrArg Model.Obj.msg (forwardObj_of_decodeForward _ _ _ _ _ _ hd)
      cases heq
  · split at hm
    · obtain ⟨q, _, he⟩ := List.mem_map.mp hm
      cases he
      have heq := congrArg Model.Obj.msg (forwardObj_of_decodeForward _ _ _ _ _ _ hd)
      cases heq
    · cases hm

omit [DecidableEq V] in
private theorem candidate_stamp (v : V)
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    {o : Wire (Fintype.card V) S.vote} {t : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (pubOf E) hn)}
    (ho : o ∈ rho.signedCandidate v d
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st d).2)
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (h : ForwardStampsBounded (st.1 hn).envelope) : t ≤ (st.1 hn).envelope.now := by
  cases d with
  | poll u => exact poll_candidate_stamp S epochOf rho hn v st u ho hd h
  | act s k =>
    obtain ⟨_, _, hm, _⟩ := rho.mem_signedCandidate.mp ho
    exact absurd hm List.not_mem_nil
  | propose s hs =>
    obtain ⟨m, cs, _, _, _, rfl⟩ := rho.mem_signedCandidate.mp ho
    have he := forwardObj_of_decodeForward _ _ _ _ _ _ hd
    injection he with hauth hmsg _
    subst hmsg
    have hh : (ShapeRole.proposer s : ShapeRole S.vote.Kind) = .poll := by
      injection hauth with _ h
      exact (propose_candidateRole_of_not_vote S s hs fun _ _ h => by cases h).symm.trans h
    cases hh
  | pollPropose u =>
    have hempty : ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
        st
        (.pollPropose u)).2 = [] := by
      dsimp only [protoOf, compiled, compile, withMempool,
        Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
        Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      rfl
    obtain ⟨m, cs, hm, _, _⟩ := rho.mem_signedCandidate.mp ho
    rw [hempty] at hm
    cases hm

omit [DecidableEq V] in
private theorem gossip_no_forward
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
        (u : Time)
    {o : Wire (Fintype.card V) S.vote} {x : Fin (Fintype.card V)} {t : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (pubOf E) hn)}
    (ho : o ∈ Model.gossipCandidates _ st u)
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B)) : False := by
  obtain ⟨mc, _, rfl⟩ := Model.mem_gossipCandidates.mp ho
  have hs := decodeForward_signer hd
  change none = some x at hs
  cases hs

/-- A released native carrier's stamp is bounded by the sending event.
Only the shared wire publisher is used; native FG admission is not replayed. -/
theorem released_forward_stamp_le (hv : rho.ExecutionValid) {i : Nat} {v : V} {u : Time}
    (he : rho.SendsAt v i u) {o : Wire (Fintype.card V) S.vote} (ho : o ∈ rho.releasesAt i)
    {t : Time} {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (pubOf E) hn)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B)) : t ≤ u := by
  rcases he with he | ⟨receipt, he⟩
  · have hb := stateAt_forwardStampsBounded S epochOf rho hn hv v i
    obtain ⟨cs, hc, hrel, _⟩ := rho.tick_flat (rho.stateBefore i v) v u
    simp only [Model.Run.releasesAt, he] at ho
    rw [hrel] at ho
    rcases hc o (Model.releaseAll_subset
      (P := protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) _ _ _ _ o
          ho)
          with hc | hc
    · obtain ⟨d, _, st, hr, hc⟩ := rho.dutyCandidate_iff.mp hc
      have hclocked : ForwardStampsBounded
          (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
            (rho.stateBefore i v).st u (Model.mempool rho.inbox v u)).1 hn).envelope := by
        rw [forwardStampsBounded_iff] at hb ⊢
        exact fun q hq => (hb q hq).trans (now_le_event S epochOf rho hn hv v he)
      have hs := reached_stamps S epochOf hn hr hclocked
      exact (candidate_stamp S epochOf rho hn v st d hc hd hs.1).trans hs.2.le
    · exact (gossip_no_forward S epochOf rho hn _ u hc hd).elim
  · have hb := stateAt_forwardStampsBounded S epochOf rho hn hv v i
    obtain ⟨cs, hc, hrel, _⟩ := rho.deliver_flat (rho.stateBefore i v) v receipt u
    simp only [Model.Run.releasesAt, he] at ho
    rw [hrel] at ho
    rcases hc o (Model.releaseAll_subset
      (P := protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) _ _ _ _ o
          ho)
          with hc | hc
    · obtain ⟨d, _, st, hr, hc⟩ := rho.deliverCandidate_iff.mp hc
      have hp := visit_forwardStampsBounded (stateAt S epochOf rho hn v i).envelope.voteIO
        (Model.digests rho.hash receipt) (stateAt S epochOf rho hn v i) receipt hb
      have hs := reached_stamps S epochOf hn hr hp
      have hclock := congrArg Prod.snd (process_identity (stateAt S epochOf rho hn v i)
        receipt (Model.digests rho.hash receipt))
      exact (candidate_stamp S epochOf rho hn v st d hc hd hs.1).trans
        (hs.2.le.trans (hclock.le.trans (now_le_event S epochOf rho hn hv v he)))
    · exact (gossip_no_forward S epochOf rho hn _ u hc hd).elim

/-- A recursively carried block wrapper signed by a currently honest key
cannot claim a time after the actual receipt. Decoding uses the receipt's
digest list, transported to the original publication only inside the proof. -/
theorem received_forward_stamp_le_at (hv : rho.ExecutionValid)
    {i : Nat} {v : V} {receipt o : Wire (Fintype.card V) S.vote}
    {x : Fin (Fintype.card V)} {t u : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (pubOf E) hn)}
    (he : rho.events[i]? = some (.deliver v receipt u))
    (hc : Model.Obj.Contains receipt o) (hx : rho.key x ∉ rho.faultyAt u)
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash receipt) o =
      some (x, t, p, B)) : t ≤ u := by
  have hsign : rho.signerOf o = some (rho.key x) := by
    change o.signer?.map rho.key = some (rho.key x)
    rw [decodeForward_signer hd]
    rfl
  obtain ⟨j, s, hj, hs, ho⟩ := hv.unforgeable i v receipt u he o hc (rho.key x) hsign hx
  have hd' : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey (rho.key x), t, p, B) := by
    have h := (decodeForward_digests_iff rho.hash hc).mp hd
    rw [Model.Run.ownKey, Equiv.symm_apply_apply]
    exact h
  have ht := released_forward_stamp_le S epochOf rho hn hv hs ho hd'
  apply ht.trans
  rcases hs with hs | ⟨receipt', hs⟩ <;>
    exact (Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv hs he hj).elim
      le_of_lt (fun h => h.1.le)

/-- Honesty at the claimed stamp suffices: an earlier receipt would still
have an honest signer, contradicting the native publication bound. -/
theorem received_forward_stamp_le_of_stamp_at (hv : rho.ExecutionValid)
    {i : Nat} {v : V} {receipt o : Wire (Fintype.card V) S.vote}
    {x : Fin (Fintype.card V)} {t u : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (pubOf E) hn)}
    (he : rho.events[i]? = some (.deliver v receipt u))
    (hc : Model.Obj.Contains receipt o) (hx : rho.key x ∉ rho.faultyAt t)
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash receipt) o =
      some (x, t, p, B)) : t ≤ u := by
  by_contra h
  exact h (received_forward_stamp_le_at S epochOf rho hn hv he hc
    (fun hf => hx (rho.faultyAt_mono (lt_of_not_ge h).le hf)) hd)

end Consensus.Goldilocks.Dynasty.Simulation
