module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.HeldRelease
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ScheduledPublication
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.LocalAdmission
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.QueueRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ProposalPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EngineQueue
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EnvelopeInventory
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SourceRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.EngineState
import ConsensusLean.Lemmas.Model.DutyFold

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- The public-tick duty arms the held flush. Own-publication recording
cannot undo that flag. -/
theorem proposalPrefix_ticked (v : V) (i : Nat) (t : Time)
    (hsel : rho.ownKey v ∈ rho.sel .poll) :
    ((proposalPrefix S epochOf rho v i t).st.1 hn).envelope.ticked = true := by
  rw [proposalPrefix_eq]
  change (((rho.dutyStep v _ (.pollPropose t.toNat)).1.st.1 hn).envelope.ticked) = true
  rw [dutyStep_pollPropose_state S epochOf rho hn v _ _ hsel]

omit [DecidableEq V] in
/-- A scheduled proposal retains the release flag and the exact clock/key.
It may accept its own block, but it does not consume delayed signatures. -/
theorem proposeAt_flush_identity (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t :
    let post := (rho.runDuties v nd ((skeleton (pubOf E) S.vote).proposeAt t)).1.st.1 hn
    (post.envelope.self, post.envelope.now, post.envelope.ticked) =
      ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now,
        (nd.st.1 hn).envelope.ticked) := by
  rcases Goldilocks.Simulation.Skeleton.proposeAt_cases (skeleton (pubOf E) S.vote) t with
    ⟨he, _⟩ | ⟨s, hs, he, _⟩
  · rw [he]; rfl
  · rw [he]
    change let post := ((rho.dutyStep v nd (.propose s hs)).1.st.1 hn)
      (post.envelope.self, post.envelope.now, post.envelope.ticked) = _
    rw (config := { transparency := .default }) [rho.dutyStep_eq]
    split
    · apply Model.releaseAll_invariant
        (fun st :
            (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State =>
          ((st.1 hn).envelope.self, (st.1 hn).envelope.now, (st.1 hn).envelope.ticked) =
            ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now,
              (nd.st.1 hn).envelope.ticked)) rho.hash (rho.ownKey v)
      · intro st o hd _ h
        have hi := recordOwn_identity (st.1 hn) o hd
        have hs := congrArg Prod.fst hi
        have ht := congrArg Prod.snd hi
        dsimp only at hs ht
        rw (config := { transparency := .default })
          [hs, ht, recordOwn_ticked (st.1 hn) o hd]
        exact h
      · dsimp only
          [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
          Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        dsimp only [AsChainShape.nodeOps]
        have hi := propose_identity (nd.st.1 hn) (S.sign (pubOf E)) (S.release (pubOf E)) s
        have hs := congrArg Prod.fst hi
        have ht := congrArg Prod.snd hi
        dsimp only at hs ht
        rw [hs, ht, propose_ticked]
    · rfl

/-- At an enabled tick, a held own row is published either by an earlier
duty or by the first trailing poll after the public tick and proposal. -/
theorem tick_held_released (hv : rho.ExecutionValid) {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) {a : FG.Att (Fintype.card V)}
    (ha : a ∈ (stateAt S epochOf rho hn v i).envelope.held)
    (hkey : a.val = rho.ownKey v)
    (hr : S.release (pubOf E) (rho.ownKey v) t = true) :
    attObj (binding := S.vote) a ∈ rho.releasesAt i := by
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  let pre : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E).Duty :=
    [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
      (skeleton (pubOf E) S.vote).proposeAt t
  let mid := (rho.runDuties v clk pre).1
  have hsel := engine_poll_selected S epochOf rho hv v
  have ht := (hv.in_horizon _ (List.mem_of_getElem? he)).1
  change 0 ≤ t at ht
  have hds : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E).duties t =
      pre ++ [.poll t.toNat, .poll t.toNat] := by
    change (skeleton (pubOf E) S.vote).duties t = _
    dsimp only [pre]
    simp only [Skeleton.duties, Skeleton.stepAt, skeleton, ht, ite_true,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append]
    rfl
  have hi := proposeAt_flush_identity S epochOf rho hn v (proposalPrefix S epochOf rho v i t) t
  have hmid : (mid.st.1 hn).envelope.self = rho.ownKey v ∧
      (mid.st.1 hn).envelope.now = t ∧ (mid.st.1 hn).envelope.ticked = true := by
    have hm : mid = (rho.runDuties v (proposalPrefix S epochOf rho v i t)
        ((skeleton (pubOf E) S.vote).proposeAt t)).1 := by
      dsimp only [mid, pre]
      rw (config := { transparency := .default })
        [rho.runDuties_append_fst]
      have hp := proposalPrefix_eq S epochOf rho v i t
      change proposalPrefix S epochOf rho v i t =
        (rho.runDuties v clk [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]).1 at hp
      rw [hp]
      rfl
    rw [hm]
    have hs := congrArg Prod.fst hi
    have hn' := congrArg (fun x => x.2.1) hi
    have ht' := congrArg (fun x => x.2.2) hi
    dsimp only at hs hn' ht'
    refine ⟨hs.trans ?_, hn'.trans (proposalPrefix_now S epochOf rho hn v i t),
      ht'.trans (proposalPrefix_ticked S epochOf rho hn v i t hsel)⟩
    rw [proposalPrefix_eq]
    apply rho.runDuties_invariant (fun st => (st.1 hn).envelope.self = rho.ownKey v)
    · intro st d _ hk
      cases d with
      | act s k => exact hk
      | propose s hs =>
        dsimp only
            [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
          Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        exact (congrArg Prod.fst (propose_identity _ _ _ s)).trans hk
      | pollPropose n =>
        dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
          Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        exact (congrArg Prod.fst (nodeTick_identity _ _ _)).trans hk
      | poll n =>
        dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
          Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        exact (congrArg Prod.fst (pollBatch_identity _ _ (n : Time))).trans hk
    · intro st o hd _ hk
      exact (congrArg Prod.fst (recordOwn_identity (st.1 hn) o hd)).trans hk
    · exact self_eq_ownKey S epochOf rho hn v i
  simp only [Model.Run.releasesAt, he]
  rw [rho.tick_of_awake _ v t (hv.tick_awake v t (List.mem_of_getElem? he))]
  apply List.mem_append_left
  rw [hds, rho.runDuties_append]
  rcases runDuties_held_or_released S epochOf rho hn v hsel hkey pre clk ha with hh | hr'
  · apply List.mem_append_right
    rw (config := { transparency := .default }) [rho.runDuties_cons]
    apply List.mem_append_left
    apply poll_att_released S epochOf rho hn v mid t.toNat hsel a hkey
    apply pollBatch_att_of_held
    · rw [hmid.1, hmid.2.1, hmid.2.2, hr]
      rfl
    · exact hh
  · exact List.mem_append_left _ hr'

omit [DecidableEq V] in
/-- A deferred successful signing poll retains its new row after the engine
records that poll's actual publications. -/
theorem dutyStep_signed_held (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) n
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    {B : Blk (S.params (pubOf E) hn)} {a : FG.Att (Fintype.card V)}
    (hc : .fg (.attest B (some a)) ∈ pollCuts (S.release (pubOf E)) (nd.st.1 hn))
    (hr : S.release (pubOf E) (nd.st.1 hn).envelope.self
      (nd.st.1 hn).envelope.now = false) :
    a ∈ ((rho.dutyStep v nd (.poll n)).1.st.1 hn).envelope.held := by
  rw (config := { transparency := .default }) [rho.dutyStep_eq]
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.poll n)) from
        hsel),
    releaseAll_held S epochOf rho hn]
  dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
    Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
  rw [dite_eq_left hn]
  exact pollCuts_signed_held _ _ (n : Time) hc hr

omit [DecidableEq V] in
/-- A deferred signature at an arbitrary scheduled poll survives the rest
of the duties unless those duties actually publish it. -/
theorem runDuties_signed_held_or_released (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) pre
        post n
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    {B : Blk (S.params (pubOf E) hn)} {a : FG.Att (Fintype.card V)}
    (hkey : a.val = rho.ownKey v)
    (hc : .fg (.attest B (some a)) ∈ pollCuts (S.release (pubOf E))
      ((rho.runDuties v nd pre).1.st.1 hn))
    (hr : S.release (pubOf E) ((rho.runDuties v nd pre).1.st.1 hn).envelope.self
      ((rho.runDuties v nd pre).1.st.1 hn).envelope.now = false) :
    a ∈ ((rho.runDuties v nd (pre ++ .poll n :: post)).1.st.1 hn).envelope.held ∨
      attObj (binding := S.vote) a ∈ (rho.runDuties v nd (pre ++ .poll n :: post)).2 := by
  have hh := dutyStep_signed_held S epochOf rho hn v (rho.runDuties v nd pre).1 n hsel hc hr
  rcases runDuties_held_or_released S epochOf rho hn v hsel hkey post _ hh with hh | hp
  · left
    rw (config := { transparency := .default })
      [rho.runDuties_append_fst, rho.runDuties_cons]
    exact hh
  · right
    rw [rho.runDuties_append]
    apply List.mem_append_right
    rw (config := { transparency := .default }) [rho.runDuties_cons]
    exact List.mem_append_right _ hp

/-- Deferred signing at any actual projected cut leaves the new row held
after that engine event, unless the same event has already published it. -/
theorem projectedTrace_sign_held_or_released (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).SignAt y k a)
    (hr : S.release (pubOf E) y ((projectedTrace S epochOf rho hn).time k) = false) :
    ∃ i t, rho.events[i]? = some (.tick (rho.key y) t) ∧
      (projectedTrace S epochOf rho hn).time k = t ∧
      (a ∈ (stateAt S epochOf rho hn (rho.key y) (i + 1)).envelope.held ∨
        attObj (binding := S.vote) a ∈ rho.releasesAt i) := by
  obtain ⟨i, t, pre, post, n, B, he, ht, hds, hsel, hpoll⟩ :=
    projectedTrace_sign_poll_origin S epochOf rho hn hv hc
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
      (rho.stateBefore i (rho.key y)).st t (Model.mempool rho.inbox (rho.key y) t),
      (rho.stateBefore i (rho.key y)).seen⟩
  have hi := runDuties_identity S epochOf rho hn (rho.key y) clk pre
  have hs : ((rho.runDuties (rho.key y) clk pre).1.st.1 hn).envelope.self = y := by
    have hs := congrArg Prod.fst hi
    dsimp only at hs
    exact hs.trans ((self_eq_ownKey S epochOf rho hn (rho.key y) i).trans
      (rho.key.symm_apply_apply y))
  have htime : ((rho.runDuties (rho.key y) clk pre).1.st.1 hn).envelope.now = t :=
    congrArg Prod.snd hi
  have hkey : a.val = y := (pollCuts_signed_val _ _ hpoll).trans hs
  have hown : a.val = rho.ownKey (rho.key y) := by
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hkey
  have hselected : rho.ownKey (rho.key y) ∈ rho.sel .poll := by
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hsel
  have h := runDuties_signed_held_or_released S epochOf rho hn (rho.key y) clk pre post n
    hselected hown hpoll (by rw [hs, htime, ← ht]; exact hr)
  rw [← hds] at h
  refine ⟨i, t, he, ht, ?_⟩
  rcases h with hh | hp
  · left
    rw [show stateAt S epochOf rho hn (rho.key y) (i + 1) =
      (rho.step (rho.stateBefore i) (.tick (rho.key y) t) (rho.key y)).st.1 hn from
      congrArg (fun w => (w (rho.key y)).st.1 hn) (rho.stateBefore_succ he)]
    simp only [Model.Run.step, Function.update_self]
    rw [rho.tick_of_awake _ _ _ (hv.tick_awake _ _ (List.mem_of_getElem? he)),
      releaseAll_held S epochOf rho hn]
    exact hh
  · right
    simp only [Model.Run.releasesAt, he]
    rw [rho.tick_of_awake _ _ _ (hv.tick_awake _ _ (List.mem_of_getElem? he))]
    exact List.mem_append_left _ hp

/-- A delayed own row is published no later than any later enabled tick.
Intervening receipts and restarts cannot postpone service beyond that tick. -/
theorem held_released_by_tick (hv : rho.ExecutionValid) {v : V} {i j : Nat}
    {t : Time} (he : rho.events[j]? = some (.tick v t)) (hij : i ≤ j)
    {a : FG.Att (Fintype.card V)}
    (ha : a ∈ (stateAt S epochOf rho hn v i).envelope.held)
    (hkey : a.val = rho.ownKey v)
    (hr : S.release (pubOf E) (rho.ownKey v) t = true) :
    ∃ k u, i ≤ k ∧ k ≤ j ∧ u ≤ t ∧ rho.SendsAt v k u ∧
      attObj (binding := S.vote) a ∈ rho.releasesAt k := by
  rcases held_until_released S epochOf rho hn hv v ha hkey j hij with hh | ⟨k, u, hik, hkj, hs, hp⟩
  · exact ⟨j, t, hij, le_rfl, le_rfl, Or.inl he,
      tick_held_released S epochOf rho hn hv he hh hkey hr⟩
  · have hut : u ≤ t := by
      rcases hs with hs | ⟨o, hs⟩
      · have ho := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv hs he hkj
        exact ho.elim le_of_lt (fun h => h.1.le)
      · have ho := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv hs he hkj
        exact ho.elim le_of_lt (fun h => h.1.le)
    exact ⟨k, u, hik, hkj.le, hut, hs, hp⟩

/-- A deferred signature is actually published by any later awake time at
which release is permitted. Tick totality supplies the service event. -/
theorem projectedTrace_deferred_released_by_awake (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).SignAt y k a)
    (hr : S.release (pubOf E) y ((projectedTrace S epochOf rho hn).time k) = false)
    {T : Time} (hT : (projectedTrace S epochOf rho hn).time k < T)
    (hzero : 0 ≤ T) (hhor : T ≤ rho.horizon)
    (hhonest : rho.point.HonestAt (rho.key y) T)
    (hawake : E.awake (rho.key y) T = true)
    (hrelease : S.release (pubOf E) y T = true) :
    ∃ u ≤ T, rho.releases (rho.key y) (attObj (binding := S.vote) a) u := by
  obtain ⟨i, t, he, ht, hh | hp⟩ :=
    projectedTrace_sign_held_or_released S epochOf rho hn hv hc hr
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp
      (hv.tick_total (rho.key y) T hzero hhor hhonest hawake)
    have hij := event_before_of_time_lt S epochOf rho hv he hj (by
      simpa only [Model.Event.time, ← ht] using hT)
    have hkey := ((ownAttQueue_iff _).mp
      (engine_ownAttQueue S epochOf rho hn (rho.key y) (i + 1))).2 a hh
    rw [self_eq_ownKey] at hkey
    obtain ⟨r, u, _, _, hu, hs, hp⟩ := held_released_by_tick S epochOf rho hn hv hj hij
      hh hkey (by simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hrelease)
    exact ⟨u, hu, r, hs, hp⟩
  · exact ⟨t, (ht ▸ hT).le, i, Or.inl he, hp⟩

/-- Every native signature is published by any later permitted awake time,
whether its signing poll released immediately or deferred the row. -/
theorem projectedTrace_sign_released_by_awake (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).SignAt y k a)
    {T : Time} (hT : (projectedTrace S epochOf rho hn).time k < T)
    (hzero : 0 ≤ T) (hhor : T ≤ rho.horizon)
    (hhonest : rho.point.HonestAt (rho.key y) T)
    (hawake : E.awake (rho.key y) T = true)
    (hrelease : S.release (pubOf E) y T = true) :
    ∃ u ≤ T, rho.releases (rho.key y) (attObj (binding := S.vote) a) u := by
  cases hr : S.release (pubOf E) y ((projectedTrace S epochOf rho hn).time k) with
  | false =>
    exact projectedTrace_deferred_released_by_awake S epochOf rho hn hv hc hr
      hT hzero hhor hhonest hawake hrelease
  | true => exact ⟨_, hT.le, projectedTrace_sign_released S epochOf rho hn hv hc hr⟩

/-- A release opportunity in a bounded healthy interval publishes the actual
signed row by the interval bound. An opportunity at the signing clock uses
the signing poll itself, rather than a fictitious later tick. -/
theorem projectedTrace_sign_released_by_bound (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).SignAt y k a)
    {b : Time} (hb : b ≤ rho.horizon)
    (hhonest : rho.point.HonestAt (rho.key y) b)
    (hawake : ∀ t, (projectedTrace S epochOf rho hn).time k ≤ t → t ≤ b →
      E.awake (rho.key y) t = true)
    (hgap : ∃ t, (projectedTrace S epochOf rho hn).time k ≤ t ∧ t ≤ b ∧
      S.release (pubOf E) y t = true) :
    ∃ u ≤ b, rho.releases (rho.key y) (attObj (binding := S.vote) a) u := by
  obtain ⟨t, hkt, htb, hrelease⟩ := hgap
  rcases hkt.eq_or_lt with heq | hlt
  · exact ⟨_, hkt.trans htb,
      projectedTrace_sign_released S epochOf rho hn hv hc (heq ▸ hrelease)⟩
  · obtain ⟨i, s, pre, post, n, B, he, ht, _⟩ :=
      projectedTrace_sign_poll_origin S epochOf rho hn hv hc
    have hzero : 0 ≤ t := (ht ▸ (hv.in_horizon _ (List.mem_of_getElem? he)).1).trans hkt
    obtain ⟨u, hut, hu⟩ := projectedTrace_sign_released_by_awake S epochOf rho hn hv hc hlt
      hzero (htb.trans hb) (fun hf => hhonest (rho.faultyAt_mono htb hf))
      (hawake t hkt htb) hrelease
    exact ⟨u, hut.trans htb, hu⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
