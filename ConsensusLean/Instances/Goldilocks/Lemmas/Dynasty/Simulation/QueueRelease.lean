module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.HeldRelease
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.LocalAdmission
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SourceRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EnvelopeInventory
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.VoteQueue
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EngineQueue
import ConsensusLean.Lemmas.Model.DutyFold

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Source updates only append to the ordinary publication queue. -/
theorem pollPrepared_mem_outbox (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) {b : Body}
    (hb : b ∈ st.envelope.outbox) :
    b ∈ (pollPrepared release st).envelope.outbox := by
  rw [pollPrepared_eq]
  dsimp only
  split
  · rcases fgUpdate_outbox_cases (pollAdmitted release st) (fun _ _ => true) release with
      he | ⟨a, he⟩
    · rwa [he, pollAdmitted_outbox]
    · rw [he]
      exact List.mem_append_left _ (by rwa [pollAdmitted_outbox])
  · rwa [pollAdmitted_outbox]

/-- An ordinary pending row is retained or emitted by the next batch poll. -/
theorem pollBatch_pending_or_emitted (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) t {a : FG.Att sp.n}
    (ha : .att (encodeAtt a) ∈ st.envelope.outbox) :
    .att (encodeAtt a) ∈ (AsChainShape.pollBatch release st t).1.envelope.outbox ∨
      (.att (encodeAtt a), []) ∈ (AsChainShape.pollBatch release st t).2 := by
  have hp := pollPrepared_mem_outbox release st ha
  cases he : (pollPrepared release st).envelope.outbox with
  | nil => rw [he] at hp; cases hp
  | cons b bs =>
    rw [he] at hp
    rcases List.mem_cons.mp hp with heq | hm
    · right
      apply pollBatch_att_of_head
      rw [he, ← heq]
      rfl
    · left
      rwa [pollBatch_outbox, he]

/-- Every AC bookkeeping call appends emissions without discarding pending rows. -/
theorem apply_mem_outbox (st : AsChainShape.State sp R binding) origin r
    {b : Body} (hb : b ∈ st.envelope.outbox) :
    b ∈ (AsChainShape.apply st origin r).envelope.outbox :=
  List.mem_append_left _ hb

private theorem onBlock_mem_outbox (st : AsChainShape.State sp R binding) b
    {a : Body} (ha : a ∈ st.envelope.outbox) :
    a ∈ (AsChainShape.apply st none
      (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node st.envelope.now b)
      ).envelope.outbox := apply_mem_outbox st _ _ ha

/-- Own-publication recording cannot discard ordinary pending rows. -/
theorem recordOwn_mem_outbox (st : AsChainShape.State sp R binding) o hs
    {b : Body} (hb : b ∈ st.envelope.outbox) :
    b ∈ (AsChainShape.recordOwn st o hs).envelope.outbox := by
  unfold AsChainShape.recordOwn
  split
  · exact hb
  · unfold NodeAsChainShape.recordBlock
    split
    · exact onBlock_mem_outbox st _ hb
    · exact hb
  · exact hb

/-- Enabled signing either emits immediately or leaves the signed row in
the ordinary queue. No bound on older queued publications is needed. -/
theorem pollCuts_signed_pending_or_emitted (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) t {B : Blk sp} {a : FG.Att sp.n}
    (hc : .fg (.attest B (some a)) ∈ pollCuts release st)
    (hr : release st.envelope.self st.envelope.now = true) :
    .att (encodeAtt a) ∈ (AsChainShape.pollBatch release st t).1.envelope.outbox ∨
      (.att (encodeAtt a), []) ∈ (AsChainShape.pollBatch release st t).2 := by
  obtain ⟨hdue, hsign⟩ := pollCuts_signed_origin release st hc
  obtain ⟨htarget, record, hsig⟩ := updateCuts_signed_origin _ hsign
  have heq : afterFlush release st = pollAdmitted release st := by
    rw [afterFlush_eq, pollAdmitted_eq]
  have hi := afterFlush_identity release st
  have hs := congrArg Prod.fst hi
  have ht := congrArg Prod.snd hi
  dsimp only at hs ht
  have hp : .att (encodeAtt a) ∈ (pollPrepared release st).envelope.outbox := by
    rw [pollPrepared_eq]
    dsimp only
    rw [← heq, ite_eq_left hdue, fgUpdate_signed_outbox release _ htarget hsig (by
      rw [hs, ht]; exact hr)]
    exact List.mem_append_right _ List.mem_cons_self
  cases he : (pollPrepared release st).envelope.outbox with
  | nil => rw [he] at hp; cases hp
  | cons b bs =>
    rw [he] at hp
    rcases List.mem_cons.mp hp with heq | hm
    · right
      apply pollBatch_att_of_head
      rw [he, ← heq]
      rfl
    · left
      rwa [pollBatch_outbox, he]

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- A selected poll cannot lose a pending own row during candidate recording. -/
theorem dutyStep_pending_or_released (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) d
    (hsel : rho.ownKey v ∈ rho.sel .poll) {a : FG.Att (Fintype.card V)}
    (ha : .att (encodeAtt a) ∈ (nd.st.1 hn).envelope.outbox)
    (hkey : a.val = rho.ownKey v) :
    .att (encodeAtt a) ∈ ((rho.dutyStep v nd d).1.st.1 hn).envelope.outbox ∨
      attObj (binding := S.vote) a ∈ (rho.dutyStep v nd d).2 := by
  cases d with
  | poll n =>
    rcases pollBatch_pending_or_emitted (S.release (pubOf E)) (nd.st.1 hn)
        (n : Time) ha with hp | he
    · left
      rw [dutyStep_poll_outbox S epochOf rho hn _ _ _ hsel]
      exact hp
    · exact Or.inr (poll_att_released S epochOf rho hn v nd n hsel a hkey he)
  | act s k =>
    left
    rw (config := { transparency := .default }) [rho.dutyStep_eq]
    split
    · apply Model.releaseAll_invariant
        (fun st => .att (encodeAtt a) ∈ (st.1 hn).envelope.outbox) rho.hash (rho.ownKey v)
      · intro st o hd _ hp
        exact recordOwn_mem_outbox (st.1 hn) o hd hp
      · exact ha
    · exact ha
  | pollPropose n =>
    left
    rw [dutyStep_pollPropose_state S epochOf rho hn _ _ _ hsel]
    unfold NodeAsChainShape.nodeTick
    split
    · exact apply_mem_outbox _ none _ ha
    · exact ha
  | propose s hs =>
    left
    rw (config := { transparency := .default }) [rho.dutyStep_eq]
    split
    · apply Model.releaseAll_invariant
        (fun st => .att (encodeAtt a) ∈ (st.1 hn).envelope.outbox) rho.hash (rho.ownKey v)
      · intro st o hd _ hp
        exact recordOwn_mem_outbox (st.1 hn) o hd hp
      · dsimp only
          [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
          Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        dsimp only [AsChainShape.nodeOps]
        unfold NodeAsChainShape.propose
        dsimp only
        split <;> exact ha
    · exact ha

omit [DecidableEq V] in
/-- Ordinary queued rows survive the whole duty fold unless actually published. -/
theorem runDuties_pending_or_released (v : V)
    (hsel : rho.ownKey v ∈ rho.sel .poll) {a : FG.Att (Fintype.card V)}
    (hkey : a.val = rho.ownKey v) :
    ∀ ds (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)),
      .att (encodeAtt a) ∈ (nd.st.1 hn).envelope.outbox →
      .att (encodeAtt a) ∈ ((rho.runDuties v nd ds).1.st.1 hn).envelope.outbox ∨
        attObj (binding := S.vote) a ∈ (rho.runDuties v nd ds).2 := by
  intro ds
  induction ds with
  | nil => intro nd ha; exact Or.inl ha
  | cons d ds ih =>
    intro nd ha
    rw [rho.runDuties_cons]
    rcases dutyStep_pending_or_released S epochOf rho hn v nd d hsel ha hkey with hp | hr
    · rcases ih _ hp with hp | hr
      · exact Or.inl hp
      · exact Or.inr (List.mem_append_right _ hr)
    · exact Or.inr (List.mem_append_left _ hr)

omit [DecidableEq V] in
/-- Enabled signing at a duty leaves the new row pending or actually released. -/
theorem dutyStep_signed_pending_or_released (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) n
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    {B : Blk (S.params (pubOf E) hn)} {a : FG.Att (Fintype.card V)}
    (hkey : a.val = rho.ownKey v)
    (hc : .fg (.attest B (some a)) ∈ pollCuts (S.release (pubOf E)) (nd.st.1 hn))
    (hr : S.release (pubOf E) (nd.st.1 hn).envelope.self
      (nd.st.1 hn).envelope.now = true) :
    .att (encodeAtt a) ∈ ((rho.dutyStep v nd (.poll n)).1.st.1 hn).envelope.outbox ∨
      attObj (binding := S.vote) a ∈ (rho.dutyStep v nd (.poll n)).2 := by
  rcases pollCuts_signed_pending_or_emitted (S.release (pubOf E)) (nd.st.1 hn)
      (n : Time) hc hr with hp | he
  · left
    rw [dutyStep_poll_outbox S epochOf rho hn _ _ _ hsel]
    exact hp
  · exact Or.inr (poll_att_released S epochOf rho hn v nd n hsel a hkey he)

omit [DecidableEq V] in
/-- Enabled signing survives the remaining duty fold as pending or released. -/
theorem runDuties_signed_pending_or_released (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) pre
        post n
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    {B : Blk (S.params (pubOf E) hn)} {a : FG.Att (Fintype.card V)}
    (hkey : a.val = rho.ownKey v)
    (hc : .fg (.attest B (some a)) ∈ pollCuts (S.release (pubOf E))
      ((rho.runDuties v nd pre).1.st.1 hn))
    (hr : S.release (pubOf E) ((rho.runDuties v nd pre).1.st.1 hn).envelope.self
      ((rho.runDuties v nd pre).1.st.1 hn).envelope.now = true) :
    .att (encodeAtt a) ∈ ((rho.runDuties v nd (pre ++ .poll n :: post)).1.st.1 hn
      ).envelope.outbox ∨
      attObj (binding := S.vote) a ∈ (rho.runDuties v nd (pre ++ .poll n :: post)).2 := by
  rcases dutyStep_signed_pending_or_released S epochOf rho hn v
      (rho.runDuties v nd pre).1 n hsel hkey hc hr with hp | hr
  · rcases runDuties_pending_or_released S epochOf rho hn v hsel hkey post _ hp with hp | hr
    · left
      rw (config := { transparency := .default })
        [rho.runDuties_append_fst, rho.runDuties_cons]
      exact hp
    · right
      rw [rho.runDuties_append]
      apply List.mem_append_right
      rw (config := { transparency := .default }) [rho.runDuties_cons]
      exact List.mem_append_right _ hr
  · right
    rw [rho.runDuties_append]
    apply List.mem_append_right
    rw (config := { transparency := .default }) [rho.runDuties_cons]
    exact List.mem_append_left _ hr

/-- Every arbitrary native signature whose release is enabled is actually
published by its signing tick. End-of-tick queue drainage rules out delay. -/
theorem projectedTrace_sign_released (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).SignAt y k a)
    (hr : S.release (pubOf E) y ((projectedTrace S epochOf rho hn).time k) = true) :
    rho.releases (rho.key y) (attObj (binding := S.vote) a)
      ((projectedTrace S epochOf rho hn).time k) := by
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
  have hkey : a.val = rho.ownKey (rho.key y) := by
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using
      (pollCuts_signed_val _ _ hpoll).trans hs
  have hselected := engine_poll_selected S epochOf rho hv (rho.key y)
  have h := runDuties_signed_pending_or_released S epochOf rho hn (rho.key y) clk pre post n
    hselected hkey hpoll (by rw [hs, htime, ← ht]; exact hr)
  rw [← hds] at h
  have hnonneg := (hv.in_horizon _ (List.mem_of_getElem? he)).1
  change 0 ≤ t at hnonneg
  rcases h with hp | hp
  · have hb : (clk.st.1 hn).envelope.outbox.length ≤ 1 := by
      change (stateAt S epochOf rho hn (rho.key y) i).envelope.outbox.length ≤ 1
      rw [engine_outbox_empty S epochOf rho hn hv]
      simp
    have hempty := tickDuties_outbox_empty S epochOf rho hn (rho.key y) clk t hnonneg rfl
      hselected hb
    rw [hempty] at hp
    cases hp
  · refine ⟨i, Or.inl (ht ▸ he), ?_⟩
    simp only [Model.Run.releasesAt, he]
    rw [rho.tick_of_awake _ _ _ (hv.tick_awake _ _ (List.mem_of_getElem? he))]
    exact List.mem_append_left _ hp

end Consensus.Goldilocks.Dynasty.Simulation

end
