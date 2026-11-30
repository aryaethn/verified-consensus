module
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Trace
import all ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Trace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import all ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Steps
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.RunSimulates
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.VoteForwardQueue
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Const
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
public import ConsensusLean.Proofs.RegimesRealizable.Main
import ConsensusLean.Lemmas.Tactic.Linarith
@[expose] public section

/-! # Witnesses for the Goldilocks refinement statements

Labelled by kind (CONTRIBUTING "Statements"):

* (a) `selValid_proposer`: in a run admitted by the engine (`SelValid`, part of
  `ExecutionValid`), each slot selects exactly its run-specific proposer. The skeleton requires
  one proposer but does not fix its identity.
* (b) `selValid_exists`: a valid selection exists (the schedule with everyone polling), so
  `SelValid` is satisfiable. -/

namespace Consensus.Goldilocks.Simulation.Test
open AsChainShape

open Shape
open Consensus.Model (pubOf SelSpec)

variable {V : Type} [Fintype V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks { S with vote := AsChainShape.stock })) E)
  (hn : 1 ≤ Fintype.card V)

/-- The skeleton requires one proposer without fixing its identity. -/
theorem skeleton_proposerSel (s : Nat) :
    (goldilocks { S with vote := AsChainShape.stock } (pubOf E)).skel.proposerSel s =
      .sized 1 := rfl

/-- In an admitted run, the node schedule is the selected proposer. -/
theorem selValid_proposer (hsel : rho.SelValid) (s : Nat) :
    rho.sel (.proposer s) = {runProposer { S with vote := stock } rho hn s} :=
  Simulation.selValid_proposer { S with vote := stock } rho hn hsel s

include hn in
/-- The schedule with everyone polling is an admissible selection. -/
theorem selValid_exists :
    ∃ sel : (Model.protoOf (compiled (goldilocks { S with vote := AsChainShape.stock })) E).Role →
        Finset (Fin (Fintype.card V)),
      (Model.protoOf (compiled (goldilocks { S with vote := AsChainShape.stock })) E).SelAdmits
        sel := by
  refine ⟨fun r => match r with
    | .proposer _ => {⟨0, hn⟩}
    | .duty _ k => k.elim
    | .poll => Finset.univ, ?_⟩
  intro r
  cases r with
  | proposer s =>
    change ((goldilocks { S with vote := AsChainShape.stock }
      (pubOf E)).skel.proposerSel s).Admits _
    rw [skeleton_proposerSel S s]
    change ({(⟨0, hn⟩ : Fin (Fintype.card V))} : Finset _).card = min 1 (Fintype.card V)
    simp [min_eq_left hn]
  | duty _ k => exact k.elim
  | poll => rfl

variable [DecidableEq V]

omit [DecidableEq V] in
/-- Under constant faults the time-indexed honest keys are the honest keys at every time. -/
theorem honestKeysAt_const (hf : rho.point.ConstantFaults) :
    honestKeysAt { S with vote := stock } rho = fun _ => honestKeys { S with vote := stock } rho :=
  funext fun t => Set.ext fun y => by
    rw [mem_honestKeysAt_iff, mem_honestKeys_iff,
      show rho.faultyAt (min t rho.horizon) = rho.faultyAt 0 from hf _]

/-- Under constant faults the canonical trace is a static `GoldilocksRun` for the honest keys:
the growing-fault run (`simTraceAt_goldilocksRun`) at the constant honest set, read through
`Growing.LocalRun.const_iff`. -/
theorem goldilocksRun_of_at (hf : rho.point.ConstantFaults) (hv : rho.ExecutionValid) :
    GoldilocksRun (runProposer { S with vote := stock } rho hn)
      (digestOf { S with vote := stock } rho)
      (honestKeys { S with vote := stock } rho) (simTrace { S with vote := stock } rho hn) := by
  have h := simTraceAt_goldilocksRun { S with vote := stock } rho hn hv
  rw [honestKeysAt_const S rho hf, simTraceAt_eq] at h
  exact
    { toLocalRun := Growing.LocalRun.const_iff.1 h.toLocalRun
      genesis_root_ok := h.genesis_root_ok
      vstart := h.vstart }

/-- Exact-time release cannot be satisfied solely by a later send, even at the horizon. -/
theorem released_requires_same_time (v : V)
    (o : (Model.protoOf (compiled (goldilocks { S with vote := AsChainShape.stock })) E).Object)
    (τ : Time)
    (h : ReleasedFrom { S with vote := stock } rho v o τ) : rho.releases v o τ :=
  (releasedFrom_iff { S with vote := stock } rho v o τ).mp h

/-- An admission at the horizon still requires a relay at that same time. -/
theorem relayed_at_horizon (v : V)
    (o : (Model.protoOf (compiled (goldilocks { S with vote := AsChainShape.stock })) E).Object)
    (h : RelayedFrom { S with vote := stock } rho v o rho.horizon) :
    ∃ cs, o ∈ cs ∧ rho.releases v (.mk .none (.data .relay) cs) rho.horizon :=
  (relayedFrom_iff { S with vote := stock } rho v o rho.horizon).mp h

/-- At the stock binding `releasedFrom_of_pending` concludes its population-wide form, by `rfl`:
the pending body was released as the object signed in the poll role. -/
theorem releasedFrom_of_pending_stock (hv : rho.ExecutionValid) {i : Nat}
    {ev : Model.Event V (Model.protoOf (compiled (goldilocks { S with vote := stock })) E).Object}
    (he : rho.events[i]? = some ev) {b : Body}
    (hb : b ∈ (stateAt { S with vote := stock } rho hn ev.node (i + 1)).outbox) :
    ReleasedFrom { S with vote := stock } rho ev.node
      (Model.Obj.mk (.signed (rho.ownKey ev.node) .poll) (.data b) []) ev.time :=
  releasedFrom_of_pending { S with vote := stock } rho hn hv he hb

omit [DecidableEq V] in
/-- A canonical block declaring one head vote, which `on_block` accepts, runs only the block
handler: its declaration is header data, not a carried vote object, so no message handler runs
for it (goldilocks-spec.tex §"Declarations are not votes"). -/
theorem declared_vote_no_message_after_accepted_block {sp : AC.ACParams}
    (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (hs : List (Blocks.Header Info × Nat)) (i : Nat)
    (σ : State sp stock) (B : Blk sp) (v : AC.Vote sp.n)
    (ha : B.fgPayload = []) (_hp : B.acPayload = ([v], []))
    (hc : canonEvent sp σ.voteIO hs (blockObj sp B) = some (.block B))
    (hslot : ¬ sp.toParams.slotOf σ.now < B.slot) (hfg : σ.node.fg.onBlock B ≠ none) :
    deliverRecs σ.voteIO proposer dg hs σ.self σ.now i
        (delivered σ.voteIO hs σ (blockObj sp B)) σ.node 0 =
      groupRecs proposer dg σ.self σ.node σ.now (Nat.pair i 0) (.block B) := by
  have hr : ¬ Refuses σ.voteIO hs σ (blockObj sp B) := fun h =>
    ((refuses_iff_of_canonEvent σ.voteIO hs hc).mp h).elim hslot hfg
  have hd : delivered σ.voteIO hs σ (blockObj sp B) = [blockObj sp B] := by
    have hcar : (blockObj sp (binding := stock) B).carried = [] := by
      simp [blockObj_eq, Model.Obj.carried, payloadObjs, ha]
    rw [delivered_eq, visit_of_not_refuses σ.voteIO hs hr, hcar, visitList]
    rfl
  rw [hd]
  simp [deliverRecs_cons, deliverRecs_nil, hc]

omit [DecidableEq V] in
/-- A canonical block that `on_block` drops as of a future slot, or that the FG refuses, is
delivered alone: no handler runs for it (composition.tex §"Blocks"). -/
theorem payload_skipped_after_refused_block {sp : AC.ACParams}
    (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (hs : List (Blocks.Header Info × Nat)) (i : Nat)
    (σ : State sp stock) (B : Blk sp)
    (hc : canonEvent sp σ.voteIO hs (blockObj sp B) = some (.block B))
    (hrefused : sp.toParams.slotOf σ.now < B.slot ∨ σ.node.fg.onBlock B = none) :
    deliverRecs σ.voteIO proposer dg hs σ.self σ.now i
        (delivered σ.voteIO hs σ (blockObj sp B)) σ.node 0 =
      groupRecs proposer dg σ.self σ.node σ.now (Nat.pair i 0) (.block B) := by
  have hd : delivered σ.voteIO hs σ (blockObj sp B) = [blockObj sp B] := by
    rw [delivered_eq]
    rcases visit_cases σ.voteIO hs σ (blockObj sp B) with ⟨-, hv⟩ | ⟨hr, -⟩
    · rw [hv]
    · exact absurd ((refuses_iff_of_canonEvent σ.voteIO hs hc).mpr hrefused) hr
  rw [hd]
  simp [deliverRecs_cons, deliverRecs_nil, hc]

omit [DecidableEq V] in
/-- A proposer-signed header that fails the wire checks (no canonical block) is dropped with no
effect, also for what it carries: a delivery of it makes no handler call, so the vote it carries
is not processed (composition.tex §"Blocks"). -/
theorem undecoded_block_dropped {sp : AC.ACParams}
    (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (hs : List (Blocks.Header Info × Nat)) (self : Fin sp.n) (t : Time) (i : Nat)
    (σ : State sp stock) (k : Fin sp.n) (s : Nat) (h : Blocks.Header Info)
    (v : AC.Vote sp.n) (z : Nat)
    (hc : canonEvent sp σ.voteIO hs
      (.mk (.signed k (.proposer s)) (.item h) [voteObj v z]) = none) :
    deliverRecs σ.voteIO proposer dg hs self t i
      (delivered σ.voteIO hs σ (.mk (.signed k (.proposer s)) (.item h) [voteObj v z]))
      σ.node 0 = [] := by
  let o : Wire sp.n stock := .mk (.signed k (.proposer s)) (.item h) [voteObj v z]
  change canonEvent sp σ.voteIO hs o = none at hc
  have hr : Refuses σ.voteIO hs σ o :=
    (refuses_iff _ _ _ _).2 ⟨trivial, fun B hB => by rw [hc] at hB; cases hB⟩
  have hd : delivered σ.voteIO hs σ o = [o] := by
    rw [delivered_eq]
    rcases visit_cases σ.voteIO hs σ o with ⟨-, hv⟩ | ⟨hn, -⟩
    · rw [hv]
    · exact absurd hr hn
  change deliverRecs σ.voteIO proposer dg hs self t i (delivered σ.voteIO hs σ o) σ.node 0 = []
  rw [hd, deliverRecs_cons_none _ _ _ _ _ _ _ _ _ _ _ hc, deliverRecs_nil]

omit [DecidableEq V] in
/-- Two nested relay wrappers still execute the carried vote's message handler, with its
actual cuts and post-states, rather than dropping the inner wrapper's contents. -/
theorem nested_payload_message {sp : AC.ACParams}
    (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (hs : List (Blocks.Header Info × Nat)) (self : Fin sp.n) (t : Time) (i : Nat)
    (σ : State sp stock) (v : AC.Vote sp.n) (z : Nat)
    (hcheck : σ.voteIO.check v.val (stock.voteRole v.slot) (encodeVote v) z = true) :
    deliverRecs σ.voteIO proposer dg hs self t i
      (delivered σ.voteIO hs σ (.mk .none (.data .relay) [.mk .none (.data .relay) [voteObj v z]]))
      σ.node 0 =
      groupRecs proposer dg self σ.node t (Nat.pair i 2) (.message v) := by
  have hd : delivered σ.voteIO hs σ
      (.mk .none (.data .relay) [.mk .none (.data .relay) [voteObj v z]]) =
      [.mk .none (.data .relay) [.mk .none (.data .relay) [voteObj v z]],
        .mk .none (.data .relay) [voteObj v z], voteObj v z] := by
    rw [delivered_eq]
    rw [visit_of_not_refuses σ.voteIO hs (not_refuses_of_data σ.voteIO hs rfl),
      Model.Obj.carried, visitList_cons,
      visit_of_not_refuses σ.voteIO hs (not_refuses_of_data σ.voteIO hs rfl),
      Model.Obj.carried, visitList_cons,
      visit_of_carried_eq_nil σ.voteIO hs _ (o := voteObj v z) rfl]
    simp [visitList_nil_eq]
  have hz : ∀ cs, canonEvent sp σ.voteIO hs (.mk .none (.data .relay) cs) = none := by
    intro cs
    simp [canonEvent_eq, decodeBlock_eq, decodeVoteObj, presented, decodeAttObj, stock]
  have hv : canonEvent sp σ.voteIO hs (voteObj v z) = some (.message v) := by
    rw [canonEvent_voteObj, ite_eq_left hcheck]
  rw [hd, deliverRecs_cons_none _ _ _ _ _ _ _ _ _ _ _ (hz _),
    deliverRecs_cons_none _ _ _ _ _ _ _ _ _ _ _ (hz _),
    deliverRecs_cons_some _ _ _ _ _ _ _ _ _ _ _ _ hv, deliverRecs_nil, List.append_nil]

/-- Unsigned timestamps cannot certify forwarding freshness. -/
theorem unsigned_forward_rejected (sp : AC.ACParams) (hs : List (Blocks.Header Info × Nat))
    (t : Time) (cs : List (Wire sp.n)) :
    decodeForward sp hs (.mk .none (.data (.forward t)) cs) = none := by
  simp [decodeForward]

/-- A parent signed by a different origin cannot satisfy the forwarding chain. -/
theorem foreign_parent_rejected (sp : AC.ACParams) (hs : List (Blocks.Header Info × Nat))
    (x y : Fin sp.n) (hne : y ≠ x) (t pt : Time) (B A : Blk sp)
    (p : Wire sp.n) (pp : Option (Wire sp.n))
    (hb : decodeBlock sp hs (blockObj sp (binding := stock) B) = some B)
    (hp : decodeForward sp hs p = some (y, pt, pp, A)) :
    decodeForward sp hs (forwardObj sp x t (some p) B) = none := by
  simp [forwardObj, decodeForward, hb, hp, hne]

/-- A negative claimed acceptance time is rejected even for a canonical genesis child. -/
theorem negative_forward_rejected (sp : AC.ACParams) (hs : List (Blocks.Header Info × Nat))
    (x : Fin sp.n) (t : Time) (ht : t < 0) (B : Blk sp)
    (hb : decodeBlock sp hs (blockObj sp (binding := stock) B) = some B) :
    decodeForward sp (binding := stock) hs (forwardObj sp x t none B) = none := by
  simp [forwardObj, decodeForward, hb, not_le.mpr ht]

/-- Carrying a parent in the current envelope is insufficient: the exact parent
must already be held. A different timestamped object does not substitute for it. -/
theorem forward_dependency_preheld :
    let parent : Wire 1 := .mk (.signed 0 .poll) (.data (.forward 1)) []
    let other : Wire 1 := .mk (.signed 0 .poll) (.data (.forward 2)) []
    let child : Wire 1 := .mk (.signed 0 .poll) (.data (.forward 3))
      [parent, .mk .none (.data .relay) []]
    (dependencies 1).ready [] child = false ∧
      (dependencies 1).ready [other] child = false ∧
      (dependencies 1).ready [parent] child = true := by
  decide

/-- Without observation metadata, the horizon consists of times covered by a labelled action. -/
theorem action_only_horizon {sp : AC.ACParams}
    (tr : GoldilocksTrace sp) (h : tr.observationHorizon = none) (t : Time) :
    tr.InHorizon t ↔ ∃ i, tr.label i ≠ none ∧ t ≤ tr.time i := by
  simp [RunTrace.InHorizon, h]

/-- Projection preserves finite observation metadata, including the absence of it. -/
theorem projection_observation {sp : AC.ACParams}
    (tr : GoldilocksTrace sp) :
    tr.projAC.observationHorizon = tr.observationHorizon ∧
      tr.projFG.observationHorizon = tr.observationHorizon := ⟨rfl, rfl⟩

/-- Regression: a non-public terminal observation belongs to a valid run. -/
def terminalPoint : EnvPoint (Fin 1) :=
  ⟨⟨2, by decide, 2, by decide, fun _ _ => true⟩, fun _ => ∅,
    monotone_const, 1, fun _ _ => []⟩

/-- A ready reader remains awake at the finite horizon, and a strictly later unlabelled
cut exists. The old constant-horizon filler makes this conclusion impossible. -/
theorem terminal_observation (S : Setup) :
    ∃ rho : Model.Run (compiled (goldilocks { S with vote := AsChainShape.stock }))
      terminalPoint.env,
      rho.ExecutionValid ∧ rho.horizon = 1 ∧
      rho.point.Ready (Regimes.catchUp (({ S with vote := AsChainShape.stock } : Setup).params
        (pubOf terminalPoint.env) (by decide)))
        0 rho.horizon ∧
      (simTrace { S with vote := stock } rho (by decide)).awake (rho.ownKey 0) rho.horizon ∧
      ∃ j, (simTrace { S with vote := stock } rho (by decide)).label j = none ∧
        Regimes.CutAfter (simTrace { S with vote := stock } rho (by decide)) j rho.horizon := by
  let sel : (Model.protoOf (compiled (goldilocks { S with vote := AsChainShape.stock }))
      terminalPoint.env).Role →
      Finset (Fin (Fintype.card (Fin 1))) := fun _ => Finset.univ
  have hsel : (Model.protoOf (compiled (goldilocks { S with vote := AsChainShape.stock }))
      terminalPoint.env).SelAdmits sel := by
    intro r
    cases r with
    | proposer s => change (Finset.univ : Finset (Fin 1)).card = min 1 1; decide
    | poll => rfl
    | duty s k => exact k.elim
  obtain ⟨rho, hp, _, _, hv, _, _⟩ := Shape.coverage
    (goldilocks { S with vote := AsChainShape.stock }) terminalPoint
    (by decide) (by exact Equiv.refl _) sel hsel 0
  have hh : rho.horizon = 1 := congrArg EnvPoint.horizon hp
  have hr : rho.point.Ready (Regimes.catchUp (({ S with vote := AsChainShape.stock } : Setup).params
      (pubOf terminalPoint.env) (by decide)))
      0 rho.horizon := by
    rw [hp]
    exact ⟨by simp [EnvPoint.HonestAt, terminalPoint], fun _ _ _ => rfl⟩
  refine ⟨rho, hv, hh, hr, ?_, (allCuts { S with vote := stock } rho (by decide)).length, ?_, ?_⟩
  · rw [simTrace_awake_iff { S with vote := stock } rho (by decide),
      awakeAt_iff { S with vote := stock } rho (by decide)]
    exact ⟨rfl, hv.horizon_nonneg, le_rfl⟩
  · rw [simTrace_label { S with vote := stock } rho (by decide), List.getElem?_length]; rfl
  · constructor
    · intro k hk
      apply simTrace_labelled_time_le { S with vote := stock } rho (by decide) hv
      rw [simTrace_label { S with vote := stock } rho (by decide), List.getElem?_eq_getElem hk]
      simp
    · rw [simTrace_time { S with vote := stock } rho (by decide), List.getElem?_length]
      simp

/-- Raw hashes at and on both sides of genesis round-trip without naming genesis.
In particular, a raw parent digest equal to genesis is a valid non-genesis reference. -/
theorem tagged_genesis_boundary :
    taggedRoot 7 6 = 6 ∧ taggedRoot 7 7 = 8 ∧ taggedRoot 7 8 = 9 ∧
      parentRoot 7 (.digest 7) = some 8 ∧ parentRef 7 (some 8) = .digest 7 ∧
      parentRef 7 (some 7) = .root := by decide

/-- Engine Δ=2 induces protocol Δ=2 (`Δ_p = Δ_e`), with no increment in either grid:
slots of `4Δ = 8`. -/
theorem protocol_delay_grid (S : Setup) :
    let pub : Model.Public := ⟨1, 2, by decide, 2, by decide⟩
    (({ S with vote := AsChainShape.stock } : Setup).params pub (by decide)).Δ = 2 ∧
      (goldilocks { S with vote := AsChainShape.stock } pub).skel.grid.slotTime 1 = 8 ∧
      (goldilocksShape (({ S with vote := AsChainShape.stock } : Setup).params pub
        (by decide))).skel.grid.slotTime 1 = 8 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Half-open engine delivery (held by `base + Δ − 1`) is strict protocol delivery
(`< base + Δ_p`) at `Δ_p = Δ_e`. -/
theorem protocol_delivery_endpoint (S : Setup) (pub : Model.Public) (hn : 1 ≤ pub.n)
    (base delivered : Time) (h : delivered ≤ base + pub.ΔAC - 1) :
    delivered < base + (({ S with vote := AsChainShape.stock } : Setup).params pub hn).Δ := by
  change delivered < base + pub.ΔAC
  linarith

/-- **Control**: the protocol delay adds no slack, so a receipt at the engine bound
`base + Δ` itself is not strictly before `base + Δ_p`. -/
theorem protocol_delivery_bound_not_strict (S : Setup) (pub : Model.Public) (hn : 1 ≤ pub.n)
    (base : Time) :
    ¬ base + pub.ΔAC <
      base + (({ S with vote := AsChainShape.stock } : Setup).params pub hn).Δ := by
  change ¬ base + pub.ΔAC < base + pub.ΔAC
  exact lt_irrefl _

/-- Actual successful cuts queue a parent and child at one timestamp, with the child's
exact parent wrapper supplied by the persistent root map. Refusal queues neither. -/
theorem acceptance_publication_order {sp : AC.ACParams}
    (st : State sp) (A B : Blk sp)
    (ha : A.parent = some sp.genesisRoot) (hb : B.parent = some A.root)
    (hroot : A.root ≠ sp.genesisRoot) (hq : st.forwards = []) :
    (apply st none (st.node, [.fg (.block A true), .fg (.block B true)])).forwards =
      [(st.now, [blockObj sp A]),
       (st.now, [forwardObj sp st.self st.now none A, blockObj sp B])] ∧
    (apply st none (st.node, [.fg (.block A false)])).forwards = [] := by
  simp [apply, queueAccepted, ha, hb, hroot, hq, Function.update]

/-- The installed poll drains all timestamped wrappers in order and retains their durable map. -/
theorem publisher_poll_drain {sp : AC.ACParams}
    (st : State sp) (t : Time)
    (hf : st.fgDue = false) (ho : st.outbox = []) (hh : st.held = []) :
    (goldilocksShape sp).pollBatch st t =
      ({ st with forwards := [], voteForwards := [] },
        st.forwards.map (fun p => (.forward p.1, p.2)) ++
        st.voteForwards.map (fun p => (.voteForward p.1 (encodeVote p.2.1), [p.2.2]))) := by
  change pollBatch st t = _
  cases ht : st.ticked <;> simp [pollBatch, poll, hf, ho, hh, ht] <;> rfl

/-- A duplicate block is refused by the actual node handler and creates no fresh candidate. -/
theorem duplicate_no_publication {sp : AC.ACParams}
    (st : State sp) (B : Blk sp)
    (hs : st.node.fg.blocks B.root = some B) :
    (apply st none (Node.onBlock st.self st.node st.now B)).forwards = st.forwards := by
  unfold Node.onBlock
  split
  · rfl
  · have hr : st.node.fg.onBlock B = none := by
      unfold Store.onBlock
      cases hp : B.parent <;> simp [hs]
    rw [hr]
    rfl

/-- A duplicate block is not relayed: a receipt of a block the node already holds leaves the
relay queue unchanged (composition.tex §"Model": a refused receipt is not forwarded). -/
theorem duplicate_not_relayed {sp : AC.ACParams}
    (hs : List (Blocks.Header Info × Nat))
    (st : State sp) (o : Wire sp.n) (B : Blk sp)
    (hc : canonEvent sp st.voteIO hs o = some (.block B))
    (hheld : st.node.fg.blocks B.root = some B) :
    (processOne st.voteIO hs st o).relayBuf = st.relayBuf := by
  rw [AsChainShape.processOne_eq]
  rw [hc]
  dsimp only
  unfold relayIf
  split_ifs with h
  · exact absurd hheld h.1
  · rfl

/-- Restart replay forwards nothing: a restart at `t ≥ 0` (`ac_restart`, which rebuilds the pool
by replaying the frame's blocks) queues no vote envelope, no block wrapper, no relay and no body
(composition.tex §"Model": the replay re-processes blocks already accepted and sends nothing). -/
theorem restart_replay_forwards_nothing {sp : AC.ACParams}
    (k : Fin sp.n) (d : State sp) (t : Time)
    (ht : 0 ≤ t) :
    (restore k d t).voteForwards = d.voteForwards ∧ (restore k d t).forwards = d.forwards ∧
      (restore k d t).relayBuf = d.relayBuf ∧ (restore k d t).outbox = d.outbox := by
  have hnil := restart_emits_nil k d.node.ac (Node.frame d.node) t ht
  rw [restore_eq]
  simp only [apply, Node.restart, Node.acCall, hnil, emitted, List.filterMap_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_nil,
    List.dedup_nil, List.filter_nil, List.foldl_cons, List.foldl_nil, and_self]

/-- A vote the restart dropped and the replay did not restore is forwarded again when it is
re-admitted: processing an object that inserts it into the restored pool queues its envelope,
stamped with the new admission time `t` (a fresh admission by a call other than the restart). -/
theorem readmitted_after_restart_forwarded {sp : AC.ACParams}
    (hs : List (Blocks.Header Info × Nat))
    (k : Fin sp.n) (d : State sp) (t : Time) (o : Wire sp.n) (m : AC.Vote sp.n)
    (hg : VoteGate (restore k d t))
    (hdrop : m ∉ (restore k d t).node.ac.pool m.slot)
    (hnew : m ∈ (processOne (restore k d t).voteIO hs (restore k d t) o).node.ac.pool m.slot) :
    ∃ w, (t, m, w) ∈ (processOne (restore k d t).voteIO hs (restore k d t) o).voteForwards :=
  processOne_pool_insertion_queued _ hs (restore k d t) hg o m hdrop hnew

/-- Wire equality alone cannot identify an accepted block's root: headers omit that field.
Publication provenance must use decoding with the engine digest, not only `forwardObj` equality. -/
theorem forwarding_root_alias (sp : AC.ACParams) (x : Fin sp.n) (t : Time)
    (p : Option (Wire sp.n)) (B : Blk sp) :
    forwardObj sp x t p { B with root := B.root + 1 } = forwardObj sp x t p B ∧
      ({ B with root := B.root + 1 } : Blk sp) ≠ B := by
  refine ⟨rfl, ?_⟩
  intro h
  have hr := congrArg (fun C : Blk sp => C.root) h
  simp at hr

/-- **Row classification** (`isFGAtt`): a standalone attestation and a
relay wrapper of attestations only are rows (bound `ΔF`); a mixed relay wrapper (an attestation
with a vote) and the empty relay wrapper are not (bound `Δ`). -/
theorem isFGAtt_classification {n : Nat} (a : FG.Att n) (v : AC.Vote n) (z : Nat) :
    isFGAtt (attObj (binding := stock) a) ∧
      isFGAtt (.mk .none (.data .relay) [attObj a] : Wire n) ∧
      ¬ isFGAtt (.mk .none (.data .relay) [attObj a, voteObj v z] : Wire n) ∧
      ¬ isFGAtt (.mk .none (.data .relay) [] : Wire n) := by
  simp [isFGAtt, IsAttObj, attObj, voteObj]

end Consensus.Goldilocks.Simulation.Test
