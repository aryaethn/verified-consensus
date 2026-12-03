module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

@[expose] public section

/-! # A1.1 at an ePBS HEAD cast

Compare the observations made by the two duties, not a reconstruction of their votes from
the pools at the end of the slot. No liveness, aligned pins or honest committee is assumed. -/

namespace Consensus.EpbsGoldilocks

open Classical in
/-- The signers AC.unlock counts against a node: all equivocators, and the participants
with resolved support on a branch incomparable with that node. -/
noncomputable def opponents {n} (Φ : Frame n) (d : Declaration n Node) (x : Node) :=
  d.participants.filter fun k => 1 < (d.held.filter fun v => v.signer = k).card ∨
    ∃ v ∈ d.support, v.signer = k ∧ ¬ Extends Φ x v.target ∧ ¬ Extends Φ v.target x

variable {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams)

/-- Bridge a recorded tally to a walk input. Replay that very frame, time and role and
match the entire tally added there, before `tryHead` marks its emitted ballot. Quantifying
over every matching input includes the actual call even if later packet parts add samples. -/
def WalkInput (sp : Goldilocks.AC.ACParams) (q : Tally sp.n) (proposer : Bool)
    (A : State sp.n) : Prop :=
  (AC.walk sp A q.frame q.time proposer).1.tallies = {q with emittedHead := none} :: A.tallies

/-- Admission synchrony for one ballot role, the ePBS analogue of stock `SyncACAt`.
An actual pool entry carries its AC acceptance time, not the time the wire object was seen.
Every slot-s ballot so accepted before the freeze by a then-honest node occurs in the
proposer's held declaration at the slot-(s+1) duty, or two distinct ballots of its slot
and signer already occur there. None need yet count as resolved support. -/
def AdmissionSync {α : Type} (r : (epbsSystem ep V).Run) (s : Nat)
    (pool : State (Fintype.card V) → Pool (Fintype.card V) α)
    (decl : Declaration (Fintype.card V) α) : Prop :=
  let Δ := r.1.ΔAC
  ∀ v j, j ≤ r.2.events.length → ∀ b u, (b,u) ∈ pool (Reads.atCut r v j).node.ac →
    b.slot = s → u < 4 * Δ * s + 3 * Δ → r.2.point.HonestAt v u →
      b ∈ decl.held ∨ ∃ c ∈ decl.held, ∃ d ∈ decl.held, c ≠ d ∧ c.slot = s ∧ d.slot = s ∧
        c.signer = b.signer ∧ d.signer = b.signer

open Classical in
/-- Equality of the data used by `Declaration.score`, without identifying the held ballots
of equivocators. Each such signer contributes one wildcard HEAD or zero direct PTC votes. -/
def ScoreViewAgree {n α} (d e : Declaration n α) : Prop :=
  d.participants = e.participants ∧ ∀ k ∈ d.participants,
    let dv := d.held.filter fun b => b.signer = k
    let ev := e.held.filter fun b => b.signer = k
    (1 < dv.card ↔ 1 < ev.card) ∧ (dv.card ≤ 1 → dv ∩ d.support = ev ∩ e.support)

/-- The local state the proposal duty of event `i` at time `t` reads at node `v`: the clock
applied to the state before the event, then the `.tick` duty with its own recordings. -/
noncomputable def proposalRead (r : (epbsSystem ep V).Run) (i : Nat) (v : V) (t : Time) :
    Family.Local ep (Model.pubOf r.1) :=
  let nd := r.2.stateBefore i v
  let pre : Model.Node (Model.protoOf (epbsFamily ep) r.1) :=
    ⟨(Model.protoOf (epbsFamily ep) r.1).clock nd.st t (Model.mempool r.2.inbox v t), nd.seen⟩
  (r.2.dutyStep v pre (.tick t)).1.st

/-- Growing-fault A1.1. On a valid collision-free run, compare the proposer's slot-start
tally with an actual cast that sees its proposal and agrees on the earlier beacon tree.
Use the AC-admission analogue of stock `SyncACAt` alongside raw delivery. `Delivers`
bounds holding (including FG and transaction traffic), not AC admission. It transports
the relayed blocks and envelopes needed to resolve admitted ballots. The Healthy derivation
from honest relay and PSync after future ballots are ignored before deduplication remains
a proof obligation. The voter is honest at the cast; the proposer is honest through both duties.

On every cast voter opponents are a subset of proposer opponents; before the deadline the
ballot targets the honest proposal itself at PENDING. At the deadline opponents coincide.
Only the status comparison uses samples. The proposer's input is the AC state its proposal
duty actually read in event `i`: after the clock and the `.tick` duty with its own recordings
(`proposalRead`), not chosen to fit the voter. Its recorded tally replays that input, so the
PTC and readiness premises speak about the pools behind the proposal. The voter's input stays
universal.
Compare the walk inputs, with every earlier FULL
in the proposer's domain ready at the voter and two-way readiness on the earlier tree.
At the split compared, require agreement on both status children and, for an older split,
the parent-viability waiver. Discharging two-way readiness on Healthy runs remains open. -/
def ProposerVotersAgree : Prop := ∀ (r : (epbsSystem ep V).Run),
  let S := epbsSystem ep V
  S.Valid r → ¬ S.Excuse r → ∀ s i j (C : Beacon (Fintype.card V)) y,
  let Δ := r.1.ΔAC
  let t : Time := 4 * Δ * (s + 1 : Nat)
  let p := r.2.key C.proposer
  C.slot = s + 1 → Proposed ep r i C →
  ∀ qp ∈ Reads.talliesAt r p i, qp.kind = .proposer → qp.time = t →
  ∀ qy ∈ Reads.talliesAt r y j, qy.kind = .voter →
  ∀ h, qy.emittedHead = some h → h.slot = s + 1 →
  r.2.point.HonestAt p (max t qy.time) → r.2.point.HonestAt y qy.time →
  (S.log r).Delivers (S.pt r) (fun u => max u (4 * Δ * s) + Δ - 1)
    (fun u => max u (4 * Δ * s) + r.1.ΔFG - 1) (t + Δ - 1) →
  AdmissionSync ep r s State.heads qp.heads →
  C ∈ qy.frame.tree → {B ∈ qp.frame.tree | B.slot ≤ s} = {B ∈ qy.frame.tree | B.slot ≤ s} →
  (∀ B ∈ qp.frame.tree, B.slot ≤ s → opponents qy.frame qy.heads ⟨B.root,.pending⟩ ⊆
    opponents qp.frame C.acPayload.heads ⟨B.root,.pending⟩) ∧
  (qy.time < t + Δ → h.target = ⟨C.root,.pending⟩) ∧
  (qy.time = t + Δ →
    (∀ B ∈ qp.frame.tree, B.slot ≤ s → opponents qy.frame qy.heads ⟨B.root,.pending⟩ =
      opponents qp.frame C.acPayload.heads ⟨B.root,.pending⟩) ∧
    (∀ ap dp ay dy, qp.walkDomain = some (ap, dp) → qy.walkDomain = some (ay, dy) →
      let sp := Family.params (Reads.atCut r p i)
      let P := eraseState (proposalRead ep r i p t).node.ac
      WalkInput sp qp true P ∧
      ∀ Y, WalkInput sp qy false Y →
      AC.uniqueProposal sp Y qy.frame (s+1) C →
      (∀ w u, (w,u) ∈ Y.ptc → w.slot = s → u < Goldilocks.AC.freeze sp (s+1) →
        P.ptc.counts w) →
      (∀ w u, (w,u) ∈ P.ptc → w.slot = s → Y.ptc.counts w) →
      (∀ B ∈ qp.frame.tree, dp ⟨B.root,.full⟩ → ReadyPayload B Y.holds Y.sampled id) →
      (∀ B ∈ qp.frame.tree, B.slot ≤ s →
        (ReadyPayload B P.holds P.sampled id ↔ ReadyPayload B Y.holds Y.sampled id)) →
      (ScoreViewAgree C.acPayload.heads qy.heads →
        ∀ B ∈ qp.frame.tree, B.slot ≤ s →
        (dp ⟨B.root,.full⟩ ↔ dy ⟨B.root,.full⟩) → (dp ⟨B.root,.empty⟩ ↔ dy ⟨B.root,.empty⟩) →
        (B.slot < s → (ForkChoice.parentViable qp.frame B ↔ ForkChoice.parentViable qy.frame B)) →
        let split := chooseStatus qy.frame ay (s+1) B qy.heads
          (AC.splitCount sp Y qy.frame (s+1) false B) dy Y.holds id
        (B.slot = s → ∀ status, ChildBinds B C status → split = status) ∧
        (B.slot < s → chooseStatus qp.frame ap (s+1) B C.acPayload.heads
          (AC.splitCount sp P qp.frame (s+1) true B) dp P.holds id = split))))

end Consensus.EpbsGoldilocks

end
