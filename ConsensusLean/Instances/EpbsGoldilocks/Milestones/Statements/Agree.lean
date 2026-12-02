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
def WalkInput (sp : Goldilocks.AC.ACParams) (q : Tally sp.n) (proposer : Bool) (A : State sp.n) : Prop :=
  (AC.walk sp A q.frame q.time proposer).1.tallies = {q with emittedHead := none} :: A.tallies

/-- Growing-fault A1.1. On a valid collision-free run, compare the proposer's slot-start
tally with an actual cast that sees its proposal and agrees on the earlier beacon tree.
`Delivers` bounds raw message holding (including FG and transaction obligations), not AC
admission as in stock `SyncACAt`. The voter is honest at the cast; the proposer is honest
through both duties.

On every cast voter opponents are a subset of proposer opponents; before the deadline the
ballot targets the honest proposal itself at PENDING. At the deadline opponents coincide.
Only the status comparison uses samples: compare the walk inputs, with every earlier FULL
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
  C ∈ qy.frame.tree → {B ∈ qp.frame.tree | B.slot ≤ s} = {B ∈ qy.frame.tree | B.slot ≤ s} →
  (∀ B ∈ qp.frame.tree, B.slot ≤ s → opponents qy.frame qy.heads ⟨B.root,.pending⟩ ⊆
    opponents qp.frame C.acPayload.heads ⟨B.root,.pending⟩) ∧
  (qy.time < t + Δ → h.target = ⟨C.root,.pending⟩) ∧
  (qy.time = t + Δ →
    (∀ B ∈ qp.frame.tree, B.slot ≤ s → opponents qy.frame qy.heads ⟨B.root,.pending⟩ =
      opponents qp.frame C.acPayload.heads ⟨B.root,.pending⟩) ∧
    (∀ ap dp ay dy, qp.walkDomain = some (ap, dp) → qy.walkDomain = some (ay, dy) →
      let sp := Family.params (Reads.atCut r p i)
      ∀ P Y, WalkInput sp qp true P → WalkInput sp qy false Y →
      (∀ B ∈ qp.frame.tree, dp ⟨B.root,.full⟩ → ReadyPayload B Y.holds Y.sampled id) →
      (∀ B ∈ qp.frame.tree, B.slot ≤ s →
        (ReadyPayload B P.holds P.sampled id ↔ ReadyPayload B Y.holds Y.sampled id)) →
      ∃ ptc, qy.ptc = some ptc ∧ ∀ B ∈ qp.frame.tree, B.slot ≤ s →
        (dp ⟨B.root,.full⟩ ↔ dy ⟨B.root,.full⟩) → (dp ⟨B.root,.empty⟩ ↔ dy ⟨B.root,.empty⟩) →
        (B.slot < s → (ForkChoice.parentViable qp.frame B ↔ ForkChoice.parentViable qy.frame B)) →
        chooseStatus qp.frame ap (s+1) B C.acPayload.heads C.acPayload.payloads dp P.holds id =
        chooseStatus qy.frame ay (s+1) B qy.heads ptc dy Y.holds id))

end Consensus.EpbsGoldilocks

end
