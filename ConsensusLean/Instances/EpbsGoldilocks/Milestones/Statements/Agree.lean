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

/-- Growing-fault A1.1. On a valid collision-free run, compare the proposer's slot-start
tally with an actual cast that sees its proposal and agrees on the earlier beacon tree.
AC delivery is synchronous for the previous batch through the cast deadline. The voter is
honest at the cast and the proposer remains honest through both duties. Every FULL node of
the proposal walk has a ready payload at the voter by the cast.

On every cast voter opponents are a subset of proposer opponents; before the deadline the
ballot targets the honest proposal itself at PENDING. At the deadline opponents coincide.
For the deadline status comparison both sides must be ready on the same earlier payloads
and admit the same FULL nodes in their recorded domains. Discharging the two-way premise
on Healthy runs is an open sample-timing question. -/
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
  ∀ ap dp ay dy, qp.walkDomain = some (ap, dp) → qy.walkDomain = some (ay, dy) →
  let P := (Reads.atCut r p (i+1)).node.ac
  let Y := (Reads.atCut r y (j+1)).node.ac
  (∀ B ∈ qp.frame.tree, dp ⟨B.root,.full⟩ → ReadyPayload B Y.holds Y.sampled id) →
  (∀ B ∈ qp.frame.tree, B.slot ≤ s → opponents qy.frame qy.heads ⟨B.root,.pending⟩ ⊆
    opponents qp.frame C.acPayload.heads ⟨B.root,.pending⟩) ∧
  (qy.time < t + Δ → h.target = ⟨C.root,.pending⟩) ∧
  (qy.time = t + Δ →
    (∀ B ∈ qp.frame.tree, B.slot ≤ s → opponents qy.frame qy.heads ⟨B.root,.pending⟩ =
      opponents qp.frame C.acPayload.heads ⟨B.root,.pending⟩) ∧
    ((∀ B ∈ qp.frame.tree, B.slot ≤ s →
      (ReadyPayload B P.holds P.sampled id ↔ ReadyPayload B Y.holds Y.sampled id) ∧
      (dp ⟨B.root,.full⟩ ↔ dy ⟨B.root,.full⟩)) →
      ∃ ptc, qy.ptc = some ptc ∧ ∀ B ∈ qp.frame.tree, B.slot ≤ s →
        chooseStatus qp.frame ap (s+1) B C.acPayload.heads C.acPayload.payloads dp P.holds id =
        chooseStatus qy.frame ay (s+1) B qy.heads ptc dy Y.holds id))

end Consensus.EpbsGoldilocks

end
