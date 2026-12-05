module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.RefinedSubset
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Carrier
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Strict
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Lemmas.Model.Laws

/-! # The deadline cast of a held proposal's slot, the proposer's old tree included

As `SleepyRows/DeadlineCast.lean`, with the deadline replay's tree equality replaced by
inclusion and the walk-set condition on the caster's extra old blocks
(`deadline_walk_of_proposer_replay_of_subset`): a healthy run does not give equality, since a
faulty validator can show the caster alone a late block of an old slot. Inclusion and the
walk-set condition are read above both finalized blocks: the caster may have finalized a newer
block than the proposer. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The pre-cast locks of a cast witness** (`walkInput_of_head_cast_ptc_locks`): the witness
does not pool the cast's own ballot `h`, and each lock is a lock of the voter at the cut moved
down in the next cut's store (same slot, kind and expiry), or lies below a confirmation of a read
appended in the cast's event. -/
def CastLocks (r : (epbsSystem ep V).Run) (v : V) (j : Nat) (h : HeadVote (Fintype.card V))
    (A : State (Fintype.card V)) : Prop :=
  (∀ u, (h, u) ∉ A.heads) ∧ ∀ l ∈ A.locks,
    (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
      l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
    ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
      (∃ x, Compat.Confirms (Family.params (Reads.atCut r v j)) q' x ∧
        LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
      (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
        eraseBlock D = eraseBlock B) ∧
      ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads

theorem castLocks_iff {r : (epbsSystem ep V).Run} {v : V} {j : Nat}
    {h : HeadVote (Fintype.card V)} {A : State (Fintype.card V)} :
    CastLocks r v j h A ↔ (∀ u, (h, u) ∉ A.heads) ∧ ∀ l ∈ A.locks,
      (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
        l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
      ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
        (∃ x, Compat.Confirms (Family.params (Reads.atCut r v j)) q' x ∧
          LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
        (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
          eraseBlock D = eraseBlock B) ∧
        ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads :=
  Iff.rfl

/-- **The inputs of the deadline replay for a proposal `B` proposed at event `i`, at one cast**:
the honest deadline cast of `B`'s slot recorded by tally `q` of `y` at event `j`, with emitted
HEAD `h`, the proposer's old tree included in the caster's
(`deadline_walk_of_proposer_replay_of_subset`). -/
def DeadlineCastInputsAt (r : (epbsSystem ep V).Run) (i : Nat) (B : Beacon (Fintype.card V))
    (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)) : Prop :=
    let sp := Family.params (Reads.atCut r y j)
    B ∈ q.frame.tree ∧
    (∃ A, WalkInput sp q false A ∧ CastState r y j q h A ∧
        (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc ∧ CastLocks r y j h A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      sp.slot q.time = B.slot ∧ AC.uniqueProposal sp A q.frame B.slot B ∧
      A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
      (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
        (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) ∧
      ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
        ReadyPayload C A.holds (fun E => ∃ τ < q.time,
          (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) ∧
    ∃ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 ∧
      p ∈ Reads.talliesAt r (r.2.key B.proposer) i ∧ p.kind = .proposer ∧
      Goldilocks.FrameOK p.frame ∧ Goldilocks.FrameOK q.frame ∧
      (∀ X ∈ p.frame.tree, X.slot ≤ k →
        (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree) ∧
      (∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree →
        (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) →
        (∀ A, WalkInput sp q false A →
          (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
            (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
          Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (k + 1)) ≤
            A.targetStamp ⟨X.root, .pending⟩) ∧
        ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C) ∧
      (q.frame.F ∈ p.frame.tree →
        ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree, X.root = Y.root → X = Y) ∧
      (∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads) ∧
      (∀ R ∈ q.frame.tree, B.parent = some R.root → R ∈ q.frame.viableHeads) ∧
      (∀ X ∈ q.frame.viableHeads, X.slot ≤ k → q.frame.Anc X B → X ∈ p.frame.tree) ∧
      (∀ C ∈ q.frame.tree, C.slot < k → q.frame.Anc C B →
        (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F C) →
        ForkChoice.parentViable p.frame C → ForkChoice.parentViable q.frame C ∨
          q.heads.participants.card < 2 * q.heads.score (Extends q.frame ⟨C.root, .full⟩) true ∨
          q.heads.score (Extends q.frame ⟨C.root, .full⟩) true <
            q.heads.score (Extends q.frame ⟨C.root, .empty⟩) true) ∧
      p.heads.participants.card = q.heads.participants.card ∧
      (∀ Y ∈ p.frame.tree, Y.slot ≤ k →
        (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
        (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ s : Status,
          p.heads.score (Extends p.frame ⟨Y.root, s⟩) true =
            q.heads.score (Extends q.frame ⟨Y.root, s⟩) true) ∧
      (∃ (R : Beacon (Fintype.card V)) (u : Status), R ∈ q.frame.tree ∧ ChildBinds R B u) ∧
      ((AC.walk sp (eraseState (proposalRead ep r i (r.2.key B.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
        (∀ R ∈ p.frame.tree, ChildBinds R B .empty → R ∈ p.frame.viableHeads ∨
          ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) ∧
      B ∈ q.frame.viableHeads ∧
      let P := eraseState (proposalRead ep r i (r.2.key B.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
      ∀ A ap aq dp dq, WalkInput sp q false A →
        CastState r y j q h A →
        (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc → CastLocks r y j h A →
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
        p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
        (∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry →
          (∃ C ∈ q.frame.tree, C.root = l.target.root) →
          Extends q.frame l.target ⟨B.root, .pending⟩) ∧
        (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
          Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
          chooseStatus q.frame aq (sp.slot q.time) C q.heads
            (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
        (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
          Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
          let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
          (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
            q.heads.participants.card < 2 * score D) ∧
          ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
        (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
          chooseStatus q.frame aq (sp.slot q.time) C q.heads
            (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) ∧
        (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
          Extends p.frame ap ⟨C.root, .empty⟩ →
          Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
          dq ⟨C.root, .full⟩ → C.slot = k →
          directMajority C (AC.splitCount sp A q.frame (k + 1) false C) → dp ⟨C.root, .full⟩) ∧
        (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
          Extends p.frame ap ⟨C.root, .empty⟩ →
          Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
          dq ⟨C.root, .full⟩ → C.slot < k → OlderFullWins q.frame q.heads C →
          ReadyPayload C P.holds P.sampled id) ∧
        (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .full →
          Extends p.frame ap ⟨C.root, .full⟩ →
          Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
          dq ⟨C.root, .empty⟩ → dp ⟨C.root, .empty⟩) ∧
        (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
          t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) ∧
        (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v)

/-- **The inputs of the deadline replay for a proposal `B` proposed at event `i`**, at every
honest deadline cast of `B`'s slot (`DeadlineCastInputsAt`). -/
def DeadlineCastInputsSubset (r : (epbsSystem ep V).Run) (i : Nat) (B : Beacon (Fintype.card V)) :
    Prop :=
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    DeadlineCastInputsAt r i B y j q h

variable {r : (epbsSystem ep V).Run}

private theorem emitted_le_voted_atCut' (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {i j : Nat} (hij : i < j) (hj : j ≤ r.2.events.length)
    (ha : EmittedAt r a i) :
    (a.slot : Int) ≤ (Reads.atCut r (r.2.key a.signer) j).node.ac.voted := by
  obtain ⟨q, hq, ha, -⟩ := emittedAt_iff.mp ha
  have hmem : q ∈ (Reads.atCut r (r.2.key a.signer) (i + 1)).node.ac.tallies := by
    unfold Reads.talliesAt at hq
    exact List.mem_of_mem_take (List.mem_reverse.mp hq)
  have grow : ∀ k, i + 1 ≤ k → q ∈ (Reads.atCut r (r.2.key a.signer) k).node.ac.tallies := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hmem
    | succ k _ ih =>
      obtain ⟨qs, hqs, -⟩ := Compat.wMoved_iff.mp
        (wMoved_atCut_succ (r := r) (r.2.key a.signer) (j := k))
      rw [hqs]
      exact List.mem_append_right qs ih
  exact (Compat.emitOnce_iff.mp (emitOnce_atCut hv _ j hj)).2.1 q (grow j hij) a ha

/-- **The cast witness does not pool the cast's own ballot**, from its voting guard and pool
sources (the argument of `walkInput_of_head_cast_locks_own`): an authentic HEAD in the incoming
packet requires a strictly earlier release. -/
private theorem own_not_pooled (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hon : r.2.point.HonestAt v (r.2.cutTime (j + 1))) {A : State (Fintype.card V)}
    (hs : h.slot = (Family.params (Reads.atCut r v j)).slot q.time)
    (hne : A.voted ≠ ((Family.params (Reads.atCut r v j)).slot q.time : Int))
    (hlow : (Reads.atCut r v j).node.ac.voted ≤ A.voted)
    (hupp : A.voted ≤ ((Family.params (Reads.atCut r v j)).slot q.time : Int))
    (hsource : ∀ x ∈ A.heads, x ∈ (Reads.atCut r v j).node.ac.heads ∨
        (∃ o x', r.2.events[j]? = some (.deliver v o q.time) ∧ x' ∈ o.parts ∧
          x'.msg = .data (.ac (.head x.1)) ∧ Wire.authentic x' (.head x.1)) ∨
        (x.1.slot : Int) ≤ A.voted) :
    ∀ u, (h, u) ∉ A.heads := by
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hh
  have hj : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j + 1) = q.time := by
    simpa only [Model.Run.cutTime, he] using ht
  have hk := emitted_signer_key hv hq hh
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    j (j + 1) (Nat.le_succ j) hj
  have hhj : r.2.point.HonestAt (r.2.key h.signer) (r.2.cutTime j) := by
    rw [hk]
    exact fun hf => hon (r.2.faultyAt_mono hmono hf)
  have bound : ∀ {i}, i < j → EmittedAt r h i → (h.slot : Int) ≤ A.voted := by
    intro i hi hem
    have hle := emitted_le_voted_atCut' hv hi (Nat.le_of_succ_le hj) hem
    rw [hk] at hle
    exact hle.trans hlow
  intro u hu
  apply hne
  apply le_antisymm hupp
  rw [← hs]
  rcases hsource (h, u) hu with hold | ⟨o, x, hd, hx, hm, ha⟩ | hguard
  · obtain ⟨i, hi, hem⟩ := pool_ballot_emitted hv (Nat.le_of_succ_le hj) hold hhj
    exact bound hi hem
  · have hsig : r.2.signerOf x = some v := by
      have hAuth : x.auth = .signed h.signer (.c1 h.slot) := ha
      obtain ⟨auth, msg, parts⟩ := x
      change auth = _ at hAuth
      subst auth
      exact congrArg some hk
    have hv' : r.2.ExecutionValid := hv
    obtain ⟨i, t, hi, hsend, hrel⟩ := hv'.unforgeable j v o q.time hd x hx v hsig (hcut ▸ hon)
    exact (Family.released_head_le_voted r hv (Nat.le_of_succ_le hj) hi hsend hrel h hm ha).trans
      hlow
  · exact hguard

/-- **The cast witness of the subset replay**: the caster's actual walk input, keeping its
blocks (up to erasure) in the next cut (C-AC's `walkInput_of_head_cast_kept`), with the
proposal unique in it (`uniqueProposal_of_castReceipts`) and its FULL ancestors ready, given a
readiness supplier on every input that keeps the cut's payload receipts. -/
theorem castWitness_of_ready (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hMem : B ∈ q.frame.tree)
    (hReady : let L := (Reads.atCut r y j).node.ac
      ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
        (∀ x ∈ L.observations, x ∈ A.observations) →
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
          ReadyPayload C A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ A, WalkInput sp q false A ∧ CastState r y j q h A ∧
      (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc ∧ CastLocks r y j h A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      sp.slot q.time = B.slot ∧ AC.uniqueProposal sp A q.frame B.slot B ∧
      A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
      (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
        (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) ∧
      ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
        ReadyPayload C A.holds (fun E => ∃ τ < q.time,
          (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id := by
  obtain ⟨A, hpp, ⟨hLower, hk, hslot, htime, hjoin, hinj, hA, hH, hPtc, hB1, hB2, hEmit, hRec,
    hEnv, hObs, hDecl⟩, hKeep, hne, hlow, hupp, hsource, hLocks⟩ :=
    walkInput_of_head_cast_ptc_locks r hv hq hh
  have hOwn := own_not_pooled hv hq hh (by
    obtain ⟨e, he, het⟩ := cast_event r hv hq hh
    have hcut : r.2.cutTime (j + 1) = q.time := by simpa only [Run.cutTime, he] using het
    exact hcut ▸ hy) hslot hne hlow hupp hsource
  have hCS : CastState r y j q h A := castState_iff.mpr ⟨hLower, hk, hslot, htime, hjoin, hinj, hA,
    hH, hPtc, hB1, hB2, hEmit, hRec, hEnv, hObs, hDecl⟩
  obtain ⟨e, he, het⟩ := cast_event r hv hq hh
  have hj : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j + 1) = q.time := by simpa only [Run.cutTime, he] using het
  have hProposal := uniqueProposal_of_castReceipts (j := j + 1) hv hB hj (hcut.symm ▸ hy)
    (hcut.trans ht).le hRec hMem
  exact ⟨A, hA, hCS, hpp, castLocks_iff.mpr ⟨hOwn, hLocks⟩, hEmit, hslot.symm.trans hs, hProposal,
    hPtc, hKeep,
    hReady A hLower.2.2.1 hLower.2.2.2⟩

/-- **The deadline replay inputs at one cast from their non-routine parts.** The proposer's
tally comes from the proposal (`proposed_parent_status`), both frames are well formed (lane B's
`deadline_cast_frame_ok`, `deadline_proposer_frame_ok`), and the proposal's binding parent is
its parent in the caster's frame: the proposer's finalized block, of an old slot, is shared,
so the proposal is not the caster's finalized block. -/
theorem deadlineCastInputsAt_of_parts (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hpos : 0 < B.slot)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hs : h.slot = B.slot)
    (hparts :
      let sp := Family.params (Reads.atCut r y j)
      B ∈ q.frame.tree ∧
    (∃ A, WalkInput sp q false A ∧ CastState r y j q h A ∧
        (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc ∧ CastLocks r y j h A ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
        sp.slot q.time = B.slot ∧ AC.uniqueProposal sp A q.frame B.slot B ∧
        A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) ∧
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
          ReadyPayload C A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) ∧
      ∀ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 →
        p ∈ Reads.talliesAt r (r.2.key B.proposer) i → p.kind = .proposer →
        (∀ X ∈ p.frame.tree, X.slot ≤ k →
          (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree) ∧
        (∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree →
          (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) →
          (∀ A, WalkInput sp q false A →
            (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
              (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
            Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (k + 1)) ≤
              A.targetStamp ⟨X.root, .pending⟩) ∧
          ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C) ∧
        (q.frame.F ∈ p.frame.tree →
          ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree, X.root = Y.root → X = Y) ∧
        (∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads) ∧
        (∀ R ∈ q.frame.tree, B.parent = some R.root → R ∈ q.frame.viableHeads) ∧
        (∀ X ∈ q.frame.viableHeads, X.slot ≤ k → q.frame.Anc X B → X ∈ p.frame.tree) ∧
        (∀ C ∈ q.frame.tree, C.slot < k → q.frame.Anc C B →
          (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F C) →
          ForkChoice.parentViable p.frame C → ForkChoice.parentViable q.frame C ∨
            q.heads.participants.card < 2 * q.heads.score (Extends q.frame ⟨C.root, .full⟩) true ∨
            q.heads.score (Extends q.frame ⟨C.root, .full⟩) true <
              q.heads.score (Extends q.frame ⟨C.root, .empty⟩) true) ∧
        p.heads.participants.card = q.heads.participants.card ∧
        (∀ Y ∈ p.frame.tree, Y.slot ≤ k →
          (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
          (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ s : Status,
            p.heads.score (Extends p.frame ⟨Y.root, s⟩) true =
              q.heads.score (Extends q.frame ⟨Y.root, s⟩) true) ∧
        ((AC.walk sp (eraseState (proposalRead ep r i (r.2.key B.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
          (∀ R ∈ p.frame.tree, ChildBinds R B .empty → R ∈ p.frame.viableHeads ∨
            ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) ∧
        B ∈ q.frame.viableHeads ∧
        let P := eraseState (proposalRead ep r i (r.2.key B.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
        ∀ A ap aq dp dq, WalkInput sp q false A →
          CastState r y j q h A →
          (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc → CastLocks r y j h A →
          (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
            (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
          p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
          (∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry →
            (∃ C ∈ q.frame.tree, C.root = l.target.root) →
            Extends q.frame l.target ⟨B.root, .pending⟩) ∧
          (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
            Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
            chooseStatus q.frame aq (sp.slot q.time) C q.heads
              (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
          (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
            Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
            let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
            (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
              q.heads.participants.card < 2 * score D) ∧
            ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
          (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
            chooseStatus q.frame aq (sp.slot q.time) C q.heads
              (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame ap ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
            dq ⟨C.root, .full⟩ → C.slot = k →
            directMajority C (AC.splitCount sp A q.frame (k + 1) false C) → dp ⟨C.root, .full⟩) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame ap ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
            dq ⟨C.root, .full⟩ → C.slot < k → OlderFullWins q.frame q.heads C →
            ReadyPayload C P.holds P.sampled id) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .full →
            Extends p.frame ap ⟨C.root, .full⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
            dq ⟨C.root, .empty⟩ → dp ⟨C.root, .empty⟩) ∧
          (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
            t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) ∧
          (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v)) :
    DeadlineCastInputsAt r i B y j q h := by
  obtain ⟨hMem, hReady, hrest⟩ := hparts
  obtain ⟨k, hk⟩ : ∃ k, B.slot = k + 1 := ⟨B.slot - 1, by omega⟩
  obtain ⟨L, -, p, hp, hpk, -⟩ := proposed_parent_status r hB.1 hpos
  have hFP := deadline_proposer_frame_ok hk hB hp hpk
  have hFQ := deadline_cast_frame_ok hv hq hh
  obtain ⟨hSub, hExtra, hRootPQ, hViable, hParentV, hParV, hOlder, hCard, hScore, hResolved, hBV,
    hImp⟩ :=
    hrest k p hk hp hpk
  obtain ⟨ev, hev, -⟩ := cast_event r hv hq hh
  have hj := (List.getElem?_eq_some_iff.mp hev).1
  have hCastBound : BoundTree q.frame.tree := by
    have hKeep := (tally_frame_retained r.2 hv y j hj q hq).2
    have hBound := boundTree_erase
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
    exact boundTree_iff.mpr fun C hC D hD => boundTree_iff.mp hBound C (hKeep hC) D (hKeep hD)
  obtain ⟨-, hpFrame, -, -, -, -⟩ := proposed_read_walk r hk hB.1 hp hpk
  have hTick : r.2.events[i]? = some (Model.Event.tick (r.2.key B.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))) := by simpa only [hk] using hB.1.1
  obtain ⟨hSlot, -⟩ := Family.lockSlot_proposalRead r hv rfl hTick
  have hFs : p.frame.F.slot ≤ k := by
    have hF := hFP.rooted.1
    rw [hpFrame] at hF ⊢
    obtain ⟨F, hF, hEq⟩ := hF
    rw [← hEq]
    exact (AC.lockSlot_iff.mp hSlot).1 F hF.1
  -- the caster's finalized block is of an old slot, so it is not the proposal
  have hqFs : q.frame.F.slot ≤ k := by
    by_cases hqF : q.frame.F ∈ p.frame.tree
    · rw [hpFrame] at hqF
      obtain ⟨F, hF, hEq⟩ := hqF
      rw [← hEq]
      exact (AC.lockSlot_iff.mp hSlot).1 F hF.1
    · have hFq := hSub _ hFP.rooted.1 hFs fun h => (hqF h).elim
      exact (Goldilocks.Anc.slot_le hFQ.coherent (hFQ.rooted.2 p.frame.F hFq)).1.trans hFs
  have hNotFinal : B ≠ q.frame.F := by intro he; rw [← he, hk] at hqFs; omega
  obtain ⟨R, hR, u, hBind⟩ : ∃ R ∈ q.frame.tree, ∃ u, ChildBinds R B u := by
    rcases Relation.ReflTransGen.cases_tail (hFQ.rooted.2 B hMem) with he | ⟨R, _, hEdge⟩
    · exact (hNotFinal he).elim
    · obtain ⟨hR, _, hPar⟩ := hEdge
      obtain ⟨u, hBind⟩ := boundTree_iff.mp hCastBound B hMem R hR hPar
      exact ⟨R, hR, u, hBind⟩
  exact ⟨hMem, hReady, k, p, hk, hp, hpk, hFP, hFQ, hSub, hExtra, hRootPQ, hViable, hParentV,
    hParV, hOlder, hCard, hScore, ⟨R, u, hR, hBind⟩, hResolved, hBV, hImp⟩

/-- **The deadline replay inputs from their non-routine parts**, at every cast
(`deadlineCastInputsAt_of_parts`). The proposer's tally comes
from the proposal (`proposed_parent_status`), both frames are well formed (lane B's
`deadline_cast_frame_ok`, `deadline_proposer_frame_ok`), and the proposal's binding parent is
its parent in the caster's frame: the proposer's finalized block, of an old slot, is shared,
so the proposal is not the caster's finalized block. -/
theorem deadlineCastInputsSubset_of_parts (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hpos : 0 < B.slot)
    (hparts : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
      q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      let sp := Family.params (Reads.atCut r y j)
      B ∈ q.frame.tree ∧
    (∃ A, WalkInput sp q false A ∧ CastState r y j q h A ∧
        (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc ∧ CastLocks r y j h A ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
        sp.slot q.time = B.slot ∧ AC.uniqueProposal sp A q.frame B.slot B ∧
        A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) ∧
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
          ReadyPayload C A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) ∧
      ∀ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 →
        p ∈ Reads.talliesAt r (r.2.key B.proposer) i → p.kind = .proposer →
        (∀ X ∈ p.frame.tree, X.slot ≤ k →
          (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree) ∧
        (∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree →
          (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) →
          (∀ A, WalkInput sp q false A →
            (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
              (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
            Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (k + 1)) ≤
              A.targetStamp ⟨X.root, .pending⟩) ∧
          ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C) ∧
        (q.frame.F ∈ p.frame.tree →
          ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree, X.root = Y.root → X = Y) ∧
        (∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads) ∧
        (∀ R ∈ q.frame.tree, B.parent = some R.root → R ∈ q.frame.viableHeads) ∧
        (∀ X ∈ q.frame.viableHeads, X.slot ≤ k → q.frame.Anc X B → X ∈ p.frame.tree) ∧
        (∀ C ∈ q.frame.tree, C.slot < k → q.frame.Anc C B →
          (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F C) →
          ForkChoice.parentViable p.frame C → ForkChoice.parentViable q.frame C ∨
            q.heads.participants.card < 2 * q.heads.score (Extends q.frame ⟨C.root, .full⟩) true ∨
            q.heads.score (Extends q.frame ⟨C.root, .full⟩) true <
              q.heads.score (Extends q.frame ⟨C.root, .empty⟩) true) ∧
        p.heads.participants.card = q.heads.participants.card ∧
        (∀ Y ∈ p.frame.tree, Y.slot ≤ k →
          (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
          (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ s : Status,
            p.heads.score (Extends p.frame ⟨Y.root, s⟩) true =
              q.heads.score (Extends q.frame ⟨Y.root, s⟩) true) ∧
        ((AC.walk sp (eraseState (proposalRead ep r i (r.2.key B.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
          (∀ R ∈ p.frame.tree, ChildBinds R B .empty → R ∈ p.frame.viableHeads ∨
            ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) ∧
        B ∈ q.frame.viableHeads ∧
        let P := eraseState (proposalRead ep r i (r.2.key B.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
        ∀ A ap aq dp dq, WalkInput sp q false A →
          CastState r y j q h A →
          (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc → CastLocks r y j h A →
          (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
            (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
          p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
          (∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry →
            (∃ C ∈ q.frame.tree, C.root = l.target.root) →
            Extends q.frame l.target ⟨B.root, .pending⟩) ∧
          (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
            Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
            chooseStatus q.frame aq (sp.slot q.time) C q.heads
              (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
          (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
            Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
            let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
            (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
              q.heads.participants.card < 2 * score D) ∧
            ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
          (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
            chooseStatus q.frame aq (sp.slot q.time) C q.heads
              (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame ap ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
            dq ⟨C.root, .full⟩ → C.slot = k →
            directMajority C (AC.splitCount sp A q.frame (k + 1) false C) → dp ⟨C.root, .full⟩) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame ap ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
            dq ⟨C.root, .full⟩ → C.slot < k → OlderFullWins q.frame q.heads C →
            ReadyPayload C P.holds P.sampled id) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .full →
            Extends p.frame ap ⟨C.root, .full⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
            dq ⟨C.root, .empty⟩ → dp ⟨C.root, .empty⟩) ∧
          (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
            t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) ∧
          (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v)) :
    DeadlineCastInputsSubset r i B :=
  fun y j q h hq hh hs ht hy =>
    deadlineCastInputsAt_of_parts hv hB hpos hq hh hs (hparts y j q h hq hh hs ht hy)

/-- **A deadline HEAD of an honest proposal's slot targets its PENDING node, and the proposal
is a block the caster holds after the cast**, given the subset-form replay inputs at this cast. -/
theorem deadline_cast_target_of_at (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hin : DeadlineCastInputsAt r i B y j q h) :
    h.target = ⟨B.root, .pending⟩ ∧
      ∃ T ∈ (Reads.atCut r y (j + 1)).node.fg.tree, T.root = B.root ∧ T.slot = B.slot := by
  obtain ⟨hMem, hCast, k, p, hBs, hp, hpk, hFP, hFQ, hSub, hExtra, hRootPQ, hViable, hParentV,
    hParV, hOlder, hCard, hScore, ⟨R, u, hR, hBind⟩, hResolved, hBV, hImp⟩ := hin
  obtain ⟨A', hA', hCS, hPL, hCL, hCast⟩ := hCast
  have hKeepA : ∀ e ∈ A'.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
      (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks := hCast.2.2.2.2.1
  obtain ⟨ap, aq, dp, dq, -, hPd, hQd, -, hRes⟩ :=
    deadline_walk_of_proposer_replay_of_subset hv hB hBs hp hpk hq hh hs ht hMem
      ⟨hA', hCast⟩ hFP hFQ hSub hExtra hRootPQ hViable hParentV hParV hOlder hCard hScore hR hBind
      hResolved
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hImp A' ap aq dp dq hA' hCS hPL hCL hKeepA hPd hQd
  refine ⟨(hRes hBV h2 h3 h4 h5 h6 h7 h8 h9 h10).2, ?_⟩
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  obtain ⟨D, hD, hDB⟩ := (tally_frame_retained r.2 hv y j hjl q hq).2 hMem
  subst hDB
  exact ⟨D, hD, rfl, rfl⟩

/-- **A deadline HEAD of an honest proposal's slot targets its PENDING node, and the proposal
is a block the caster holds after the cast**, given the subset-form replay inputs. -/
theorem deadline_cast_target_of_subset (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hin : DeadlineCastInputsSubset r i B)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time) :
    h.target = ⟨B.root, .pending⟩ ∧
      ∃ T ∈ (Reads.atCut r y (j + 1)).node.fg.tree, T.root = B.root ∧ T.slot = B.slot :=
  deadline_cast_target_of_at hv hB hq hh hs ht (hin y j q h hq hh hs ht hy)

/-- **The proposer's read frame holds honest blocks**: it is the erased store of the proposer,
honest at the proposal. -/
theorem deadline_proposer_frame_honest (hv : (epbsSystem ep V).Valid r) {i k : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer) : p.frame.tree ⊆ HonestBlocks r := by
  have hev := hB.1.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hti : evtTime r i = 4 * r.1.ΔAC * (B.slot : Int) := evtTime_of_getElem hev
  have hvh : r.2.point.HonestAt (r.2.key B.proposer) (r.2.cutTime i) :=
    honestAt_of_le ((cutTime_le hv (Nat.le_succ i) hil).trans (by
      change evtTime r i ≤ _
      rw [hti]; change _ ≤ 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC; linarith [r.1.ΔAC_pos]))
      hB.2
  obtain ⟨-, hfr, -, -, -, -⟩ := proposed_read_walk r hk hB.1 hp hpk
  have hpf : p.frame = eraseFrame (Reads.atCut r (r.2.key B.proposer) i).node.fg.toFrame := by
    rw [hfr]
    change eraseFrame (proposalRead ep r i (r.2.key B.proposer)
      (slotStart r (k + 1))).node.fg.toFrame = _
    rw [proposalRead_fg_eq_atCut r (r.2.key B.proposer) i k]
  intro X hX
  rw [hpf] at hX
  obtain ⟨X0, hX0, rfl⟩ := hX
  exact (store_honest_erased hv ⟨hil.le, hvh⟩ hX0.1).1

/-- **The proposer's and an honest caster's frames agree on roots** on an excuse-free run: both
are erased honest stores, and honest blocks are determined by their roots
(`honestBlocks_root_inj`). -/
theorem deadline_frames_root_inj (hclean : CleanRun r) {i k : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hy : r.2.point.HonestAt y q.time) :
    ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree, X.root = Y.root → X = Y := by
  have hv := hclean.1
  have hinj := honestBlocks_root_inj hclean
  -- the caster's frame: erased blocks of its store after the cast
  obtain ⟨ev, hevj, -⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
  obtain ⟨hqt, hqsub⟩ := tally_frame_retained r.2 hv y j hjl q hq
  have hQ : q.frame.tree ⊆ HonestBlocks r := by
    intro Z hZ
    obtain ⟨Z0, hZ0, rfl⟩ := hqsub hZ
    exact (store_honest_erased hv ⟨hjl, hqt ▸ hy⟩ hZ0).1
  have hP := deadline_proposer_frame_honest hv hB hk hp hpk
  exact fun X hX Y hY hr => hinj (hP hX) (hQ hY) hr

/-- **A proposer block above the caster's finalized block is in an honest deadline cast frame
of the proposal's slot**, in a healthy run served through the cast: the proposer accepted it
before the proposal, so block service delivers it to the caster's store by the cast. -/
theorem proposerBlock_mem_cast_frame {g z : Time} (hh : HealthyRun r g) (hnet : NetService r g z)
    {i k : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    (hg : max g 0 ≤ slotStart r B.slot) {p : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i) (hpk : p.kind = .proposer)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh' : q.emittedHead = some h)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z) {X : Beacon (Fintype.card V)} (hX : X ∈ p.frame.tree)
    (hXF : Goldilocks.Anc (HonestBlocks r) q.frame.F X) : X ∈ q.frame.tree := by
  have hv := hh.1.1
  -- the proposer's frame is its erased store at the proposal's cut
  have hev := hB.1.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hti : evtTime r i = 4 * r.1.ΔAC * (B.slot : Int) := evtTime_of_getElem hev
  have hvi (t : Time) (htle : t ≤ evtTime r i) : r.2.point.HonestAt (r.2.key B.proposer) t :=
    honestAt_of_le (htle.trans (by
      rw [hti]; change _ ≤ 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC; linarith [r.1.ΔAC_pos])) hB.2
  obtain ⟨-, hfr, -, -, -, -⟩ := proposed_read_walk r hk hB.1 hp hpk
  have hpf : p.frame = eraseFrame (Reads.atCut r (r.2.key B.proposer) i).node.fg.toFrame := by
    rw [hfr]
    change eraseFrame (proposalRead ep r i (r.2.key B.proposer)
      (slotStart r (k + 1))).node.fg.toFrame = _
    rw [proposalRead_fg_eq_atCut r (r.2.key B.proposer) i k]
  rw [hpf] at hX
  obtain ⟨X0, hX0, rfl⟩ := hX
  have hE := (store_honest_erased hv ⟨hil.le, hvi _ (cutTime_le hv (Nat.le_succ i) hil)⟩ hX0.1).2
  erw [hE] at hXF ⊢
  -- the caster's frame is its erased call store
  obtain ⟨p', e, ℓ, hpe, -, -, hf⟩ := cast_call_store hv hq hh'
  have hp' := (List.getElem?_eq_some_iff.mp hpe).1
  obtain ⟨ev, hevj, het⟩ := cast_event r hv hq hh'
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
  have hjt : evtTime r j = q.time := (Family.evtTime_of hevj).trans het
  have hjy : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  set st := fgBeforeCall r y j p' with hst
  have hsubH := fgBeforeCall_honestBlocks hv (p := p') (isCall_of_log_index hp').1 hjy
  have hstF : st.F ∈ st.tree :=
    (Goldilocks.Store.cache_invariants _ _ _ st (reachable_fgBeforeCall (r := r) y j p')).1
  have hEF : eraseBlock st.F = st.F :=
    (store_honest_erased hv ⟨hjl, (tally_frame_retained r.2 hv y j hjl q hq).1 ▸ hy⟩
      ((fgBeforeCall_tree_bounds (r := r) y j p').2 hstF)).2
  have hqF : q.frame.F = st.F := by rw [hf]; exact hEF
  rw [hqF] at hXF
  have hreach := reachable_fgBeforeCall (r := r) y j p'
  have hcoh := honestBlocks_coherent hh.1
  rw [hf]
  rcases held_atCut_source (r := r) (r.2.key B.proposer) i hX0.1 with hgen | ⟨k0, hk0, hacc⟩
  · rcases hXF.cases_tail with heq | ⟨Y, -, hYX⟩
    · rw [heq]
      exact ⟨st.F, ⟨hstF, .refl⟩, hEF⟩
    · exact absurd hYX.2.2 (by rw [hgen]; simp [Goldilocks.Params.genesisBlock])
  · have hk0t : evtTime r k0 ≤ evtTime r i := evtTime_mono hv hk0.le hil
    have hdl : deadline r y j (max (evtTime r k0) g) r.1.ΔAC ≤ evtTime r j := by
      have hd := Family.deadline_le (r := r) (y := y) (k := j) (τ := max (evtTime r k0) g)
        (δ := r.1.ΔAC) (S := max g 0) (fun j' _ hj' => by
          obtain ⟨t, ht'⟩ := Family.restart_event hv hj'
          rw [Family.evtTime_of ht']
          exact restart_event_le_gst_of_healthy hv hh.2.2 (List.mem_of_getElem? ht'))
      have hm : max (max (evtTime r k0) g) (max g 0) ≤ slotStart r B.slot := by
        refine max_le (max_le ?_ ((le_max_left g 0).trans hg)) hg
        rw [← Proposed.evtTime_eq_slotStart hB.1]
        exact hk0t
      rw [hjt, ht]
      linarith
    obtain ⟨hsub0, hF0⟩ := fgBeforeCall_mono (r := r) y j (Nat.zero_le p')
    have hfl0 : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F X0 :=
      (Goldilocks.Anc.mono hsubH hF0).trans hXF
    have hBst := held_at_close_of_served_block hnet (hvi _ hk0t) (Or.inl hacc) hjy hp'
      (hjt ▸ hz) hdl hfl0
    exact ⟨X0, ⟨hBst, ProtocolBlocks.anc_of_anc_universe hreach hcoh hsubH hXF hBst⟩, hE⟩

/-- **The proposer's old tree above the caster's finalized block is in an honest deadline cast
frame** (the inclusion input of the subset replay, guarded above both finalized blocks), in a
healthy run served through the cast. When the caster's finalized block is not in the proposer's
tree, the input `hLag` places it below the proposer's finalized block among the honest blocks. -/
theorem deadline_sub_cast {g z : Time} (hh : HealthyRun r g) (hnet : NetService r g z)
    {i k : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    (hg : max g 0 ≤ slotStart r B.slot) {p : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i) (hpk : p.kind = .proposer)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh' : q.emittedHead = some h)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z)
    (hLag : q.frame.F ∉ p.frame.tree →
      Goldilocks.Anc (HonestBlocks r) q.frame.F p.frame.F) :
    ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree := by
  intro X hX _ hguard
  have hPH := deadline_proposer_frame_honest hh.1.1 hB hk hp hpk
  refine proposerBlock_mem_cast_frame hh hnet hB hk hg hp hpk hq hh' ht hy hz hX ?_
  by_cases hqF : q.frame.F ∈ p.frame.tree
  · exact Goldilocks.Anc.mono hPH (hguard hqF)
  · exact (hLag hqF).trans (Goldilocks.Anc.mono hPH
      ((deadline_proposer_frame_ok hk hB hp hpk).rooted.2 X hX))

/-- **An honest deadline cast frame of the proposal's slot does not finalize the proposal**:
the finalizer of a non-genesis finalized block strictly extends it (`F_lt_finalizer`), and the
cast frame holds no block above the proposal's slot. -/
theorem proposal_ne_cast_F (hv : (epbsSystem ep V).Valid r) {B : Beacon (Fintype.card V)}
    (hpos : 0 < B.slot) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hs : h.slot = B.slot) : B ≠ q.frame.F := by
  intro hBF
  obtain ⟨p', e, ℓ, -, -, -, hf⟩ := cast_call_store hv hq hh
  set st := fgBeforeCall r y j p'
  have hreach := reachable_fgBeforeCall (r := r) y j p'
  have hFs : st.F.slot = B.slot := by rw [hBF, hf]; rfl
  by_cases hg : st.F = (Family.params (Reads.atCut r y j)).toParams.genesisBlock
      (epbsAC (Family.params (Reads.atCut r y j))).genesisPayload
  · rw [hg] at hFs
    exact absurd hFs (by simp [Goldilocks.Params.genesisBlock]; omega)
  obtain ⟨C, hC, -, hFC, hne⟩ := ProtocolBlocks.F_lt_finalizer hreach hg
  have hlt : st.F.slot < C.slot :=
    (Goldilocks.Anc.slot_le (Goldilocks.Store.accepted_tree _ _ _ st hreach).2.1 hFC).2 hne
  have hle := cast_frame_slot_le hv hq hh (eraseBlock C) (by rw [hf]; exact ⟨C, ⟨hC, hFC⟩, rfl⟩)
  change C.slot ≤ h.slot at hle
  omega

/-- **The lag floor of the subset replay**: when the caster's finalized block is not in the
proposer's tree, it lies below the proposer's finalized block among the honest blocks. Both are
honest ancestors of the proposal through the proposer's walk tip; a caster's finalized block
strictly above the proposer's would be an ancestor of the tip, hence in the proposer's tree. -/
theorem deadline_cast_lag_floor (hclean : CleanRun r) {i k : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hs : h.slot = B.slot) (hy : r.2.point.HonestAt y q.time)
    (hBq : B ∈ q.frame.tree) :
    q.frame.F ∉ p.frame.tree → Goldilocks.Anc (HonestBlocks r) q.frame.F p.frame.F := by
  intro hqF
  have hv := hclean.1
  let sp := Family.params (Reads.atCut r y j)
  let P := eraseState (proposalRead ep r i (r.2.key B.proposer)
    (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
  have hcoh := honestBlocks_coherent hclean
  have hFP := deadline_proposer_frame_ok hk hB hp hpk
  have hFQ := deadline_cast_frame_ok hv hq hh
  have hPH := deadline_proposer_frame_honest hv hB hk hp hpk
  obtain ⟨ev, hevj, -⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
  obtain ⟨hqt, hqsub⟩ := tally_frame_retained r.2 hv y j hjl q hq
  have hQH : q.frame.tree ⊆ HonestBlocks r := by
    intro Z hZ
    obtain ⟨Z0, hZ0, rfl⟩ := hqsub hZ
    exact (store_honest_erased hv ⟨hjl, hqt ▸ hy⟩ hZ0).1
  -- the proposer's walk tip is the proposal's parent
  have hP : WalkInput sp p true P := proposed_read_walkInput r hk hB.1 hp hpk
  obtain ⟨-, hpFrame, hpTime, hNone, hPar, -⟩ := proposed_read_walk r hk hB.1 hp hpk
  have he : {p with emittedHead := none} = p := by cases p; simp_all
  have hw := hP.trans (congrArg (· :: P.tallies) he)
  have hParent : B.parent = some (AC.walk sp P p.frame p.time true).2.2.head.root := by
    simpa only [hpTime, hpFrame] using hPar
  obtain ⟨a, d, hd⟩ := recorded_domain_exists hP
  obtain ⟨S, hS, hHead, -, -⟩ := proposer_walk_tip_status sp P p.frame p.time
    hFP.coherent.1 hFP.rooted.1 hw hd
  rw [hHead] at hParent
  have hSB : Goldilocks.ParentIn (HonestBlocks r) S B := ⟨hPH hS, hQH hBq, hParent⟩
  have hpB := (Goldilocks.Anc.mono hPH (hFP.rooted.2 S hS)).tail hSB
  have hqB := Goldilocks.Anc.mono hQH (hFQ.rooted.2 B hBq)
  rcases Goldilocks.Anc.total hcoh hqB hpB with h1 | h2
  · exact h1
  exfalso
  rcases hqB.cases_tail with heq | ⟨Y, hqY, hYB⟩
  · exact proposal_ne_cast_F hv (by omega) hq hh hs heq
  obtain rfl : Y = S := hcoh.1 hYB.1 hSB.1 (Option.some.inj (hYB.2.2.symm.trans hSB.2.2))
  -- an honest ancestor of a proposer block above the proposer's floor is a proposer block
  have key : ∀ Z, Goldilocks.Anc (HonestBlocks r) q.frame.F Z → Z ∈ p.frame.tree →
      q.frame.F ∈ p.frame.tree := by
    intro Z hZ
    induction hZ with
    | refl => exact id
    | @tail Y' Z _ hY'Z ih =>
      intro hZp
      rcases (hFP.rooted.2 Z hZp).cases_tail with hFZ | ⟨Z', _, hZ'Z⟩
      · subst hFZ
        have := (Goldilocks.Anc.slot_le hcoh (h2.trans (by assumption))).1
        have := hcoh.2 _ hY'Z.1 _ hY'Z.2.1 hY'Z.2.2
        omega
      · obtain rfl : Y' = Z' := hcoh.1 hY'Z.1 (hPH hZ'Z.1)
          (Option.some.inj (hY'Z.2.2.symm.trans hZ'Z.2.2))
        exact ih hZ'Z.1
  exact hqF (key Y hqY hS)

/-- **The guarded inclusion conjunct of the subset replay, supplied** in a healthy run served
through the cast: `deadline_sub_cast` with the lag floor `deadline_cast_lag_floor`. -/
theorem deadline_sub_cast_of_served {g z : Time} (hh : HealthyRun r g) (hnet : NetService r g z)
    {i k : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    (hg : max g 0 ≤ slotStart r B.slot) {p : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i) (hpk : p.kind = .proposer)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh' : q.emittedHead = some h) (hs : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z) (hBq : B ∈ q.frame.tree) :
    ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree :=
  deadline_sub_cast hh hnet hB hk hg hp hpk hq hh' ht hy hz
    (deadline_cast_lag_floor hh.1 hB hk hp hpk hq hh' hs hy hBq)

/-- **The older-split condition of the subset replay inside a frame window.** When both the
proposer's read (at `ts(B.slot)`) and the honest deadline cast (at `ts(B.slot) + Δ`) lie in a
frame window, a parent viable at the proposer is viable at the caster: the window pins the
viability inputs at both call stores (`isViable_transfer_of_frameWindow`), and the parent is
shared, by root injectivity, unless the line node is the caster's finalized block. In that case
the parent, viable at the proposer, would lie above the caster's finalized block
(`floor_anc_of_frameWindow`), which is its child. -/
theorem deadline_older_of_frameWindow (hclean : CleanRun r) {lo hi : Time} {M : Nat}
    {top : Prop} {J : Beacon (Fintype.card V)} (hwindow : FrameWindow r lo hi M top J)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {i k : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (ht : q.time = slotStart r B.slot + r.1.ΔAC)
    (hy : r.2.point.HonestAt y q.time) (hlo : lo ≤ slotStart r B.slot)
    (hhi : slotStart r B.slot + r.1.ΔAC ≤ hi) :
    ∀ C ∈ q.frame.tree, ForkChoice.parentViable p.frame C → ForkChoice.parentViable q.frame C := by
  have hv := hclean.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := honestBlocks_coherent hclean
  have hFQ := deadline_cast_frame_ok hv hq hh
  -- the proposer's read is a call store of the proposal event
  have hpos : 0 < B.slot := by omega
  obtain ⟨pp, e0, hpe0, -, -, hpst⟩ := proposal_call_logged hB.1 hpos
  have hpp := (List.getElem?_eq_some_iff.mp hpe0).1
  obtain ⟨-, hfr, -, -, -, -⟩ := proposed_read_walk r hk hB.1 hp hpk
  have hpf : p.frame = eraseFrame (fgBeforeCall r (r.2.key B.proposer) i pp).toFrame := by
    rw [hfr]
    change eraseFrame (proposalRead ep r i (r.2.key B.proposer)
      (slotStart r (k + 1))).node.fg.toFrame = _
    rw [← hk, ← hpst]
  have hit : evtTime r i = slotStart r B.slot := Proposed.evtTime_eq_slotStart hB.1
  have hvi : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := fun hf =>
    hB.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  have hsP := fgBeforeCall_honestBlocks hv (p := pp) (isCall_of_log_index hpp).1 hvi
  -- the caster's read is its call store at the cast
  obtain ⟨p', e, ℓ, hpe, -, -, hf⟩ := cast_call_store hv hq hh
  have hp' := (List.getElem?_eq_some_iff.mp hpe).1
  obtain ⟨ev, hevj, het⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
  have hjt : evtTime r j = q.time := (Family.evtTime_of hevj).trans het
  have hjy : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  have hsQ := fgBeforeCall_honestBlocks hv (p := p') (isCall_of_log_index hp').1 hjy
  have hix : lo ≤ evtTime r i := hit ▸ hlo
  have hih : evtTime r i ≤ hi := by rw [hit]; linarith only [hhi, hΔ]
  have hjx : lo ≤ evtTime r j := by rw [hjt, ht]; linarith only [hlo, hΔ]
  have hjh : evtTime r j ≤ hi := by rw [hjt, ht]; exact hhi
  -- call-store blocks are their erasures
  have hEq {X : Beacon (Fintype.card V)} (hX : X ∈ (fgBeforeCall r y j p').tree) :
      eraseBlock X = X :=
    (store_honest_erased hv ⟨hjl, (tally_frame_retained r.2 hv y j hjl q hq).1 ▸ hy⟩
      ((fgBeforeCall_tree_bounds (r := r) y j p').2 hX)).2
  intro C hC ⟨P, hPv, hpar⟩
  rw [hpf] at hPv
  obtain ⟨P0, ⟨hP0t, -, hP0V⟩, rfl⟩ := hPv
  have hP0H := hsP hP0t
  change C.parent = some P0.root at hpar
  have hCH : C ∈ HonestBlocks r := by
    rw [hf] at hC
    obtain ⟨C0, ⟨hC0, -⟩, rfl⟩ := hC
    erw [hEq hC0]
    exact hsQ hC0
  have hqF : q.frame.F = (fgBeforeCall r y j p').F := by
    rw [hf]
    exact hEq (Goldilocks.Store.cache_invariants _ _ _ _
      (reachable_fgBeforeCall (r := r) y j p')).1
  rcases (hFQ.rooted.2 C hC).cases_tail with hCF | ⟨P', _, hP'C⟩
  · -- the parent would lie above the caster's finalized block, its child
    exfalso
    have hfl := floor_anc_of_frameWindow hwindow hclean hpp hp' hvi hjy hix hih hjx hjh hP0t
      hP0V hmargin
    rw [← hqF, ← hCF] at hfl
    have h1 := (Goldilocks.Anc.slot_le hcoh hfl).1
    have h2 := hcoh.2 P0 hP0H C hCH hpar
    omega
  -- the shared parent: viability transfers between the window's call stores
  have hP'q := hP'C.1
  rw [hf] at hP'q
  obtain ⟨P1, ⟨hP1t, hP1F⟩, hP1e⟩ := hP'q
  erw [hEq hP1t] at hP1e
  subst hP1e
  obtain rfl : P0 = P1 := hcoh.1 hP0H (hsQ hP1t) (Option.some.inj (hpar.symm.trans hP'C.2.2))
  have hV := isViable_transfer_of_frameWindow hwindow hclean hpp hp' hvi hjy hix hih hjx hjh
    hP0t hP1t hP0V
  refine ⟨P0, ?_, hpar⟩
  rw [hf]
  exact ⟨P0, ⟨hP1t, hP1F, hV⟩, hEq hP1t⟩

end Consensus.EpbsGoldilocks

end
