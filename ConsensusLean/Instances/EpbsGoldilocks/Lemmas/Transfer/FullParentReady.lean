module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.RefinedSubset
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PayloadReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Lemmas.Model.Laws

/-! # A FULL binding in the FG store carries its parent's ready payload

`FullParentSample`'s argument with the whole readiness of the parent: a header binding its parent
FULL is admitted only when the node is ready for the parent's payload (`¬ missingDependency`),
and envelopes and observations only grow. So every block of every node binds its parent FULL
only when that node holds an envelope binding the parent and a sample of its payload
(`run_fullParentsReady`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

section Local

variable {ep : EpbsParams} {p : Model.Public}

/-- The FG store of `L` is keyed by root, and each held block binding its parent FULL has its
parent held, with the parent's payload ready (a held binding envelope and a sample) in the AC
state. -/
def FullParentsReady (L : Family.Local ep p) : Prop :=
  (∀ r D, L.node.fg.blocks r = some D → D.root = r) ∧
  ∀ r D, L.node.fg.blocks r = some D → D.parent = none ∨ ∃ Q,
    L.node.fg.blocks Q.root = some Q ∧ D.parent = some Q.root ∧
    (D.acPayload.parentPayload = some Q.acPayload.bid.digest →
      ReadyPayload Q L.node.ac.holds L.node.ac.sampled id)

namespace FullParentsReady

/-- Admission of a held FULL-binding child makes its held parent's payload ready. -/
theorem ready_of_binding {L : Family.Local ep p} (h : FullParentsReady L) {B C : Beacon p.n}
    (hB : L.node.fg.blocks B.root = some B) (hC : L.node.fg.blocks C.root = some C)
    (hbind : ChildBinds B C .full) : ReadyPayload B L.node.ac.holds L.node.ac.sampled id := by
  rcases h.2 _ _ hC with hn | ⟨D, hD, hp, hs⟩
  · exact (Option.some_ne_none _ (hbind.1.symm.trans hn)).elim
  have hr := Option.some.inj (hp.symm.trans hbind.1)
  rw [hr] at hD
  obtain rfl := Option.some.inj (hD.symm.trans hB)
  exact hs hbind.2.2

private theorem ready_mono {L U : Family.Local ep p} {Q : Beacon p.n}
    (he : L.node.ac.envelopes ⊆ U.node.ac.envelopes)
    (ho : L.node.ac.observations ⊆ U.node.ac.observations)
    (h : ReadyPayload Q L.node.ac.holds L.node.ac.sampled id) :
    ReadyPayload Q U.node.ac.holds U.node.ac.sampled id := by
  obtain ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := h
  exact ⟨P, ⟨u, he hu⟩, hb, ⟨w, ho hw⟩⟩

theorem keep {L U : Family.Local ep p} (h : FullParentsReady L)
    (hb : U.node.fg.blocks = L.node.fg.blocks)
    (he : L.node.ac.envelopes ⊆ U.node.ac.envelopes)
    (ho : L.node.ac.observations ⊆ U.node.ac.observations) : FullParentsReady U := by
  refine ⟨fun r D hD => h.1 r D (hb ▸ hD), fun r D hD => ?_⟩
  rcases h.2 r D (hb ▸ hD) with hn | ⟨Q, hQ, hp, hs⟩
  · exact Or.inl hn
  · exact Or.inr ⟨Q, hb ▸ hQ, hp, fun hpp => ready_mono he ho (hs hpp)⟩

private theorem add {L U : Family.Local ep p} (h : FullParentsReady L) (B : Beacon p.n)
    (hn : L.node.fg.blocks B.root = none)
    (hb : U.node.fg.blocks = Function.update L.node.fg.blocks B.root (some B))
    (he : L.node.ac.envelopes ⊆ U.node.ac.envelopes)
    (ho : L.node.ac.observations ⊆ U.node.ac.observations)
    (Q : Beacon p.n) (hQ : L.node.fg.blocks Q.root = some Q) (hp : B.parent = some Q.root)
    (hs : B.acPayload.parentPayload = some Q.acPayload.bid.digest →
      ReadyPayload Q L.node.ac.holds L.node.ac.sampled id) : FullParentsReady U := by
  have old {r : Nat} (hr : L.node.fg.blocks r ≠ none) :
      U.node.fg.blocks r = L.node.fg.blocks r := by
    rw [hb, Function.update_of_ne]
    rintro rfl
    exact hr hn
  have hQ' : U.node.fg.blocks Q.root = some Q :=
    (old (by rw [hQ]; exact Option.some_ne_none _)).trans hQ
  refine ⟨fun r D hD => ?_, fun r D hD => ?_⟩
  · rw [hb] at hD
    by_cases hr : r = B.root
    · subst hr
      rw [Function.update_self] at hD
      cases hD
      rfl
    · rw [Function.update_of_ne hr] at hD
      exact h.1 r D hD
  · rw [hb] at hD
    by_cases hr : r = B.root
    · subst hr
      rw [Function.update_self] at hD
      cases hD
      exact Or.inr ⟨Q, hQ', hp, fun hpp => ready_mono he ho (hs hpp)⟩
    · rw [Function.update_of_ne hr] at hD
      rcases h.2 r D hD with hn' | ⟨X, hX, hpx, hs'⟩
      · exact Or.inl hn'
      · exact Or.inr ⟨X, (old (by rw [hX]; exact Option.some_ne_none _)).trans hX, hpx,
          fun hpp => ready_mono he ho (hs' hpp)⟩

/-- The FG store after a block call is the old one or the old one with exactly `B` added. -/
private theorem node_onBlock_blocks (self : Fin p.n)
    {A : NodeAC (clock ep p (Nat.zero_lt_of_lt self.isLt)).toParams} (st : NodeState A)
    (t : Time) (B : A.Blk) :
    (Node.onBlock self st t B).1.fg.blocks = st.fg.blocks ∨
      (st.fg.blocks B.root = none ∧ (Node.onBlock self st t B).1.fg.blocks =
        Function.update st.fg.blocks B.root (some B)) := by
  unfold Node.onBlock
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  · rename_i fg hf
    exact Or.inr (store_onBlock_blocks hf)

/-- The blocks after an admission: unchanged, or exactly one new block on an admitted item. -/
private def IngestBlocks (L : Family.Local ep p) (o : Wire.Object p.n)
    (U : Family.Local ep p) : Prop :=
  U.node.fg.blocks = L.node.fg.blocks ∨
    ∃ (i : Wire.Item p.n) (B : Beacon p.n), ¬ Family.missingDependency L o ∧
      o.msg = .item i ∧ B.parent = some (Wire.parentRoot ep.genesisRoot i.parent) ∧
      B.acPayload.parentPayload = i.header.parentPayload ∧
      L.node.fg.blocks B.root = none ∧
      U.node.fg.blocks = Function.update L.node.fg.blocks B.root (some B)

private theorem ingest_blocks (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : IngestBlocks L o (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  rename_i hmiss
  split
  · rename_i m hm
    split <;> exact Or.inl rfl
  · rename_i a ha
    split
    · left
      change (Store.onAttestation L.node.fg a).blocks = _
      unfold Store.onAttestation
      split <;> rfl
    · exact Or.inl rfl
  · exact Or.inl rfl
  · rename_i i hi
    split
    · rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Family.Local ep p := {L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := Family.publish U (some o) (Node.onBlock U.key U.node U.time B)
        have hw : W.node.fg.blocks = L.node.fg.blocks ∨ (L.node.fg.blocks B.root = none ∧
            W.node.fg.blocks = Function.update L.node.fg.blocks B.root (some B)) :=
          node_onBlock_blocks U.key U.node U.time B
        have hW : IngestBlocks L o W := by
          rcases hw with hw | ⟨hn, hw⟩
          · exact Or.inl hw
          · exact Or.inr ⟨i, B, hmiss, hi, rfl, rfl, hn, hw⟩
        change IngestBlocks L o (if W.node.fg.blocks B.root = some B then _ else W)
        split <;> exact hW
      · exact Or.inl rfl
    · exact Or.inl rfl

theorem ingest {L : Family.Local ep p} (h : FullParentsReady L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : FullParentsReady (Family.ingest L o ds) := by
  have ho := observations_ingest L o ds
  have he := (receipts_ingest L o ds).2.1
  rcases ingest_blocks L o ds with hb | ⟨i, B, hmiss, hi, hp, hpp, hn, hb⟩
  · exact h.keep hb he ho
  · unfold Family.missingDependency at hmiss
    have hm := fun h' => hmiss ⟨i, hi, h'⟩
    revert hm
    cases hP : L.node.fg.blocks (Wire.parentRoot ep.genesisRoot i.parent) with
    | none => exact fun hm => (hm trivial).elim
    | some Q =>
      intro hm
      have hr : Q.root = Wire.parentRoot ep.genesisRoot i.parent := h.1 _ _ hP
      refine h.add B hn hb he ho Q (hr ▸ hP) (hr ▸ hp) fun hb' => ?_
      by_contra hn'
      exact hm ⟨hpp ▸ hb', hn'⟩

private theorem node_release (L : Family.Local ep p) : (Family.release L).node = L.node := by
  simp only [Family.release]
  split <;> rfl

theorem release {L : Family.Local ep p} (h : FullParentsReady L) :
    FullParentsReady (Family.release L) :=
  h.keep (by rw [node_release]) (by rw [node_release]) (by rw [node_release])

theorem retry {L : Family.Local ep p} (h : FullParentsReady L) (k : Nat) :
    FullParentsReady (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e _
      exact ih (release (ingest (L := {L with pending := L.pending.erase e}) h e.1 e.2))

theorem process {L : Family.Local ep p} (h : FullParentsReady L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : FullParentsReady (Family.process L o ds) := by
  unfold Family.process
  have hr : FullParentsReady (Family.noteProposals L o.parts ds) := h
  refine List.foldlRecOn (motive := FullParentsReady) _ _ hr ?_
  intro U hu x _
  exact retry (release (ingest hu x ds)) _

theorem recordOwn {L : Family.Local ep p} (h : FullParentsReady L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : FullParentsReady (Family.recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  have hr : FullParentsReady R := h
  let U := Family.release (Family.ingest R o ds)
  have hp := retry (release (ingest hr o ds)) (if L.atTick then 0 else U.pending.length)
  simp only [Family.recordOwn]
  split
  · generalize Family.retry (if L.atTick then 0 else U.pending.length) U = W at hp ⊢
    split
    · refine retry ?_ _
      rename_i e _ _
      exact hp.keep rfl (fun x hx => (AC.envelopes_step (sp := Family.params W) W.node.ac
        (Goldilocks.Node.frame W.node) W.time W.key
        (.message (.observation ⟨e.slot, e.root, e.payload⟩)) (by intro h; cases h)).1 x hx)
        (observations_onMessage _ _)
    · exact hp
  · exact hp

theorem act {L : Family.Local ep p} (h : FullParentsReady L) (d : Duty) :
    FullParentsReady (Family.act L d).1 := by
  have ho := observations_act L d
  have he := act_envelopes_subset L d
  cases d with
  | receive t =>
    have go (xs : List (Wire.Object p.n × List (Wire.Item p.n × Nat))) (U : Family.Local ep p)
        (hU : FullParentsReady U) :
        FullParentsReady (xs.foldl (fun u (o, ds) => Family.process u o ds) U) := by
      induction xs generalizing U with
      | nil => exact hU
      | cons x xs ih => exact ih _ (process hU x.1 x.2)
    exact go L.inbox {L with time := t, inbox := []} h
  | tick t => exact h.keep rfl he ho
  | propose s =>
    refine h.keep ?_ he ho
    simp only [Family.act]
    split <;> rfl
  | offer s =>
    refine h.keep ?_ he ho
    simp only [Family.act]
    split_ifs with hc
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
  | release => exact h.keep (by simp only [Family.act, node_release]) he ho
  | retry => exact retry h _
  | attest =>
    refine h.keep ?_ he ho
    by_cases hp : (Family.params L).toParams.IsPublic L.time
    · have e := Family.act_attest_of_public L hp
      rw [e]
      dsimp only
      split
      · rfl
      · dsimp only
        split <;> rfl
    · rw [Family.act_attest_of_not_public L hp]

theorem init (k : Fin p.n) (own : Role → Bool) :
    FullParentsReady (Family.init ep p k own) := by
  refine ⟨fun r D hD => ?_, fun r D hD => ?_⟩ <;>
  · change (if r = ep.genesisRoot then some _ else none) = some D at hD
    split at hD
    · cases hD
      first | exact (by assumption : r = ep.genesisRoot).symm | exact Or.inl rfl
    · cases hD

end FullParentsReady

end Local

section Run

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

/-- Every node at every cut binds a held parent FULL only with an observation of its payload. -/
theorem run_fullParentsReady (ρ : Run (epbsFamily ep) E) (i : Nat) (v : V) :
    FullParentsReady (ρ.stateBefore i v).st := by
  induction i with
  | zero => exact FullParentsReady.init _ _
  | succ i ih =>
    cases he : ρ.events[i]? with
    | none =>
      have h : ρ.events.length ≤ i := List.getElem?_eq_none_iff.mp he
      simp only [Run.stateBefore, List.take_of_length_le h, List.take_of_length_le (by omega :
        ρ.events.length ≤ i + 1)] at ih ⊢
      exact ih
    | some e =>
      rw [ρ.stateBefore_succ he]
      cases e with
      | tick w t =>
        simp only [Run.step]
        by_cases h : v = w
        · subst w
          rw [Function.update_self]
          exact ρ.tick_invariant (fun L => FullParentsReady L) _ _ _
            (fun _ d _ h => h.act d) (fun _ o ds _ h => h.recordOwn o ds) (ih.keep rfl
              (List.Subset.refl _) (List.Subset.refl _))
        · simpa only [Function.update_of_ne h] using ih
      | deliver w o t =>
        simp only [Run.step]
        by_cases h : v = w
        · subst w
          rw [Function.update_self]
          exact ρ.deliver_invariant (fun L => FullParentsReady L) _ _ _ _
            (fun _ d _ h => h.act d) (fun _ o' ds _ h => h.recordOwn o' ds)
            (ih.keep rfl (List.Subset.refl _) (List.Subset.refl _))
        · simpa only [Function.update_of_ne h] using ih
      | restart w t =>
        simp only [Run.step]
        by_cases h : v = w
        · subst w
          rw [Function.update_self]
          exact ih.keep rfl (List.Subset.refl _) (List.Subset.refl _)
        · simpa only [Function.update_of_ne h] using ih

variable {r : (epbsSystem ep V).Run}

/-- **The proposer is ready for every beacon with a FULL child in its read frame.** At an honest
proposal `C` of slot `s + 1` (event `i`), the erased read frame is the cut-`i` store; a FULL
child there was admitted only with its parent ready (`run_fullParentsReady`), and the read keeps
that readiness (`proposalRead_readyPayload`). -/
theorem proposalRead_childReady {i s : Nat} {Cp : Beacon (Fintype.card V)}
    (hC : Proposed ep r i Cp) (hCs : Cp.slot = s + 1) {B C : Beacon (Fintype.card V)}
    (hB : B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key Cp.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node)).tree)
    (hC' : C ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key Cp.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node)).tree)
    (hbind : ChildBinds B C .full) :
    ReadyPayload B (eraseState (proposalRead ep r i (r.2.key Cp.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac).holds
      (eraseState (proposalRead ep r i (r.2.key Cp.proposer)
        (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac).sampled id := by
  let v := r.2.key Cp.proposer
  have hfg := proposalRead_fg_eq_atCut r v i s
  obtain ⟨B0, hB0, rfl⟩ := hB
  obtain ⟨C0, hC0, rfl⟩ := hC'
  replace hB0 : B0 ∈ _ ∧ _ := hB0
  replace hC0 : C0 ∈ _ ∧ _ := hC0
  replace hB0 := hB0.1
  replace hC0 := hC0.1
  change B0 ∈ (proposalRead ep r i v (slotStart r (s + 1))).node.fg.tree at hB0
  change C0 ∈ (proposalRead ep r i v (slotStart r (s + 1))).node.fg.tree at hC0
  rw [hfg] at hB0 hC0
  have hinv : FullParentsReady (Reads.atCut r v i) := run_fullParentsReady r.2 i v
  have hR := FullParentsReady.ready_of_binding hinv hB0 hC0 hbind
  have hpos : 0 < Cp.slot := by omega
  have h := proposalRead_readyPayload hC hpos hR
  rw [hCs] at h
  exact h

/-- Supply the restricted split comparisons on the recorded cast input. Only the older
viable-head case needs separate readiness; fresh rivals and reflected FULL children use
receipts from this cast and the proposal's own read, respectively. -/
theorem deadline_splits_of_castState (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) (hSS : SampleSound r avail)
    {g z : Time} (hnet : NetService r g z) {i j k : Nat} {y : V}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQs : Q.slot = k + 1)
    (hg : g ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hrs : ∀ l ≤ i, RestartAt r (r.2.key Q.proposer) l →
      evtTime r l ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hAwake : r.2.point.AwakeOnClosed (r.2.key Q.proposer) (slotStart r k) (slotStart r (k + 1)))
    {p q : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z) (hMem : Q ∈ q.frame.tree) (hQV : Q ∈ q.frame.viableHeads)
    {A : State (Fintype.card V)} (hCS : CastState r y j q h A)
    {ap aq dp dq} (hPd : p.walkDomain = some (ap, dp)) (hQd : q.walkDomain = some (aq, dq))
    {G : Beacon (Fintype.card V)} (hShare : SharedAbove p q k G) (hViable : ViableBack p q k G)
    (hRawS : ∀ X ∈ castWalkSet (sp := Family.params (Reads.atCut r y j)) A q,
      X.slot ≤ k → q.frame.Anc G X → X ∈ p.frame.tree) :
    let sp := Family.params (Reads.atCut r y j)
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac
    (∀ B C, B ∈ q.frame.viableHeads → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends p.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → B.slot < k → OlderFullWins q.frame q.heads B →
      ReadyPayload B P.holds P.sampled id) →
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty → q.frame.Anc G B →
      Extends p.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ →
      (B.slot = k ∧ directMajority B (AC.splitCount sp A q.frame (k + 1) false B) ∨
        B.slot < k ∧ OlderFullWins q.frame q.heads B) → dp ⟨B.root, .full⟩) ∧
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .full → q.frame.Anc G B →
      Extends p.frame ap ⟨B.root, .full⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .empty⟩ → dp ⟨B.root, .empty⟩) := by
  intro sp P hOlder
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
  have hj := (List.getElem?_eq_some_iff.mp hev).1
  have htime : evtTime r j = q.time := by simp only [evtTime, Model.Run.cutTime, hev, het]
  have hit : evtTime r i = slotStart r Q.slot := Family.evtTime_of hQ.1.1
  have hle : evtTime r i ≤ q.time := by
    rw [hit, ht]
    exact Int.le_add_of_nonneg_right r.1.ΔAC_pos.le
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) :=
    fun hf => hQ.2 (r.2.point.faultyAt_mono (ht ▸ hle) hf)
  have hFrameP := deadline_proposer_frame_ok hQs hQ hp hpk
  have hFrameQ := deadline_cast_frame_ok hv hq hh
  have hSlots B (hB : B ∈ q.frame.tree) : B.slot ≤ k + 1 :=
    (cast_frame_slot_le hv hq hh B hB).trans_eq (hs.trans hQs)
  have hUnique D (hD : D ∈ q.frame.tree) (hDs : D.slot = k + 1) : D = Q := by
    have hEq := slot_succ_tree_unique r hv hQs hQ.1 hq hh (ht.symm ▸ hQ.2) D hD hDs
    have hRoot : (eraseBlock D).root = Q.root := congrArg Goldilocks.Block.root hEq
    exact hFrameQ.coherent.1 hD hMem hRoot
  obtain ⟨-, -, hslot, -, -, -, hA, -, -, -, -, -, -, hAE, hAO, -⟩ := castState_iff.mp hCS
  have hTime : sp.slot q.time = Q.slot := hslot.symm.trans hs
  obtain ⟨-, hpFrame, -, -, -, -⟩ := proposed_read_walk r hQs hQ.1 hp hpk
  refine deadline_splits_of_subset (proposed_read_walkInput r hQs hQ.1 hp hpk) hA hPd hQd
    hMem hQV hTime hQs hFrameQ.coherent hFrameQ.rooted.2 hFrameP.rooted.2 hShare hViable hRawS
    hSlots hUnique ?_ ?_ hOlder
  · intro B C hB hC hBC hd hBs
    exact freshFull_proposalReady hv hS hSS hnet hQ.1 hQs hyi (hle.trans hz) hg hrs hAwake hj
      (htime.symm ▸ hy) hAE hAO (hTime.trans hQs) hA hQd hSlots hUnique hB hBs hC hBC hd hQV
      (hFrameQ.rooted.2 B hB)
  · exact fun _ _ hB hC hBC => proposalRead_childReady hQ.1 hQs (hpFrame ▸ hB) (hpFrame ▸ hC) hBC

open Classical in
/-- The replay floor is the caster's finalized block if it is in the proposer frame, and the
proposer's finalized block otherwise. A block named on the proposer path and present at the
caster lies above this floor. -/
private theorem deadline_split_floor {n k : Nat} {p q : Tally n}
    (hp : Goldilocks.FrameOK p.frame) (hq : Goldilocks.FrameOK q.frame)
    (hSlots : ∀ X ∈ p.frame.tree, X.slot ≤ k)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree)
    {a : Node} (ha : ∃ X ∈ p.frame.tree, X.root = a.root)
    {B : Beacon n} (hB : B ∈ q.frame.tree) {st : Status}
    (hPath : Extends p.frame a ⟨B.root, st⟩) :
    q.frame.Anc (if q.frame.F ∈ p.frame.tree then q.frame.F else p.frame.F) B := by
  classical
  split
  · exact hq.rooted.2 B hB
  · rename_i hNot
    obtain ⟨X, hX, hXr⟩ := root_of_extends ha hPath
    have hAll Y (hY : Y ∈ p.frame.tree) (hYs : Y.slot ≤ k) : Y ∈ q.frame.tree :=
      hSub Y hY hYs fun h => (hNot h).elim
    obtain rfl := hq.coherent.1 (hAll X hX (hSlots X hX)) hB hXr
    exact anc_transport_of_sub hp.coherent hAll (hp.rooted.2 X hX) (hSlots X hX)

/-- Supply the fresh FULL and EMPTY assembler callbacks without an extra floor hypothesis.
The recorded proposer path puts each queried split above the effective replay floor. -/
theorem deadline_split_callbacks (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) (hSS : SampleSound r avail)
    {g z : Time} (hnet : NetService r g z) {i j k : Nat} {y : V}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQs : Q.slot = k + 1)
    (hg : g ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hrs : ∀ l ≤ i, RestartAt r (r.2.key Q.proposer) l →
      evtTime r l ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hAwake : r.2.point.AwakeOnClosed (r.2.key Q.proposer) (slotStart r k) (slotStart r (k + 1)))
    {p q : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z) (hMem : Q ∈ q.frame.tree) (hQV : Q ∈ q.frame.viableHeads)
    {A : State (Fintype.card V)} (hCS : CastState r y j q h A)
    {ap aq dp dq} (hPd : p.walkDomain = some (ap, dp)) (hQd : q.walkDomain = some (aq, dq))
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree)
    (hRoot : q.frame.F ∈ p.frame.tree → ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree,
      X.root = Y.root → X = Y)
    (hViable : ∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads)
    (hScore : ∀ Y ∈ p.frame.tree, Y.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ st : Status,
        p.heads.score (Extends p.frame ⟨Y.root, st⟩) true =
          q.heads.score (Extends q.frame ⟨Y.root, st⟩) true) :
    let sp := Family.params (Reads.atCut r y j)
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac
    (∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) →
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (k + 1)) ≤
        A.targetStamp ⟨X.root, .pending⟩ ∧
      ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C) →
    (∀ B C, B ∈ q.frame.viableHeads → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends p.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → B.slot < k → OlderFullWins q.frame q.heads B →
      ReadyPayload B P.holds P.sampled id) →
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends p.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → B.slot = k →
      directMajority B (AC.splitCount sp A q.frame (k + 1) false B) → dp ⟨B.root, .full⟩) ∧
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .full →
      Extends p.frame ap ⟨B.root, .full⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .empty⟩ → dp ⟨B.root, .empty⟩) := by
  classical
  intro sp P hExtra hOlder
  have hFP := deadline_proposer_frame_ok hQs hQ hp hpk
  have hFQ := deadline_cast_frame_ok hv hq hh
  have hShare := deadline_shared_above hFP hFQ hSub hRoot hScore
  obtain ⟨-, -, hslot, -, -, -, -, -⟩ := castState_iff.mp hCS
  have hTime : sp.slot q.time = k + 1 := hslot.symm.trans (hs.trans hQs)
  have hTick : r.2.events[i]? = some (Model.Event.tick (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))) := by simpa only [hQs] using hQ.1.1
  obtain ⟨hSlot, -⟩ := Family.lockSlot_proposalRead r hv rfl hTick
  obtain ⟨hw, hpFrame, hpTime, _, _, _⟩ := proposed_read_walk r hQs hQ.1 hp hpk
  have hSlots X (hX : X ∈ p.frame.tree) : X.slot ≤ k := by
    rw [hpFrame] at hX
    obtain ⟨Y, hY, rfl⟩ := hX
    exact (AC.lockSlot_iff.mp hSlot).1 Y hY.1
  have hP : WalkInput sp p true P := proposed_read_walkInput r hQs hQ.1 hp hpk
  have hDom : (AC.walk sp P p.frame p.time true).1.tallies.head?.bind Tally.walkDomain =
      some (ap, dp) := by rw [show _ = _ from hP]; exact hPd
  obtain ⟨T, hT, _, hTr, -⟩ := proposer_walk_tip_status sp P p.frame p.time
    hFP.coherent.1 hFP.rooted.1 (by rw [hpFrame, hpTime]; exact hw) hPd
  have hAp := root_of_extends_left ⟨T, hT, hTr.symm⟩ (recorded_anchor_extends hFP.rooted.1 hDom)
  have hRawS : ∀ X ∈ castWalkSet (sp := sp) A q, X.slot ≤ k →
      q.frame.Anc (if q.frame.F ∈ p.frame.tree then q.frame.F else p.frame.F) X →
      X ∈ p.frame.tree := by
    intro X hX hXs hGX
    by_contra hXp
    obtain ⟨hStamp, hNo⟩ := hExtra X hX.1 hXs hXp fun hF => by simpa [hF] using hGX
    rcases hX.2 with hEarly | ⟨C, hC, hCs, hXC⟩
    · rw [hTime] at hEarly
      exact (not_lt_of_ge hStamp) hEarly
    · exact hNo C hC (hCs.trans hTime) hXC
  obtain ⟨hFull, hEmpty⟩ := deadline_splits_of_castState hv hS hSS hnet hQ hQs hg hrs hAwake
    hp hpk hq hh hs ht hy hz hMem hQV hCS hPd hQd hShare (fun X hX hXs _ => hViable X hX hXs)
    hRawS hOlder
  exact ⟨fun B C hB hC hBC hPath hCQ hd hs hMaj =>
    hFull B C hB hC hBC (deadline_split_floor hFP hFQ hSlots hSub hAp hB hPath)
      hPath hCQ hd (Or.inl ⟨hs, hMaj⟩), fun B C hB hC hBC hPath hCQ hd =>
    hEmpty B C hB hC hBC (deadline_split_floor hFP hFQ hSlots hSub hAp hB hPath) hPath hCQ hd⟩

/-- Supply the replay's FULL-rival premise from fresh cast receipts or the proposer's
readiness for a held FULL child. Only an older viable head needs separate transport. -/
theorem deadline_splitF_of_relay (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) (hSS : SampleSound r avail)
    {g z : Time} (hnet : NetService r g z) {i j k : Nat} {y : V}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQs : Q.slot = k + 1)
    (hz : evtTime r i ≤ z) (hg : g ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hrs : ∀ l ≤ i, RestartAt r (r.2.key Q.proposer) l →
      evtTime r l ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hAwake : r.2.point.AwakeOnClosed (r.2.key Q.proposer) (slotStart r k) (slotStart r (k + 1)))
    {p q : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hMem : Q ∈ q.frame.tree) (hQV : Q ∈ q.frame.viableHeads)
    (hFrameP : Goldilocks.FrameOK p.frame) (hFrameQ : Goldilocks.FrameOK q.frame)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    {A : State (Fintype.card V)} (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hAE : A.envelopes ⊆ (Reads.atCut r y (j + 1)).node.ac.envelopes)
    (hAO : A.observations ⊆ (Reads.atCut r y (j + 1)).node.ac.observations)
    {ap aq dp dq} (hPd : p.walkDomain = some (ap, dp)) (hQd : q.walkDomain = some (aq, dq))
    (hOlderHead : ∀ B C, B ∈ q.frame.viableHeads → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends q.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → B.slot < k → OlderFullWins q.frame q.heads B → dp ⟨B.root, .full⟩) :
    ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends q.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ →
      (B.slot = k ∧ directMajority B (AC.splitCount (Family.params (Reads.atCut r y j))
        A q.frame (k + 1) false B) ∨ B.slot < k ∧ OlderFullWins q.frame q.heads B) →
      dp ⟨B.root, .full⟩ := by
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
  have hj := (List.getElem?_eq_some_iff.mp hev).1
  have hyj : r.2.point.HonestAt y (evtTime r j) := by
    simpa only [evtTime, Run.cutTime, hev, het] using hy
  have hi : r.2.events[i]? = some (.tick (r.2.key Q.proposer) (slotStart r Q.slot)) := hQ.1.1
  have hit : evtTime r i = slotStart r Q.slot := by simp only [evtTime, Run.cutTime, hi, Event.time]
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := by
    rw [hit]
    exact fun hf => hQ.2 (r.2.point.faultyAt_mono (Int.le_add_of_nonneg_right r.1.ΔAC_pos.le) hf)
  have hCastBound : BoundTree q.frame.tree := by
    have hKeep := (tally_frame_retained r.2 hv y j hj q hq).2
    have hBound := boundTree_erase
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
    exact boundTree_iff.mpr fun C hC B hB => boundTree_iff.mp hBound C (hKeep hC) B (hKeep hB)
  have hUnique D (hD : D ∈ q.frame.tree) (hDs : D.slot = k + 1) : D = Q := by
    have hEq := slot_succ_tree_unique r hv hQs hQ.1 hq hh (ht.symm ▸ hQ.2) D hD hDs
    have hRoot : (eraseBlock D).root = Q.root := congrArg Goldilocks.Block.root hEq
    exact hFrameQ.coherent.1 hD hMem hRoot
  have hqSlot : (Family.params (Reads.atCut r y j)).slot q.time = k + 1 := by
    obtain ⟨_, -, hslot, -⟩ := walkInput_of_head_cast r hv hq hh
    exact hslot.symm.trans (hs.trans hQs)
  let P := eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac
  have hP : WalkInput (Family.params (Reads.atCut r y j)) p true P :=
    proposed_read_walkInput r hQs hQ.1 hp hpk
  have hSlots B (hB : B ∈ q.frame.tree) : B.slot ≤ k + 1 :=
    (cast_frame_slot_le hv hq hh B hB).trans_eq (hs.trans hQs)
  have hFresh := splitF_fresh hv hS hSS hnet hQ.1 hQs hyi hz hg hrs hAwake hj hyj rfl hAE hAO hqSlot
    hP hA hPd hQd hMem hFrameQ.coherent.1 hCastBound hFrameP.rooted.2 hTree hViable hSlots
    hUnique (fun B => B.slot = k) (fun _ _ hBs => Or.inl hBs) hFrameQ.rooted.2 hQV
  obtain ⟨-, hpFrame, -, -, -, -⟩ := proposed_read_walk r hQs hQ.1 hp hpk
  have hChild := splitF_of_full_child hP hA hPd hQd hMem hFrameQ.coherent.1 hCastBound
    hFrameP.rooted.2 hTree hViable hSlots hUnique
    (fun _ _ hB hD hBind => proposalRead_childReady hQ.1 hQs (hpFrame ▸ hB) (hpFrame ▸ hD) hBind)
  intro B C hB hC hBind hStart hEnd hD hGate
  rcases hGate with ⟨hBs, _⟩ | ⟨hBs, hWin⟩
  · exact hFresh B C hB hC hBind hStart hEnd hD hBs
  · classical
    by_cases hHead : B ∈ q.frame.viableHeads
    · exact hOlderHead B C hHead hC hBind hStart hEnd hD hBs hWin
    · exact hChild B C hB hC hBind hStart hEnd hD hHead

/-- Replay the deadline cast with the FULL and PTC relays supplied on its recorded input.
Only the older viable-head case of FULL transport still requires a separate comparison. -/
theorem deadline_walk_of_proposer_replay_of_relay {g z : Time} (hr : HealthyRun r g)
    (hnet : NetService r g z) {i j k : Nat} {y : V} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hQs : Q.slot = k + 1)
    {p q : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z) (hg : max g 0 ≤ slotStart r k) (hMem : Q ∈ q.frame.tree)
    (hReady : let L := (Reads.atCut r y j).node.ac
      ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
        (∀ x ∈ L.observations, x ∈ A.observations) →
        ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload B A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hView : ScoreViewAgree p.heads q.heads)
    (hEmpty : ∀ R ∈ p.frame.tree, ChildBinds R Q .empty → R ∈ p.frame.viableHeads ∨
      ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ (A : State sp.n) (ap aq : Node) (dp dq : Node → Prop), WalkInput sp q false A ∧
      p.walkDomain = some (ap, dp) ∧ q.walkDomain = some (aq, dq) ∧
      (Q ∈ q.frame.viableHeads →
      (∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry →
        (∃ B ∈ q.frame.tree, B.root = l.target.root) →
        Extends q.frame l.target ⟨Q.root, .pending⟩) →
      (∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
        Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ ap →
        chooseStatus q.frame aq (sp.slot q.time) B q.heads
          (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = st) →
      (∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
        Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ ap →
        let score (D : Beacon sp.n) := q.heads.score (Extends q.frame ⟨D.root, .pending⟩) true
        (B ∉ q.frame.viableHeads ∨ C.slot = sp.slot q.time ∨
          q.heads.participants.card < 2 * score C) ∧
        ∀ D ∈ q.frame.tree, ChildBinds B D st → D ≠ C → score D < score C) →
      (∀ B ∈ q.frame.tree, ap.root = B.root → ap.status ≠ .pending →
        chooseStatus q.frame aq (sp.slot q.time) B q.heads
          (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = ap.status) →
      (∀ B C, B ∈ q.frame.viableHeads → C ∈ q.frame.tree → ChildBinds B C .empty →
        Extends q.frame ap ⟨B.root, .empty⟩ →
        Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
        dq ⟨B.root, .full⟩ → B.slot < k → OlderFullWins q.frame q.heads B → dp ⟨B.root, .full⟩) →
      (AC.walk sp A q.frame q.time false).2.1 = ⟨Q.root, .pending⟩ ∧
      h.target = ⟨Q.root, .pending⟩) := by
  have hv := hr.1.1
  obtain ⟨A, hA, hEmit, hSlot, hUnique, hPost, -, hPre, hAE, hAO, hFull⟩ :=
    cast_full_line_ready_with_relay hv hQ hq hh hs ht hy hMem hReady
  have hFrameP := deadline_proposer_frame_ok hQs hQ hp hpk
  have hFrameQ := deadline_cast_frame_ok hv hq hh
  obtain ⟨ap, aq, dp, dq, -, hPd, hQd, -, hReplay⟩ :=
    deadline_walk_of_proposer_replay_at_input hv hQ hQs hp hpk hq hh hs ht hMem
      ⟨hA, hEmit, hSlot, hUnique, hPost, hFull⟩ hFrameQ hTree hViable hView hEmpty
  have hRestart v l (hl : RestartAt r v l) : evtTime r l ≤ slotStart r k := by
    obtain ⟨t, he⟩ := Family.restart_event hv hl
    rw [Family.evtTime_of he]
    exact (restart_event_le_gst_of_healthy hv hr.2.2 (List.mem_of_getElem? he)).trans hg
  obtain ⟨hFrozen, hLive⟩ := deadline_ptc_of_relay hr hnet hQ hQs hq hh hs ht hy hz
    ((le_max_left g 0).trans hg) (fun l _ hl => hRestart _ l hl) (fun l _ hl => hRestart _ l hl)
    hPre hPost
  have hit : evtTime r i = slotStart r (k + 1) := by
    simpa only [Event.time, hQs, slotStart] using Family.evtTime_of hQ.1.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hTime : slotStart r (k + 1) ≤ q.time := by
    rw [ht, hQs]
    exact Int.le_add_of_nonneg_right hΔ.le
  obtain ⟨ev, he, het⟩ := cast_event r hv hq hh
  have hj := (List.getElem?_eq_some_iff.mp he).1
  have hAwake : r.2.point.AwakeOnClosed (r.2.key Q.proposer)
      (slotStart r k) (slotStart r (k + 1)) := by
    intro t hlo hhi
    have hHor := (hv.in_horizon ev (List.mem_of_getElem? he)).2
    rw [het] at hHor
    exact hr.2.2.2.1.2 _ t (hg.trans hlo) (hhi.trans (hTime.trans hHor))
      (fun hf => hQ.2 (r.2.point.faultyAt_mono
        (hhi.trans (hQs ▸ Int.le_add_of_nonneg_right hΔ.le)) hf))
  have hgF : slotStart r k ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC := by
    change 4 * r.1.ΔAC * k ≤ _
    exact Int.le_add_of_nonneg_right (Int.mul_nonneg (by decide) hΔ.le)
  have hCastBound : BoundTree q.frame.tree := by
    have hKeep := (tally_frame_retained r.2 hv y j hj q hq).2
    have hBound := boundTree_erase
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
    exact boundTree_iff.mpr fun C hC B hB => boundTree_iff.mp hBound C (hKeep hC) B (hKeep hB)
  have hUnique D (hD : D ∈ q.frame.tree) (hDs : D.slot = k + 1) : D = Q := by
    have hEq := slot_succ_tree_unique r hv hQs hQ.1 hq hh (ht.symm ▸ hQ.2) D hD hDs
    have hRoot : (eraseBlock D).root = Q.root := congrArg Goldilocks.Block.root hEq
    exact hFrameQ.coherent.1 hD hMem hRoot
  have hSplitE := splitE_of_frames (proposed_read_walkInput r hQs hQ.1 hp hpk) hA hPd hQd
    hMem hFrameQ.coherent.1 hCastBound hFrameP.rooted.2 hTree hViable
    (fun B hB => (cast_frame_slot_le hv hq hh B hB).trans_eq (hs.trans hQs)) hUnique
  obtain ⟨avail, hadm⟩ := hr.2.1
  refine ⟨A, ap, aq, dp, dq, hA, hPd, hQd, fun hV hL hS hC hE hOlder => ?_⟩
  have hSplitF := deadline_splitF_of_relay hv hadm.1 hadm.2 hnet hQ hQs
    (hit.symm ▸ hTime.trans hz) ((le_max_left g 0).trans (hg.trans hgF))
    (fun l _ hl => (hRestart _ l hl).trans hgF) hAwake hp hpk hq hh hs ht hy hMem hV hFrameP hFrameQ
    hTree hViable hA hAE hAO hPd hQd hOlder
  exact hReplay hV hL hS hC hE hSplitF hSplitE hFrozen hLive

end Run

end Consensus.EpbsGoldilocks

end
