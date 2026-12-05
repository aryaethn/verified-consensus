module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt

public section

/-! # Every AC offer is backed by a seen bid, and the AC proposer key is the node's key

The AC state records a bid offer only on receiving the bid message, which a node processes only
from a seen authentic bid object; no other AC step touches the offers or the proposer key, and
seen objects are never dropped. So at every cut every offer is said by a seen authentic bid
object and the proposer key is the node's own key (`OffersOk`, `offersOk_atCut`): an own
proposal's bid is its own or backed by its carried objects. -/

namespace Consensus.EpbsGoldilocks

open Wire

section AC

variable (sp : Goldilocks.AC.ACParams)

theorem offers_optimistic (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).offers = A.offers ∧
      (AC.optimistic sp A Φ t).proposerKey = A.proposerKey := by
  unfold AC.optimistic
  dsimp only
  split <;> split <;> (try exact ⟨rfl, rfl⟩) <;> simp only [AC.record] <;> split <;>
    exact ⟨rfl, rfl⟩

theorem offers_tryHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.offers = A.offers ∧
      (AC.tryHead sp A Φ t k).1.proposerKey = A.proposerKey := by
  unfold AC.tryHead
  dsimp only
  split <;> try exact ⟨rfl, rfl⟩
  split <;> try exact ⟨rfl, rfl⟩
  split <;> try exact ⟨rfl, rfl⟩
  rw [(offers_optimistic sp _ _ _).1, (offers_optimistic sp _ _ _).2]
  unfold AC.receive
  exact ⟨rfl, rfl⟩

theorem offers_receive (A : State sp.n) (t : Time) (m : Message sp.n) :
    (∀ b ∈ (AC.receive sp A t m).offers, b ∈ A.offers ∨ m = .bid b) ∧
      (AC.receive sp A t m).proposerKey = A.proposerKey := by
  classical
  cases m <;> simp only [AC.receive]
  all_goals first
    | exact ⟨fun b hb => Or.inl hb, rfl⟩
    | exact ⟨fun b hb => Or.inl hb, trivial⟩
    | (split
       · exact ⟨fun b hb => Or.inl hb, rfl⟩
       · refine ⟨fun b hb => ?_, rfl⟩
         rcases List.mem_append.mp hb with hb | hb
         · exact Or.inl hb
         · rw [List.mem_singleton] at hb; subst hb; exact Or.inr rfl)
    | (split <;> exact ⟨fun b hb => Or.inl hb, rfl⟩)

theorem offers_tick (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tick sp A Φ t k).1.offers = A.offers ∧
      (AC.tick sp A Φ t k).1.proposerKey = A.proposerKey := by
  have hr (s : Nat) : (AC.regular sp A Φ t s).offers = A.offers ∧
      (AC.regular sp A Φ t s).proposerKey = A.proposerKey := by
    unfold AC.regular
    dsimp only
    split <;> (try exact ⟨rfl, rfl⟩)
    split <;> (try exact ⟨rfl, rfl⟩)
    unfold AC.record
    split <;> exact ⟨rfl, rfl⟩
  unfold AC.tick
  dsimp only
  split <;> try exact ⟨rfl, rfl⟩
  split
  · exact offers_tryHead ..
  split <;> try exact ⟨rfl, rfl⟩
  split <;> dsimp only [AC.receive] <;> split <;> first | exact ⟨rfl, rfl⟩ | exact hr _

end AC

section Node

variable {ep : EpbsParams} {p : Model.Public}

theorem offers_onMessage (L : Family.Local ep p) (m : Message p.n) :
    (∀ b ∈ (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.offers,
      b ∈ L.node.ac.offers ∨ m = .bid b) ∧
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.proposerKey =
      L.node.ac.proposerKey := by
  change (∀ b ∈ (AC.tryHead _ (AC.optimistic _ (AC.receive _ (eraseState L.node.ac) _ m) _ _)
      _ _ _).1.offers, _) ∧ (AC.tryHead _ (AC.optimistic _ (AC.receive _ (eraseState L.node.ac)
      _ m) _ _) _ _ _).1.proposerKey = _
  rw (config := {transparency := .default}) [(offers_tryHead ..).1, (offers_tryHead ..).2,
    (offers_optimistic ..).1, (offers_optimistic ..).2]
  exact offers_receive _ _ _ _

theorem offers_onBlock (L : Family.Local ep p) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.offers = L.node.ac.offers ∧
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.proposerKey =
      L.node.ac.proposerKey := by
  classical
  unfold Goldilocks.Node.onBlock
  split <;> try exact ⟨rfl, rfl⟩
  split <;> try exact ⟨rfl, rfl⟩
  change (AC.tryHead _ (AC.optimistic _ (if _ then eraseState L.node.ac else _) _ _)
      _ _ _).1.offers = _ ∧ (AC.tryHead _ (AC.optimistic _ (if _ then eraseState L.node.ac
      else _) _ _) _ _ _).1.proposerKey = _
  rw (config := {transparency := .default}) [(offers_tryHead ..).1, (offers_tryHead ..).2,
    (offers_optimistic ..).1, (offers_optimistic ..).2]
  split <;> exact ⟨rfl, rfl⟩

end Node

namespace Family

variable {ep : EpbsParams} {p : Model.Public}

/-- The AC proposer key is the node's key, and every AC offer is said by a seen authentic bid. -/
def OffersOk (L : Local ep p) : Prop :=
  L.node.ac.proposerKey = L.key ∧ ∀ b ∈ L.node.ac.offers, ∃ z ∈ L.seen,
    z.msg = .data (.ac (.bid b)) ∧ authentic z (.bid b)

theorem offersOk_iff (L : Local ep p) : OffersOk L ↔
    L.node.ac.proposerKey = L.key ∧ ∀ b ∈ L.node.ac.offers, ∃ z ∈ L.seen,
      z.msg = .data (.ac (.bid b)) ∧ authentic z (.bid b) := Iff.rfl

theorem OffersOk.of_sub {L U : Local ep p} (h : OffersOk L) (hk : U.key = L.key)
    (hs : L.seen ⊆ U.seen) (hp : U.node.ac.proposerKey = L.node.ac.proposerKey)
    (ho : ∀ b ∈ U.node.ac.offers, b ∈ L.node.ac.offers ∨ ∃ z ∈ U.seen,
      z.msg = .data (.ac (.bid b)) ∧ authentic z (.bid b)) : OffersOk U := by
  refine ⟨hp.trans (h.1.trans hk.symm), fun b hb => ?_⟩
  rcases ho b hb with hb | hz
  · obtain ⟨z, hz, h1, h2⟩ := h.2 b hb
    exact ⟨z, hs hz, h1, h2⟩
  · exact hz

theorem OffersOk.of_eq {L U : Local ep p} (h : OffersOk L) (hk : U.key = L.key)
    (hs : L.seen ⊆ U.seen) (hp : U.node.ac.proposerKey = L.node.ac.proposerKey)
    (ho : U.node.ac.offers = L.node.ac.offers) : OffersOk U :=
  h.of_sub hk hs hp fun _ hb => Or.inl (ho ▸ hb)

/-- **Ingesting keeps `OffersOk`**: a new offer comes from the seen bid object itself. -/
theorem OffersOk.ingest {L : Local ep p} (h : OffersOk L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : OffersOk (Family.ingest L o ds) := by
  classical
  have hc : ∀ x ∈ L.seen, x ∈ o :: L.seen := fun _ hx => List.mem_cons_of_mem _ hx
  by_cases fwd : Forwarding o
  · unfold Family.ingest; simp only [fwd, ite_true]; exact h
  by_cases seen : o ∈ L.seen
  · unfold Family.ingest; simp only [fwd, seen, ite_true, ite_false]; exact h
  by_cases fut : futureSlot L o
  · unfold Family.ingest; simp only [fwd, seen, fut, ite_true, ite_false]; exact h
  by_cases dep : missingDependency L o
  · unfold Family.ingest; simp only [fwd, seen, fut, dep, ite_true, ite_false]
    exact h.of_eq rfl (fun _ hx => hx) rfl rfl
  unfold Family.ingest
  simp only [fwd, seen, fut, dep, ite_false]
  split
  · rename_i m hm
    split
    · rename_i ha
      let U : Local ep p := { L with
        seen := o :: L.seen
        relay := if ∀ x, m ≠ .observation x then o :: L.relay else L.relay }
      obtain ⟨h1, h2⟩ := offers_onMessage U m
      refine h.of_sub rfl hc h2 fun b hb => ?_
      rcases h1 b hb with hb | hbm
      · exact Or.inl hb
      · exact Or.inr ⟨o, List.mem_cons_self, hbm ▸ hm, hbm ▸ ha⟩
    · exact h.of_eq rfl hc rfl rfl
  · split
    · exact h.of_eq rfl hc rfl rfl
    · exact h.of_eq rfl hc rfl rfl
  · exact h.of_eq rfl hc rfl rfl
  · rename_i i hm
    split
    · rename_i k s dg hauth hlook
      split
      · rename_i hcond
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations (i.beacon ep.genesisRoot dg k).root
          (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)
        let U : Local ep p := { L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with declarations := decl}} }
        obtain ⟨h1, h2⟩ := offers_onBlock U (i.beacon ep.genesisRoot dg k)
        have hpub : OffersOk (publish U (some o)
            (Goldilocks.Node.onBlock U.key U.node U.time (i.beacon ep.genesisRoot dg k))) :=
          h.of_eq rfl hc h2 h1
        split
        · exact hpub.of_eq rfl (fun _ hx => hx) rfl rfl
        · exact hpub
      · exact h.of_eq rfl hc rfl rfl
    · exact h.of_eq rfl hc rfl rfl

theorem OffersOk.release {L : Local ep p} (h : OffersOk L) :
    OffersOk (Family.release L) := by
  unfold Family.release
  dsimp only
  split
  · exact h
  · exact h

theorem OffersOk.retry (k : Nat) {L : Local ep p} (h : OffersOk L) :
    OffersOk (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e _
      exact ih ((OffersOk.ingest (L := {L with pending := L.pending.erase e}) h _ _).release)

theorem OffersOk.process {L : Local ep p} (h : OffersOk L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : OffersOk (Family.process L o ds) := by
  unfold Family.process
  have h' : OffersOk (Family.noteProposals L o.parts ds) := h
  apply List.foldlRecOn (motive := OffersOk) _ _ h'
  intro U hu x _
  exact (hu.ingest x ds).release.retry _

theorem OffersOk.recordOwn {L : Local ep p} (h : OffersOk L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : OffersOk (Family.recordOwn L o ds) := by
  let S := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hu := ((OffersOk.ingest (L := Family.noteProposals L [o] ds) h o ds).release).retry
    (if L.atTick then 0 else S.pending.length)
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S.pending.length) S = U at hu ⊢
    split
    · refine OffersOk.retry _ (hu.of_sub rfl (fun _ hx => hx) (offers_onMessage U _).2
        fun b hb => ?_)
      rcases (offers_onMessage U _).1 b hb with hb | hb
      · exact Or.inl hb
      · cases hb
    · exact hu
  · exact hu

theorem OffersOk.act {L : Local ep p} (h : OffersOk L) (d : Duty) :
    OffersOk (Family.act L d).1 := by
  classical
  cases d with
  | retry => exact OffersOk.retry (L := L) _ h
  | receive t =>
    have h₀ : OffersOk ({L with time := t, inbox := []} : Local ep p) := h
    have : OffersOk (L.inbox.foldl (fun u e => Family.process u e.1 e.2)
        ({L with time := t, inbox := []} : Local ep p)) := by
      apply List.foldlRecOn (motive := OffersOk) _ _ h₀
      intro U hU e _
      exact hU.process e.1 e.2
    exact this
  | tick t =>
    exact h.of_eq rfl (fun _ hx => hx) (offers_tick (params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).2
      (offers_tick (params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).1
  | release => exact h.release
  | propose s =>
    have hp : (Goldilocks.Node.acProposal L.node L.time).1.ac.offers = L.node.ac.offers ∧
        (Goldilocks.Node.acProposal L.node L.time).1.ac.proposerKey = L.node.ac.proposerKey := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.offers = _ ∧
        (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.proposerKey = _
      simp only [AC.proposal]
      split <;> exact ⟨rfl, rfl⟩
    simp only [Family.act]
    split <;> exact h.of_eq rfl (fun _ hx => hx) hp.2 hp.1
  | offer s => simp only [Family.act]; split <;> exact h
  | attest =>
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [Family.act_attest_of_public L hp]
      dsimp only
      split
      · exact h
      · split
        · exact h
        · exact h
    · rw [Family.act_attest_of_not_public L hp]
      exact h

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem tick_offersOk (nd : CallLog.EngineNode ep E) (y : V) (t : Time)
    (h : OffersOk nd.st) : OffersOk (ρ.tick nd y t).1.st := by
  have hc : OffersOk ((Model.protoOf (epbsFamily ep) E).clock nd.st t
      (Model.mempool ρ.inbox y t)) := by exact h
  cases hw : E.awake y t
  · rw [ρ.tick_of_asleep nd y t hw]; exact hc
  rw [ρ.tick_of_awake nd y t hw]
  refine releaseAll_pres ρ OffersOk _ _ _ ?_ (fun c _ L hL => hL.recordOwn _ _)
  exact runDuties_pres ρ OffersOk y _ _ hc fun d _ nd' hq =>
    dutyStep_pres ρ OffersOk y nd' d hq (hq.act d) (fun c _ L hL => hL.recordOwn _ _)

theorem deliver_offersOk (nd : CallLog.EngineNode ep E) (y : V) (o) (t : Time)
    (h : OffersOk nd.st) : OffersOk (ρ.deliver nd y o t).1.st := by
  have hc : OffersOk ((Model.protoOf (epbsFamily ep) E).process nd.st o
      (Model.digests ρ.hash o)) := by exact h
  rw [ρ.deliver_eq nd y o t]
  refine releaseAll_pres ρ OffersOk _ _ _ ?_ (fun c _ L hL => hL.recordOwn _ _)
  exact runDuties_pres ρ OffersOk y _ _ hc fun d _ nd' hq =>
    dutyStep_pres ρ OffersOk y nd' d hq (hq.act d) (fun c _ L hL => hL.recordOwn _ _)

end Engine

section Run

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **At every cut every pooled attestation is well formed and signed in a part of a seen signed
object.** -/
theorem offersOk_atCut (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    OffersOk (Reads.atCut r y k) := by
  induction k with
  | zero => exact ⟨rfl, fun b hb => by cases hb⟩
  | succ k ih =>
    unfold Reads.atCut at ih ⊢
    cases he : r.2.events[k]? with
    | none =>
      have hw : r.2.stateBefore (k + 1) = r.2.stateBefore k := by
        simp [Model.Run.stateBefore, List.take_add_one, he]
      rw [hw]
      exact ih
    | some e =>
      rw [r.2.stateBefore_succ he]
      cases e with
      | tick v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact tick_offersOk r.2 _ y t ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | deliver v o t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact deliver_offersOk r.2 _ y o t ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | restart v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih

end Run

end Family

end Consensus.EpbsGoldilocks

end
