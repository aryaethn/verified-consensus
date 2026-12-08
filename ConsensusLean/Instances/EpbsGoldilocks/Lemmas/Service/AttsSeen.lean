module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ItemLog
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

public section

/-! # Every pooled FG attestation is well formed and signed in a seen object

A node pools an attestation only from a seen signed attestation object (`ingest` of an FG
message) or from the payload of an accepted item, whose ingest checked that every attestation is
well formed and signed among the item object's parts; the item object is seen and signed. Seen
objects are never dropped. So at every cut every pooled attestation is well formed and signed in a
part of a seen signed object (`AttsSeen`, `attsSeen_atCut`): an own proposal, which carries the
seen signed objects, passes the attestation check of its own ingest. -/

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- `a` is well formed and signed in a part of a signed object of `S`. -/
def AttOk (S : List (Object p.n)) (a : Goldilocks.FG.Att p.n) : Prop :=
  a.WellFormed ∧ ∃ z ∈ S, z.auth ≠ .none ∧ ∃ x ∈ z.parts, x.auth = .signed a.val .fg ∧
    x.msg = .data (.fg a)

theorem attOk_iff (S : List (Object p.n)) (a : Goldilocks.FG.Att p.n) : AttOk S a ↔
    a.WellFormed ∧ ∃ z ∈ S, z.auth ≠ .none ∧ ∃ x ∈ z.parts, x.auth = .signed a.val .fg ∧
      x.msg = .data (.fg a) := Iff.rfl

theorem AttOk.mono {S S' : List (Object p.n)} {a : Goldilocks.FG.Att p.n} (h : AttOk S a)
    (hs : S ⊆ S') : AttOk S' a := by
  obtain ⟨hw, z, hz, rest⟩ := h
  exact ⟨hw, z, hs hz, rest⟩

/-- Every pooled attestation is well formed and signed in a part of a seen signed object. -/
def AttsSeen (L : Local ep p) : Prop := ∀ a ∈ L.node.fg.atts, AttOk L.seen a

theorem attsSeen_iff (L : Local ep p) : AttsSeen L ↔ ∀ a ∈ L.node.fg.atts, AttOk L.seen a :=
  Iff.rfl

theorem AttsSeen.of_sub {L U : Local ep p} (h : AttsSeen L) (hs : L.seen ⊆ U.seen)
    (ha : ∀ a ∈ U.node.fg.atts, a ∈ L.node.fg.atts ∨ AttOk U.seen a) : AttsSeen U := by
  intro a hU
  rcases ha a hU with hL | hok
  · exact (h a hL).mono hs
  · exact hok

theorem AttsSeen.of_eq {L U : Local ep p} (h : AttsSeen L) (hs : L.seen ⊆ U.seen)
    (ha : U.node.fg.atts = L.node.fg.atts) : AttsSeen U :=
  h.of_sub hs fun _ hU => Or.inl (ha ▸ hU)

/-- Publishing a block call keeps `AttsSeen` when the block's payload attestations are
supported by `L`'s seen objects. -/
theorem AttsSeen.publish_onBlock {L : Local ep p} (h : AttsSeen L)
    (o : Option (Object p.n)) (B : Beacon p.n) (hB : ∀ a ∈ B.fgPayload, AttOk L.seen a) :
    AttsSeen (publish L o (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · exact h.of_eq (fun _ hx => hx) rfl
  split
  · exact h.of_eq (fun _ hx => hx) rfl
  · rename_i fg' hfg
    obtain ⟨-, -, -, -, -, -, -, -, hatts⟩ := Goldilocks.Store.onBlock_fields hfg
    refine h.of_sub (fun _ hx => hx) fun a ha => ?_
    rcases hatts a ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (hB a ha)

/-- **Ingesting keeps `AttsSeen`**: a pooled attestation comes from the seen object itself, or
from an accepted item's checked payload. -/
theorem AttsSeen.ingest {L : Local ep p} (h : AttsSeen L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : AttsSeen (Family.ingest L o ds) := by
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
    exact h.of_eq (fun _ hx => hx) rfl
  unfold Family.ingest
  simp only [fwd, seen, fut, dep, ite_false]
  split
  · split
    · exact h.of_eq hc rfl
    · exact h.of_eq hc rfl
  · rename_i a hm
    split
    · rename_i ha
      refine h.of_sub hc fun b hb => ?_
      rcases (Goldilocks.Store.onAttestation_fields L.node.fg a).2.2 b hb with hb | hba
      · exact Or.inl hb
      · rw [hba]
        refine Or.inr ⟨ha.2, o, List.mem_cons_self, by rw [ha.1]; simp, o, ?_, ha.1, hm⟩
        exact CallLog.mem_parts_self o
    · exact h.of_eq hc rfl
  · exact h.of_eq hc rfl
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
        have hU : AttsSeen U := h.of_eq hc rfl
        have hpub := hU.publish_onBlock (some o) (i.beacon ep.genesisRoot dg k)
          (fun a ha => by
            obtain ⟨hw, x, hx, hxa, hxm⟩ := hcond.2.2.2.2.1 a ha
            exact ⟨hw, o, List.mem_cons_self, by rw [hauth]; simp, x, hx, hxa, hxm⟩)
        split
        · exact hpub.of_eq (fun _ hx => hx) rfl
        · exact hpub
      · exact h.of_eq hc rfl
    · exact h.of_eq hc rfl

theorem AttsSeen.release {L : Local ep p} (h : AttsSeen L) :
    AttsSeen (Family.release L) := by
  unfold Family.release
  dsimp only
  split
  · exact h
  · exact h

theorem AttsSeen.retry (k : Nat) {L : Local ep p} (h : AttsSeen L) :
    AttsSeen (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e _
      exact ih ((AttsSeen.ingest (L := {L with pending := L.pending.erase e}) h _ _).release)

theorem AttsSeen.process {L : Local ep p} (h : AttsSeen L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : AttsSeen (Family.process L o ds) := by
  unfold Family.process
  have h' : AttsSeen (Family.noteProposals L o.parts ds) := h
  apply List.foldlRecOn (motive := AttsSeen) _ _ h'
  intro U hu x _
  exact (hu.ingest x ds).release.retry _

theorem AttsSeen.recordOwn {L : Local ep p} (h : AttsSeen L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : AttsSeen (Family.recordOwn L o ds) := by
  let S := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hu := ((AttsSeen.ingest (L := Family.noteProposals L [o] ds) h o ds).release).retry
    (if L.atTick then 0 else S.pending.length)
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S.pending.length) S = U at hu ⊢
    split
    · exact AttsSeen.retry _ (L := Family.publish U none _) hu
    · exact hu
  · exact hu

theorem AttsSeen.act {L : Local ep p} (h : AttsSeen L) (d : Duty) :
    AttsSeen (Family.act L d).1 := by
  classical
  cases d with
  | retry => exact AttsSeen.retry (L := L) _ h
  | receive t =>
    have h₀ : AttsSeen ({L with time := t, inbox := []} : Local ep p) := h
    have : AttsSeen (L.inbox.foldl (fun u e => Family.process u e.1 e.2)
        ({L with time := t, inbox := []} : Local ep p)) := by
      apply List.foldlRecOn (motive := AttsSeen) _ _ h₀
      intro U hU e _
      exact hU.process e.1 e.2
    exact this
  | tick t => exact h
  | release => exact h.release
  | propose s => simp only [Family.act]; split <;> exact h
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

theorem tick_attsSeen (nd : CallLog.EngineNode ep E) (y : V) (t : Time)
    (h : AttsSeen nd.st) : AttsSeen (ρ.tick nd y t).1.st := by
  have hc : AttsSeen ((Model.protoOf (epbsFamily ep) E).clock nd.st t
      (Model.mempool ρ.inbox y t)) := by exact h
  cases hw : E.awake y t
  · rw [ρ.tick_of_asleep nd y t hw]; exact hc
  rw [ρ.tick_of_awake nd y t hw]
  refine releaseAll_pres ρ AttsSeen _ _ _ ?_ (fun c _ L hL => hL.recordOwn _ _)
  exact runDuties_pres ρ AttsSeen y _ _ hc fun d _ nd' hq =>
    dutyStep_pres ρ AttsSeen y nd' d hq (hq.act d) (fun c _ L hL => hL.recordOwn _ _)

theorem deliver_attsSeen (nd : CallLog.EngineNode ep E) (y : V) (o) (t : Time)
    (h : AttsSeen nd.st) : AttsSeen (ρ.deliver nd y o t).1.st := by
  have hc : AttsSeen ((Model.protoOf (epbsFamily ep) E).process nd.st o
      (Model.digests ρ.hash o)) := by exact h
  rw [ρ.deliver_eq nd y o t]
  refine releaseAll_pres ρ AttsSeen _ _ _ ?_ (fun c _ L hL => hL.recordOwn _ _)
  exact runDuties_pres ρ AttsSeen y _ _ hc fun d _ nd' hq =>
    dutyStep_pres ρ AttsSeen y nd' d hq (hq.act d) (fun c _ L hL => hL.recordOwn _ _)

end Engine

section Run

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **At every cut every pooled attestation is well formed and signed in a part of a seen signed
object.** -/
theorem attsSeen_atCut (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    AttsSeen (Reads.atCut r y k) := by
  induction k with
  | zero =>
    intro a ha
    cases ha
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
          exact tick_attsSeen r.2 _ y t ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | deliver v o t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact deliver_attsSeen r.2 _ y o t ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | restart v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih

end Run

end Consensus.EpbsGoldilocks.Family

end
