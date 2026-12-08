module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Candidates

/-! # A proposal carries the envelopes its proposer holds

An honest proposer signs its item together with every authenticated object it has seen
(`Spec/Family.lean`, the `.propose` duty). Every envelope the proposer holds is backed by a
seen object (`Family.SeenFrom`), so the released proposal carries it as a part. This is how
the envelope of every FULL ancestor reaches a receiver of the proposal; stock Goldilocks has no
payload envelope and no such step. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- The local state at the proposal duty: the tick event's state after its first duty. -/
noncomputable abbrev proposeLocal (r : (epbsSystem ep V).Run) (i : Nat) (v : V) (t : Time) :
    Family.Local ep (pubOf r.1) :=
  (r.2.dutyStep v ⟨(protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st t
    (mempool r.2.inbox v t), (r.2.stateBefore i v).seen⟩ (.tick t)).1.st

/-- The provenance of a seen object: a part of some released or received object. -/
def SeenOk (r : (epbsSystem ep V).Run) (x : Wire.Object (Fintype.card V)) :
    Prop :=
  ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts

/-- **Seen provenance at the proposal duty.** -/
theorem seenFrom_proposeLocal {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i : Nat} {v : V} {t : Time}
    (he : r.2.events[i]? = some (Event.tick v t)) :
    Family.SeenFrom r.2.hash (SeenOk r) (proposeLocal r i v t) ∧
      Family.Headers (proposeLocal r i v t) := by
  classical
  let Q : Family.Local ep (pubOf r.1) → Prop := fun L =>
    Family.SeenFrom r.2.hash (SeenOk r) L ∧ Family.Headers L
  let nd := r.2.stateBefore i v
  let start : Model.Node (protoOf (epbsFamily ep) r.1) :=
    ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
  have ih : Q nd.st := ⟨Family.seenFrom_atCut r v i, Family.headers_atCut r v i⟩
  have hstart : Q start.st := by
    obtain ⟨h1, h2⟩ := ih
    have e1 := (Family.seenFrom_iff r.2.hash (SeenOk r) nd.st).mp h1
    have e2 := (Family.headers_iff nd.st).mp h2
    exact ⟨(Family.seenFrom_iff _ _ _).mpr e1, (Family.headers_iff _).mpr e2⟩
  have hawake : r.1.awake v t = true :=
    hv.tick_awake v t (List.mem_of_getElem? he)
  have hd (o : Wire.Object (Fintype.card V)) (x : Wire.Item (Fintype.card V) × Nat)
      (hx : x ∈ digests (P := protoOf (epbsFamily ep) r.1) r.2.hash o) : x.2 = r.2.hash x.1 := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    rfl
  have hone : (r.2.runDuties v start [.tick t]).2 = (r.2.dutyStep v start (.tick t)).2 := by
    rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.runDuties_nil]
    simp only [List.append_nil]
  have hrel : ∀ o, o ∈ (r.2.runDuties v start [.tick t]).2 → o ∈ r.2.releasesAt i := by
    intro o ho
    rw [hone] at ho
    obtain ⟨rest, hd'⟩ : ∃ rest, (protoOf (epbsFamily ep) r.1).duties t = .tick t :: rest :=
      ⟨_, rfl⟩
    simp only [Run.releasesAt, he]
    rw (config := {transparency := .default}) [r.2.tick_of_awake _ _ _ hawake]
    refine List.mem_append_left _ ?_
    change o ∈ (r.2.runDuties v start ((protoOf (epbsFamily ep) r.1).duties t)).2
    rw [hd']
    rw (config := {transparency := .default}) [r.2.runDuties_cons]
    exact List.mem_append_left _ ho
  have hL : Q (r.2.runDuties v start [.tick t]).1.st :=
    Family.runDuties_invariant_digests r v Q start [.tick t]
      (fun _ d hs => ⟨hs.1.act hs.2 d, hs.2.act d⟩)
      (fun s o ho hs => ⟨hs.1.recordOwn hs.2 o _ (fun x hx =>
          ⟨v, t, o, Or.inl ⟨i, Or.inl he, hrel o ho⟩, hx⟩) (hd o), hs.2.recordOwn o _⟩)
      hstart
  have heq : (r.2.runDuties v start [.tick t]).1 = (r.2.dutyStep v start (.tick t)).1 := by
    rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.runDuties_nil]
  rw [heq] at hL
  exact hL

/-- **An honest proposal carries every envelope its proposer holds at the proposal duty.** -/
theorem proposal_carries_held {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hpos : 0 < C.slot) :
    ∃ o ∈ r.2.releasesAt i, SignedProposal ep r o C ∧
      ∀ P, (proposeLocal r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac.holds P →
        Family.backed o.parts (.envelope P) := by
  classical
  obtain ⟨htick, o, ho, hsp⟩ := hC
  refine ⟨o, ho, hsp, ?_⟩
  obtain ⟨it, hm, -, -⟩ := hsp
  obtain ⟨-, ⟨args, hmem, rfl⟩, -⟩ := released_item_propose_read hpos htick ho hm
  have hS := (seenFrom_proposeLocal hv htick).1
  intro P hP
  obtain ⟨x, hx, hxm, hxa⟩ := ((Family.seenFrom_iff _ _ _).mp hS).2.2.1 P hP
  have hargs : args = (proposeLocal r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).seen.filter
      fun o => o.auth ≠ .none := by
    revert hmem
    simp only [Family.act]
    split
    · intro h; cases h
    · intro h
      exact (Prod.mk.inj (List.mem_singleton.mp h)).2
  have hxs : x ∈ args := by
    rw [hargs]
    refine List.mem_filter.mpr ⟨hx, ?_⟩
    have : x.auth = .signed P.signer .builder := hxa
    simp [this]
  exact ⟨x, Model.Obj.Contains.step hxs (Model.Obj.Contains.refl x), hxm, hxa⟩

end Consensus.EpbsGoldilocks

end
