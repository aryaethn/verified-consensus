module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

/-! # Every stored block binds a payload status to its stored parent

Item admission (`Family.ingest`, Spec/Family.lean:193-196) accepts a block only if its parent is
stored and its header's `parentPayload` is `none` or the stored parent's bid digest. The FG store
adds a block only at a fresh root and never overwrites one, so the check stays true of the stored
parent (`Bound`, an invariant of each node's state, by the steps of `covered_atCut`,
Batch/FrameHeaders.lean). With the store's increasing slots along parents
(`Store.accepted_tree`) and root injectivity of the honest blocks, every honest block with an
honest parent binds FULL or EMPTY to it (`honestChildBinds_of_run`). -/

public section

namespace Consensus.EpbsGoldilocks

namespace Family

open Goldilocks Model Wire

variable {ep : EpbsParams} {p : Public}

/-- Each stored block with a parent root has a stored parent there, and its header binds that
parent's payload or none. -/
def Bound (L : Local ep p) : Prop :=
  ∀ C : Beacon p.n, L.node.fg.blocks C.root = some C → ∀ pr, C.parent = some pr →
    ∃ P, L.node.fg.blocks pr = some P ∧
      (C.acPayload.parentPayload = none ∨ C.acPayload.parentPayload = some P.acPayload.bid.digest)

theorem bound_iff {L : Local ep p} : Bound L ↔
    ∀ C : Beacon p.n, L.node.fg.blocks C.root = some C → ∀ pr, C.parent = some pr →
      ∃ P, L.node.fg.blocks pr = some P ∧ (C.acPayload.parentPayload = none ∨
        C.acPayload.parentPayload = some P.acPayload.bid.digest) := Iff.rfl

private theorem Bound.keep {L U : Local ep p} (h : Bound L)
    (hf : U.node.fg.blocks = L.node.fg.blocks) : Bound U := by
  unfold Bound; rw [hf]; exact h

private theorem Bound.onBlock {L : Local ep p} (h : Bound L) (B : Beacon p.n)
    (hpar : ∀ pr, B.parent = some pr → ∃ P, L.node.fg.blocks pr = some P ∧
      (B.acPayload.parentPayload = none ∨
        B.acPayload.parentPayload = some P.acPayload.bid.digest)) :
    Bound {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1} := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · exact h
  split
  · exact h
  rename_i fg hf
  obtain ⟨hnew, hstore⟩ := store_onBlock_blocks hf
  change ∀ C : Beacon p.n, fg.blocks C.root = some C → ∀ pr, C.parent = some pr →
    ∃ P, fg.blocks pr = some P ∧ _
  rw [hstore]
  have old : ∀ pr P, L.node.fg.blocks pr = some P →
      Function.update L.node.fg.blocks B.root (some B) pr = some P := by
    intro pr P hP
    have hne : pr ≠ B.root := fun he => by rw [he, hnew] at hP; cases hP
    rw [Function.update_of_ne hne]; exact hP
  intro C hC pr hpr
  by_cases hr : C.root = B.root
  · rw [hr, Function.update_self] at hC
    obtain rfl := (Option.some.inj hC).symm
    obtain ⟨P, hP, hb⟩ := hpar pr hpr
    exact ⟨P, old pr P hP, hb⟩
  · rw [Function.update_of_ne hr] at hC
    obtain ⟨P, hP, hb⟩ := h C hC pr hpr
    exact ⟨P, old pr P hP, hb⟩

private theorem Bound.ingest {L : Local ep p} (h : Bound L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Bound (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · rename_i m hm
    split
    · exact h.keep rfl
    · exact h
  · split
    · refine h.keep ?_
      change (Store.onAttestation L.node.fg _).blocks = _
      unfold Store.onAttestation
      split <;> rfl
    · exact h
  · exact h
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · rename_i hc
        let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations B.root
          (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        have hw : Bound (publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)) := by
          refine Bound.keep (L := {U with node := (Goldilocks.Node.onBlock U.key U.node U.time B).1})
            ?_ rfl
          refine Bound.onBlock (L := U) (h.keep rfl) B ?_
          intro pr hpr
          obtain ⟨P, hP, hb⟩ := hc.2.2.2.1
          obtain rfl : parentRoot ep.genesisRoot i.parent = pr := Option.some.inj hpr
          exact ⟨P, hP, hb⟩
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        change Bound (if W.node.fg.blocks B.root = some B then _ else W)
        split
        · exact hw.keep rfl
        · exact hw
      · exact h
    · exact h

private theorem Bound.release {L : Local ep p} (h : Bound L) : Bound (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem Bound.retry (k : Nat) {L : Local ep p} (h : Bound L) :
    Bound (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have h' : Bound {L with pending := L.pending.erase e} := h
      exact ih ((h'.ingest e.1 e.2).release)

private theorem Bound.process {L : Local ep p} (h : Bound L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Bound (Family.process L o ds) := by
  unfold Family.process
  have hn : Bound (Family.noteProposals L o.parts ds) := h
  apply List.foldlRecOn (motive := Bound) _ _ hn
  intro U hu x _
  exact ((hu.ingest x ds).release).retry _

private theorem Bound.recordOwn {L : Local ep p} (h : Bound L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Bound (Family.recordOwn L o ds) := by
  have hn : Bound (Family.noteProposals L [o] ds) := h
  let v := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hu : Bound (Family.retry (if L.atTick then 0 else v.pending.length) v) :=
    ((hn.ingest o ds).release).retry _
  unfold Family.recordOwn
  dsimp only
  generalize Family.retry (if L.atTick then 0 else v.pending.length) v = U at hu ⊢
  split
  · split
    · refine Bound.retry _ ?_
      exact hu.keep rfl
    · exact hu
  · exact hu

private theorem Bound.act {L : Local ep p} (h : Bound L) (d : Duty) :
    Bound (Family.act L d).1 := by
  classical
  cases d with
  | retry => exact h.retry _
  | receive t =>
    apply (show ∀ U, Bound U → Bound {U with outbox := []} from fun _ hu => hu)
    have h' : Bound {L with time := t, inbox := []} := h
    apply List.foldlRecOn (motive := Bound) _ _ h'
    intro U hu e _
    exact hu.process e.1 e.2
  | release => exact h.release
  | tick t => exact h.keep rfl
  | propose s =>
    simp only [Family.act]
    split <;> exact h.keep rfl
  | offer s =>
    simp only [Family.act]
    split <;> exact h
  | attest =>
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [Family.act_attest_of_public L hp]
      dsimp only
      split
      · exact h.keep rfl
      · split <;> exact h.keep rfl
    · rw [Family.act_attest_of_not_public L hp]
      exact h

private theorem Bound.init (k : Fin p.n) (own : Role → Bool) :
    Bound (Family.init ep p k own) := by
  let a := epbsAC (clock ep p (Nat.zero_lt_of_lt k.isLt))
  let G := (clock ep p (Nat.zero_lt_of_lt k.isLt)).toParams.genesisBlock a.genesisPayload
  change ∀ C : Beacon p.n, (if C.root = ep.genesisRoot then some G else none) = some C → _
  intro C hC pr hpr
  split at hC
  · obtain rfl := Option.some.inj hC
    cases hpr
  · cases hC

theorem bound_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) : Bound (Reads.atCut r v i) := by
  induction i with
  | zero => exact Bound.init _ _
  | succ i ih =>
    unfold Reads.atCut at ih ⊢
    cases he : r.2.events[i]? with
    | none =>
      simpa only [Run.stateBefore, List.take_add_one, he, Option.toList_none, List.append_nil]
        using ih
    | some e =>
      rw [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          exact r.2.tick_invariant Bound _ v t (fun s d _ hs => hs.act d)
            (fun s o ds _ hs => hs.recordOwn o ds) ih
        | deliver w o t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          exact r.2.deliver_invariant Bound _ v o t (fun s d _ hs => hs.act d)
            (fun s x ds _ hs => hs.recordOwn x ds) ih
        | restart w t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          exact ih.keep rfl
      · cases e <;> simp only [Event.node] at hw <;>
          simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih

end Family

/-- **Named input `HonestChildBinds`, discharged** (stated in Refined.lean): every honest block
whose parent is an honest block binds FULL or EMPTY to it. -/
theorem honestChildBinds_of_run {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) :
    ∀ B ∈ HonestBlocks r, ∀ C ∈ HonestBlocks r, C.parent = some B.root →
      ChildBinds B C .full ∨ ChildBinds B C .empty := by
  have hcoh : Goldilocks.Coherent (FGProjection.RunCuts.HeldBlocks r) :=
    FGProjection.RunCuts.held_coherent r hv hnc fun _ h => h
  intro B hB C hC hp
  obtain ⟨y, i, t, hi, ht0, hle, hy, hCy⟩ := hC
  obtain ⟨P, hP, hb⟩ := Family.bound_atCut r y i C hCy B.root hp
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hPr : P.root = B.root := Goldilocks.Store.Reachable.blocks_root hreach hP
  have hPt : P ∈ (Reads.atCut r y i).node.fg.tree := by
    change (Reads.atCut r y i).node.fg.blocks P.root = some P
    rw [hPr]; exact hP
  obtain rfl : P = B := hcoh.1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, i, hPt⟩)
    (let ⟨y', j, _, _, _, _, _, hB'⟩ := hB; FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y', j, hB'⟩)
    hPr
  have hslot : P.slot < C.slot :=
    (Goldilocks.Store.accepted_tree _ _ _ _ hreach).2.1.2 P hPt C hCy hp
  rcases hb with hb | hb
  · exact Or.inr ⟨hp, hslot, hb⟩
  · exact Or.inl ⟨hp, hslot, hb⟩

end Consensus.EpbsGoldilocks

end
