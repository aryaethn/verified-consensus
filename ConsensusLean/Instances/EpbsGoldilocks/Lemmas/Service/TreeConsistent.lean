module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

public section

/-! # Every stored block binds its stored parent's payload or none

A node stores a block only by accepting it from an item object whose parent is stored and whose
parent payload is none or the stored parent's bid digest (`ingest`); stored blocks are never
replaced. So at every cut every stored block with a parent has that parent stored, and its parent
payload is none or that parent's digest (`TreeConsistent`, `treeConsistent_atCut`). -/

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- A block's parent payload is none or the bid digest of `P`. -/
def ConsistentWith (B P : Beacon p.n) : Prop :=
  B.acPayload.parentPayload = none ∨ B.acPayload.parentPayload = some P.acPayload.bid.digest

theorem consistentWith_iff (B P : Beacon p.n) : ConsistentWith B P ↔
    B.acPayload.parentPayload = none ∨ B.acPayload.parentPayload = some P.acPayload.bid.digest :=
  Iff.rfl

/-- Every stored block with a parent has the parent stored and binds its payload or none. -/
def TreeConsistent (L : Local ep p) : Prop :=
  ∀ ρ X, L.node.fg.blocks ρ = some X → ∀ π, X.parent = some π →
    ∃ P, L.node.fg.blocks π = some P ∧ ConsistentWith X P

theorem treeConsistent_iff (L : Local ep p) : TreeConsistent L ↔
    ∀ ρ X, L.node.fg.blocks ρ = some X → ∀ π, X.parent = some π →
      ∃ P, L.node.fg.blocks π = some P ∧ ConsistentWith X P := Iff.rfl

theorem TreeConsistent.of_blocks {L U : Local ep p} (h : TreeConsistent L)
    (hb : ∀ ρ, U.node.fg.blocks ρ = L.node.fg.blocks ρ) : TreeConsistent U := by
  intro ρ X hX π hπ
  obtain ⟨P, hP, hc⟩ := h ρ X ((hb ρ).symm.trans hX) π hπ
  exact ⟨P, (hb π).trans hP, hc⟩

private theorem onBlock_blocks {P : Goldilocks.Params} {ACP : Type}
    {st st' : Goldilocks.Store P ACP} {B : Goldilocks.NodeBlock P ACP}
    (h : st.onBlock B = some st') (ρ : Nat) :
    st'.blocks ρ = if ρ = B.root then some B else st.blocks ρ := by
  obtain ⟨pr, σ', -, -, -, -, -, rfl⟩ := Goldilocks.Store.onBlock_eq_some h
  let ins : Goldilocks.Store P ACP := { st with
    blocks := Function.update st.blocks B.root (some B),
    σ := Function.update st.σ B.root σ' }
  obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq (ins.updateFinality σ') B.fgPayload
  change ((ins.updateFinality σ').addAtts B.fgPayload).blocks ρ = _
  rw [he]
  change (ins.updateFinality σ').blocks ρ = _
  rw [(Goldilocks.Store.updateFinality_spec ins σ').1]
  change Function.update st.blocks B.root (some B) ρ = _
  by_cases hρ : ρ = B.root
  · subst hρ; simp
  · simp [hρ]

/-- Publishing a block call keeps `TreeConsistent` when the block's parent is stored and its
payload is consistent with it. -/
theorem TreeConsistent.publish_onBlock {L : Local ep p} (h : TreeConsistent L)
    (o : Option (Object p.n)) (B : Beacon p.n)
    (hB : ∀ π, B.parent = some π → ∃ P, L.node.fg.blocks π = some P ∧ ConsistentWith B P) :
    TreeConsistent (publish L o (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · exact h.of_blocks fun _ => rfl
  split
  · exact h.of_blocks fun _ => rfl
  · rename_i fg' hfg
    obtain ⟨-, -, -, hnew, -⟩ := Goldilocks.Store.onBlock_eq_some hfg
    have hb : ∀ ρ, fg'.blocks ρ = if ρ = B.root then some B else L.node.fg.blocks ρ :=
      onBlock_blocks hfg
    have keep : ∀ π P, L.node.fg.blocks π = some P → fg'.blocks π = some P := by
      intro π P hP
      rw [hb π]
      by_cases hπ : π = B.root
      · subst hπ; rw [hnew] at hP; cases hP
      · simpa [hπ] using hP
    intro ρ X hX π hπ
    change fg'.blocks ρ = some X at hX
    change ∃ P, fg'.blocks π = some P ∧ ConsistentWith X P
    rw [hb ρ] at hX
    by_cases hρ : ρ = B.root
    · obtain rfl : B = X := by simp [hρ] at hX; exact Option.some.inj hX
      obtain ⟨P, hP, hc⟩ := hB π hπ
      exact ⟨P, keep π P hP, hc⟩
    · have hX : L.node.fg.blocks ρ = some X := by simpa [hρ] using hX
      obtain ⟨P, hP, hc⟩ := h ρ X hX π hπ
      exact ⟨P, keep π P hP, hc⟩

/-- **Ingesting keeps `TreeConsistent`**: an accepted item's parent passed the check. -/
theorem TreeConsistent.ingest {L : Local ep p} (h : TreeConsistent L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : TreeConsistent (Family.ingest L o ds) := by
  classical
  by_cases fwd : Forwarding o
  · unfold Family.ingest; simp only [fwd, ite_true]; exact h
  by_cases seen : o ∈ L.seen
  · unfold Family.ingest; simp only [fwd, seen, ite_true, ite_false]; exact h
  by_cases fut : futureSlot L o
  · unfold Family.ingest; simp only [fwd, seen, fut, ite_true, ite_false]; exact h
  by_cases dep : missingDependency L o
  · unfold Family.ingest; simp only [fwd, seen, fut, dep, ite_true, ite_false]
    exact h.of_blocks fun _ => rfl
  unfold Family.ingest
  simp only [fwd, seen, fut, dep, ite_false]
  split
  · split
    · exact h.of_blocks fun _ => rfl
    · exact h.of_blocks fun _ => rfl
  · split
    · exact h.of_blocks fun ρ => congrFun (Goldilocks.Store.onAttestation_fields L.node.fg _).1 ρ
    · exact h.of_blocks fun _ => rfl
  · exact h.of_blocks fun _ => rfl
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
        have hU : TreeConsistent U := h.of_blocks fun _ => rfl
        obtain ⟨P, hP, hc⟩ := hcond.2.2.2.1
        have hpub := hU.publish_onBlock (some o) (i.beacon ep.genesisRoot dg k)
          (fun π hπ => by
            cases hπ
            exact ⟨P, hP, hc⟩)
        split
        · exact hpub.of_blocks fun _ => rfl
        · exact hpub
      · exact h.of_blocks fun _ => rfl
    · exact h.of_blocks fun _ => rfl

theorem TreeConsistent.release {L : Local ep p} (h : TreeConsistent L) :
    TreeConsistent (Family.release L) := by
  unfold Family.release
  dsimp only
  split
  · exact h
  · exact h

theorem TreeConsistent.retry (k : Nat) {L : Local ep p} (h : TreeConsistent L) :
    TreeConsistent (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e _
      exact ih ((TreeConsistent.ingest (L := {L with pending := L.pending.erase e}) h _ _).release)

theorem TreeConsistent.process {L : Local ep p} (h : TreeConsistent L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : TreeConsistent (Family.process L o ds) := by
  unfold Family.process
  have h' : TreeConsistent (Family.noteProposals L o.parts ds) := h
  apply List.foldlRecOn (motive := TreeConsistent) _ _ h'
  intro U hu x _
  exact (hu.ingest x ds).release.retry _

theorem TreeConsistent.recordOwn {L : Local ep p} (h : TreeConsistent L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : TreeConsistent (Family.recordOwn L o ds) := by
  let S := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hu := ((TreeConsistent.ingest (L := Family.noteProposals L [o] ds) h o ds).release).retry
    (if L.atTick then 0 else S.pending.length)
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S.pending.length) S = U at hu ⊢
    split
    · exact TreeConsistent.retry _ (L := Family.publish U none _) hu
    · exact hu
  · exact hu

theorem TreeConsistent.act {L : Local ep p} (h : TreeConsistent L) (d : Duty) :
    TreeConsistent (Family.act L d).1 := by
  classical
  cases d with
  | retry => exact TreeConsistent.retry (L := L) _ h
  | receive t =>
    have h₀ : TreeConsistent ({L with time := t, inbox := []} : Local ep p) := h
    have : TreeConsistent (L.inbox.foldl (fun u e => Family.process u e.1 e.2)
        ({L with time := t, inbox := []} : Local ep p)) := by
      apply List.foldlRecOn (motive := TreeConsistent) _ _ h₀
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

theorem tick_treeConsistent (nd : CallLog.EngineNode ep E) (y : V) (t : Time)
    (h : TreeConsistent nd.st) : TreeConsistent (ρ.tick nd y t).1.st := by
  have hc : TreeConsistent ((Model.protoOf (epbsFamily ep) E).clock nd.st t
      (Model.mempool ρ.inbox y t)) := by exact h
  cases hw : E.awake y t
  · rw [ρ.tick_of_asleep nd y t hw]; exact hc
  rw [ρ.tick_of_awake nd y t hw]
  refine releaseAll_pres ρ TreeConsistent _ _ _ ?_ (fun c _ L hL => hL.recordOwn _ _)
  exact runDuties_pres ρ TreeConsistent y _ _ hc fun d _ nd' hq =>
    dutyStep_pres ρ TreeConsistent y nd' d hq (hq.act d) (fun c _ L hL => hL.recordOwn _ _)

theorem deliver_treeConsistent (nd : CallLog.EngineNode ep E) (y : V) (o) (t : Time)
    (h : TreeConsistent nd.st) : TreeConsistent (ρ.deliver nd y o t).1.st := by
  have hc : TreeConsistent ((Model.protoOf (epbsFamily ep) E).process nd.st o
      (Model.digests ρ.hash o)) := by exact h
  rw [ρ.deliver_eq nd y o t]
  refine releaseAll_pres ρ TreeConsistent _ _ _ ?_ (fun c _ L hL => hL.recordOwn _ _)
  exact runDuties_pres ρ TreeConsistent y _ _ hc fun d _ nd' hq =>
    dutyStep_pres ρ TreeConsistent y nd' d hq (hq.act d) (fun c _ L hL => hL.recordOwn _ _)

end Engine

section Run

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **At every cut every stored block with a parent has it stored and binds its payload or
none.** -/
theorem treeConsistent_atCut (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    TreeConsistent (Reads.atCut r y k) := by
  induction k with
  | zero =>
    intro ρ' X hX π hπ
    change (if ρ' = ep.genesisRoot then some _ else none) = some X at hX
    split_ifs at hX
    cases hX
    cases hπ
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
          exact tick_treeConsistent r.2 _ y t ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | deliver v o t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact deliver_treeConsistent r.2 _ y o t ih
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
