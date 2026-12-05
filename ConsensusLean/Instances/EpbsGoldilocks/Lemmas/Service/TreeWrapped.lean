module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.WrapLog
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

public section

/-! # Every stored non-genesis block has a wrapper

A node stores a block only by accepting it from a processed item object, and then queues a signed
`forward` wrapper for it, carrying its wrapper of the parent; the parent is stored, so by the same
fact it has a wrapper unless it is genesis. So at every cut every stored block other than genesis
has an entry in the node's wrapper map (`TreeWrapped`, `treeWrapped_atCut`). -/

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- Every stored block other than genesis has a wrapper entry. -/
def TreeWrapped (L : Local ep p) : Prop :=
  ∀ ρ X, L.node.fg.blocks ρ = some X → ρ ≠ ep.genesisRoot → ∃ W, (ρ, W) ∈ L.wrappers

theorem treeWrapped_iff (L : Local ep p) : TreeWrapped L ↔
    ∀ ρ X, L.node.fg.blocks ρ = some X → ρ ≠ ep.genesisRoot → ∃ W, (ρ, W) ∈ L.wrappers :=
  Iff.rfl

theorem TreeWrapped.of_sub {L U : Local ep p} (h : TreeWrapped L)
    (hb : ∀ ρ, U.node.fg.blocks ρ = L.node.fg.blocks ρ) (hw : L.wrappers ⊆ U.wrappers) :
    TreeWrapped U := fun ρ X hX hg => (h ρ X ((hb ρ).symm.trans hX) hg).imp fun _ h => hw h

private theorem lookup_isSome {β : Type} :
    ∀ (l : List (Nat × β)) {a : Nat} {b : β}, (a, b) ∈ l → (l.lookup a).isSome
  | [], _, _, h => by cases h
  | (k, v) :: l, a, b, h => by
    simp only [List.lookup]
    split
    · rfl
    · rename_i hk
      rcases List.mem_cons.mp h with h | h
      · cases h; simp at hk
      · exact lookup_isSome l h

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

private theorem queueAccepted_sub (L : Local ep p) (o : Object p.n)
    (W : List (Nat × Object p.n) × List (Forward p.n)) (B : Beacon p.n) :
    W.1 ⊆ (queueAccepted L o W B).1 := by
  unfold queueAccepted
  dsimp only
  split
  · exact List.Subset.refl _
  · exact fun x hx => List.mem_cons_of_mem _ hx

/-- Publishing a block call keeps `TreeWrapped`: an accepted block gets its wrapper, since its
parent is stored and so has one, unless it is genesis. -/
theorem TreeWrapped.publish_onBlock {L : Local ep p} (h : TreeWrapped L) (o : Object p.n)
    (B : Beacon p.n) :
    TreeWrapped (publish L (some o) (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · exact h.of_sub (fun _ => rfl) (List.Subset.refl _)
  split
  · exact h.of_sub (fun _ => rfl) (List.Subset.refl _)
  · rename_i fg' hfg
    intro ρ X hX hg
    change fg'.blocks ρ = some X at hX
    change ∃ W, (ρ, W) ∈ (queueAccepted L o (L.wrappers, L.forwards) B).1
    rw [onBlock_blocks hfg ρ] at hX
    split_ifs at hX with hρ
    · subst hρ
      obtain ⟨pr, σ', hp, -, hpr, -⟩ := Goldilocks.Store.onBlock_eq_some hfg
      unfold queueAccepted
      simp only [hp]
      by_cases hpg : pr = ep.genesisRoot
      · simp only [hpg, ite_true]
        exact ⟨_, List.mem_cons_self⟩
      · simp only [hpg, ite_false]
        obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hpr
        obtain ⟨W, hW⟩ := h pr P hP hpg
        obtain ⟨W', hl⟩ := Option.isSome_iff_exists.mp (lookup_isSome _ hW)
        simp only [hl, Option.map_some]
        exact ⟨_, List.mem_cons_self⟩
    · exact (h ρ X hX hg).imp fun _ hw => queueAccepted_sub L o _ B hw

/-- **Ingesting keeps `TreeWrapped`**: an accepted block gets a wrapper. -/
theorem TreeWrapped.ingest {L : Local ep p} (h : TreeWrapped L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : TreeWrapped (Family.ingest L o ds) := by
  classical
  have hw : L.wrappers ⊆ (Family.ingest L o ds).wrappers := by
    have := ((CallLog.wrapNew_iff (fun i => (ds.lookup i).getD 0) _ _ _).mp
      (CallLog.ingestLog_wrapNew_of L o ds (.retry o) fun _ _ _ hl => by simp [hl])).1
    rwa [CallLog.ingestLog_state] at this
  by_cases fwd : Forwarding o
  · unfold Family.ingest; simp only [fwd, ite_true]; exact h
  by_cases seen : o ∈ L.seen
  · unfold Family.ingest; simp only [fwd, seen, ite_true, ite_false]; exact h
  by_cases fut : futureSlot L o
  · unfold Family.ingest; simp only [fwd, seen, fut, ite_true, ite_false]; exact h
  by_cases dep : missingDependency L o
  · unfold Family.ingest; simp only [fwd, seen, fut, dep, ite_true, ite_false]
    exact h.of_sub (fun _ => rfl) (List.Subset.refl _)
  unfold Family.ingest at hw ⊢
  simp only [fwd, seen, fut, dep, ite_false] at hw ⊢
  split
  · rename_i m hm
    simp only [hm] at hw
    split
    · rename_i ha
      simp only [ha, ite_true] at hw
      exact h.of_sub (fun _ => rfl) hw
    · exact h.of_sub (fun _ => rfl) (List.Subset.refl _)
  · split
    · refine h.of_sub (fun ρ => ?_) (List.Subset.refl _)
      exact congrFun (Goldilocks.Store.onAttestation_fields L.node.fg _).1 ρ
    · exact h.of_sub (fun _ => rfl) (List.Subset.refl _)
  · exact h.of_sub (fun _ => rfl) (List.Subset.refl _)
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
        have hU : TreeWrapped U := h.of_sub (fun _ => rfl) (List.Subset.refl _)
        have hP := hU.publish_onBlock o (i.beacon ep.genesisRoot dg k)
        split
        · exact hP.of_sub (fun _ => rfl) (List.Subset.refl _)
        · exact hP
      · exact h.of_sub (fun _ => rfl) (List.Subset.refl _)
    · exact h.of_sub (fun _ => rfl) (List.Subset.refl _)

theorem TreeWrapped.release {L : Local ep p} (h : TreeWrapped L) :
    TreeWrapped (Family.release L) := by
  unfold Family.release
  dsimp only
  split
  · exact h
  · exact h

theorem TreeWrapped.retry (k : Nat) {L : Local ep p} (h : TreeWrapped L) :
    TreeWrapped (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e _
      exact ih ((TreeWrapped.ingest (L := {L with pending := L.pending.erase e}) h _ _).release)

theorem TreeWrapped.process {L : Local ep p} (h : TreeWrapped L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : TreeWrapped (Family.process L o ds) := by
  unfold Family.process
  have h' : TreeWrapped (Family.noteProposals L o.parts ds) := h
  apply List.foldlRecOn (motive := TreeWrapped) _ _ h'
  intro U hu x _
  exact (hu.ingest x ds).release.retry _

theorem TreeWrapped.recordOwn {L : Local ep p} (h : TreeWrapped L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : TreeWrapped (Family.recordOwn L o ds) := by
  let S := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hu := ((TreeWrapped.ingest (L := Family.noteProposals L [o] ds) h o ds).release).retry
    (if L.atTick then 0 else S.pending.length)
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S.pending.length) S = U at hu ⊢
    split
    · exact TreeWrapped.retry _ (L := Family.publish U none _) hu
    · exact hu
  · exact hu

theorem TreeWrapped.act {L : Local ep p} (h : TreeWrapped L) (d : Duty) :
    TreeWrapped (Family.act L d).1 := by
  classical
  cases d with
  | retry => exact TreeWrapped.retry (L := L) _ h
  | receive t =>
    have h₀ : TreeWrapped ({L with time := t, inbox := []} : Local ep p) := h
    have : TreeWrapped (L.inbox.foldl (fun u e => Family.process u e.1 e.2)
        ({L with time := t, inbox := []} : Local ep p)) := by
      apply List.foldlRecOn (motive := TreeWrapped) _ _ h₀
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

theorem tick_treeWrapped (nd : CallLog.EngineNode ep E) (y : V) (t : Time)
    (h : TreeWrapped nd.st) : TreeWrapped (ρ.tick nd y t).1.st := by
  have hc : TreeWrapped ((Model.protoOf (epbsFamily ep) E).clock nd.st t
      (Model.mempool ρ.inbox y t)) := by exact h
  cases hw : E.awake y t
  · rw [ρ.tick_of_asleep nd y t hw]; exact hc
  rw [ρ.tick_of_awake nd y t hw]
  refine releaseAll_pres ρ TreeWrapped _ _ _ ?_ (fun c _ L hL => hL.recordOwn _ _)
  exact runDuties_pres ρ TreeWrapped y _ _ hc fun d _ nd' hq =>
    dutyStep_pres ρ TreeWrapped y nd' d hq (hq.act d) (fun c _ L hL => hL.recordOwn _ _)

theorem deliver_treeWrapped (nd : CallLog.EngineNode ep E) (y : V) (o) (t : Time)
    (h : TreeWrapped nd.st) : TreeWrapped (ρ.deliver nd y o t).1.st := by
  have hc : TreeWrapped ((Model.protoOf (epbsFamily ep) E).process nd.st o
      (Model.digests ρ.hash o)) := by exact h
  rw [ρ.deliver_eq nd y o t]
  refine releaseAll_pres ρ TreeWrapped _ _ _ ?_ (fun c _ L hL => hL.recordOwn _ _)
  exact runDuties_pres ρ TreeWrapped y _ _ hc fun d _ nd' hq =>
    dutyStep_pres ρ TreeWrapped y nd' d hq (hq.act d) (fun c _ L hL => hL.recordOwn _ _)

end Engine

section Run

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **At every cut every stored non-genesis block has a wrapper.** -/
theorem treeWrapped_atCut (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    TreeWrapped (Reads.atCut r y k) := by
  induction k with
  | zero =>
    intro ρ' X hX hg
    change (if ρ' = ep.genesisRoot then some _ else none) = some X at hX
    simp [hg] at hX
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
          exact tick_treeWrapped r.2 _ y t ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | deliver v o t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact deliver_treeWrapped r.2 _ y o t ih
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
