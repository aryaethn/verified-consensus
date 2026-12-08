module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import all ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease

public section

namespace Consensus.EpbsGoldilocks

open Model Family Wire

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

/-- Away from the reserved genesis root, a retained AC header is an actual wire proposal. -/
theorem retained_wireProposal (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {B : Beacon (Fintype.card V)} {u : Time}
    (hB : (B, u) ∈ (Reads.atCut r v i).node.ac.blocks) (hg : B.root ≠ ep.genesisRoot) :
    WireProposal ep r B := by
  have h := seenFrom_atCut r v i
  obtain ⟨x, hx, src⟩ := h.2.2.2 (B,u) hB (Or.inr hg)
  obtain ⟨w, t, o, ho, hp⟩ := h.1 x hx
  exact ⟨w, t, o, ho, x, hp, src⟩

private def FGHeaders {p : Public} (L : Local ep p) : Prop :=
  Headers L ∧ ∀ root B, L.node.fg.blocks root = some B →
    ∃ u, (eraseBlock B, u) ∈ L.node.ac.blocks

private theorem FGHeaders.keep {p : Public} {L U : Local ep p} (h : FGHeaders L)
    (hh : Headers U) (hf : U.node.fg.blocks = L.node.fg.blocks) (hr : Retains L U) :
    FGHeaders U := ⟨hh, fun root B hm => by
      obtain ⟨u, hu⟩ := h.2 root B (hf ▸ hm)
      exact ⟨u, hr hu⟩⟩

private theorem fgHeaders_onBlock {p : Public} {L : Local ep p} (h : FGHeaders L) (B : Beacon p.n)
    (hslot : B.slot = B.acPayload.bid.slot) :
    FGHeaders {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1} := by
  classical
  refine ⟨h.1.onBlock B hslot, ?_⟩
  intro root D hD
  have hr := onBlock_retains L h.1 B
  let M := (Goldilocks.Node.onBlock L.key L.node L.time B).1
  change M.fg.blocks root = some D at hD
  change ∃ u, (eraseBlock D,u) ∈ M.ac.blocks
  change L.node.ac.blocks ⊆ M.ac.blocks at hr
  by_cases ht : (params L).toParams.slotOf L.time < B.slot
  · have he : M = L.node := by simp only [M, Goldilocks.Node.onBlock, ite_eq_left ht]
    rw [he] at hD ⊢
    exact h.2 root D hD
  cases hfg : L.node.fg.onBlock B with
  | none =>
    have he : M = L.node := by simp only [M, Goldilocks.Node.onBlock, ite_eq_right ht, hfg]
    rw [he] at hD ⊢
    exact h.2 root D hD
  | some fg =>
    have he : M = (Goldilocks.Node.acCall L.key {L.node with fg := fg} L.time (.block B)).1 := by
      simp only [M, Goldilocks.Node.onBlock, ite_eq_right ht, hfg]
    obtain ⟨hn, hu⟩ := store_onBlock_blocks hfg
    rw [he] at hD ⊢
    rw [he] at hr
    change fg.blocks root = some D at hD
    rw [hu] at hD
    by_cases he : root = B.root
    · subst root
      rw [Function.update_self] at hD
      cases hD
      refine ⟨L.time, ?_⟩
      change (eraseBlock B, L.time) ∈ (AC.tryHead (params L)
        (AC.optimistic (params L) _ _ L.time) _ L.time L.key).1.blocks
      rw (config := {transparency := .default}) [tryHead_blocks, optimistic_blocks]
      split
      · rename_i hx
        obtain ⟨C,u,hC,hroot⟩ := hx
        rw [h.1.erase] at hC
        have hbad := (h.1 (C,u) hC).2.2
        obtain ⟨X,hX,_⟩ := hbad
        change C.root = B.root at hroot
        rw [hroot, hn] at hX
        cases hX
      · exact List.mem_cons_self
    · rw [Function.update_of_ne he] at hD
      obtain ⟨u, hu⟩ := h.2 root D hD
      exact ⟨u, hr hu⟩

private theorem FGHeaders.ingest {p : Public} {L : Local ep p} (h : FGHeaders L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) : FGHeaders (Family.ingest L o ds) := by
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
    · have he := (onMessage_blocks L m).trans h.1.erase
      exact h.keep (h.1.congr he rfl) rfl (fun _ hx => he.symm ▸ hx)
    · exact h
  · rename_i a ha
    split
    · have he : (Goldilocks.Store.onAttestation L.node.fg a).blocks = L.node.fg.blocks := by
        unfold Goldilocks.Store.onAttestation
        split <;> rfl
      exact h.keep (h.1.congr rfl he) he (fun _ hx => hx)
    · exact h
  · exact h
  · rename_i i hi
    split
    · rename_i k s dg hak hd
      split
      · rename_i accepted
        have hs : (i.beacon ep.genesisRoot dg k).slot =
            (i.beacon ep.genesisRoot dg k).acPayload.bid.slot :=
          accepted.2.1.trans accepted.2.2.1.symm
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Local ep p := {L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hW : FGHeaders W := fgHeaders_onBlock (L := U) h B hs
        change FGHeaders (@ite _ (W.node.fg.blocks B.root = some B) (Classical.propDecidable _) _ W)
        by_cases he : W.node.fg.blocks B.root = some B
        · rw [ite_eq_left he]
          exact hW
        · rw [ite_eq_right he]
          exact hW
      · exact h
    · exact h

private theorem FGHeaders.release {p : Public} {L : Local ep p} (h : FGHeaders L) :
    FGHeaders (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem FGHeaders.retry {p : Public} {L : Local ep p} (h : FGHeaders L) (k : Nat) :
    FGHeaders (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e _
      have h' : FGHeaders {L with pending := L.pending.erase e} := h
      exact ih (h'.ingest e.1 e.2).release

private theorem FGHeaders.recordOwn {p : Public} {L : Local ep p} (h : FGHeaders L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    FGHeaders (Family.recordOwn L o ds) := by
  let L' := Family.noteProposals L [o] ds
  let R := Family.release (Family.ingest L' o ds)
  have hr : FGHeaders L' := h
  have hu : FGHeaders (Family.retry (if L.atTick then 0 else R.pending.length) R) :=
    (hr.ingest o ds).release.retry _
  unfold Family.recordOwn
  dsimp only
  exact hu

private theorem FGHeaders.act {p : Public} {L : Local ep p} (h : FGHeaders L) (d : Duty) :
    FGHeaders (Family.act L d).1 := by
  have hh := h.1.act d
  have hr := act_retains h.1 d
  cases d with
  | receive t =>
    let U : Local ep p := {L with time := t, inbox := []}
    have hU : FGHeaders U := h
    refine List.foldlRecOn (motive := FGHeaders) L.inbox _ hU ?_
    intro W hW e _
    unfold Family.process
    have hr : FGHeaders (Family.noteProposals W e.1.parts e.2) := hW
    refine List.foldlRecOn (motive := FGHeaders) _ _ hr ?_
    intro Q hQ x _
    exact ((hQ.ingest x e.2).release).retry _
  | tick t => exact h.keep hh rfl hr
  | propose s =>
    refine h.keep hh ?_ hr
    simp only [Family.act]
    split <;> rfl
  | offer s =>
    unfold Family.act
    dsimp only
    split <;> exact h
  | release => exact h.release
  | retry => exact h.retry _
  | attest =>
    refine h.keep hh ?_ hr
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [Family.act_attest_of_public L hp]
      dsimp only
      split
      · rfl
      · dsimp only
        split <;> rfl
    · rw [Family.act_attest_of_not_public L hp]

private theorem fgHeaders_atCut (r : Run (epbsFamily ep) E) (i : Nat) (v : V) :
    FGHeaders (r.stateBefore i v).st := by
  induction i with
  | zero =>
    refine ⟨Headers.init _ _, fun root B hB => ?_⟩
    change (if root = ep.genesisRoot then some _ else none) = some B at hB
    split at hB
    · cases hB
      exact ⟨0, List.mem_singleton_self _⟩
    · cases hB
  | succ i ih =>
    cases he : r.events[i]? with
    | none =>
      simpa only [Run.stateBefore, List.take_add_one, he, Option.toList_none, List.append_nil]
        using ih
    | some e =>
      rw [r.stateBefore_succ he]
      cases e with
      | tick w t =>
        by_cases h : v = w
        · subst w
          simp only [Run.step, Function.update_self]
          exact r.tick_invariant FGHeaders _ _ _ (fun _ d _ h => h.act d)
            (fun _ o ds _ h => h.recordOwn o ds) ih
        · simpa only [Run.step, Function.update_of_ne h] using ih
      | deliver w o t =>
        by_cases h : v = w
        · subst w
          simp only [Run.step, Function.update_self]
          exact r.deliver_invariant FGHeaders _ _ _ _ (fun _ d _ h => h.act d)
            (fun _ o ds _ h => h.recordOwn o ds) ih
        · simpa only [Run.step, Function.update_of_ne h] using ih
      | restart w t =>
        by_cases h : v = w
        · subst w
          simp only [Run.step, Function.update_self]
          have he := ih.1.erase
          exact ih.keep (ih.1.congr he rfl) rfl (fun _ hm => he.symm ▸ hm)
        · simpa only [Run.step, Function.update_of_ne h] using ih

/-- Every header in the accepted FG store is retained by AC, with payment evidence erased. -/
theorem eraseBlock_mem_retained (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v i).node.fg.tree) :
    eraseBlock B ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst := by
  obtain ⟨u, hu⟩ := (fgHeaders_atCut r.2 i v).2 B.root B hB
  exact List.mem_map.mpr ⟨(eraseBlock B, u), hu, rfl⟩

/-- Away from genesis, the erased FG store consists of admitted wire proposals. -/
theorem fg_wireProposal (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {B : Beacon (Fintype.card V)}
    (hB : B ∈ eraseBlock '' (Reads.atCut r v i).node.fg.tree) (hg : B.root ≠ ep.genesisRoot) :
    WireProposal ep r B := by
  obtain ⟨D, hD, rfl⟩ := hB
  obtain ⟨u, hu⟩ := (fgHeaders_atCut r.2 i v).2 D.root D hD
  exact retained_wireProposal r v i hu hg

end Consensus.EpbsGoldilocks

end
