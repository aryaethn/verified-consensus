module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

/-! # The lock chain at every cut of a run

Every node of an ePBS run keeps, at every event cut, a reachable FG store whose parent edges all
bind a status, lock targets named by held blocks, and the lock chain in its erased frame. The
frame is then well formed for the one-frame lemmas of `LockChain`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

section Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Goldilocks.Store P ACP}

/-- A held block's parent root names a held block. -/
theorem Store.parent_held (hr : st.Reachable acp₀) {C : NodeBlock P ACP} (hC : C ∈ st.tree)
    {r : Nat} (hp : C.parent = some r) : ∃ Q ∈ st.tree, Q.root = r := by
  have h := (Store.accepted_tree P ACP acp₀ st hr).2.2.2 C hC
  cases h with
  | refl => cases hp
  | tail _ he =>
    obtain ⟨hQ, -, hQC⟩ := he
    exact ⟨_, hQ, Option.some.inj (hQC.symm.trans hp)⟩

end Store

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- The node-level chain: a reachable store with bound parent edges, lock targets named by held
blocks, and the lock chain in the erased frame. -/
def NodeChain (nd : Goldilocks.NodeState (epbsAC sp)) : Prop :=
  nd.fg.Reachable (epbsAC sp).genesisPayload ∧ BoundTree nd.fg.tree ∧
    (∀ l ∈ nd.ac.locks, ∃ X ∈ nd.fg.tree, X.root = l.target.root) ∧
    LockChain (eraseFrame (Goldilocks.Node.frame nd)) nd.ac

theorem nodeChain_iff {nd : Goldilocks.NodeState (epbsAC sp)} :
    NodeChain nd ↔ nd.fg.Reachable (epbsAC sp).genesisPayload ∧ BoundTree nd.fg.tree ∧
      (∀ l ∈ nd.ac.locks, ∃ X ∈ nd.fg.tree, X.root = l.target.root) ∧
      LockChain (eraseFrame (Goldilocks.Node.frame nd)) nd.ac := Iff.rfl

section Frame

variable {st : Goldilocks.Store sp.toParams (Header sp.n)}
  (hr : st.Reachable (epbsAC sp).genesisPayload)
include hr

/-- The erased frame of a reachable store is finite. -/
theorem erase_finite : (eraseFrame st.toFrame).tree.Finite :=
  ((Store.accepted_tree _ _ _ st hr).1.subset (fun _ h => h.1)).image _

/-- Roots are injective on the erased frame of a reachable store. -/
theorem erase_injOn : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame st.toFrame).tree := by
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ he
  rw [(Store.accepted_tree _ _ _ st hr).2.1.1 hX.1 hY.1 he]

/-- The root is in the erased frame of a reachable store. -/
theorem erase_F_mem : (eraseFrame st.toFrame).F ∈ (eraseFrame st.toFrame).tree :=
  ⟨st.F, ⟨(Store.cache_invariants _ _ _ st hr).1, .refl⟩, rfl⟩

omit hr in
/-- **The erased frame of a reachable bound store is anchored.** -/
theorem erase_anchored (hb : BoundTree st.tree) (y : Node)
    (hy : ∃ B ∈ (eraseFrame st.toFrame).tree, B.root = y.root) :
    Extends (eraseFrame st.toFrame) ⟨(eraseFrame st.toFrame).F.root, .pending⟩ y := by
  refine anchored_of_bound ?_ ?_ hy
  · rintro _ ⟨C, ⟨hC, hFC⟩, rfl⟩
    exact anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict .refl hFC)
  · exact boundTree_erase (boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hb C hC.1 P hP.1)

end Frame

/-- **An AC call keeps the node chain.** -/
theorem nodeChain_acCall {nd : Goldilocks.NodeState (epbsAC sp)} (h : NodeChain nd)
    (self : Fin sp.n) (t : Time) (c : (epbsAC sp).Call) :
    NodeChain (Goldilocks.Node.acCall self nd t c).1 := by
  obtain ⟨hr, hb, hheld, hc⟩ := h
  refine ⟨hr, hb, ?_, ?_⟩
  · exact step_targets (R := fun r => ∃ X ∈ nd.fg.tree, X.root = r)
      (fun _ ⟨X, hX, he⟩ => ⟨X, hX.1, he ▸ rfl⟩) (erase_F_mem hr) hheld self c
  · exact lockChain_step (erase_finite hr) (erase_injOn hr) (erase_anchored hb) hc self c

/-- **An accepted block keeps the node chain** when it binds its parent's payload status. -/
theorem nodeChain_fgBlock {nd : Goldilocks.NodeState (epbsAC sp)} (h : NodeChain nd)
    {B : Beacon sp.n} {fg' : Goldilocks.Store sp.toParams (epbsAC sp).Payload}
    (hB : nd.fg.onBlock B = some fg')
    (hbind : ∀ Q ∈ nd.fg.tree, B.parent = some Q.root →
      B.acPayload.parentPayload = none ∨ B.acPayload.parentPayload = some Q.acPayload.bid.digest) :
    NodeChain { nd with fg := fg' } := by
  obtain ⟨hr, hb, hheld, hc⟩ := h
  have hr' : fg'.Reachable (epbsAC sp).genesisPayload := hr.tail (Or.inl ⟨B, hB⟩)
  have hT' : fg'.tree = insert B nd.fg.tree :=
    (Store.tree_grows _ _ _ nd.fg hr).1 B fg' hB
  have hnew : nd.fg.blocks B.root = none := (store_onBlock_blocks hB).1
  have hnotin : ∀ X ∈ nd.fg.tree, X.root ≠ B.root := by
    intro X hX he
    have : nd.fg.blocks X.root = some X := hX
    rw [he, hnew] at this
    cases this
  have hcoh := (Store.accepted_tree _ _ _ fg' hr').2.1
  refine ⟨hr', ?_, ?_, ?_⟩
  · refine boundTree_iff.mpr ?_
    intro C hC Q hQ hpar
    rw [hT'] at hC hQ
    have hslot := hcoh.2 Q (hT' ▸ hQ) C (hT' ▸ hC) hpar
    rcases hC with rfl | hC
    · rcases hQ with rfl | hQ
      · exact ((Nat.lt_irrefl _) hslot).elim
      rcases hbind Q hQ hpar with h0 | h1
      · exact ⟨.empty, hpar, hslot, h0⟩
      · exact ⟨.full, hpar, hslot, h1⟩
    · rcases hQ with rfl | hQ
      · obtain ⟨Q', hQ', hQr⟩ := Store.parent_held hr hC hpar
        exact (hnotin Q' hQ' hQr).elim
      · exact boundTree_iff.mp hb C hC Q hQ hpar
  · intro l hl
    obtain ⟨X, hX, he⟩ := hheld l hl
    exact ⟨X, hT' ▸ Set.mem_insert_of_mem _ hX, he⟩
  · have hs := (Store.accept_is_frame_step _ _ _ nd.fg hr).1 B fg' hB
    refine lockChain_frameStep (Φ := nd.fg.toFrame) (Ψ := fg'.toFrame) hs ?_ ?_ hc
    · intro X hX Y hY he
      have sub : insert B nd.fg.toFrame.tree ⊆ fg'.tree := by
        rw [hT']; exact Set.insert_subset_insert (fun _ h => h.1)
      exact hcoh.1 (sub hX) (sub hY) he
    · intro l hl he
      obtain ⟨X, hX, hXr⟩ := hheld l hl
      exact hnotin X hX (hXr.trans he)

/-- A processed attestation keeps the node chain. -/
theorem nodeChain_fgAttestation {nd : Goldilocks.NodeState (epbsAC sp)} (h : NodeChain nd)
    (a : Goldilocks.FG.Att sp.n) : NodeChain { nd with fg := nd.fg.onAttestation a } := by
  obtain ⟨hr, hb, hheld, hc⟩ := h
  have hT : (nd.fg.onAttestation a).tree = nd.fg.tree :=
    (Store.tree_grows _ _ _ nd.fg hr).2 a
  have hΦ : (nd.fg.onAttestation a).toFrame = nd.fg.toFrame :=
    (Store.accept_is_frame_step _ _ _ nd.fg hr).2 a
  refine ⟨hr.tail (Or.inr ⟨a, rfl⟩), hT ▸ hb, hT ▸ hheld, ?_⟩
  change LockChain (eraseFrame (nd.fg.onAttestation a).toFrame) nd.ac
  rw [hΦ]
  exact hc

/-- The node chain reads only the store and the locks. -/
theorem nodeChain_keep {nd nd' : Goldilocks.NodeState (epbsAC sp)} (h : NodeChain nd)
    (hf : nd'.fg = nd.fg) (hl : nd'.ac.locks = nd.ac.locks) : NodeChain nd' := by
  obtain ⟨hr, hb, hheld, hc⟩ := h
  refine ⟨hf ▸ hr, hf ▸ hb, fun l hlk => hf ▸ hheld l (hl ▸ hlk), ?_⟩
  change LockChain (eraseFrame nd'.fg.toFrame) nd'.ac
  rw [hf]
  exact lockChain_of_locks_eq hl hc

/-- **A node block call keeps the node chain** when the block binds its parent's payload
status. -/
theorem nodeChain_onBlock {nd : Goldilocks.NodeState (epbsAC sp)} (h : NodeChain nd)
    (self : Fin sp.n) (t : Time) (B : Beacon sp.n)
    (hbind : ∀ Q ∈ nd.fg.tree, B.parent = some Q.root →
      B.acPayload.parentPayload = none ∨ B.acPayload.parentPayload = some Q.acPayload.bid.digest) :
    NodeChain (Goldilocks.Node.onBlock self nd t B).1 := by
  unfold Goldilocks.Node.onBlock
  split
  · exact h
  split
  · exact h
  · rename_i fg' hfg
    exact nodeChain_acCall (nodeChain_fgBlock h hfg hbind) self t _

/-- An initial node has the node chain. -/
theorem nodeChain_init (a : State sp.n) (ha : a.locks = []) :
    NodeChain (Goldilocks.Node.initWith (epbsAC sp) a) := by
  refine ⟨.refl, ?_, ?_, ?_⟩
  · refine boundTree_iff.mpr ?_
    intro C hC Q hQ hpar
    obtain ⟨-, -, -, hg⟩ := Store.accepted_tree _ _ _ _ (Relation.ReflTransGen.refl :
      (Goldilocks.Store.init (P := sp.toParams) (epbsAC sp).genesisPayload).Reachable
        (epbsAC sp).genesisPayload)
    have hC' : (Goldilocks.Store.init (P := sp.toParams) (epbsAC sp).genesisPayload).blocks
        C.root = some C := hC
    unfold Goldilocks.Store.init at hC'
    dsimp only at hC'
    split at hC'
    · obtain rfl := Option.some.inj hC'
      cases hpar
    · cases hC'
  · intro l hl
    change l ∈ a.locks at hl
    rw [ha] at hl
    cases hl
  · refine lockChain_iff.mpr (locksComparable_iff.mpr ?_)
    intro l hl
    change l ∈ a.locks at hl
    rw [ha] at hl
    cases hl

end AC

namespace Family

open Goldilocks Model Wire

variable {ep : EpbsParams} {p : Public}

private def Inv (L : Local ep p) : Prop := AC.NodeChain (sp := params L) L.node

private theorem Inv.keep {L : Local ep p} (h : Inv L) {nd : NodeState (epbsAC (params L))}
    (hf : nd.fg = L.node.fg) (hl : nd.ac.locks = L.node.ac.locks) :
    AC.NodeChain (sp := params L) nd :=
  AC.nodeChain_keep h hf hl

private theorem Inv.onMessage {L : Local ep p} (h : Inv L) (m : Message p.n) :
    Inv (transition L (Goldilocks.Node.onMessage L.key L.node L.time m)) :=
  AC.nodeChain_acCall h _ _ _

private theorem Inv.ingest {L : Local ep p} (h : Inv L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Inv (Family.ingest L o ds) := by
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
  · rename_i m hm
    split
    · exact Inv.onMessage h m
    · exact h
  · split
    · exact AC.nodeChain_fgAttestation h _
    · exact h
  · exact h
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · rename_i hguard
        let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations B.root
          (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        have hU : Inv U := h.keep rfl rfl
        have hbind : ∀ Q ∈ U.node.fg.tree, B.parent = some Q.root →
            B.acPayload.parentPayload = none ∨
              B.acPayload.parentPayload = some Q.acPayload.bid.digest := by
          intro Q hQ hpar
          obtain ⟨P, hP, hpp⟩ := hguard.2.2.2.1
          have hQr : Q.root = parentRoot ep.genesisRoot i.parent :=
            (Option.some.inj hpar).symm
          have hQb : U.node.fg.blocks Q.root = some Q := hQ
          rw [hQr] at hQb
          obtain rfl : Q = P := Option.some.inj (hQb.symm.trans hP)
          exact hpp
        let W := transition U (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hw : Inv W := AC.nodeChain_onBlock hU _ _ B hbind
        change Inv (if W.node.fg.blocks B.root = some B then _ else W)
        split <;> exact hw
      · exact h
    · exact h

private theorem Inv.release {L : Local ep p} (h : Inv L) : Inv (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem Inv.retry (k : Nat) {L : Local ep p} (h : Inv L) : Inv (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have h' : Inv {L with pending := L.pending.erase e} := h
      exact ih ((h'.ingest e.1 e.2).release)

private theorem Inv.note {L : Local ep p} (h : Inv L) (os : List (Object p.n))
    (ds : List (Item p.n × Nat)) : Inv (Family.noteProposals L os ds) :=
  h.keep rfl rfl

private theorem Inv.process {L : Local ep p} (h : Inv L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Inv (Family.process L o ds) := by
  unfold Family.process
  apply List.foldlRecOn (motive := Inv) _ _ (h.note o.parts ds)
  intro U hu x _
  exact ((hu.ingest x ds).release).retry _

private theorem Inv.recordOwn {L : Local ep p} (h : Inv L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Inv (Family.recordOwn L o ds) := by
  have hu := (((h.note [o] ds).ingest o ds).release).retry
    (Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)).pending.length
  unfold Family.recordOwn
  dsimp only
  split
  · split
    · exact (hu.onMessage _).retry _
    · exact hu
  · exact hu

private theorem Inv.act {L : Local ep p} (h : Inv L) (d : Duty) : Inv (Family.act L d).1 := by
  classical
  cases d with
  | receive t =>
    apply (show ∀ U, Inv U → Inv {U with outbox := []} from fun _ hu => hu)
    have h' : Inv {L with time := t, inbox := []} := h
    apply List.foldlRecOn (motive := Inv) _ _ h'
    intro U hu e _
    exact hu.process e.1 e.2
  | release => exact h.release
  | tick t => exact AC.nodeChain_acCall h _ _ _
  | propose s =>
    simp only [Family.act]
    split <;> exact h.keep rfl AC.proposal_locks
  | offer s =>
    simp only [Family.act]
    split <;> exact h
  | attest =>
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [Family.act_attest_of_public L hp]
      dsimp only
      split
      · exact h.keep rfl rfl
      · split
        · exact h.keep rfl rfl
        · exact h.keep rfl rfl
    · rw [Family.act_attest_of_not_public L hp]
      exact h

private theorem Inv.init (k : Fin p.n) (own : Role → Bool) : Inv (Family.init ep p k own) :=
  AC.nodeChain_init _ rfl

private theorem inv_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) : Inv (Reads.atCut r v i) := by
  induction i with
  | zero => exact Inv.init _ _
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
          exact r.2.tick_invariant Inv _ v t (fun s d _ hs => hs.act d)
            (fun s o ds _ hs => hs.recordOwn o ds) (ih.keep rfl rfl)
        | deliver w o t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          exact r.2.deliver_invariant Inv _ v o t (fun s d _ hs => hs.act d)
            (fun s x ds _ hs => hs.recordOwn x ds) (ih.keep rfl rfl)
        | restart w t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          exact AC.nodeChain_acCall ih _ _ _
      · cases e <;> simp only [Event.node] at hw <;>
          simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih

/-- **The node chain at every cut.** Every node of an ePBS run has, at every event cut, a
reachable FG store with bound parent edges, lock targets named by held blocks, and the lock chain
in its erased frame. -/
theorem nodeChain_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    AC.NodeChain (sp := params (Reads.atCut r v i)) (Reads.atCut r v i).node :=
  inv_atCut r v i

/-- **The erased frame at every cut is anchored, finite, root-injective and rooted**, and the
node's locks form a chain in it. -/
theorem frame_wellFormed_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    let L := Reads.atCut r v i
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    Φ.tree.Finite ∧ Set.InjOn (fun B : Beacon (params L).n => B.root) Φ.tree ∧ Φ.F ∈ Φ.tree ∧
      (∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y) ∧
      AC.LockChain Φ L.node.ac := by
  intro L Φ
  obtain ⟨hr, hb, -, hc⟩ := AC.nodeChain_iff.mp (nodeChain_atCut r v i)
  exact ⟨AC.erase_finite hr, AC.erase_injOn hr, AC.erase_F_mem hr, AC.erase_anchored hb, hc⟩

/-- **The FG source at every cut is below the pre-call anchor**: the block a node hands to
`fg_attest` after cut `i` is the beacon of a node at or below its anchor. -/
theorem toFG_le_anchor_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) {t : Time}
    {B : Beacon (params (Reads.atCut r v i)).n} :
    let L := Reads.atCut r v i
    let Φ := Goldilocks.Node.frame L.node
    ((epbsAC (params L)).toFG L.node.ac Φ t).2 = some B →
    ∃ x, AC.beacon (params L) (eraseFrame Φ) x = B ∧
      Extends (eraseFrame Φ) x (AC.anchor (params L) (eraseState L.node.ac) (eraseFrame Φ) t) := by
  intro L Φ h
  obtain ⟨hT, hR, -, -, hc⟩ := frame_wellFormed_atCut r v i
  exact AC.toFG_le_anchor hT hR hc h

end Family

end Consensus.EpbsGoldilocks

end
