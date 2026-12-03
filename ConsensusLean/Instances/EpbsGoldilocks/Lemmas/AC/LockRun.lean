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

/-- **A node invariant liftable through node events.** `Q` holds initially and is kept, at every
node with the lock chain, by each place where an event changes the node: a change of the other
local fields; a node change that keeps the store and every AC field except tallies, declarations,
proposal receipts, input and blocks (and the record); a received AC message held in `seen` with
its authentic object, or a local observation; a node block call whose block binds its parent's
payload status; a processed attestation; the tick call; and a restart. -/
structure NodeLift (Q : Local ep p → Prop) : Prop where
  init : ∀ k own, Q (Family.init ep p k own)
  frame : ∀ L U : Local ep p, AC.NodeChain L.node → Q L → U.key = L.key → U.node = L.node → Q U
  keep : ∀ L U : Local ep p, AC.NodeChain L.node → Q L → U.key = L.key →
    U.node.fg = L.node.fg → (∃ tal dec rcp inp blk, U.node.ac = { L.node.ac with
      tallies := tal
      declarations := dec
      proposalReceipts := rcp
      input := inp
      blocks := blk }) → Q U
  message : ∀ (L : Local ep p) (m : Message p.n), AC.NodeChain L.node → Q L →
    ((∃ o ∈ L.seen, o.msg = .data (.ac m) ∧ authentic o m) ∨ ∃ x, m = .observation x) →
    Q (transition L (Goldilocks.Node.onMessage L.key L.node L.time m))
  block : ∀ (L : Local ep p) (B : Beacon p.n), AC.NodeChain L.node → Q L →
    (∀ P ∈ L.node.fg.tree, B.parent = some P.root → B.acPayload.parentPayload = none ∨
      B.acPayload.parentPayload = some P.acPayload.bid.digest) →
    Q {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1}
  attestation : ∀ (L : Local ep p) (a : FG.Att p.n), AC.NodeChain L.node → Q L →
    Q {L with node := (Goldilocks.Node.onAttestation L.node a).1}
  tick : ∀ (L : Local ep p) (t : Time), AC.NodeChain L.node → Q L →
    Q {L with node := (Goldilocks.Node.acCall L.key L.node t .tick).1}
  restart : ∀ (L : Local ep p) (k : Fin p.n) (t : Time), AC.NodeChain L.node → Q L →
    Q { L with
      time := t
      pending := []
      inbox := []
      outbox := []
      atTick := false
      node := (Goldilocks.Node.restart k L.node t).1 }

private theorem proposal_ac (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) : ∃ tal blk, (AC.proposal sp (eraseState A) Φ t).1 = { A with
      tallies := tal
      declarations := A.declarations
      proposalReceipts := A.proposalReceipts
      input := A.input
      blocks := blk } := by
  unfold AC.proposal
  dsimp only
  split
  · exact ⟨A.tallies, _, rfl⟩
  · exact ⟨_, _, rfl⟩

section Lift

variable {Q : Local ep p → Prop} (H : NodeLift Q)
include H

private def Inv (Q : Local ep p → Prop) (L : Local ep p) : Prop :=
  Q L ∧ AC.NodeChain (sp := params L) L.node

private theorem invFrame {L U : Local ep p} (h : Inv Q L) (hk : U.key = L.key)
    (hn : U.node = L.node) : Inv Q U :=
  ⟨H.frame L U h.2 h.1 hk hn, by rw [hn]; exact h.2⟩

private theorem invKeep {L U : Local ep p} (h : Inv Q L) (hk : U.key = L.key)
    (hf : U.node.fg = L.node.fg) {tal dec rcp inp blk}
    (ha : U.node.ac = { L.node.ac with
      tallies := tal
      declarations := dec
      proposalReceipts := rcp
      input := inp
      blocks := blk }) : Inv Q U :=
  ⟨H.keep L U h.2 h.1 hk hf ⟨tal, dec, rcp, inp, blk, ha⟩,
    AC.nodeChain_keep h.2 hf (by rw [ha])⟩

private theorem invMessage {L : Local ep p} (h : Inv Q L) (m : Message p.n)
    (hc : (∃ o ∈ L.seen, o.msg = .data (.ac m) ∧ authentic o m) ∨ ∃ x, m = .observation x) :
    Inv Q (transition L (Goldilocks.Node.onMessage L.key L.node L.time m)) :=
  ⟨H.message L m h.2 h.1 hc, AC.nodeChain_acCall h.2 _ _ _⟩

private theorem invIngest {L : Local ep p} (h : Inv Q L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Inv Q (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · exact invFrame H h rfl rfl
  let L' : Local ep p := { L with
    seen := o :: L.seen
    relay := if o.auth = .none then L.relay else o :: L.relay }
  have hL' : Inv Q L' := invFrame H h rfl rfl
  split
  · rename_i m hm
    split
    · rename_i ha
      exact invMessage H hL' m (Or.inl ⟨o, List.mem_cons_self, hm, ha⟩)
    · exact hL'
  · split
    · rename_i a _ _
      have h₁ : Inv Q {L' with node := (Goldilocks.Node.onAttestation L'.node a).1} :=
        ⟨H.attestation L' a hL'.2 hL'.1, AC.nodeChain_fgAttestation hL'.2 a⟩
      exact invFrame H h₁ rfl rfl
    · exact hL'
  · exact hL'
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · rename_i hguard
        let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations B.root
          (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)
        let U : Local ep p := { L' with
          node := {L.node with ac := {L.node.ac with declarations := decl}} }
        have hU : Inv Q U := invKeep H hL' rfl rfl (tal := L.node.ac.tallies)
          (rcp := L.node.ac.proposalReceipts) (inp := L.node.ac.input)
          (blk := L.node.ac.blocks) rfl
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
        have hV : Inv Q {U with node := (Goldilocks.Node.onBlock U.key U.node U.time B).1} :=
          ⟨H.block U B hU.2 hU.1 hbind, AC.nodeChain_onBlock hU.2 _ _ B hbind⟩
        let W := transition U (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hw : Inv Q W := invFrame H hV rfl rfl
        change Inv Q (if W.node.fg.blocks B.root = some B then _ else W)
        split
        · exact invFrame H hw rfl rfl
        · exact hw
      · exact hL'
    · exact hL'

private theorem invRelease {L : Local ep p} (h : Inv Q L) : Inv Q (Family.release L) := by
  unfold Family.release
  dsimp only
  split
  · exact invFrame H h rfl rfl
  · exact invFrame H h rfl rfl

private theorem invRetry (k : Nat) {L : Local ep p} (h : Inv Q L) :
    Inv Q (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have h' : Inv Q {L with pending := L.pending.erase e} := invFrame H h rfl rfl
      exact ih (invRelease H (invIngest H h' e.1 e.2))

private theorem invNote {L : Local ep p} (h : Inv Q L) (os : List (Object p.n))
    (ds : List (Item p.n × Nat)) : Inv Q (Family.noteProposals L os ds) :=
  invKeep H h rfl rfl (tal := L.node.ac.tallies) (dec := L.node.ac.declarations)
    (inp := L.node.ac.input) (blk := L.node.ac.blocks) rfl

private theorem invProcess {L : Local ep p} (h : Inv Q L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Inv Q (Family.process L o ds) := by
  unfold Family.process
  apply List.foldlRecOn (motive := Inv Q) _ _ (invNote H h o.parts ds)
  intro U hu x _
  exact invRetry H _ (invRelease H (invIngest H hu x ds))

private theorem invRecordOwn {L : Local ep p} (h : Inv Q L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Inv Q (Family.recordOwn L o ds) := by
  let v := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hu := invRetry H (if L.atTick then 0 else v.pending.length)
    (invRelease H (invIngest H (invNote H h [o] ds) o ds))
  unfold Family.recordOwn
  dsimp only
  generalize Family.retry (if L.atTick then 0 else v.pending.length) v = U at hu ⊢
  split
  · split
    · exact invRetry H _ (invMessage H hu _ (Or.inr ⟨_, rfl⟩))
    · exact hu
  · exact hu

private theorem invAct {L : Local ep p} (h : Inv Q L) (d : Duty) :
    Inv Q (Family.act L d).1 := by
  classical
  cases d with
  | retry => exact invRetry H _ h
  | receive t =>
    have h' : Inv Q {L with time := t, inbox := []} := invFrame H h rfl rfl
    have hf : Inv Q (L.inbox.foldl (fun u (e : Object p.n × List (Item p.n × Nat)) =>
        process u e.1 e.2) {L with time := t, inbox := []}) := by
      apply List.foldlRecOn (motive := Inv Q) _ _ h'
      intro U hu e _
      exact invProcess H hu e.1 e.2
    exact invFrame H hf rfl rfl
  | release => exact invFrame H (invRelease H h) rfl rfl
  | tick t =>
    have h₁ : Inv Q {L with node := (Goldilocks.Node.acCall L.key L.node t .tick).1} :=
      ⟨H.tick L t h.2 h.1, AC.nodeChain_acCall h.2 _ _ _⟩
    exact invFrame H (invFrame H h₁ rfl rfl) rfl rfl
  | propose s =>
    simp only [Family.act]
    obtain ⟨tal, blk, he⟩ := proposal_ac (params L) L.node.ac
      (eraseFrame (show Frame p.n from Goldilocks.Node.frame L.node)) L.time
    have hk : Inv Q {L with node := (Goldilocks.Node.acProposal L.node L.time).1} :=
      invKeep H h rfl rfl he
    split
    · exact hk
    · exact invFrame H hk rfl rfl
  | offer s =>
    simp only [Family.act]
    split
    · exact invFrame H h rfl rfl
    · exact h
  | attest =>
    have hk : Inv Q {L with node := (Goldilocks.Node.acToFG L.node L.time).1} :=
      invKeep H h rfl rfl (tal := L.node.ac.tallies) (dec := L.node.ac.declarations)
        (rcp := L.node.ac.proposalReceipts) (inp := L.node.ac.input) rfl
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [Family.act_attest_of_public L hp]
      dsimp only
      split
      · exact hk
      · split
        · exact hk
        · exact invKeep H hk rfl rfl (tal := L.node.ac.tallies)
            (dec := L.node.ac.declarations) (rcp := L.node.ac.proposalReceipts)
            (inp := L.node.ac.input) (blk := (eraseState L.node.ac).blocks) rfl
    · rw [Family.act_attest_of_not_public L hp]
      exact h

end Lift

/-- **The lift through node events.** A node invariant `Q` liftable through node events holds,
together with the node chain, at every cut of every node of a run. -/
theorem nodeLift_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {Q : Local ep (pubOf r.1) → Prop} (H : NodeLift Q)
    (v : V) (i : Nat) :
    Q (Reads.atCut r v i) ∧
      AC.NodeChain (sp := params (Reads.atCut r v i)) (Reads.atCut r v i).node := by
  induction i with
  | zero => exact ⟨H.init (r.2.ownKey v) (fun r' => decide (r.2.ownKey v ∈ r.2.sel r')),
    AC.nodeChain_init _ rfl⟩
  | succ i ih =>
    change Inv Q (Reads.atCut r v i) at ih
    change Inv Q (Reads.atCut r v (i + 1))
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
          exact r.2.tick_invariant (Inv Q) _ v t (fun s d _ hs => invAct H hs d)
            (fun s o ds _ hs => invRecordOwn H hs o ds)
            (invKeep H ih rfl rfl (tal := _) (dec := _) (rcp := _) (blk := _) rfl)
        | deliver w o t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          exact r.2.deliver_invariant (Inv Q) _ v o t (fun s d _ hs => invAct H hs d)
            (fun s x ds _ hs => invRecordOwn H hs x ds) (invFrame H ih rfl rfl)
        | restart w t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          exact ⟨H.restart _ (r.2.ownKey v) t ih.2 ih.1, AC.nodeChain_acCall ih.2 _ _ _⟩
      · cases e <;> simp only [Event.node] at hw <;>
          simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih

/-- `NodeChain` itself lifts, with the trivial invariant. -/
theorem nodeLift_true : NodeLift (ep := ep) (p := p) (fun _ => True) :=
  ⟨fun _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩

/-- **The node chain at every cut.** Every node of an ePBS run has, at every event cut, a
reachable FG store with bound parent edges, lock targets named by held blocks, and the lock chain
in its erased frame. -/
theorem nodeChain_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    AC.NodeChain (sp := params (Reads.atCut r v i)) (Reads.atCut r v i).node :=
  (nodeLift_atCut r (Q := fun _ => True) nodeLift_true v i).2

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
