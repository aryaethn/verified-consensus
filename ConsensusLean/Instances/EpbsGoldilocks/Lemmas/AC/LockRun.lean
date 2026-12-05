module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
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
node with the lock chain whose seen objects satisfy `ok`, by each place where an event changes the
node: a change of the other local fields; a node change that keeps the store and every AC field
except tallies (which grow by a prefix), declarations, proposal receipts, input and blocks (and
the record); a received AC message held in `seen` with its authentic object, or a local
observation; a node block call whose block binds its parent's payload status; a processed
attestation; the tick call; and a restart.
In a run, `ok x` says that `x` is a part of an object released or received in the run
(`nodeLift_atCut`). -/
structure NodeLift (ok : Object p.n → Prop) (Q : Local ep p → Prop) : Prop where
  init : ∀ k own, Q (Family.init ep p k own)
  frame : ∀ L U : Local ep p, AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L →
    U.key = L.key → U.node = L.node → Q U
  keep : ∀ L U : Local ep p, AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L → U.key = L.key →
    U.node.fg = L.node.fg → (∃ tal dec rcp inp,
      ∃ blk : {b // b = L.node.ac.blocks ∨ b = (eraseState L.node.ac).blocks},
      U.node.ac = { L.node.ac with
        tallies := List.map (fun q : Tally _ => {q with emittedHead := none}) tal ++
          L.node.ac.tallies
        declarations := dec
        proposalReceipts := rcp
        input := inp
        blocks := blk.1 }) → Q U
  message : ∀ (L : Local ep p) (m : Message p.n), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) →
    Q L → ((∃ o ∈ L.seen, o.msg = .data (.ac m) ∧ authentic o m) ∨ ∃ x, m = .observation x) →
    Q (transition L (Goldilocks.Node.onMessage L.key L.node L.time m))
  block : ∀ (L : Local ep p) (B : Beacon p.n), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) →
    Q L → (∀ P ∈ L.node.fg.tree, B.parent = some P.root → B.acPayload.parentPayload = none ∨
      B.acPayload.parentPayload = some P.acPayload.bid.digest) →
    Q {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1}
  attestation : ∀ (L : Local ep p) (a : FG.Att p.n), AC.NodeChain L.node →
    (∀ o ∈ L.seen, ok o) → Q L → Q {L with node := (Goldilocks.Node.onAttestation L.node a).1}
  tick : ∀ (L : Local ep p) (t : Time), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L →
    Q {L with node := (Goldilocks.Node.acCall L.key L.node t .tick).1}
  restart : ∀ (L : Local ep p) (k : Fin p.n) (t : Time), AC.NodeChain L.node →
    (∀ o ∈ L.seen, ok o) → Q L →
    Q { L with
      time := t
      pending := []
      inbox := []
      outbox := []
      atTick := false
      node := (Goldilocks.Node.restart k L.node t).1 }

/-- **A node invariant liftable through node events while a time guard holds.** As `NodeLift`,
but the sites that process a message, a block or an attestation at the node's clock, and the tick
call at its time, may also assume `G` of that time. In a run, `G` holds at the times of the
node's ticks and deliveries before the cut (`nodeLiftOn_atCut`); restarts are unguarded. -/
structure NodeLiftOn (ok : Object p.n → Prop) (G : Time → Prop) (Q : Local ep p → Prop) :
    Prop where
  init : ∀ k own, Q (Family.init ep p k own)
  frame : ∀ L U : Local ep p, AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L →
    U.key = L.key → U.node = L.node → Q U
  keep : ∀ L U : Local ep p, AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L → U.key = L.key →
    U.node.fg = L.node.fg → (∃ tal dec rcp inp,
      ∃ blk : {b // b = L.node.ac.blocks ∨ b = (eraseState L.node.ac).blocks},
      U.node.ac = { L.node.ac with
        tallies := List.map (fun q : Tally _ => {q with emittedHead := none}) tal ++
          L.node.ac.tallies
        declarations := dec
        proposalReceipts := rcp
        input := inp
        blocks := blk.1 }) → Q U
  message : ∀ (L : Local ep p) (m : Message p.n), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) →
    Q L → G L.time →
    ((∃ o ∈ L.seen, o.msg = .data (.ac m) ∧ authentic o m) ∨ ∃ x, m = .observation x) →
    Q (transition L (Goldilocks.Node.onMessage L.key L.node L.time m))
  block : ∀ (L : Local ep p) (B : Beacon p.n), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) →
    Q L → G L.time → (∀ P ∈ L.node.fg.tree, B.parent = some P.root →
      B.acPayload.parentPayload = none ∨
      B.acPayload.parentPayload = some P.acPayload.bid.digest) →
    Q {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1}
  attestation : ∀ (L : Local ep p) (a : FG.Att p.n), AC.NodeChain L.node →
    (∀ o ∈ L.seen, ok o) → Q L → G L.time →
    Q {L with node := (Goldilocks.Node.onAttestation L.node a).1}
  tick : ∀ (L : Local ep p) (t : Time), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L →
    G t → Q {L with node := (Goldilocks.Node.acCall L.key L.node t .tick).1}
  restart : ∀ (L : Local ep p) (k : Fin p.n) (t : Time), AC.NodeChain L.node →
    (∀ o ∈ L.seen, ok o) → Q L →
    Q { L with
      time := t
      pending := []
      inbox := []
      outbox := []
      atTick := false
      node := (Goldilocks.Node.restart k L.node t).1 }

/-- **The step fields of `NodeLiftOn`**, without the initial state and the restart: they carry an
invariant, or a relation to a fixed earlier state, through one node event other than a restart
(`nodeStepOn_succ`). A restart clears the pool and the queues, so a relation that mentions them is
handled there directly. -/
structure NodeStepOn (ok : Object p.n → Prop) (G : Time → Prop) (Q : Local ep p → Prop) :
    Prop where
  frame : ∀ L U : Local ep p, AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L →
    U.key = L.key → U.node = L.node → Q U
  keep : ∀ L U : Local ep p, AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L → U.key = L.key →
    U.node.fg = L.node.fg → (∃ tal dec rcp inp,
      ∃ blk : {b // b = L.node.ac.blocks ∨ b = (eraseState L.node.ac).blocks},
      U.node.ac = { L.node.ac with
        tallies := List.map (fun q : Tally _ => {q with emittedHead := none}) tal ++
          L.node.ac.tallies
        declarations := dec
        proposalReceipts := rcp
        input := inp
        blocks := blk.1 }) → Q U
  message : ∀ (L : Local ep p) (m : Message p.n), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) →
    Q L → G L.time →
    ((∃ o ∈ L.seen, o.msg = .data (.ac m) ∧ authentic o m) ∨ ∃ x, m = .observation x) →
    Q (transition L (Goldilocks.Node.onMessage L.key L.node L.time m))
  block : ∀ (L : Local ep p) (B : Beacon p.n), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) →
    Q L → G L.time → (∀ P ∈ L.node.fg.tree, B.parent = some P.root →
      B.acPayload.parentPayload = none ∨
      B.acPayload.parentPayload = some P.acPayload.bid.digest) →
    Q {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1}
  attestation : ∀ (L : Local ep p) (a : FG.Att p.n), AC.NodeChain L.node →
    (∀ o ∈ L.seen, ok o) → Q L → G L.time →
    Q {L with node := (Goldilocks.Node.onAttestation L.node a).1}
  tick : ∀ (L : Local ep p) (t : Time), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L →
    G t → Q {L with node := (Goldilocks.Node.acCall L.key L.node t .tick).1}

/-- A guarded lift has the step fields. -/
theorem NodeLiftOn.toStep {ok : Object p.n → Prop} {G : Time → Prop} {Q : Local ep p → Prop}
    (H : NodeLiftOn ok G Q) : NodeStepOn ok G Q :=
  ⟨H.frame, H.keep, H.message, H.block, H.attestation, H.tick⟩

/-- A step lift under a guard is a step lift under every stronger guard. -/
theorem NodeStepOn.mono {ok : Object p.n → Prop} {G G' : Time → Prop} {Q : Local ep p → Prop}
    (H : NodeStepOn ok G Q) (hG : ∀ τ, G' τ → G τ) : NodeStepOn ok G' Q :=
  ⟨H.frame, H.keep, fun L m hc hs hq hg => H.message L m hc hs hq (hG _ hg),
    fun L B hc hs hq hg => H.block L B hc hs hq (hG _ hg),
    fun L a hc hs hq hg => H.attestation L a hc hs hq (hG _ hg),
    fun L t hc hs hq hg => H.tick L t hc hs hq (hG _ hg)⟩

/-- An unguarded lift is a lift under any guard. -/
theorem NodeLift.on {ok : Object p.n → Prop} {Q : Local ep p → Prop} (H : NodeLift ok Q)
    (G : Time → Prop) : NodeLiftOn ok G Q :=
  ⟨H.init, H.frame, H.keep, fun L m hc hs hq _ => H.message L m hc hs hq,
    fun L B hc hs hq _ => H.block L B hc hs hq, fun L a hc hs hq _ => H.attestation L a hc hs hq,
    fun L t hc hs hq _ => H.tick L t hc hs hq, H.restart⟩

private theorem proposal_ac (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) : ∃ tal, ∃ blk : {b // b = A.blocks ∨ b = (eraseState A).blocks},
      (AC.proposal sp (eraseState A) Φ t).1 = { A with
      tallies := List.map (fun q : Tally _ => {q with emittedHead := none}) tal ++ A.tallies
      declarations := A.declarations
      proposalReceipts := A.proposalReceipts
      input := A.input
      blocks := blk.1 } := by
  unfold AC.proposal
  dsimp only
  split
  · exact ⟨[], ⟨_, Or.inr rfl⟩, rfl⟩
  · exact ⟨(AC.walk sp (eraseState A) Φ t true).1.tallies.take 1, ⟨_, Or.inr rfl⟩, rfl⟩

section Seen

variable {ok : Object p.n → Prop}

/-- Seen objects satisfy `ok`, and so do the parts of every queued object. -/
def SeenOk (ok : Object p.n → Prop) (L : Local ep p) : Prop :=
  (∀ o ∈ L.seen, ok o) ∧ ∀ e ∈ L.pending ++ L.inbox, ∀ x ∈ e.1.parts, ok x

theorem seenOk_iff {L : Local ep p} : SeenOk ok L ↔
    (∀ o ∈ L.seen, ok o) ∧ ∀ e ∈ L.pending ++ L.inbox, ∀ x ∈ e.1.parts, ok x := Iff.rfl

theorem seenOk_ingest {L : Local ep p} (h : SeenOk ok L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (hp : ∀ x ∈ o.parts, ok x) :
    SeenOk ok (Family.ingest L o ds) := by
  classical
  have key : SeenOk ok { L with
      seen := o :: L.seen
      relay := if o.auth = .none then L.relay else o :: L.relay } := by
    refine ⟨fun x hx => ?_, h.2⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp x (Obj.Contains.refl x)
    · exact h.1 x hx
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · refine ⟨h.1, fun e he => ?_⟩
    change e ∈ (if (o, ds) ∈ L.pending then L.pending else L.pending ++ [(o, ds)]) ++ L.inbox
      at he
    split at he
    · exact h.2 e he
    · rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exact h.2 e (List.mem_append_left _ he)
        · obtain rfl := List.mem_singleton.mp he
          exact hp
      · exact h.2 e (List.mem_append_right _ he)
  repeat' split
  all_goals exact key

theorem seenOk_release {L : Local ep p} (h : SeenOk ok L) :
    SeenOk ok (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

theorem seenOk_erase [BEq (Object p.n × List (Item p.n × Nat))] {L : Local ep p}
    (h : SeenOk ok L)
    (e : Object p.n × List (Item p.n × Nat)) :
    SeenOk ok {L with pending := L.pending.erase e} :=
  ⟨h.1, fun f hf => h.2 f (by
    rcases List.mem_append.mp hf with hf | hf
    · exact List.mem_append_left _ (List.mem_of_mem_erase hf)
    · exact List.mem_append_right _ hf)⟩

end Seen

section Lift

variable {ok : Object p.n → Prop} {G : Time → Prop} {Q : Local ep p → Prop}
  (H : NodeStepOn ok G Q)
include H

/-- The lifted invariant inside one node event. -/
def Inv0 (Q : Local ep p → Prop) (L : Local ep p) : Prop :=
  Q L ∧ AC.NodeChain (sp := params L) L.node

/-- The lifted invariant between steps, with the seen provenance. -/
def Inv (ok : Object p.n → Prop) (Q : Local ep p → Prop) (L : Local ep p) : Prop :=
  Inv0 Q L ∧ SeenOk ok L

/-- The lifted invariant inside a guarded event: the clock satisfies the guard. -/
def InvG (ok : Object p.n → Prop) (G : Time → Prop) (Q : Local ep p → Prop)
    (L : Local ep p) : Prop :=
  Inv ok Q L ∧ G L.time

omit H in
theorem inv0_iff {L : Local ep p} : Inv0 Q L ↔ Q L ∧ AC.NodeChain (sp := params L) L.node :=
  Iff.rfl

omit H in
theorem inv_iff {L : Local ep p} : Inv ok Q L ↔ Inv0 Q L ∧ SeenOk ok L := Iff.rfl

omit H in
theorem invG_iff {L : Local ep p} : InvG ok G Q L ↔
    ((Q L ∧ AC.NodeChain (sp := params L) L.node) ∧ SeenOk ok L) ∧ G L.time := Iff.rfl

theorem invFrame {L U : Local ep p} (h : Inv0 Q L) (hs : ∀ o ∈ L.seen, ok o)
    (hk : U.key = L.key) (hn : U.node = L.node) : Inv0 Q U :=
  ⟨H.frame L U h.2 hs h.1 hk hn, by rw [hn]; exact h.2⟩

theorem invKeep {L U : Local ep p} (h : Inv0 Q L) (hs : ∀ o ∈ L.seen, ok o)
    (hk : U.key = L.key) (hf : U.node.fg = L.node.fg) {tal dec rcp inp}
    {blk : {b // b = L.node.ac.blocks ∨ b = (eraseState L.node.ac).blocks}}
    (ha : U.node.ac = { L.node.ac with
      tallies := List.map (fun q : Tally _ => {q with emittedHead := none}) tal ++ L.node.ac.tallies
      declarations := dec
      proposalReceipts := rcp
      input := inp
      blocks := blk.1 }) : Inv0 Q U :=
  ⟨H.keep L U h.2 hs h.1 hk hf ⟨tal, dec, rcp, inp, blk, ha⟩,
    AC.nodeChain_keep h.2 hf (by rw [ha])⟩

theorem invMessage {L : Local ep p} (h : Inv0 Q L) (hs : ∀ o ∈ L.seen, ok o)
    (hG : G L.time) (m : Message p.n)
    (hc : (∃ o ∈ L.seen, o.msg = .data (.ac m) ∧ authentic o m) ∨ ∃ x, m = .observation x)
    (origin : Option (Object p.n)) :
    Inv0 Q (publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) :=
  invFrame H (L := transition L (Goldilocks.Node.onMessage L.key L.node L.time m))
    ⟨H.message L m h.2 hs h.1 hG hc, AC.nodeChain_acCall h.2 _ _ _⟩ hs rfl rfl

theorem invIngest0 {L : Local ep p} (h : Inv0 Q L) (hs : ∀ o ∈ L.seen, ok o)
    (hG : G L.time) (o : Object p.n) (ho : ok o) (ds : List (Item p.n × Nat)) :
    Inv0 Q (Family.ingest L o ds) := by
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
  · exact invFrame H h hs rfl rfl
  let L' : Local ep p := { L with seen := o :: L.seen }
  have hL' : Inv0 Q L' := invFrame H h hs rfl rfl
  have hs' : ∀ x ∈ L'.seen, ok x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ho
    · exact hs x hx
  split
  · rename_i m hm
    split
    · rename_i ha
      exact invMessage H
        (L := {L' with relay := if (∀ x, m ≠ Message.observation x) then o :: L.relay else L.relay})
        (invFrame H h hs rfl rfl) hs' hG m
        (Or.inl ⟨o, List.mem_cons_self, hm, ha⟩) (some o)
    · exact hL'
  · split
    · rename_i a _ _
      have h₁ : Inv0 Q {L' with node := (Goldilocks.Node.onAttestation L'.node a).1} :=
        ⟨H.attestation L' a hL'.2 hs' hL'.1 hG, AC.nodeChain_fgAttestation hL'.2 a⟩
      exact invFrame (U := transition {L' with relay := o :: L.relay} _) H h₁ hs' rfl rfl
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
        have hU : Inv0 Q U := invKeep H hL' hs' rfl rfl (tal := [])
          (rcp := L.node.ac.proposalReceipts) (inp := L.node.ac.input)
          (blk := ⟨_, Or.inl rfl⟩) rfl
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
        have hV : Inv0 Q {U with node := (Goldilocks.Node.onBlock U.key U.node U.time B).1} :=
          ⟨H.block U B hU.2 hs' hU.1 hG hbind, AC.nodeChain_onBlock hU.2 _ _ B hbind⟩
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hw : Inv0 Q W := invFrame H hV hs' rfl rfl
        change Inv0 Q (if W.node.fg.blocks B.root = some B then _ else W)
        split
        · exact invFrame H hw hs' rfl rfl
        · exact hw
      · exact hL'
    · exact hL'

omit H in
private theorem release_time (L : Local ep p) : (Family.release L).time = L.time := by
  unfold Family.release
  dsimp only
  split <;> rfl

theorem invIngest {L : Local ep p} (h : InvG ok G Q L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (hp : ∀ x ∈ o.parts, ok x) :
    InvG ok G Q (Family.ingest L o ds) :=
  ⟨⟨invIngest0 H h.1.1 h.1.2.1 h.2 o (hp o (Obj.Contains.refl o)) ds,
    seenOk_ingest h.1.2 o ds hp⟩,
    by
      have ht := congrArg Prod.snd (ingest_key_time L o ds)
      dsimp only at ht
      rw [ht]
      exact h.2⟩

theorem invRelease {L : Local ep p} (h : InvG ok G Q L) :
    InvG ok G Q (Family.release L) := by
  refine ⟨⟨?_, seenOk_release h.1.2⟩, (release_time L) ▸ h.2⟩
  unfold Family.release
  dsimp only
  split
  · exact invFrame H h.1.1 h.1.2.1 rfl rfl
  · exact invFrame H h.1.1 h.1.2.1 rfl rfl

theorem invRetry (k : Nat) {L : Local ep p} (h : InvG ok G Q L) :
    InvG ok G Q (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have h' : InvG ok G Q {L with pending := L.pending.erase e} :=
        ⟨⟨invFrame H h.1.1 h.1.2.1 rfl rfl, seenOk_erase h.1.2 e⟩, h.2⟩
      exact ih (invRelease H (invIngest H h' e.1 e.2
        (h.1.2.2 e (List.mem_append_left _ (List.mem_of_find?_eq_some he)))))

theorem invNote {L : Local ep p} (h : InvG ok G Q L) (os : List (Object p.n))
    (ds : List (Item p.n × Nat)) : InvG ok G Q (Family.noteProposals L os ds) :=
  ⟨⟨invKeep H h.1.1 h.1.2.1 rfl rfl (tal := []) (dec := L.node.ac.declarations)
    (inp := L.node.ac.input) (blk := ⟨_, Or.inl rfl⟩) rfl, h.1.2⟩, h.2⟩

theorem invProcess {L : Local ep p} (h : InvG ok G Q L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (hp : ∀ x ∈ o.parts, ok x) :
    InvG ok G Q (Family.process L o ds) := by
  unfold Family.process
  apply List.foldlRecOn (motive := InvG ok G Q) _ _ (invNote H h o.parts ds)
  intro U hu x hx
  exact invRetry H _ (invRelease H (invIngest H hu x ds
    (fun y hy => hp y (Obj.Contains.trans (List.mem_reverse.mp hx) hy))))

theorem invRecordOwn {L : Local ep p} (h : InvG ok G Q L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (hp : ∀ x ∈ o.parts, ok x) :
    InvG ok G Q (Family.recordOwn L o ds) := by
  let S := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hu := invRetry H (if L.atTick then 0 else S.pending.length)
    (invRelease H (invIngest H (invNote H h [o] ds) o ds hp))
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S.pending.length) S = U at hu ⊢
    split
    · exact invRetry H _
        ⟨⟨invMessage H hu.1.1 hu.1.2.1 hu.2 _ (Or.inr ⟨_, rfl⟩) none, hu.1.2⟩, hu.2⟩
    · exact hu
  · exact hu

theorem invAct {L : Local ep p} (h : InvG ok G Q L) (d : Duty)
    (hd : ∀ t, d = .receive t ∨ d = .tick t → G t) : InvG ok G Q (Family.act L d).1 := by
  classical
  cases d with
  | receive t =>
    have h' : InvG ok G Q {L with time := t, inbox := []} :=
      ⟨⟨invFrame H h.1.1 h.1.2.1 rfl rfl, h.1.2.1, fun e he =>
        h.1.2.2 e (List.mem_append_left _ (by simpa using he))⟩, hd t (Or.inl rfl)⟩
    have hf : InvG ok G Q (L.inbox.foldl (fun u (e : Object p.n × List (Item p.n × Nat)) =>
        process u e.1 e.2) {L with time := t, inbox := []}) := by
      apply List.foldlRecOn (motive := InvG ok G Q) _ _ h'
      intro U hu e he
      exact invProcess H hu e.1 e.2 (h.1.2.2 e (List.mem_append_right _ he))
    exact ⟨⟨invFrame H hf.1.1 hf.1.2.1 rfl rfl, hf.1.2⟩, hf.2⟩
  | release =>
    have hr := invRelease H h
    exact ⟨⟨invFrame H hr.1.1 hr.1.2.1 rfl rfl, hr.1.2⟩, hr.2⟩
  | retry =>
    have hr := invRetry H L.pending.length h
    exact ⟨⟨invFrame H hr.1.1 hr.1.2.1 rfl rfl, hr.1.2⟩, hr.2⟩
  | tick t =>
    have h₁ : Inv0 Q {L with node := (Goldilocks.Node.acCall L.key L.node t .tick).1} :=
      ⟨H.tick L t h.1.1.2 h.1.2.1 h.1.1.1 (hd t (Or.inr rfl)), AC.nodeChain_acCall h.1.1.2 _ _ _⟩
    exact ⟨⟨invFrame H (invFrame H h₁ h.1.2.1 rfl rfl) h.1.2.1 rfl rfl, h.1.2⟩, h.2⟩
  | propose s =>
    simp only [Family.act]
    obtain ⟨tal, blk, he⟩ := proposal_ac (params L) L.node.ac
      (eraseFrame (show Frame p.n from Goldilocks.Node.frame L.node)) L.time
    have hk : Inv0 Q {L with node := (Goldilocks.Node.acProposal L.node L.time).1} :=
      invKeep H h.1.1 h.1.2.1 rfl rfl he
    split
    · exact ⟨⟨hk, h.1.2⟩, h.2⟩
    · exact ⟨⟨invFrame H hk h.1.2.1 rfl rfl, h.1.2⟩, h.2⟩
  | offer s =>
    simp only [Family.act]
    split
    · exact ⟨⟨invFrame H h.1.1 h.1.2.1 rfl rfl, h.1.2⟩, h.2⟩
    · exact h
  | attest =>
    have hk : Inv0 Q {L with node := (Goldilocks.Node.acToFG L.node L.time).1} :=
      invKeep H h.1.1 h.1.2.1 rfl rfl (tal := [])
        (dec := L.node.ac.declarations) (rcp := L.node.ac.proposalReceipts)
        (inp := L.node.ac.input) (blk := ⟨_, Or.inr rfl⟩) rfl
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [Family.act_attest_of_public L hp]
      dsimp only
      split
      · exact ⟨⟨hk, h.1.2⟩, h.2⟩
      · split
        · exact ⟨⟨hk, h.1.2⟩, h.2⟩
        · exact ⟨⟨invKeep H hk h.1.2.1 rfl rfl (tal := [])
            (dec := L.node.ac.declarations) (rcp := L.node.ac.proposalReceipts)
            (inp := L.node.ac.input) (blk := ⟨_, Or.inl rfl⟩) rfl, h.1.2⟩, h.2⟩
    · rw [Family.act_attest_of_not_public L hp]
      exact h

end Lift

/-- The node's tick and delivery duties at `t` carry no other time. -/
private theorem duty_time {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    {t : Time} {d : Duty} (hd : d ∈ (protoOf (epbsFamily ep) r.1).duties t ∨
      d ∈ (protoOf (epbsFamily ep) r.1).deliverDuties t) {u : Time}
    (hu : d = .receive u ∨ d = .tick u) : u = t := by
  have hd' : d ∈ (List.append ([.tick t] ++
      (if t > 0 ∧ t % (4*r.1.ΔAC) = 0 then [.propose (t / (4*r.1.ΔAC)).toNat] else []) ++
      (if t % (4*r.1.ΔAC) = 2*r.1.ΔAC then [.offer ((t / (4*r.1.ΔAC)).toNat+1)] else []))
      [.receive t, .release, .attest, .retry] : List Duty) ∨
      d ∈ ([.receive t, .release] : List Duty) := hd
  rcases hu with rfl | rfl <;> rcases hd' with hd | hd <;> (try split_ifs at hd) <;>
    simp only [List.append_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Duty.receive.injEq, Duty.tick.injEq, reduceCtorEq, false_or] at hd <;> exact hd

/-- The run's communicated parts. -/
private def RunOk {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    (x : Object (Fintype.card V)) : Prop :=
  ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts

/-- One node event carries the lifted invariant. -/
private theorem inv_succ {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (RunOk r) G Q) (v : V) (i : Nat)
    (hTi : ∀ e, r.2.events[i]? = some e → e.node = v → e.phase ≠ 0 →
      G e.time ∧ G (Reads.atCut r v i).time)
    (hR : ∀ t, r.2.events[i]? = some (.restart v t) → ∀ (L : Local ep (pubOf r.1))
      (k : Fin (pubOf r.1).n), AC.NodeChain L.node → (∀ o ∈ L.seen, RunOk r o) → Q L →
      Q { L with
        time := t
        pending := []
        inbox := []
        outbox := []
        atTick := false
        node := (Goldilocks.Node.restart k L.node t).1 })
    (ih : Inv (RunOk r) Q (Reads.atCut r v i)) : Inv (RunOk r) Q (Reads.atCut r v (i + 1)) := by
  let ok : Object (Fintype.card V) → Prop := RunOk r
  unfold Reads.atCut at ih hTi ⊢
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
        have hG := (hTi _ he rfl (by simp [Event.phase])).1
        simp only [Run.step, Function.update_self]
        let nd := r.2.stateBefore i v
        let start : Model.Node (protoOf (epbsFamily ep) r.1) :=
          ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
        have hstart : InvG ok G Q start.st :=
          ⟨⟨invKeep H ih.1 ih.2.1 rfl rfl (tal := []) (dec := _) (rcp := _)
            (blk := ⟨_, Or.inl rfl⟩) rfl,
            ih.2⟩, hG⟩
        exact (r.2.tick_invariant (InvG ok G Q) nd v t
          (fun _ d hd hs => invAct H hs d fun u hu => duty_time r (Or.inl hd) hu ▸ hG)
          (fun s o _ ho hs => invRecordOwn H hs o _ (fun x hx =>
            ⟨v, t, o, Or.inl ⟨i, Or.inl he, by simp only [Run.releasesAt, he]; exact ho⟩, hx⟩))
          hstart).1
      | deliver w o t =>
        change w = v at hw
        subst w
        have hG := hTi _ he rfl (by simp [Event.phase])
        simp only [Run.step, Function.update_self]
        let nd := r.2.stateBefore i v
        let start : Model.Node (protoOf (epbsFamily ep) r.1) :=
          ⟨(protoOf (epbsFamily ep) r.1).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
        have startI : InvG ok G Q start.st := by
          refine ⟨⟨invFrame H ih.1 ih.2.1 rfl rfl, ih.2.1, ?_⟩, hG.2⟩
          intro e he'
          let entry : Object (Fintype.card V) × List (Item (Fintype.card V) × Nat) :=
            (o, digests r.2.hash o)
          change e ∈ (r.2.stateBefore i v).st.pending ++
            ((r.2.stateBefore i v).st.inbox ++ [entry]) at he'
          rw [← List.append_assoc] at he'
          rcases List.mem_append.mp he' with he' | he'
          · exact ih.2.2 e he'
          · obtain rfl := List.mem_singleton.mp he'
            exact fun x hx => ⟨v, t, o, Or.inr ⟨i, he⟩, hx⟩
        exact (r.2.deliver_invariant (InvG ok G Q) nd v o t
          (fun _ d hd hs => invAct H hs d fun u hu => duty_time r (Or.inr hd) hu ▸ hG.1)
          (fun s x _ hx hs => invRecordOwn H hs x _ (fun y hy =>
            ⟨v, t, x, Or.inl ⟨i, Or.inr ⟨o, he⟩, by simp only [Run.releasesAt, he]; exact hx⟩,
              hy⟩)) startI).1
      | restart w t =>
        change w = v at hw
        subst w
        simp only [Run.step, Function.update_self]
        exact ⟨⟨hR t he _ (r.2.ownKey v) ih.1.2 ih.2.1 ih.1.1,
          AC.nodeChain_acCall ih.1.2 _ _ _⟩, ih.2.1, fun _ hm => by cases hm⟩
    · cases e <;> simp only [Event.node] at hw <;>
        simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih

/-- One node event carries the lifted invariant, with the guard only at the event's time: a
delivery processes its object at the receive duty, after the clock is set. -/
private theorem inv_succ_exact {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) {G : Time → Prop}
    {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (RunOk r) G Q) (v : V) (i : Nat)
    (hTi : ∀ e, r.2.events[i]? = some e → e.node = v → G e.time)
    (hR : ∀ t, r.2.events[i]? = some (.restart v t) → ∀ (L : Local ep (pubOf r.1))
      (k : Fin (pubOf r.1).n), AC.NodeChain L.node → (∀ o ∈ L.seen, RunOk r o) → Q L →
      Q { L with
        time := t
        pending := []
        inbox := []
        outbox := []
        atTick := false
        node := (Goldilocks.Node.restart k L.node t).1 })
    (ih : Inv (RunOk r) Q (Reads.atCut r v i)) : Inv (RunOk r) Q (Reads.atCut r v (i + 1)) := by
  let ok : Object (Fintype.card V) → Prop := RunOk r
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
        have hG := hTi _ he rfl
        simp only [Run.step, Function.update_self]
        let nd := r.2.stateBefore i v
        let start : Model.Node (protoOf (epbsFamily ep) r.1) :=
          ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
        have hstart : InvG ok G Q start.st :=
          ⟨⟨invKeep H ih.1 ih.2.1 rfl rfl (tal := []) (dec := _) (rcp := _)
            (blk := ⟨_, Or.inl rfl⟩) rfl,
            ih.2⟩, hG⟩
        exact (r.2.tick_invariant (InvG ok G Q) nd v t
          (fun _ d hd hs => invAct H hs d fun u hu => duty_time r (Or.inl hd) hu ▸ hG)
          (fun s o _ ho hs => invRecordOwn H hs o _ (fun x hx =>
            ⟨v, t, o, Or.inl ⟨i, Or.inl he, by simp only [Run.releasesAt, he]; exact ho⟩, hx⟩))
          hstart).1
      | deliver w o t =>
        change w = v at hw
        subst w
        have hG : G t := hTi _ he rfl
        have hv' : r.2.ExecutionValid := hv
        simp only [Run.step, Function.update_self]
        let nd := r.2.stateBefore i v
        let start : Model.Node (protoOf (epbsFamily ep) r.1) :=
          ⟨(protoOf (epbsFamily ep) r.1).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
        have startI : Inv ok Q start.st := by
          refine ⟨invFrame H ih.1 ih.2.1 rfl rfl, ih.2.1, ?_⟩
          intro e he'
          let entry : Object (Fintype.card V) × List (Item (Fintype.card V) × Nat) :=
            (o, digests r.2.hash o)
          change e ∈ (r.2.stateBefore i v).st.pending ++
            ((r.2.stateBefore i v).st.inbox ++ [entry]) at he'
          rw [← List.append_assoc] at he'
          rcases List.mem_append.mp he' with he' | he'
          · exact ih.2.2 e he'
          · obtain rfl := List.mem_singleton.mp he'
            exact fun x hx => ⟨v, t, o, Or.inr ⟨i, he⟩, hx⟩
        have hsel : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role (.receive t)) := by
          change r.2.ownKey v ∈ r.2.sel .localDuty
          rw [show r.2.sel .localDuty = Finset.univ from hv'.selValid .localDuty]
          exact Finset.mem_univ _
        have hrel : ∀ x, x ∈ (r.2.deliver nd v o t).2 → x ∈ r.2.releasesAt i := by
          intro x hx
          simp only [Run.releasesAt, he]
          exact hx
        rw (config := {transparency := .default}) [r.2.deliver_eq, r.2.runDuties_cons,
          r.2.dutyStep_eq, ite_eq_left hsel] at hrel ⊢
        have h1 : InvG ok G Q ((protoOf (epbsFamily ep) r.1).act start.st (.receive t)).1 :=
          invAct H (L := {start.st with time := t})
            ⟨⟨invFrame H startI.1 startI.2.1 rfl rfl, startI.2⟩, hG⟩ (.receive t)
            (fun u hu => by
              rcases hu with hu | hu
              · obtain rfl := Duty.receive.inj hu; exact hG
              · cases hu)
        have h2 := releaseAll_invariant (P := protoOf (epbsFamily ep) r.1) (InvG ok G Q) _ _ _ _
          (fun s x _ hx hs => invRecordOwn H hs x _ (fun y hy =>
            ⟨v, t, x, Or.inl ⟨i, Or.inr ⟨o, he⟩, hrel x (List.mem_append_left _
              (List.mem_append_left _ hx))⟩, hy⟩)) h1
        have h3 := r.2.runDuties_invariant (InvG ok G Q) v [.release] _
          (fun _ d hd hs => invAct H hs d fun u hu => by
            obtain rfl := List.mem_singleton.mp hd
            rcases hu with hu | hu <;> cases hu)
          (fun s x _ hx hs => invRecordOwn H hs x _ (fun y hy =>
            ⟨v, t, x, Or.inl ⟨i, Or.inr ⟨o, he⟩, hrel x (List.mem_append_left _
              (List.mem_append_right _ hx))⟩, hy⟩)) h2
        exact (releaseAll_invariant (P := protoOf (epbsFamily ep) r.1) (InvG ok G Q) _ _ _ _
          (fun s x _ hx hs => invRecordOwn H hs x _ (fun y hy =>
            ⟨v, t, x, Or.inl ⟨i, Or.inr ⟨o, he⟩, hrel x (List.mem_append_right _ hx)⟩, hy⟩))
          h3).1
      | restart w t =>
        change w = v at hw
        subst w
        simp only [Run.step, Function.update_self]
        exact ⟨⟨hR t he _ (r.2.ownKey v) ih.1.2 ih.2.1 ih.1.1,
          AC.nodeChain_acCall ih.1.2 _ _ _⟩, ih.2.1, fun _ hm => by cases hm⟩
    · cases e <;> simp only [Event.node] at hw <;>
        simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih

/-- The lifted invariant at every cut. -/
private theorem inv_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeLiftOn (RunOk r) G Q) (v : V) (i : Nat)
    (hT : ∀ j < i, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      G e.time ∧ G (Reads.atCut r v j).time) :
    Inv (RunOk r) Q (Reads.atCut r v i) := by
  induction i with
  | zero =>
    refine ⟨⟨H.init (r.2.ownKey v) (fun r' => decide (r.2.ownKey v ∈ r.2.sel r')),
      AC.nodeChain_init _ rfl⟩, ?_⟩
    refine ⟨fun _ hm => ?_, fun _ hm => ?_⟩ <;> cases hm
  | succ i ih =>
    exact inv_succ r H.toStep v i (hT i (Nat.lt_succ_self i)) (fun t _ L k => H.restart L k t)
      (ih fun j hj => hT j (Nat.lt_succ_of_lt hj))

/-- **The guarded lift through node events.** A node invariant `Q` liftable while `G` holds, with
`ok` "a part of an object released or received in the run", holds, together with the node chain,
at cut `i` of node `v` when `G` holds at the time of every tick and delivery of `v` before the
cut and at the node's clock just before it. -/
theorem nodeLiftOn_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeLiftOn (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      G Q)
    (v : V) (i : Nat)
    (hT : ∀ j < i, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      G e.time ∧ G (Reads.atCut r v j).time) :
    Q (Reads.atCut r v i) ∧
      AC.NodeChain (sp := params (Reads.atCut r v i)) (Reads.atCut r v i).node := by
  exact (inv_atCut r H v i hT).1

/-- **The lift through node events.** A node invariant `Q` liftable through node events, with
`ok` "a part of an object released or received in the run", holds, together with the node chain,
at every cut of every node of a run. -/
theorem nodeLift_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeLift (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts) Q)
    (v : V) (i : Nat) :
    Q (Reads.atCut r v i) ∧
      AC.NodeChain (sp := params (Reads.atCut r v i)) (Reads.atCut r v i).node :=
  nodeLiftOn_atCut r (H.on fun _ => True) v i fun _ _ _ _ _ _ => ⟨trivial, trivial⟩

/-- `NodeChain` itself lifts, with the trivial invariant. -/
theorem nodeLift_true (ok : Object p.n → Prop) : NodeLift (ep := ep) ok (fun _ => True) :=
  ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩

/-- **The guarded lift between two cuts.** A node invariant `Q` carried by every engine step under
the guard `G` (`NodeStepOn`), with `ok` "a part of an object released or received in the run",
holds at cut `i` of node `v` once it holds at an earlier cut `i₀`, when `G` holds at the time of
every event of `v` in between and none of them is a restart of `v`. This is the event walk
(ticks and deliveries through every duty, own record and release) for invariants that start in
the middle of a run. -/
theorem nodeStepOn_between {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) {G : Time → Prop}
    {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      G Q)
    (v : V) {i₀ i : Nat} (hle : i₀ ≤ i) (hQ : Q (Reads.atCut r v i₀))
    (hT : ∀ j, i₀ ≤ j → j < i → ∀ e, r.2.events[j]? = some e → e.node = v → G e.time)
    (hno : ∀ j, i₀ ≤ j → j < i → ∀ w, r.2.events[j]? ≠ some (.restart v w)) :
    Q (Reads.atCut r v i) := by
  have h₀ := inv_atCut r (G := fun _ => True) (Q := fun _ => True) ((nodeLift_true _).on _) v i₀
    fun _ _ _ _ _ _ => ⟨trivial, trivial⟩
  have base : Inv (RunOk r) Q (Reads.atCut r v i₀) := ⟨⟨hQ, h₀.1.2⟩, h₀.2⟩
  suffices h : Inv (RunOk r) Q (Reads.atCut r v i) from h.1.1
  induction i, hle using Nat.le_induction with
  | base => exact base
  | succ i hi ih =>
    exact inv_succ_exact r hv H v i (fun e he hn => hT i hi (Nat.lt_succ_self i) e he hn)
      (fun t he => absurd he (hno i hi (Nat.lt_succ_self i) t))
      (ih (fun j h1 h2 => hT j h1 (by omega)) (fun j h1 h2 => hno j h1 (by omega)))

section NodeChainSteps

private theorem invTrue {L : Local ep p} (h : AC.NodeChain (sp := params L) L.node) :
    InvG (fun _ => True) (fun _ => True) (fun _ => True) L :=
  ⟨⟨⟨trivial, h⟩, ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩⟩, trivial⟩

private theorem stepTrue : NodeStepOn (ep := ep) (p := p) (fun _ => True) (fun _ => True)
    (fun _ => True) := ((nodeLift_true _).on fun _ => True).toStep

/-- **Ingestion keeps the node chain.** -/
theorem nodeChain_ingest {L : Local ep p} (h : AC.NodeChain (sp := params L) L.node)
    (o : Object p.n) (ds : List (Item p.n × Nat)) :
    AC.NodeChain (sp := params L) (Family.ingest L o ds).node :=
  (invIngest stepTrue (invTrue h) o ds fun _ _ => trivial).1.1.2

theorem nodeChain_release {L : Local ep p} (h : AC.NodeChain (sp := params L) L.node) :
    AC.NodeChain (sp := params L) (Family.release L).node :=
  (invRelease stepTrue (invTrue h)).1.1.2

theorem nodeChain_retry {L : Local ep p} (h : AC.NodeChain (sp := params L) L.node) (k : Nat) :
    AC.NodeChain (sp := params L) (Family.retry k L).node :=
  (invRetry stepTrue k (invTrue h)).1.1.2

theorem nodeChain_process {L : Local ep p} (h : AC.NodeChain (sp := params L) L.node)
    (o : Object p.n) (ds : List (Item p.n × Nat)) :
    AC.NodeChain (sp := params L) (Family.process L o ds).node :=
  (invProcess stepTrue (invTrue h) o ds fun _ _ => trivial).1.1.2

theorem nodeChain_recordOwn {L : Local ep p} (h : AC.NodeChain (sp := params L) L.node)
    (o : Object p.n) (ds : List (Item p.n × Nat)) :
    AC.NodeChain (sp := params L) (Family.recordOwn L o ds).node :=
  (invRecordOwn stepTrue (invTrue h) o ds fun _ _ => trivial).1.1.2

theorem nodeChain_act {L : Local ep p} (h : AC.NodeChain (sp := params L) L.node) (d : Duty) :
    AC.NodeChain (sp := params L) (Family.act L d).1.node :=
  (invAct stepTrue (invTrue h) d fun _ _ => trivial).1.1.2

end NodeChainSteps

/-- **The node chain at every cut.** Every node of an ePBS run has, at every event cut, a
reachable FG store with bound parent edges, lock targets named by held blocks, and the lock chain
in its erased frame. -/
theorem nodeChain_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    AC.NodeChain (sp := params (Reads.atCut r v i)) (Reads.atCut r v i).node :=
  (nodeLift_atCut r (Q := fun _ => True) (nodeLift_true _) v i).2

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

/-- **One node event under a step lift.** The step fields carry `Q` from cut `i` of `v` to cut
`i + 1` when event `i` is not a restart of `v` and `G` holds at the time of event `i` (if it is a
tick or delivery of `v`) and at the node's clock at cut `i`. With `Q` a relation to the state at
cut `i`, this is a one-event analysis. -/
theorem nodeStepOn_succ {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      G Q) (v : V) (i : Nat)
    (hTi : ∀ e, r.2.events[i]? = some e → e.node = v → e.phase ≠ 0 →
      G e.time ∧ G (Reads.atCut r v i).time)
    (hnr : ∀ t, r.2.events[i]? ≠ some (.restart v t))
    (hQ : Q (Reads.atCut r v i)) : Q (Reads.atCut r v (i + 1)) := by
  have hS := (inv_atCut r ((nodeLift_true _).on fun _ => True) v i
    fun _ _ _ _ _ _ => ⟨trivial, trivial⟩).2
  exact (inv_succ r H v i hTi (fun t h => absurd h (hnr t))
    ⟨⟨hQ, nodeChain_atCut r v i⟩, hS⟩).1.1

/-- The duties `pre ++ post`: `pre`, then `post` from the node `pre` leaves. -/
private theorem runDuties_append {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (pre post : List Duty) :
    r.2.runDuties v nd (pre ++ post) = ((r.2.runDuties v (r.2.runDuties v nd pre).1 post).1,
      (r.2.runDuties v nd pre).2 ++ (r.2.runDuties v (r.2.runDuties v nd pre).1 post).2) := by
  induction pre generalizing nd with
  | nil => rfl
  | cons d pre ih =>
    rw [List.cons_append]
    rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.runDuties_cons, ih]
    rw [List.append_assoc]

/-- The node of `v` after the duties `pre` of its tick at `t` at event `j`, from the post-clock
node. With `pre` the duties before `.attest`, this is the state the attestation reads
(`released_fg_attest`). -/
noncomputable def tickPre {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    (v : V) (j : Nat) (t : Time) (pre : List Duty) :
    Model.Node (protoOf (epbsFamily ep) r.1) × List (protoOf (epbsFamily ep) r.1).Object :=
  r.2.runDuties v ⟨(protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j v).st t
    (mempool r.2.inbox v t), (r.2.stateBefore j v).seen⟩ pre

theorem tickPre_eq {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    (v : V) (j : Nat) (t : Time) (pre : List Duty) :
    tickPre r v j t pre = r.2.runDuties v ⟨(protoOf (epbsFamily ep) r.1).clock
      (r.2.stateBefore j v).st t (mempool r.2.inbox v t), (r.2.stateBefore j v).seen⟩ pre := by
  rfl

/-- The node before a tick's duties is the node at the cut, with the clock's transaction input. -/
theorem tickPre_nil {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    (v : V) (j : Nat) (t : Time) :
    (tickPre r v j t []).1.st.key = (Reads.atCut r v j).key ∧
      ∃ inp, (tickPre r v j t []).1.st.node =
        {(Reads.atCut r v j).node with ac := {(Reads.atCut r v j).node.ac with input := inp}} :=
  ⟨rfl, _, rfl⟩

/-- What a duty prefix of an awake tick, the rest of its duties and its gossip release, the tick
releases. -/
private theorem tickPre_releases {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true)
    {pre post : List Duty} (hds : (protoOf (epbsFamily ep) r.1).duties t = pre ++ post) :
    (∀ o ∈ (tickPre r v j t pre).2, o ∈ r.2.releasesAt j) ∧
    (∀ o ∈ (r.2.runDuties v (tickPre r v j t pre).1 post).2, o ∈ r.2.releasesAt j) ∧
    ∀ o ∈ (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v)
      (r.2.runDuties v (tickPre r v j t pre).1 post).1
      (gossipCandidates (protoOf (epbsFamily ep) r.1)
        (r.2.runDuties v (tickPre r v j t pre).1 post).1.st t)).2, o ∈ r.2.releasesAt j := by
  have hrel : r.2.releasesAt j = (r.2.tick (r.2.stateBefore j v) v t).2 := by
    simp only [Run.releasesAt, he]
  rw [hrel]
  rw (config := {transparency := .default}) [r.2.tick_of_awake _ v t hw, hds, runDuties_append]
  exact ⟨fun o ho => List.mem_append_left _ (List.mem_append_left _ ho),
    fun o ho => List.mem_append_left _ (List.mem_append_right _ ho),
    fun o ho => List.mem_append_right _ ho⟩

/-- The lifted invariant at a duty prefix of a tick, with the clock at the tick's time. -/
private theorem inv_tickPre {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (RunOk r) G Q) (v : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true) (hG : G t)
    {pre post : List Duty} (hds : (protoOf (epbsFamily ep) r.1).duties t = pre ++ post)
    (ih : Inv (RunOk r) Q (Reads.atCut r v j)) :
    InvG (RunOk r) (fun τ => G τ ∧ τ = t) Q (tickPre r v j t pre).1.st := by
  have H' := H.mono (G' := fun τ => G τ ∧ τ = t) fun _ h => h.1
  let nd := r.2.stateBefore j v
  let start : Model.Node (protoOf (epbsFamily ep) r.1) :=
    ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
  have hstart : InvG (RunOk r) (fun τ => G τ ∧ τ = t) Q start.st :=
    ⟨⟨invKeep H' ih.1 ih.2.1 rfl rfl (tal := []) (dec := _) (rcp := _)
      (blk := ⟨_, Or.inl rfl⟩) rfl,
      ih.2⟩, hG, rfl⟩
  have hrel := (tickPre_releases r v he hw hds).1
  exact r.2.runDuties_invariant _ v pre start
    (fun _ d hd hs => invAct H' hs d fun u hu => by
      obtain rfl := duty_time r (Or.inl (hds ▸ List.mem_append_left _ hd)) hu
      exact ⟨hG, rfl⟩)
    (fun s o _ ho hs => invRecordOwn H' hs o _ (fun x hx =>
      ⟨v, t, o, Or.inl ⟨j, Or.inl he, hrel o ho⟩, hx⟩)) hstart

/-- The lifted invariant from a duty prefix of a tick to the cut after the tick. -/
private theorem inv_tickPost {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (RunOk r) G Q) (v : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true) (hG : G t)
    {pre post : List Duty} (hds : (protoOf (epbsFamily ep) r.1).duties t = pre ++ post)
    (h : InvG (RunOk r) (fun τ => G τ ∧ τ = t) Q (tickPre r v j t pre).1.st) :
    Inv (RunOk r) Q (Reads.atCut r v (j + 1)) := by
  have H' := H.mono (G' := fun τ => G τ ∧ τ = t) fun _ h => h.1
  obtain ⟨-, hrel₁, hrel₂⟩ := tickPre_releases r v he hw hds
  have hpost := r.2.runDuties_invariant (InvG (RunOk r) (fun τ => G τ ∧ τ = t) Q) v
    post (tickPre r v j t pre).1
    (fun _ d hd hs => invAct H' hs d fun u hu => by
      obtain rfl := duty_time r (Or.inl (hds ▸ List.mem_append_right _ hd)) hu
      exact ⟨hG, rfl⟩)
    (fun s o _ ho hs => invRecordOwn H' hs o _ (fun x hx =>
      ⟨v, t, o, Or.inl ⟨j, Or.inl he, hrel₁ o ho⟩, hx⟩)) h
  have hg := releaseAll_invariant (P := protoOf (epbsFamily ep) r.1)
    (InvG (RunOk r) (fun τ => G τ ∧ τ = t) Q) _ _ _ _
    (fun s o _ ho hs => invRecordOwn H' hs o _ (fun x hx =>
      ⟨v, t, o, Or.inl ⟨j, Or.inl he, hrel₂ o ho⟩, hx⟩)) hpost
  unfold Reads.atCut
  rw [r.2.stateBefore_succ he]
  simp only [Run.step, Function.update_self]
  rw (config := {transparency := .default}) [r.2.tick_of_awake _ v t hw, hds, runDuties_append]
  exact hg.1

/-- **A step lift at the duty prefix of a tick.** `Q` at cut `j` of `v`, with `G` at the time `t`
of `v`'s awake tick at event `j`, holds after any prefix `pre` of the tick's duties, together
with the node chain; the clock there is `t`. -/
theorem nodeStepOn_tickPre {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      G Q) (v : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true) (hG : G t)
    {pre post : List Duty} (hds : (protoOf (epbsFamily ep) r.1).duties t = pre ++ post)
    (hQ : Q (Reads.atCut r v j)) :
    let L := (tickPre r v j t pre).1.st
    Q L ∧ AC.NodeChain (sp := params L) L.node ∧ L.time = t := by
  have hS := (inv_atCut r ((nodeLift_true _).on fun _ => True) v j
    fun _ _ _ _ _ _ => ⟨trivial, trivial⟩).2
  have h := inv_tickPre r H v he hw hG hds ⟨⟨hQ, nodeChain_atCut r v j⟩, hS⟩
  exact ⟨h.1.1.1, h.1.1.2, h.2.2⟩

/-- **A step lift from the duty prefix of a tick to the end of the tick.** `Q` at the node after
the duties `pre` of `v`'s awake tick at event `j` (with `G` at its time `t`) holds at cut
`j + 1`. With `Q` a relation to the prefix state, this carries it to the end of the event. -/
theorem nodeStepOn_tickPost {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      G Q) (v : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true) (hG : G t)
    {pre post : List Duty} (hds : (protoOf (epbsFamily ep) r.1).duties t = pre ++ post)
    (hQ : Q (tickPre r v j t pre).1.st) : Q (Reads.atCut r v (j + 1)) := by
  have hS := (inv_atCut r ((nodeLift_true _).on fun _ => True) v j
    fun _ _ _ _ _ _ => ⟨trivial, trivial⟩).2
  have h0 := inv_tickPre r ((nodeLift_true _).on G).toStep v he hw hG hds
    ⟨⟨trivial, nodeChain_atCut r v j⟩, hS⟩
  exact (inv_tickPost r H v he hw hG hds ⟨⟨⟨hQ, h0.1.1.2⟩, h0.1.2⟩, h0.2⟩).1.1

/-- **A step lift from the tick's own AC call to the end of the tick.** `Q` after the AC tick
call on the post-clock node of `v`'s awake tick at event `j` (the first duty) holds at cut
`j + 1`: the call's releases and the remaining duties are steps of the lift. -/
theorem nodeStepOn_tickCall {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) {G : Time → Prop}
    {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      G Q) (v : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true) (hG : G t)
    (hQ : let L := (tickPre r v j t []).1.st
      Q { L with node := (Goldilocks.Node.acCall L.key L.node t .tick).1 }) :
    Q (Reads.atCut r v (j + 1)) := by
  have H' := H.mono (G' := fun τ => G τ ∧ τ = t) fun _ h => h.1
  obtain ⟨post, hds⟩ : ∃ post, (protoOf (epbsFamily ep) r.1).duties t = [.tick t] ++ post :=
    ⟨_, rfl⟩
  have hS := (inv_atCut r ((nodeLift_true _).on fun _ => True) v j
    fun _ _ _ _ _ _ => ⟨trivial, trivial⟩).2
  have h0 := inv_tickPre r ((nodeLift_true _).on G).toStep v he hw hG (pre := []) (post := _)
    (by rw [hds]; rfl) ⟨⟨trivial, nodeChain_atCut r v j⟩, hS⟩
  let L := (tickPre r v j t []).1.st
  have h₁ : Inv0 Q {L with node := (Goldilocks.Node.acCall L.key L.node t .tick).1} :=
    ⟨hQ, AC.nodeChain_acCall h0.1.1.2 _ _ _⟩
  have hA : InvG (RunOk r) (fun τ => G τ ∧ τ = t) Q (Family.act L (.tick t)).1 :=
    ⟨⟨invFrame H' (invFrame H' h₁ h0.1.2.1 rfl rfl) h0.1.2.1 rfl rfl, h0.1.2⟩,
      h0.2.1, h0.2.2⟩
  have hrel := (tickPre_releases r v he hw (pre := [.tick t]) hds).1
  have hsel : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role (.tick t)) := by
    change r.2.ownKey v ∈ r.2.sel .localDuty
    have hv' : r.2.ExecutionValid := hv
    rw [show r.2.sel .localDuty = Finset.univ from hv'.selValid .localDuty]
    exact Finset.mem_univ _
  have hpre : InvG (RunOk r) (fun τ => G τ ∧ τ = t) Q (tickPre r v j t [.tick t]).1.st := by
    rw [tickPre_eq] at hrel ⊢
    rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.dutyStep_eq,
      ite_eq_left hsel] at hrel ⊢
    exact releaseAll_invariant (P := protoOf (epbsFamily ep) r.1)
      (InvG (RunOk r) (fun τ => G τ ∧ τ = t) Q) _ _ _ _
      (fun s o _ ho hs => invRecordOwn H' hs o _ (fun x hx =>
        ⟨v, t, o, Or.inl ⟨j, Or.inl he, hrel o (List.mem_append_left _ ho)⟩, hx⟩)) hA
  exact (inv_tickPost r H v he hw hG hds hpre).1.1

/-- **One node event under a step lift, guarded at the event's time only.** As
`nodeStepOn_succ`, but `G` is required only at the time of event `i` (a tick or delivery of
`v`): in a valid run every node call of the event happens at that time. With `G τ := τ = t` this
pins the clock of every call to the event's time. -/
theorem nodeStepOn_succ_exact {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) {G : Time → Prop}
    {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      G Q) (v : V) (i : Nat) (hTi : ∀ e, r.2.events[i]? = some e → e.node = v → G e.time)
    (hnr : ∀ t, r.2.events[i]? ≠ some (.restart v t))
    (hQ : Q (Reads.atCut r v i)) : Q (Reads.atCut r v (i + 1)) := by
  have hS := (inv_atCut r ((nodeLift_true _).on fun _ => True) v i
    fun _ _ _ _ _ _ => ⟨trivial, trivial⟩).2
  exact (inv_succ_exact r hv H v i hTi (fun t h => absurd h (hnr t))
    ⟨⟨hQ, nodeChain_atCut r v i⟩, hS⟩).1.1

end Family

end Consensus.EpbsGoldilocks

end
