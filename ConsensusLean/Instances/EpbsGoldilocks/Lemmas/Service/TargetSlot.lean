module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws

/-! # An honest HEAD's target block is of its slot or earlier, PENDING in its own slot

`BlockSlots`: every AC block entry of a node is of a slot at most the slot of its stamp. A block
enters only through the AC block call of an accepted item, stamped at the node's clock, and an
item of a later slot is ignored on receipt (`Family.futureSlot`); erasure keeps the slot. So the
target block of an honest cast, held by the caster at the cast, is of the cast's slot or earlier.
-/

public section

namespace Consensus.EpbsGoldilocks

open Model Family Wire

section Local

variable {ep : EpbsParams} {p : Public}

/-- Every AC block entry is of a slot at most the slot of its stamp. -/
def BlockSlots (L : Local ep p) : Prop :=
  ∀ e ∈ L.node.ac.blocks, e.1.slot ≤ (params L).slot e.2

theorem blockSlots_iff {L : Local ep p} :
    BlockSlots L ↔ ∀ e ∈ L.node.ac.blocks, e.1.slot ≤ (params L).slot e.2 := Iff.rfl

private theorem BlockSlots.congr {L U : Local ep p} (h : BlockSlots L)
    (he : ∀ e ∈ U.node.ac.blocks, e ∈ L.node.ac.blocks ∨ e ∈ (eraseState L.node.ac).blocks) :
    BlockSlots U := by
  intro e hu
  rcases he e hu with h1 | h1
  · exact h _ h1
  · obtain ⟨⟨B, t⟩, hB, rfl⟩ := List.mem_map.mp h1
    exact h (B, t) hB

private theorem BlockSlots.erase {L U : Local ep p} (h : BlockSlots L)
    (he : U.node.ac.blocks = (eraseState L.node.ac).blocks) : BlockSlots U :=
  h.congr fun _ hu => Or.inr (he ▸ hu)

private theorem BlockSlots.same {L U : Local ep p} (h : BlockSlots L)
    (he : U.node.ac.blocks = L.node.ac.blocks) : BlockSlots U :=
  h.congr fun _ hu => Or.inl (he ▸ hu)

private theorem BlockSlots.onMessage {L : Local ep p} (h : BlockSlots L) (m : Message p.n) :
    BlockSlots {L with node := (Goldilocks.Node.onMessage L.key L.node L.time m).1} := by
  refine h.erase ?_
  let Φ : Frame p.n := Goldilocks.Node.frame L.node
  change (AC.tryHead (params L) (AC.optimistic (params L) (AC.receive (params L)
      (eraseState L.node.ac) L.time m) (eraseFrame Φ) L.time)
    (eraseFrame Φ) L.time L.key).1.blocks = _
  exact (tryHead_blocks ..).trans ((optimistic_blocks ..).trans (receive_blocks ..))

private theorem BlockSlots.onBlock {L : Local ep p} (h : BlockSlots L) (B : Beacon p.n)
    (hslot : B.slot ≤ (params L).slot L.time) :
    BlockSlots {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1} := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · exact h
  split
  · exact h
  · rename_i fg hf
    let Φ : Frame p.n := Goldilocks.Node.frame {L.node with fg := fg}
    let A : State p.n := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D, u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C, L.time) :: A.blocks}
    intro e he
    change e ∈ (AC.tryHead (params L) (AC.optimistic (params L) U (eraseFrame Φ) L.time)
      (eraseFrame Φ) L.time L.key).1.blocks at he
    rw (config := {transparency := .default}) [tryHead_blocks, optimistic_blocks] at he
    have old : ∀ e ∈ A.blocks, e.1.slot ≤ (params L).slot e.2 := by
      intro e he
      obtain ⟨⟨D, t⟩, hD, rfl⟩ := List.mem_map.mp he
      exact h (D, t) hD
    dsimp only [U] at he
    split at he
    · exact old e he
    · rcases List.mem_cons.mp he with rfl | he
      · exact hslot
      · exact old e he

private theorem futureSlot_item {L : Local ep p} {o : Object p.n} (h : ¬ futureSlot L o)
    {i : Item p.n} (hi : o.msg = .item i) : i.slot ≤ (params L).slot L.time := by
  by_contra hc
  exact h (Or.inr (Or.inr ⟨i, hi, Nat.lt_of_not_le hc⟩))

theorem BlockSlots.ingest {L : Local ep p} (h : BlockSlots L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : BlockSlots (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · exact h
  rename_i hfut
  split
  · exact h
  split
  · rename_i m hm
    split
    · exact (h.onMessage m).same rfl
    · exact h
  · split
    · exact h
    · exact h
  · exact h
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Local ep p := {L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        have hU : BlockSlots U := h
        have hw : BlockSlots (publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)) :=
          hU.onBlock B (futureSlot_item hfut hi)
        change BlockSlots (if (publish U (some o)
          (Goldilocks.Node.onBlock U.key U.node U.time B)).node.fg.blocks B.root = some B
          then _ else _)
        split <;> exact hw
      · exact h
    · exact h

theorem BlockSlots.release {L : Local ep p} (h : BlockSlots L) :
    BlockSlots (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

theorem BlockSlots.retry (k : Nat) {L : Local ep p} (h : BlockSlots L) :
    BlockSlots (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have h' : BlockSlots {L with pending := L.pending.erase e} := h
      exact ih ((h'.ingest e.1 e.2).release)

theorem BlockSlots.process {L : Local ep p} (h : BlockSlots L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : BlockSlots (Family.process L o ds) := by
  unfold Family.process
  have hr : BlockSlots (Family.noteProposals L o.parts ds) := h
  apply List.foldlRecOn (motive := BlockSlots) _ _ hr
  intro U hu x _
  exact ((hu.ingest x ds).release).retry _

theorem BlockSlots.recordOwn {L : Local ep p} (h : BlockSlots L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : BlockSlots (Family.recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  let S := Family.release (Family.ingest R o ds)
  have hr : BlockSlots R := h
  have hu : BlockSlots (Family.retry (if L.atTick then 0 else S.pending.length) S) :=
    ((hr.ingest o ds).release).retry _
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S.pending.length) S = U at hu ⊢
    split
    · exact BlockSlots.retry _ ((hu.onMessage _).same rfl)
    · exact hu
  · exact hu

theorem BlockSlots.act {L : Local ep p} (h : BlockSlots L) (d : Duty) :
    BlockSlots (Family.act L d).1 := by
  classical
  cases d with
  | receive t =>
    apply (show ∀ U, BlockSlots U → BlockSlots {U with outbox := []} from fun _ hu => hu)
    have h' : BlockSlots {L with time := t, inbox := []} := h
    apply List.foldlRecOn (motive := BlockSlots) _ _ h'
    intro U hu e _
    exact hu.process e.1 e.2
  | release => exact h.release
  | retry => exact h.retry _
  | tick t => exact h.erase (tick_blocks ..)
  | propose s =>
    simp only [Family.act]
    split <;> refine h.erase ?_ <;> (
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (show Frame p.n from Goldilocks.Node.frame L.node)) L.time).1.blocks = _
      unfold AC.proposal
      dsimp only
      split
      · rfl
      · generalize AC.walk (params L) (eraseState L.node.ac)
          (eraseFrame (show Frame p.n from Goldilocks.Node.frame L.node)) L.time true = w
        obtain ⟨_, _, _⟩ := w
        rfl)
  | offer s =>
    simp only [Family.act]
    split <;> exact h
  | attest =>
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [Family.act_attest_of_public L hp]
      dsimp only
      split
      · exact h.erase rfl
      · split <;> exact h.erase rfl
    · rw [Family.act_attest_of_not_public L hp]
      exact h

end Local

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **Every AC block entry of every node at every cut is of a slot at most its stamp's.** -/
theorem blockSlots_atCut (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    BlockSlots (Reads.atCut r v i) := by
  induction i with
  | zero =>
    intro e he
    change e ∈ [((params (Reads.atCut r v 0)).toParams.genesisBlock
      (epbsAC (params (Reads.atCut r v 0))).genesisPayload, (0 : Time))] at he
    obtain rfl := List.mem_singleton.mp he
    exact Nat.zero_le _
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
          exact r.2.tick_invariant BlockSlots _ v t (fun s d _ hs => hs.act d)
            (fun s o ds _ hs => hs.recordOwn o ds) ih
        | deliver w o t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          exact r.2.deliver_invariant BlockSlots _ v o t (fun s d _ hs => hs.act d)
            (fun s x ds _ hs => hs.recordOwn x ds) ih
        | restart w t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          exact ih.erase rfl
      · cases e <;> simp only [Event.node] at hw <;>
          simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih

/-- `slot` is monotone up to a nonnegative time; before time `0` it is `0`. -/
private theorem slot_le_of_le (sp : Goldilocks.AC.ACParams) {u τ : Time} (h : u ≤ τ) :
    sp.slot u ≤ sp.slot τ := by
  rcases le_or_gt 0 u with hu | hu
  · exact ProtocolBlocks.slot_mono sp hu h
  · have h0 : sp.slot u = 0 := by
      change Nat.findGreatest _ u.toNat = 0
      rw [Int.toNat_of_nonpos hu.le, Nat.findGreatest_zero]
    omega

variable {r : (epbsSystem ep V).Run}

/-- **An honest HEAD's target block is of its slot or earlier.** The caster holds the target
block after its cast (`emitted_target_held`), with an AC block entry stamped by the cast, whose
slot bounds the block's (`blockSlots_atCut`); the cast is in its slot's voting window. -/
theorem emitted_target_slot_le (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (hE : EmittedAt r a j) :
    ∃ T ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
      T.root = a.target.root ∧ T.slot ≤ a.slot := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.mp hE
  obtain ⟨-, -, hlo, hhi⟩ := head_cast_sends hv hq hqa
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  let x := r.2.key a.signer
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
  obtain ⟨u, hu, hut⟩ := Family.stored_block_entry hv x hjl le_rfl hT
  have hs := blockSlots_atCut r x (j + 1) _ hu
  have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * a.slot := by positivity
  have hsj := slot_le_of_le (params (Reads.atCut r x (j + 1))) hut
  have hτ : (params (Reads.atCut r x (j + 1))).slot (evtTime r j) ≤ a.slot := by
    by_contra hc
    have h1 := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r x (j + 1)))
      (h0.trans hlo) ((a.slot : Int) + 1)).2 (by omega)
    change 4 * r.1.ΔAC * ((a.slot : Int) + 1) ≤ evtTime r j at h1
    linarith
  exact ⟨T, hT, hTr, (hs.trans hsj).trans hτ⟩

/-- **An honest HEAD's target is PENDING when its block is of the HEAD's slot.** The walk keeps a
block of the current slot PENDING (`chooseStatus`) except at its anchor, a live lock target or the
finalized root; and `present` keeps the status of a current-slot target. -/
theorem emitted_target_pending (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (hE : EmittedAt r a j) {T : Beacon (Fintype.card V)}
    (hT : T ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree)
    (hTr : T.root = a.target.root) (hslot : T.slot = a.slot) : a.target.status = .pending := by
  sorry

end Consensus.EpbsGoldilocks

end
