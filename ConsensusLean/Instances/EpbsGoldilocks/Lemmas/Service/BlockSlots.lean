module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Reads
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun

/-! # Every AC block entry is of a slot at most its stamp's

`BlockSlots`: a block enters a node's AC block list only through the AC block call of an accepted
item, stamped at the node's clock, and an item of a later slot is ignored on receipt
(`Family.futureSlot`); erasure and restarts keep the slot. So an honest node never holds a block
of a later slot than its receipt. -/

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

/-! ### The stamp of a block entry is the time of its insertion -/

section Insert

variable {ep : EpbsParams} {p : Public}

/-- From a reference list `S` of erased entries, at time `T`: `S` is kept, and every other entry is
stamped `T` and of a root not in `S`. -/
def NewAt (S : List (Beacon p.n × Time)) (T : Time) (L : Local ep p) : Prop :=
  (∀ f ∈ S, f ∈ L.node.ac.blocks) ∧
    ∀ e ∈ L.node.ac.blocks, e ∈ S ∨ (e.2 = T ∧ ∀ f ∈ S, f.1.root ≠ e.1.root)

variable {S : List (Beacon p.n × Time)} {T : Time}

private theorem NewAt.same {L U : Local ep p} (h : NewAt S T L)
    (he : U.node.ac.blocks = L.node.ac.blocks) : NewAt S T U := by
  unfold NewAt at h ⊢; rw [he]; exact h

private theorem NewAt.erase (hS : ∀ f ∈ S, eraseBlock f.1 = f.1) {L U : Local ep p}
    (h : NewAt S T L) (he : U.node.ac.blocks = (eraseState L.node.ac).blocks) : NewAt S T U := by
  obtain ⟨hk, hn⟩ := h
  refine ⟨fun f hf => ?_, fun e hu => ?_⟩
  · rw [he]
    have := List.mem_map_of_mem (f := Prod.map eraseBlock id) (hk f hf)
    obtain ⟨B, u⟩ := f
    change (eraseBlock B, u) ∈ _ at this
    rwa [hS _ hf] at this
  · rw [he] at hu
    obtain ⟨⟨B, u⟩, hB, rfl⟩ := List.mem_map.mp hu
    rcases hn _ hB with h1 | ⟨h1, h2⟩
    · left
      have hB : eraseBlock B = B := hS _ h1
      change (eraseBlock B, u) ∈ S
      rw [hB]; exact h1
    · exact Or.inr ⟨h1, h2⟩

private theorem NewAt.onMessage (hS : ∀ f ∈ S, eraseBlock f.1 = f.1) {L : Local ep p}
    (h : NewAt S T L) (m : Message p.n) :
    NewAt S T {L with node := (Goldilocks.Node.onMessage L.key L.node L.time m).1} := by
  refine h.erase hS ?_
  let Φ : Frame p.n := Goldilocks.Node.frame L.node
  change (AC.tryHead (params L) (AC.optimistic (params L) (AC.receive (params L)
      (eraseState L.node.ac) L.time m) (eraseFrame Φ) L.time)
    (eraseFrame Φ) L.time L.key).1.blocks = _
  exact (tryHead_blocks ..).trans ((optimistic_blocks ..).trans (receive_blocks ..))

private theorem newAt_erase_state (hS : ∀ f ∈ S, eraseBlock f.1 = f.1) {L : Local ep p}
    (h : NewAt S T L) : (∀ f ∈ S, f ∈ (eraseState L.node.ac).blocks) ∧
      ∀ e ∈ (eraseState L.node.ac).blocks, e ∈ S ∨ (e.2 = T ∧ ∀ f ∈ S, f.1.root ≠ e.1.root) :=
  NewAt.erase (U := {L with node := {L.node with ac := eraseState L.node.ac}}) hS h rfl

private theorem NewAt.onBlock (hS : ∀ f ∈ S, eraseBlock f.1 = f.1) {L : Local ep p}
    (h : NewAt S T L) (hT : L.time = T) (B : Beacon p.n) :
    NewAt S T {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1} := by
  classical
  obtain ⟨hk, hn⟩ := newAt_erase_state hS h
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
    have key : (∀ f ∈ S, f ∈ U.blocks) ∧
        ∀ e ∈ U.blocks, e ∈ S ∨ (e.2 = T ∧ ∀ f ∈ S, f.1.root ≠ e.1.root) := by
      dsimp only [U]
      split
      · exact ⟨hk, hn⟩
      · rename_i hno
        refine ⟨fun f hf => List.mem_cons_of_mem _ (hk f hf), fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact Or.inr ⟨hT, fun f hf hr => hno ⟨f.1, f.2, hk f hf, hr⟩⟩
        · exact hn e he
    refine ⟨fun f hf => ?_, fun e he => ?_⟩
    · change f ∈ (AC.tryHead (params L) (AC.optimistic (params L) U (eraseFrame Φ) L.time)
        (eraseFrame Φ) L.time L.key).1.blocks
      rw (config := {transparency := .default}) [tryHead_blocks, optimistic_blocks]
      exact key.1 f hf
    · change e ∈ (AC.tryHead (params L) (AC.optimistic (params L) U (eraseFrame Φ) L.time)
        (eraseFrame Φ) L.time L.key).1.blocks at he
      rw (config := {transparency := .default}) [tryHead_blocks, optimistic_blocks] at he
      exact key.2 e he

private theorem release_time (L : Local ep p) : (Family.release L).time = L.time := by
  unfold Family.release; dsimp only; split <;> rfl

private theorem ingest_time (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (Family.ingest L o ds).time = L.time :=
  congrArg Prod.snd (ingest_key_time L o ds)

private theorem retry_time (k : Nat) (L : Local ep p) : (Family.retry k L).time = L.time := by
  classical
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · rfl
    · rw [ih, release_time, ingest_time]

private theorem process_time (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : (Family.process L o ds).time = L.time := by
  unfold Family.process
  have h0 : (Family.noteProposals L o.parts ds).time = L.time := rfl
  exact List.foldlRecOn (motive := fun W : Local ep p => W.time = L.time) _ _ h0
    fun W hW x _ => by simp only [retry_time, release_time, ingest_time, hW]

theorem release_time' (L : Local ep p) : (Family.release L).time = L.time := release_time L

theorem NewAt.ingest (hS : ∀ f ∈ S, eraseBlock f.1 = f.1) {L : Local ep p} (h : NewAt S T L)
    (hT : L.time = T) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    NewAt S T (Family.ingest L o ds) := by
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
    · exact (h.onMessage hS m).same rfl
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
        have hU : NewAt S T U := h
        have hw : NewAt S T (publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)) :=
          hU.onBlock hS hT B
        change NewAt S T (if (publish U (some o)
          (Goldilocks.Node.onBlock U.key U.node U.time B)).node.fg.blocks B.root = some B
          then _ else _)
        split <;> exact hw
      · exact h
    · exact h

theorem NewAt.release {L : Local ep p} (h : NewAt S T L) : NewAt S T (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

theorem NewAt.retry (hS : ∀ f ∈ S, eraseBlock f.1 = f.1) (k : Nat) {L : Local ep p}
    (h : NewAt S T L) (hT : L.time = T) : NewAt S T (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have h' : NewAt S T {L with pending := L.pending.erase e} := h
      exact ih ((h'.ingest hS hT e.1 e.2).release) (by rw [release_time, ingest_time]; exact hT)

theorem NewAt.process (hS : ∀ f ∈ S, eraseBlock f.1 = f.1) {L : Local ep p} (h : NewAt S T L)
    (hT : L.time = T) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    NewAt S T (Family.process L o ds) := by
  unfold Family.process
  have hr : NewAt S T (Family.noteProposals L o.parts ds) ∧
      (Family.noteProposals L o.parts ds).time = T := ⟨h, hT⟩
  refine (List.foldlRecOn (motive := fun U => NewAt S T U ∧ U.time = T) _ _ hr ?_).1
  intro U ⟨hu, ht⟩ x _
  refine ⟨((hu.ingest hS ht x ds).release).retry hS _ ?_, ?_⟩ <;>
    simp only [retry_time, release_time, ingest_time, ht]

theorem NewAt.recordOwn (hS : ∀ f ∈ S, eraseBlock f.1 = f.1) {L : Local ep p} (h : NewAt S T L)
    (hT : L.time = T) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    NewAt S T (Family.recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  let S' := Family.release (Family.ingest R o ds)
  have hr : NewAt S T R := h
  have hRt : R.time = T := hT
  have hSt : S'.time = T := by simp only [S', release_time, ingest_time, hRt]
  have hu : NewAt S T (Family.retry (if L.atTick then 0 else S'.pending.length) S') :=
    ((hr.ingest hS hRt o ds).release).retry hS _ hSt
  have hut : (Family.retry (if L.atTick then 0 else S'.pending.length) S').time = T := by
    rw [retry_time, hSt]
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else S'.pending.length) S' = U at hu hut ⊢
    split
    · exact NewAt.retry hS _ ((hu.onMessage hS _).same rfl) hut
    · exact hu
  · exact hu

theorem NewAt.act (hS : ∀ f ∈ S, eraseBlock f.1 = f.1) {L : Local ep p} (h : NewAt S T L)
    (d : Duty) (hrecv : ∀ t, d = .receive t → t = T) (hret : d = .retry → L.time = T) :
    NewAt S T (Family.act L d).1 := by
  classical
  cases d with
  | receive t =>
    apply (show ∀ U, NewAt S T U → NewAt S T {U with outbox := []} from fun _ hu => hu)
    have h' : NewAt S T {L with time := t, inbox := []} ∧
        ({L with time := t, inbox := []} : Local ep p).time = T := ⟨h, hrecv t rfl⟩
    refine (List.foldlRecOn (motive := fun U => NewAt S T U ∧ U.time = T) _ _ h' ?_).1
    intro U ⟨hu, ht⟩ e _
    exact ⟨hu.process hS ht e.1 e.2, (process_time U e.1 e.2).trans ht⟩
  | release => exact h.release
  | retry => exact h.retry hS _ (hret rfl)
  | tick t => exact h.erase hS (tick_blocks ..)
  | propose s =>
    simp only [Family.act]
    split <;> refine h.erase hS ?_ <;> (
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
      · exact h.erase hS rfl
      · split <;> exact h.erase hS rfl
    · rw [Family.act_attest_of_not_public L hp]
      exact h

end Insert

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

/-- **One event adds only entries stamped with its time, of new roots.** -/
theorem blocks_event (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    (j : Nat) : ∀ e ∈ (Reads.atCut r v (j + 1)).node.ac.blocks,
      e ∈ (Reads.atCut r v j).node.ac.blocks ∨
        (e.2 = evtTime r j ∧ ∀ f ∈ (Reads.atCut r v j).node.ac.blocks, f.1.root ≠ e.1.root) := by
  let S := (Reads.atCut r v j).node.ac.blocks
  have hS : ∀ f ∈ S, eraseBlock f.1 = f.1 := by
    intro f hf
    have hp := ((Family.headers_iff _).mp (Family.headers_atCut r v j) f hf).2.1
    obtain ⟨⟨_, _, _, _, _, _, ⟨_, _, _, ev⟩⟩, _⟩ := f
    change ev = [] at hp
    subst hp
    rfl
  have refl : ∀ L : Local ep (pubOf r.1), L.node.ac.blocks = S → ∀ T, NewAt S T L :=
    fun L hL T => ⟨fun f hf => hL ▸ hf, fun e he => Or.inl (hL ▸ he)⟩
  suffices h : NewAt S (evtTime r j) (Reads.atCut r v (j + 1)) from h.2
  have hS0 : (r.2.stateBefore j v).st.node.ac.blocks = S := rfl
  unfold Reads.atCut
  cases he : r.2.events[j]? with
  | none =>
    have hlen : r.2.events.length ≤ j := List.getElem?_eq_none_iff.mp he
    unfold Run.stateBefore
    rw [List.take_of_length_le (hlen.trans (Nat.le_succ j)), ← List.take_of_length_le hlen]
    exact refl _ rfl _
  | some e =>
    rw [r.2.stateBefore_succ he]
    by_cases hw : e.node = v
    · have hT : evtTime r j = e.time := by simp only [evtTime, Run.cutTime, he]
      rw [hT]
      cases e with
      | tick w t =>
        change w = v at hw
        subst w
        simp only [Run.step, Function.update_self]
        let Q : Local ep (pubOf r.1) → Prop := fun s => s.time = t ∧ NewAt S t s
        have hrec : ∀ (s : Local ep (pubOf r.1)) o hs, Q s →
            Q ((protoOf (epbsFamily ep) r.1).recordOwn s o hs) := fun s o hs hq =>
          ⟨(congrArg Prod.snd (recordOwn_key_time s o hs)).trans hq.1,
            hq.2.recordOwn hS hq.1 o hs⟩
        refine (r.2.tick_invariant Q _ v t (fun s d hd hq => ?_) (fun s o hs _ hq => hrec s o hs hq)
          ⟨rfl, refl _ hS0 _⟩).2
        have hrecv : ∀ t', d = .receive t' → t' = t := by
          rintro t' rfl
          change _ ∈ [Duty.tick t] ++ _ ++ _ ++ [Duty.receive t, .release, .attest, .retry] at hd
          simp only [List.mem_append, List.mem_cons] at hd
          split_ifs at hd <;> simp_all
        refine ⟨?_, hq.2.act hS d hrecv fun _ => hq.1⟩
        have := congrArg Prod.snd (act_key_time s d)
        change (Family.act s d).1.time = _ at this
        change (Family.act s d).1.time = t
        rw [this]
        cases d <;> first | exact hrecv _ rfl | exact hq.1
      | deliver w o t =>
        change w = v at hw
        subst w
        simp only [Run.step, Function.update_self]
        let Q : Local ep (pubOf r.1) → Prop := fun s => s.time = t ∧ NewAt S t s
        have hrec : ∀ (s : Local ep (pubOf r.1)) o hs, Q s →
            Q ((protoOf (epbsFamily ep) r.1).recordOwn s o hs) := fun s o hs hq =>
          ⟨(congrArg Prod.snd (recordOwn_key_time s o hs)).trans hq.1,
            hq.2.recordOwn hS hq.1 o hs⟩
        suffices key : Q (r.2.deliver (r.2.stateBefore j v) v o t).1.st from key.2
        rw [r.2.deliver_eq]
        refine releaseAll_invariant Q _ _ _ _ (fun s o hs _ hq => hrec s o hs hq) ?_
        change Q (r.2.runDuties v _ [.receive t, .release]).1.st
        rw (config := {transparency := .default}) [r.2.runDuties_cons]
        refine r.2.runDuties_invariant Q v [.release] _ (fun s d hd hq => ?_)
          (fun s o hs _ hq => hrec s o hs hq) ?_
        · obtain rfl := List.mem_singleton.mp hd
          exact ⟨(release_time' s).trans hq.1, hq.2.release⟩
        · have hsel : r.2.ownKey v ∈
              r.2.sel ((protoOf (epbsFamily ep) r.1).role (.receive t)) := by
            change r.2.ownKey v ∈ r.2.sel .localDuty
            rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
            exact Finset.mem_univ _
          rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_left hsel]
          refine releaseAll_invariant Q _ _ _ _ (fun s o hs _ hq => hrec s o hs hq) ?_
          have h0 : NewAt S t (r.2.stateBefore j v).st := refl _ hS0 _
          refine ⟨?_, NewAt.act hS (L := ((protoOf (epbsFamily ep) r.1).process
            (r.2.stateBefore j v).st o (digests r.2.hash o))) h0 (.receive t)
            (fun t' h => (Duty.receive.inj h).symm) nofun⟩
          exact congrArg Prod.snd (act_key_time _ (.receive t))
      | restart w t =>
        change w = v at hw
        subst w
        simp only [Run.step, Function.update_self]
        exact (refl _ hS0 _).erase hS rfl
    · cases e <;> simp only [Event.node] at hw <;>
        exact refl _ (by
          simp only [Run.step]; rw [Function.update_of_ne (Ne.symm hw)]; try exact hS0) _

/-- **Every AC block entry of a node at cut `i` is genesis, or was inserted at an event `k < i`
where the node accepted a block erasing to it, stamped with that event's time.** -/
theorem block_entry_inserted (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r)
    (v : V) : ∀ i, ∀ e ∈ (Reads.atCut r v i).node.ac.blocks,
      e ∈ (Reads.atCut r v 0).node.ac.blocks ∨
        ∃ k < i, e.2 = evtTime r k ∧ ∃ D, eraseBlock D = e.1 ∧ AcceptAt r v k D := by
  intro i
  induction i with
  | zero => exact fun e he => Or.inl he
  | succ i ih =>
    intro e he
    rcases blocks_event r hv v i e he with h | ⟨ht, hroot⟩
    · rcases ih e h with h0 | ⟨k, hk, h1⟩
      · exact Or.inl h0
      · exact Or.inr ⟨k, by omega, h1⟩
    · right
      obtain ⟨D, hD, hDe⟩ :=
        (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v (i + 1))).2.1 _ _ he
      have hn : D ∉ (Reads.atCut r v i).node.fg.tree := by
        intro hDi
        obtain ⟨t', ht'⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v i)).1 D hDi
        exact hroot _ ht' (by rw [← hDe])
      exact ⟨i, Nat.lt_succ_self i, ht, D, hDe, (Family.new_block hv v hn hD).1⟩

end Consensus.EpbsGoldilocks

end
