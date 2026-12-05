module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.SysLog
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DeclCorrespondence
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath

/-! # The pre-cast state of an emitted HEAD

`CastInput pre post q`: a tally `q` with an emitted HEAD was produced by a concrete `tryHead`
call on a state `A` between `pre` and `post`: its walk, frame and pools; `A` keeps `pre`'s HEAD
pool and blocks, and the payload evidence (envelopes and observations) is kept from `pre` into
`A` and from `A` into `post`. Every AC call, local action and run event appends only such
tallies (`CastAppend`), so every emitted HEAD of an event has its pre-cast state
(`walkInput_of_head_cast`, `walkInput_of_head_cast_lower`,
`walkInput_of_head_cast_retains_payload`, `head_cast_payload_at_next_cut`). -/

public section

namespace Consensus.EpbsGoldilocks

variable (sp : Goldilocks.AC.ACParams)

private theorem optimistic_tallies (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    ∃ qs, (AC.optimistic sp A Φ t).tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.emittedHead = none := by
  classical
  have record (U : State sp.n) (x : Node) : (AC.record sp U Φ x).tallies = U.tallies := by
    unfold AC.record
    split <;> rfl
  unfold AC.optimistic
  dsimp only
  split <;> split_ifs <;> first
    | exact ⟨[], rfl, by simp⟩
    | exact ⟨[_], rfl, by simp⟩
    | (simp only [record]; first | exact ⟨[], rfl, by simp⟩ | exact ⟨[_], rfl, by simp⟩)

private theorem receive_tallies (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).tallies = A.tallies := by
  cases m <;> simp only [AC.receive] <;> try (split <;> rfl)

private theorem regular_tallies (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    ∃ qs, (AC.regular sp A Φ t s).tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.emittedHead = none := by
  unfold AC.regular
  dsimp only
  split
  · exact ⟨[_],rfl,by simp⟩
  · simp only [AC.record]
    split_ifs <;> exact ⟨[_],rfl,by simp⟩

/-- Every block of `pre` is in `post`, possibly with its payment evidence erased. -/
private def BlocksKept (pre post : State sp.n) : Prop :=
  ∀ e ∈ pre.blocks, e ∈ post.blocks ∨ (eraseBlock e.1, e.2) ∈ post.blocks

private theorem BlocksKept.trans {A U W : State sp.n} (h₁ : BlocksKept sp A U)
    (h₂ : BlocksKept sp U W) : BlocksKept sp A W := by
  intro e he
  rcases h₁ e he with h | h
  · exact h₂ e h
  · rcases h₂ _ h with h' | h'
    · exact Or.inr h'
    · refine Or.inr ?_
      have hi : eraseBlock (eraseBlock e.1) = eraseBlock e.1 := by
        cases e with | mk B u => cases B; rfl
      rw [hi] at h'
      exact h'

private theorem BlocksKept.of_sub {A U : State sp.n} (h : A.blocks ⊆ U.blocks) :
    BlocksKept sp A U := fun _ he => Or.inl (h he)

private theorem BlocksKept.erase {A U : State sp.n}
    (h : (eraseState A).blocks ⊆ U.blocks) : BlocksKept sp A U := fun _ he =>
  Or.inr (h (List.mem_map_of_mem (f := Prod.map eraseBlock id) he))

private def PayloadKept {n : Nat} (pre post : State n) : Prop :=
  pre.envelopes ⊆ post.envelopes ∧ pre.observations ⊆ post.observations

private theorem PayloadKept.refl {n : Nat} (A : State n) : PayloadKept A A :=
  ⟨List.Subset.refl _, List.Subset.refl _⟩

private theorem PayloadKept.trans {n : Nat} {A U W : State n}
    (h : PayloadKept A U) (h' : PayloadKept U W) : PayloadKept A W :=
  ⟨List.Subset.trans h.1 h'.1, List.Subset.trans h.2 h'.2⟩

private theorem eraseBlock_idem {n : Nat} (B : Beacon n) :
    eraseBlock (eraseBlock B) = eraseBlock B := by
  cases B; rfl

private theorem eraseBlock_root {n : Nat} (B : Beacon n) : (eraseBlock B).root = B.root := by
  cases B; rfl

/-- Refinement transports to any frame holding, for each block, a block of the same erasure. -/
private theorem extends_of_erase_equiv {n : Nat} {Φ Ψ : Frame n}
    (h : ∀ B ∈ Φ.tree, ∃ B' ∈ Ψ.tree, eraseBlock B' = eraseBlock B) {x y : Node}
    (hxy : Extends Φ x y) : Extends Ψ x y := by
  induction hxy with
  | refl => exact .refl
  | tail _ he ih =>
    refine ih.tail ?_
    obtain ⟨B, hB, hr, hc⟩ := he
    obtain ⟨B', hB', hBe⟩ := h B hB
    have hBr : B'.root = B.root := (eraseBlock_root B').symm.trans
      ((congrArg Goldilocks.Block.root hBe).trans (eraseBlock_root B))
    refine ⟨B', hB', hBr.trans hr, ?_⟩
    rcases hc with hc | ⟨hp, C, hC, hCr, hbind⟩
    · exact Or.inl (by rw [hBr]; exact hc)
    · obtain ⟨C', hC', hCe⟩ := h C hC
      have hCr' : C'.root = C.root := (eraseBlock_root C').symm.trans
        ((congrArg Goldilocks.Block.root hCe).trans (eraseBlock_root C))
      refine Or.inr ⟨hp, C', hC', hCr'.trans hCr, ?_⟩
      have hc : ∀ (X Y : Beacon n) (s : Status),
          ChildBinds (eraseBlock X) (eraseBlock Y) s ↔ ChildBinds X Y s := fun _ _ _ => Iff.rfl
      refine (hc B' C' _).mp ?_
      rw [hBe, hCe]
      exact (hc B C _).mpr hbind

/-- `x` refines `y` in every frame holding, for each block of `A`'s log, a block of the same
erasure. -/
private def BExt (A : State sp.n) (x y : Node) : Prop :=
  ∀ Ψ : Frame sp.n, (∀ B t, (B, t) ∈ A.blocks → ∃ B' ∈ Ψ.tree, eraseBlock B' = eraseBlock B) →
    Extends Ψ x y

private theorem BExt.refl (A : State sp.n) (x : Node) : BExt sp A x x := fun _ _ => .refl

private theorem BExt.trans {A : State sp.n} {x y z : Node} (h₁ : BExt sp A x y)
    (h₂ : BExt sp A y z) : BExt sp A x z := fun Ψ hΨ => (h₁ Ψ hΨ).trans (h₂ Ψ hΨ)

private theorem BExt.mono {A A' : State sp.n} (hK : BlocksKept sp A A') {x y : Node}
    (h : BExt sp A x y) : BExt sp A' x y := by
  intro Ψ hΨ
  refine h Ψ fun B t hB => ?_
  rcases hK (B, t) hB with h' | h'
  · exact hΨ B t h'
  · obtain ⟨B', hB', he⟩ := hΨ _ _ h'
    exact ⟨B', hB', he.trans (eraseBlock_idem B)⟩

private theorem BExt.of_extends {A : State sp.n} {Φ : Frame sp.n}
    (hΦ : ∀ B ∈ Φ.tree, ∃ t, (B, t) ∈ A.blocks) {x y : Node} (h : Extends Φ x y) :
    BExt sp A x y := fun _ hΨ =>
  extends_of_erase_equiv (fun B hB => let ⟨t, ht⟩ := hΦ B hB; hΨ B t ht) h

/-- Every block of `Φ` has, in `A`'s log, a block of the same erasure. -/
private def InLog (A : State sp.n) (Φ : Frame sp.n) : Prop :=
  ∀ B ∈ Φ.tree, ∃ e ∈ A.blocks, eraseBlock e.1 = eraseBlock B

private theorem InLog.mono {A A' : State sp.n} (hK : BlocksKept sp A A') {Φ : Frame sp.n}
    (h : InLog sp A Φ) : InLog sp A' Φ := by
  intro B hB
  obtain ⟨e, he, hee⟩ := h B hB
  rcases hK e he with h' | h'
  · exact ⟨e, h', hee⟩
  · exact ⟨_, h', (eraseBlock_idem _).trans hee⟩

/-- Every lock of `post` is a lock of `pre` moved down, keeping its slot and kind, or below a
confirmation of a regular or optimistic read appended since `pre` whose ballots are pooled. -/
private def LockMoved (pre post : State sp.n) : Prop :=
  ∀ l ∈ post.locks,
    (∃ l₀ ∈ pre.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧ BExt sp post l.target l₀.target ∧
      l₀.expiry = l.expiry) ∨
    ∃ qs, post.tallies = qs ++ pre.tallies ∧ ∃ q ∈ qs, q.slot = l.slot ∧
      (q.kind = .optimistic → l.fast = true) ∧
      (∃ x, Compat.Confirms sp q x ∧ BExt sp post l.target x) ∧ InLog sp post q.frame ∧
      ∀ c ∈ q.heads.held ∪ q.heads.support, c.slot = q.slot ∧ ∃ u, (c, u) ∈ post.heads

private theorem LockMoved.of_locks {A U : State sp.n} (hl : U.locks = A.locks) :
    LockMoved sp A U := fun l hlU =>
  Or.inl ⟨l, hl ▸ hlU, rfl, rfl, BExt.refl sp U _, rfl⟩

private theorem LockMoved.trans {A U W : State sp.n} (h₁ : LockMoved sp A U)
    (h₂ : LockMoved sp U W) (hK : BlocksKept sp U W) (hH : U.heads ⊆ W.heads)
    (htal₁ : ∃ qs, U.tallies = qs ++ A.tallies) (htal₂ : ∃ qs, W.tallies = qs ++ U.tallies) :
    LockMoved sp A W := by
  obtain ⟨qs₁, hqs₁⟩ := htal₁
  obtain ⟨qs₂, hqs₂⟩ := htal₂
  intro l hl
  rcases h₂ l hl with ⟨l₁, hl₁, hs₁, hf₁, hx₁, he₁⟩ | ⟨ys, hys, q, hq, hqs, hko, hcx, hlog, hp⟩
  · rcases h₁ l₁ hl₁ with
      ⟨l₀, hl₀, hs₀, hf₀, hx₀, he₀⟩ | ⟨xs, hxs, q, hq, hqs, hko, ⟨x, hc, hx⟩, hlog, hp⟩
    · exact Or.inl ⟨l₀, hl₀, hs₀.trans hs₁, hf₀.trans hf₁, hx₁.trans sp (hx₀.mono sp hK),
        he₀.trans he₁⟩
    · refine Or.inr ⟨qs₂ ++ xs, by rw [hqs₂, hxs, List.append_assoc], q,
        List.mem_append_right _ hq, hqs.trans hs₁, fun hk => hf₁ ▸ hko hk,
        ⟨x, hc, hx₁.trans sp (hx.mono sp hK)⟩, hlog.mono sp hK, fun c hc' => ?_⟩
      obtain ⟨h1, u, hu⟩ := hp c hc'
      exact ⟨h1, u, hH hu⟩
  · have hy : ys = qs₂ := List.append_cancel_right (hys.symm.trans hqs₂)
    subst hy
    exact Or.inr ⟨ys ++ qs₁, by rw [hys, hqs₁, List.append_assoc], q,
      List.mem_append_left _ hq, hqs, hko, hcx, hlog, hp⟩

/-- A write step of an AC call in its frame, whose blocks the pre-call state holds, is a
lock move. -/
private theorem LockMoved.of_writeStep {A A' : State sp.n} {Φ : Frame sp.n}
    (hW : Compat.WriteStep Φ A A') (hΦ : ∀ B ∈ Φ.tree, ∃ t, (B, t) ∈ A.blocks)
    (hK : BlocksKept sp A A') : LockMoved sp A A' := by
  obtain ⟨-, qs, hqs, hS⟩ := Compat.writeStep_iff.mp hW
  intro l hl
  rcases hS l hl with ⟨l₀, hl₀, hf, hs, hx, he⟩ | ⟨q, hq, hqΦ, hqs₁, hko, hw, hp⟩
  · exact Or.inl ⟨l₀, hl₀, hs, hf, (BExt.of_extends sp hΦ hx).mono sp hK, he⟩
  · obtain ⟨x, hx, hc⟩ := Compat.writes_iff.mp hw
    exact Or.inr ⟨qs, hqs, q, hq, hqs₁, hko,
      ⟨x, hc, (BExt.of_extends sp hΦ (hqΦ ▸ hx)).mono sp hK⟩,
      InLog.mono sp hK (hqΦ ▸ fun B hB => let ⟨t, ht⟩ := hΦ B hB; ⟨(B, t), ht, rfl⟩), hp⟩

/-- The pre-cast state of a HEAD emitted between `pre` and `post`: everything below holds of the
state `A` that the emitting `tryHead` reads, which keeps `pre`'s pools and blocks, and whose
payload evidence is kept from `pre` and into `post`. -/
private def CastInput (pre post : State sp.n) (q : Tally sp.n) : Prop :=
  ∀ h, q.emittedHead = some h → ∃ A, (pre.heads ⊆ A.heads ∧ BlocksKept sp pre A) ∧
    q.kind = .voter ∧ h.slot = sp.slot q.time ∧
    q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
    Set.InjOn Goldilocks.Block.root q.frame.tree ∧ q.frame.F ∈ q.frame.tree ∧
    WalkInput sp q false A ∧ A.heads ⊆ post.heads ∧ A.ptc ⊆ post.ptc ∧
    (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
    (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
    (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
    BlocksKept sp A post ∧ A.proposalReceipts ⊆ post.proposalReceipts ∧ PayloadKept pre A ∧
    PayloadKept A post ∧ (∀ B ∈ q.frame.tree, A.declarations B.root = declOf B) ∧
    (∃ qs, A.tallies = qs ++ pre.tallies) ∧ (∃ qs, post.tallies = qs ++ A.tallies) ∧
    A.voted ≠ (sp.slot q.time : Int) ∧ LockMoved sp pre A ∧ A.mayHead = pre.mayHead ∧
    pre.ptc ⊆ A.ptc

private theorem castInput_none {A U : State sp.n} {q : Tally sp.n} (h : q.emittedHead = none) :
    CastInput sp A U q := by
  intro b hb
  rw [h] at hb
  cases hb

private def CastAppend (pre post : State sp.n) (t : Time) : Prop :=
  BlocksKept sp pre post ∧ pre.heads ⊆ post.heads ∧ pre.ptc ⊆ post.ptc ∧
    pre.proposalReceipts ⊆ post.proposalReceipts ∧ PayloadKept pre post ∧
    post.mayHead = pre.mayHead ∧ LockMoved sp pre post ∧ ∃ qs, post.tallies = qs ++ pre.tallies ∧
      ∀ q ∈ qs, CastInput sp pre post q ∧ (q.emittedHead ≠ none → q.time = t)

private theorem CastAppend.of_eq {A U : State sp.n} {t : Time} (h : U.tallies = A.tallies)
    (hh : U.heads = A.heads := by rfl) (hp : U.ptc = A.ptc := by rfl)
    (hb : BlocksKept sp A U := by
      first
      | exact BlocksKept.of_sub _ (List.Subset.refl _)
      | exact BlocksKept.erase _ (List.Subset.refl _))
    (hr : A.proposalReceipts ⊆ U.proposalReceipts := by exact List.Subset.refl _)
    (hPayload : PayloadKept A U := by exact PayloadKept.refl _)
    (hl : LockMoved sp A U := by exact LockMoved.of_locks _ rfl)
    (hm : U.mayHead = A.mayHead := by rfl) :
    CastAppend sp A U t :=
  ⟨hb, hh ▸ List.Subset.refl _, hp ▸ List.Subset.refl _, hr, hPayload, hm, hl, [], h, by simp⟩

private theorem receive_pools (A : State sp.n) (t : Time) (m : Message sp.n) :
    A.heads ⊆ (AC.receive sp A t m).heads ∧ A.ptc ⊆ (AC.receive sp A t m).ptc := by
  classical
  cases m <;> simp only [AC.receive]
  case head =>
    unfold Pool.receive
    dsimp only
    split <;> exact ⟨fun _ h => by first | exact h | exact List.mem_cons_of_mem _ h,
      List.Subset.refl _⟩
  case ptc =>
    unfold Pool.receive
    dsimp only
    split <;> exact ⟨List.Subset.refl _,
      fun _ h => by first | exact h | exact List.mem_cons_of_mem _ h⟩
  all_goals split <;> exact ⟨List.Subset.refl _, List.Subset.refl _⟩

private theorem receive_payload (A : State sp.n) (t : Time) (m : Message sp.n) :
    PayloadKept A (AC.receive sp A t m) := by
  classical
  cases m with
  | head _ | ptc _ => exact PayloadKept.refl A
  | bid _ => simp only [AC.receive]; split <;> exact PayloadKept.refl A
  | envelope _ =>
    simp only [AC.receive]
    split
    · exact PayloadKept.refl A
    · exact ⟨fun _ h => List.mem_cons_of_mem _ h, List.Subset.refl _⟩
  | observation _ =>
    simp only [AC.receive]
    split
    · exact PayloadKept.refl A
    · exact ⟨List.Subset.refl _, fun _ h => List.mem_cons_of_mem _ h⟩

private theorem tryHead_pools (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    A.heads ⊆ (AC.tryHead sp A Φ t k).1.heads ∧ A.ptc ⊆ (AC.tryHead sp A Φ t k).1.ptc := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · exact ⟨List.Subset.refl _, List.Subset.refl _⟩
  · split
    · exact ⟨List.Subset.refl _, List.Subset.refl _⟩
    · split
      · exact ⟨List.Subset.refl _, List.Subset.refl _⟩
      · simp only [(optimistic_pools sp _ Φ t).1, (optimistic_pools sp _ Φ t).2]
        refine ⟨?_, ?_⟩
        · have mono (v : HeadVote sp.n) : A.heads ⊆ A.heads.receive sp t (fun _ => True) v := by
            unfold Pool.receive
            dsimp only
            split
            · exact fun _ h => List.mem_cons_of_mem _ h
            · exact List.Subset.refl _
          exact mono _
        · exact List.Subset.refl _

private theorem optimistic_blocks (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).blocks = A.blocks := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem receive_blocks (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).blocks = A.blocks := by
  cases m <;> simp only [AC.receive] <;> (try split) <;> rfl

private theorem tryHead_blocks (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.blocks = A.blocks := by
  unfold AC.tryHead
  dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.blocks = A.blocks := by
    rw [← show (AC.walk sp A Φ t false).1.blocks = A.blocks from rfl, hw]
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  rw [optimistic_blocks, receive_blocks, hU]

private theorem regular_blocks (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (AC.regular sp A Φ t s).blocks = A.blocks := by
  unfold AC.regular AC.record
  dsimp only
  split <;> (try split_ifs) <;> rfl

private theorem optimistic_receipts (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).proposalReceipts = A.proposalReceipts := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem receive_receipts (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).proposalReceipts = A.proposalReceipts := by
  cases m <;> simp only [AC.receive] <;> (try split) <;> rfl

private theorem tryHead_receipts (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.proposalReceipts = A.proposalReceipts := by
  unfold AC.tryHead
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split
  · rfl
  · rw [optimistic_receipts, receive_receipts]
    rfl

private theorem regular_receipts (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (AC.regular sp A Φ t s).proposalReceipts = A.proposalReceipts := by
  unfold AC.regular AC.record
  dsimp only
  split <;> (try split_ifs) <;> rfl

private theorem tick_receipts (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tick sp A Φ t k).1.proposalReceipts = A.proposalReceipts := by
  unfold AC.tick
  dsimp only
  split; · rfl
  split; · exact tryHead_receipts ..
  split
  · generalize he : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U
    have hU : U.proposalReceipts = A.proposalReceipts := by
      rw [← he]
      split
      · rfl
      · exact regular_receipts ..
    split
    · rw [receive_receipts]
      exact hU
    · exact hU
  · rfl

private theorem CastAppend.trans {A U W : State sp.n} {t : Time}
    (h₁ : CastAppend sp A U t) (h₂ : CastAppend sp U W t) : CastAppend sp A W t := by
  obtain ⟨hAK,hAH,hAP,hAR,hAS,hAM,hAL,xs,hx,hxs⟩ := h₁
  obtain ⟨hUK,hUH,hUP,hUR,hUS,hUM,hUL,ys,hy,hys⟩ := h₂
  refine ⟨hAK.trans sp hUK, List.Subset.trans hAH hUH, List.Subset.trans hAP hUP,
    List.Subset.trans hAR hUR, hAS.trans hUS, hUM.trans hAM,
    hAL.trans sp hUL hUK hUH ⟨xs,hx⟩ ⟨ys,hy⟩,
    ys ++ xs, by rw [hy,hx,List.append_assoc], ?_⟩
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · refine ⟨?_,(hys q hq).2⟩
    intro h hh
    obtain ⟨S,⟨hlH,hlK⟩,hk,hs,ht,hj,hr,hF,hw,hH,hP,hB,hT,he,hK,hR,hS,hE,hD,⟨zs,hz⟩,hpost,hv,
      hlm,hmh,hpp⟩ := (hys q hq).1 h hh
    exact ⟨S,⟨List.Subset.trans hAH hlH,hAK.trans sp hlK⟩,hk,hs,ht,hj,hr,hF,hw,hH,hP,hB,hT,he,
      hK,hR,hAS.trans hS,hE,hD,⟨zs ++ xs, by rw [hz,hx,List.append_assoc]⟩,hpost,hv,
      hAL.trans sp hlm hlK hlH ⟨xs,hx⟩ ⟨zs,hz⟩,hmh.trans hAM,List.Subset.trans hAP hpp⟩
  · refine ⟨?_,(hxs q hq).2⟩
    intro h hh
    obtain ⟨S,hl,hk,hs,ht,hj,hr,hF,hw,hH,hP,hB,hT,he,hK,hR,hS,hE,hD,hpre,⟨zs,hz⟩,hv,hlm,hmh,
      hpp⟩ :=
      (hxs q hq).1 h hh
    exact ⟨S,hl,hk,hs,ht,hj,hr,hF,hw,List.Subset.trans hH hUH,List.Subset.trans hP hUP,hB,hT,he,
      hK.trans sp hUK,List.Subset.trans hR hUR,hS,hE.trans hUS,hD,hpre,
      ⟨ys ++ zs, by rw [hy,hz,List.append_assoc]⟩,hv,hlm,hmh,hpp⟩

private theorem optimistic_payload (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    PayloadKept A (AC.optimistic sp A Φ t) := by
  classical
  unfold AC.optimistic
  dsimp only
  split <;> split_ifs <;> first | exact PayloadKept.refl A |
    (unfold AC.record; split <;> exact PayloadKept.refl A)

private theorem tryHead_payload (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    PayloadKept A (AC.tryHead sp A Φ t k).1 := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · exact PayloadKept.refl A
  split
  · exact PayloadKept.refl A
  split
  · exact PayloadKept.refl A
  apply PayloadKept.trans _ (optimistic_payload sp _ _ _)
  exact PayloadKept.refl A

/-- A HEAD attempt emits only if its slot is not yet voted. -/
private theorem tryHead_voted {A : State sp.n} {Φ : Frame sp.n} {t : Time} {k : Fin sp.n}
    {e : AC.Em sp} (he : e ∈ (AC.tryHead sp A Φ t k).2) : A.voted ≠ (sp.slot t : Int) := by
  intro hv
  unfold AC.tryHead at he
  rw [ite_eq_left (Or.inr (Or.inl hv))] at he
  exact List.not_mem_nil he

private theorem CastAppend.tryHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n)
    (hanch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (hr : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree)
    (hB : ∀ B ∈ Φ.tree, ∃ u, (B, u) ∈ A.blocks)
    (hT : ∀ B u, (B, u) ∈ A.blocks → ∀ D ∈ Φ.tree, D.root = B.root → D = B)
    (hD : ∀ B ∈ Φ.tree, A.declarations B.root = declOf B) :
    CastAppend sp A (AC.tryHead sp A Φ t k).1 t := by
  obtain ⟨qs, hqs, hcast⟩ := tryHead_cast sp A Φ t k
  obtain ⟨hH,hP⟩ := tryHead_pools sp A Φ t k
  have hK : BlocksKept sp A (AC.tryHead sp A Φ t k).1 :=
    BlocksKept.of_sub sp (tryHead_blocks sp A Φ t k ▸ List.Subset.refl _)
  have hR : A.proposalReceipts ⊆ (AC.tryHead sp A Φ t k).1.proposalReceipts :=
    tryHead_receipts sp A Φ t k ▸ List.Subset.refl _
  refine ⟨hK,hH,hP,hR,tryHead_payload sp A Φ t k,Compat.tryHead_mayHead A Φ t k,
    LockMoved.of_writeStep sp (Compat.writeStep_tryHead hanch A k) hB hK,qs,hqs,?_⟩
  intro q hq
  refine ⟨?_,?_⟩
  · intro h hh
    have hE := tryHead_payload sp A Φ t k
    obtain ⟨hk,rfl,rfl,hs,ht,hj,hw,e,he,hm⟩ := hcast q hq h hh
    exact ⟨A,⟨List.Subset.refl _,BlocksKept.of_sub sp (List.Subset.refl _)⟩,
      hk,hs,ht,hj,hr,hF,hw,hH,hP,hB,hT,⟨k,e,he,hm⟩,hK,hR,PayloadKept.refl A,hE,hD,⟨[],rfl⟩,
      ⟨qs,hqs⟩,tryHead_voted sp he,LockMoved.of_locks sp rfl,rfl,List.Subset.refl _⟩
  · intro hem
    cases hh : q.emittedHead with
    | none => exact (hem hh).elim
    | some h => exact (hcast q hq h hh).2.2.1

private theorem CastAppend.optimistic (A : State sp.n) (Φ : Frame sp.n) (t u : Time)
    (hB : ∀ B ∈ Φ.tree, ∃ u, (B, u) ∈ A.blocks) :
    CastAppend sp A (AC.optimistic sp A Φ t) u := by
  obtain ⟨qs,hqs,hnone⟩ := optimistic_tallies sp A Φ t
  obtain ⟨hh,hp⟩ := optimistic_pools sp A Φ t
  have hK : BlocksKept sp A (AC.optimistic sp A Φ t) :=
    BlocksKept.of_sub sp (optimistic_blocks sp A Φ t ▸ List.Subset.refl _)
  exact ⟨hK, hh ▸ List.Subset.refl _,hp ▸ List.Subset.refl _,
    optimistic_receipts sp A Φ t ▸ List.Subset.refl _,optimistic_payload sp A Φ t,
    Compat.optimistic_mayHead A Φ t,
    LockMoved.of_writeStep sp (Compat.writeStep_optimistic (t := t) A) hB hK,qs,hqs,
    fun q hq => ⟨castInput_none sp (hnone q hq), fun h => (h (hnone q hq)).elim⟩⟩

private theorem CastAppend.regular (A : State sp.n) (Φ : Frame sp.n) (t u : Time) (s : Nat)
    (hs : s = sp.slot t - 1) (hB : ∀ B ∈ Φ.tree, ∃ u, (B, u) ∈ A.blocks) :
    CastAppend sp A (AC.regular sp A Φ t s) u := by
  subst hs
  generalize hs : sp.slot t - 1 = s
  have hW : Compat.WriteStep Φ A (AC.regular sp A Φ t s) := hs ▸ Compat.writeStep_regular A
  obtain ⟨qs,hqs,hnone⟩ := regular_tallies sp A Φ t s
  obtain ⟨hh,hp⟩ := regular_pools sp A Φ t s
  have hPayload : PayloadKept A (AC.regular sp A Φ t s) := by
    classical
    unfold AC.regular
    dsimp only
    split
    · exact PayloadKept.refl A
    · simp only [AC.record]
      split_ifs <;> exact PayloadKept.refl A
  have hmh : (AC.regular sp A Φ t s).mayHead = A.mayHead := by
    unfold AC.regular
    dsimp only
    split
    · rfl
    · simp only [AC.record]
      split_ifs <;> rfl
  have hK : BlocksKept sp A (AC.regular sp A Φ t s) :=
    BlocksKept.of_sub sp (regular_blocks sp A Φ t s ▸ List.Subset.refl _)
  exact ⟨hK, hh ▸ List.Subset.refl _,hp ▸ List.Subset.refl _,
    regular_receipts sp A Φ t s ▸ List.Subset.refl _,hPayload,hmh,
    LockMoved.of_writeStep sp hW hB hK,qs,hqs,
    fun q hq => ⟨castInput_none sp (hnone q hq), fun h => (h (hnone q hq)).elim⟩⟩

private theorem CastAppend.tick (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n)
    (hanch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (hr : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree)
    (hB : ∀ B ∈ Φ.tree, ∃ u, (B, u) ∈ A.blocks)
    (hT : ∀ B u, (B, u) ∈ A.blocks → ∀ D ∈ Φ.tree, D.root = B.root → D = B)
    (hD : ∀ B ∈ Φ.tree, A.declarations B.root = declOf B) :
    CastAppend sp A (AC.tick sp A Φ t k).1 t := by
  classical
  unfold AC.tick
  dsimp only
  split
  · exact .of_eq _ rfl
  split
  · exact .tryHead _ _ _ _ _ hanch hr hF hB hT hD
  split
  · generalize hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U
    have h₀ : CastAppend sp A U t := by
      rw [← hU]
      split
      · exact .of_eq _ rfl
      · exact .regular _ _ _ _ _ _ rfl hB
    apply h₀.trans sp
    split
    · rw [show (AC.receive sp _ t (.ptc _)).tallies = _ from receive_tallies sp _ t _]
      have h := receive_pools sp U t (.ptc (payloadBallot k (sp.slot t)
        (AC.walk sp U Φ t false true).2.2.head U.holds U.sampled id))
      refine ⟨fun e he => Or.inl (by simpa [receive_blocks] using he),
        h.1,h.2,by rw [receive_receipts],by exact PayloadKept.refl _,
        Compat.receive_mayHead _ _ _,
        LockMoved.of_locks sp (AC.receive_locks _).1,[_],rfl,?_⟩
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨castInput_none sp rfl, fun hn => (hn rfl).elim⟩
    · exact .of_eq _ rfl
  · exact .of_eq _ rfl

section Family

open Family
variable {ep : EpbsParams} {p : Model.Public}

/-- The block correspondence reads only the store and the AC block log. -/
private theorem bc_congr {L U : Local ep p} (h : BlockCorrespondence L)
    (hf : U.node.fg = L.node.fg := by rfl) (hb : U.node.ac.blocks = L.node.ac.blocks := by rfl) :
    BlockCorrespondence U := by
  rw [blockCorrespondence_iff] at h ⊢
  rw [hf, hb]
  exact h

/-- The block and declaration correspondences and the node chain together. -/
private def Corr (L : Local ep p) : Prop :=
  BlockCorrespondence L ∧ DeclCorrespondence L ∧ AC.NodeChain (sp := params L) L.node

private theorem corr_congr {L U : Local ep p} (h : Corr L)
    (hf : U.node.fg = L.node.fg := by rfl) (hb : U.node.ac.blocks = L.node.ac.blocks := by rfl)
    (hd : U.node.ac.declarations = L.node.ac.declarations := by rfl)
    (hl : U.node.ac.locks = L.node.ac.locks := by rfl) : Corr U :=
  ⟨bc_congr h.1 hf hb, h.2.1.keep (by rw [hf]) hd, AC.nodeChain_keep h.2.2 hf hl⟩

private theorem Corr.ingest {L : Local ep p} (h : Corr L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : Corr (Family.ingest L o ds) :=
  ⟨h.1.ingest o ds, h.2.1.ingest o ds, nodeChain_ingest h.2.2 o ds⟩

private theorem Corr.release {L : Local ep p} (h : Corr L) : Corr (Family.release L) :=
  ⟨h.1.release, h.2.1.release, nodeChain_release h.2.2⟩

private theorem Corr.retry {L : Local ep p} (h : Corr L) (k : Nat) : Corr (Family.retry k L) :=
  ⟨h.1.retry k, h.2.1.retry k, nodeChain_retry h.2.2 k⟩

private theorem Corr.process {L : Local ep p} (h : Corr L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : Corr (Family.process L o ds) :=
  ⟨h.1.process o ds, h.2.1.process o ds, nodeChain_process h.2.2 o ds⟩

private theorem Corr.onMessage {L : Local ep p} {origin : Option (Wire.Object p.n)} (h : Corr L)
    (m : Message p.n) :
    Corr (Family.publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) :=
  ⟨h.1.onMessage m, h.2.1.onMessage m, AC.nodeChain_acCall h.2.2 L.key L.time (.message m)⟩

private theorem Corr.act {L : Local ep p} (h : Corr L) (d : Duty) : Corr (Family.act L d).1 :=
  ⟨h.1.act d, h.2.1.act d, nodeChain_act h.2.2 d⟩

private theorem Corr.recordOwn {L : Local ep p} (h : Corr L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : Corr (Family.recordOwn L o ds) :=
  ⟨h.1.recordOwn o ds, h.2.1.recordOwn o ds, nodeChain_recordOwn h.2.2 o ds⟩

/-- The erased frame of a node with the node chain is anchored at its root. -/
private theorem anch_of_chain {sp : Goldilocks.AC.ACParams}
    {nd : Goldilocks.NodeState (epbsAC sp)} (h : AC.NodeChain nd) (y : Node)
    (hy : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame nd)).tree, B.root = y.root) :
    Extends (eraseFrame (Goldilocks.Node.frame nd))
      ⟨(eraseFrame (Goldilocks.Node.frame nd)).F.root, .pending⟩ y :=
  AC.erase_anchored (AC.nodeChain_iff.mp h).2.1 y hy

private theorem CastAppend.onMessage (L : Local ep p) (m : Message p.n)
    (hb : Corr L) :
    CastAppend (params L) L.node.ac
      (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac L.time := by
  let sp := params L
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let A := AC.receive sp (eraseState L.node.ac) L.time m
  change CastAppend sp L.node.ac
    (AC.tryHead sp (AC.optimistic sp A Φ L.time) Φ L.time L.key).1 L.time
  have h := receive_pools sp (eraseState L.node.ac) L.time m
  have hr : CastAppend sp L.node.ac A L.time :=
    ⟨BlocksKept.erase sp (receive_blocks sp _ L.time m ▸ List.Subset.refl _),
      h.1,h.2,receive_receipts sp (eraseState L.node.ac) L.time m ▸ List.Subset.refl _,
      receive_payload sp (eraseState L.node.ac) L.time m,
      Compat.receive_mayHead (eraseState L.node.ac) L.time m,
      LockMoved.of_locks sp (show (AC.receive sp (eraseState L.node.ac) L.time m).locks =
        (eraseState L.node.ac).locks from
          (AC.receive_locks (sp := sp) (A := eraseState L.node.ac) (t := L.time) m).1),[],
      receive_tallies sp _ _ _,by simp⟩
  have hBA : ∀ B ∈ Φ.tree, ∃ t, (B,t) ∈ A.blocks := fun B hB => by
    change ∃ t, (B,t) ∈ (AC.receive sp (eraseState L.node.ac) L.time m).blocks
    rw (config := {transparency := .default}) [receive_blocks, hb.1.erase]
    exact hb.1.frame hB
  exact (hr.trans sp
    (.optimistic sp A Φ L.time L.time hBA)).trans sp
      (.tryHead sp _ Φ L.time L.key (anch_of_chain hb.2.2) (erased_frame_root_unique L)
        hb.1.F_mem
        (fun B hB => by
          rw (config := {transparency := .default}) [optimistic_blocks]
          exact hBA B hB)
        (fun B u hB D hD hroot => by
          rw (config := {transparency := .default})
            [optimistic_blocks, receive_blocks, hb.1.erase] at hB
          exact hb.1.frame_eq hB hD hroot)
        fun B hB => by
          rw (config := {transparency := .default})
            [optimistic_declarations, receive_declarations]
          exact hb.2.1.frame hB)

private theorem CastAppend.onBlock (L : Local ep p) (B : Beacon p.n)
    (hb : Corr L) (hB : L.node.ac.declarations B.root = declOf B)
    (hbind : ∀ Q ∈ L.node.fg.tree, B.parent = some Q.root →
      B.acPayload.parentPayload = none ∨ B.acPayload.parentPayload = some Q.acPayload.bid.digest) :
    CastAppend (params L) L.node.ac
      (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac L.time := by
  classical
  simp only [Goldilocks.Node.onBlock]
  split
  · exact .of_eq _ rfl
  split
  · exact .of_eq _ rfl
  · rename_i fg hfg
    let sp := params L
    let Φ := eraseFrame (Goldilocks.Node.frame {L.node with fg := fg})
    let A := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C,L.time) :: A.blocks}
    change CastAppend sp L.node.ac
      (AC.tryHead sp (AC.optimistic sp U Φ L.time) Φ L.time L.key).1 L.time
    have hU : CastAppend sp L.node.ac U L.time := by
      dsimp only [U]
      split
      · exact .of_eq _ rfl
      · exact .of_eq _ rfl (hb := fun e he => Or.inr (List.mem_cons_of_mem _
          (List.mem_map_of_mem (f := Prod.map eraseBlock id) he)))
    have hpost := hb.1.onBlock B
    unfold Goldilocks.Node.onBlock at hpost
    rw [ite_eq_right (by assumption), hfg] at hpost
    change BlockCorrespondence {L with node := (Goldilocks.Node.acCall L.key
      {L.node with fg := fg} L.time (.block B)).1} at hpost
    have hpostD := hb.2.1.onBlock B hB
    have hpostN := AC.nodeChain_fgBlock hb.2.2 hfg hbind
    have hBU : ∀ D ∈ Φ.tree, ∃ u, (D,u) ∈ U.blocks := fun D hD => by
      obtain ⟨u,hu⟩ := hpost.frame hD
      change (D,u) ∈ (AC.tryHead sp (AC.optimistic sp U Φ L.time) Φ L.time L.key).1.blocks at hu
      rw (config := {transparency := .default}) [tryHead_blocks, optimistic_blocks] at hu
      exact ⟨u,hu⟩
    unfold Goldilocks.Node.onBlock at hpostD
    rw [ite_eq_right (by assumption), hfg] at hpostD
    change DeclCorrespondence {L with node := (Goldilocks.Node.acCall L.key
      {L.node with fg := fg} L.time (.block B)).1} at hpostD
    exact (hU.trans sp (.optimistic sp U Φ L.time L.time hBU)).trans sp
      (.tryHead sp _ Φ L.time L.key (anch_of_chain hpostN)
        (erased_frame_root_unique {L with node := {L.node with fg}})
        hpost.F_mem
        (fun D hD => by
          rw (config := {transparency := .default}) [optimistic_blocks]
          exact hBU D hD)
        (fun D u hD E hE hr => by
          have hd : (D,u) ∈
              (AC.tryHead sp (AC.optimistic sp U Φ L.time) Φ L.time L.key).1.blocks := by
            rw (config := {transparency := .default}) [tryHead_blocks]
            exact hD
          exact hpost.frame_eq hd hE hr)
        fun D hD => by
          have h := hpostD.frame hD
          rw [show (Goldilocks.Node.acCall L.key {L.node with fg := fg} L.time
            (.block B)).1.ac.declarations = L.node.ac.declarations from
            step_declarations (sp := params L) _ _ _ _ _] at h
          rw (config := {transparency := .default}) [optimistic_declarations]
          dsimp only [U]
          split <;> exact h)

set_option backward.isDefEq.respectTransparency false in
private theorem CastAppend.ingest (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (hb : Corr L) :
    CastAppend (params L) L.node.ac (Family.ingest L o ds).node.ac L.time := by
  classical
  let sp := params L
  unfold Family.ingest
  dsimp only
  by_cases hw : Wire.Forwarding o
  · rw [ite_eq_left hw]
    exact .of_eq _ rfl
  rw [ite_eq_right hw]
  by_cases hs : o ∈ L.seen
  · rw [ite_eq_left hs]
    exact .of_eq _ rfl
  rw [ite_eq_right hs]
  by_cases hf : Family.futureSlot L o
  · rw [ite_eq_left hf]
    exact .of_eq _ rfl
  rw [ite_eq_right hf]
  by_cases hd : Family.missingDependency L o
  · rw [ite_eq_left hd]
    exact .of_eq _ rfl
  rw [ite_eq_right hd]
  cases hm : o.msg with
  | data b =>
    cases b with
    | ac m =>
      dsimp only
      by_cases ha : Wire.authentic o m
      · rw [ite_eq_left ha]
        exact CastAppend.onMessage L m hb
      · rw [ite_eq_right ha]
        exact .of_eq _ rfl
    | fg a =>
      dsimp only
      by_cases ha : o.auth = .signed a.val .fg ∧ a.WellFormed
      · rw [ite_eq_left ha]
        exact .of_eq _ rfl
      · rw [ite_eq_right ha]
        exact .of_eq _ rfl
    | forwarded | forward _ | messageForward _ _ => exact .of_eq _ rfl
  | item i =>
    dsimp only
    cases ha : o.auth with
    | signed k role =>
      cases role <;> try exact CastAppend.of_eq _ rfl
      case proposer slot =>
        cases he : ds.lookup i with
        | none => exact .of_eq _ rfl
        | some digest =>
          dsimp only
          let B := i.beacon ep.genesisRoot digest k
          by_cases h : (L.node.fg.blocks B.root).isNone ∧ i.slot = slot ∧
              i.header.bid.slot = slot ∧
              (∃ P, L.node.fg.blocks (Wire.parentRoot ep.genesisRoot i.parent) = some P ∧
                (i.header.parentPayload = none ∨
                  i.header.parentPayload = some P.acPayload.bid.digest)) ∧
              (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts,
                x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
              (i.header.bid.builder = k ∨ Wire.backed o.parts (.bid i.header.bid))
          · have go (U : Local ep p) (hU : CastAppend sp L.node.ac U.node.ac L.time)
                (b : Prop) (db : Decidable b) (rl : List (Wire.Object p.n))
                (certs : List (Nat × PaymentEvidence p.n))
                (reservations : List (Bid p.n × Nat)) : CastAppend sp L.node.ac
                  (@ite _ b db {U with relay := rl, certificates := certs, reservations}
                    U).node.ac L.time := by
              cases db with
              | isTrue hb => rw [ite_eq_left hb]; exact hU
              | isFalse hb => rw [ite_eq_right hb]; exact hU
            rw [ite_eq_left h]
            apply go
            let held := i.header.heads.held.filter fun v => v.slot + 1 = slot
            let U : Local ep p := {L with node := {L.node with ac := {L.node.ac with
              declarations := Function.update L.node.ac.declarations B.root
                (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)}}}
            refine CastAppend.onBlock U B ⟨bc_congr hb.1, hb.2.1.update
              (Option.isNone_iff_eq_none.mp h.1) _ rfl rfl,
              AC.nodeChain_keep hb.2.2 rfl rfl⟩ ?_ ?_
            rotate_left
            · intro Q hQ hpar
              obtain ⟨P, hP, hpp⟩ := h.2.2.2.1
              have hQr : Q.root = Wire.parentRoot ep.genesisRoot i.parent :=
                (Option.some.inj hpar).symm
              have hQb : U.node.fg.blocks Q.root = some Q := hQ
              rw [hQr] at hQb
              obtain rfl : Q = P := Option.some.inj (hQb.symm.trans hP)
              exact hpp
            change Function.update L.node.ac.declarations B.root _ B.root = declOf B
            rw [Function.update_self, declOf_eq]
            change _ = (⟨i.header.heads.held.filter fun v => v.slot + 1 = i.slot,
              i.header.heads.support ∩ i.header.heads.held.filter fun v => v.slot + 1 = i.slot⟩ :
                Declaration p.n Node)
            rw [h.2.1]
          · rw [ite_eq_right h]
            exact .of_eq _ rfl
    | _ => exact .of_eq _ rfl

private theorem release_time (L : Local ep p) : (Family.release L).time = L.time := by
  simp only [Family.release]
  split <;> rfl

private theorem ingest_time (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : (Family.ingest L o ds).time = L.time :=
  congrArg Prod.snd (ingest_key_time L o ds)

private theorem CastAppend.release (L : Local ep p) :
    CastAppend (params L) L.node.ac (Family.release L).node.ac L.time := by
  simp only [Family.release]
  split <;> exact .of_eq _ rfl

private theorem CastAppend.retry (L : Local ep p) (k : Nat) (hb : Corr L) :
    CastAppend (params L) L.node.ac (retry k L).node.ac L.time ∧ (retry k L).time = L.time := by
  classical
  induction k generalizing L with
  | zero => exact ⟨.of_eq _ rfl,rfl⟩
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact ⟨.of_eq _ rfl,rfl⟩
    · rename_i e he
      let U := {L with pending := L.pending.erase e}
      let W := Family.ingest U e.1 e.2
      have hW : W.time = L.time := ingest_time U _ _
      have hZ : (Family.release W).time = L.time := (release_time W).trans hW
      have hZb : Corr (Family.release W) :=
        ((corr_congr hb : Corr U).ingest _ _).release
      have hR := (ih (Family.release W) hZb).1
      rw [hZ] at hR
      exact ⟨((CastAppend.ingest U e.1 e.2 (corr_congr hb)).trans _
          (hW ▸ CastAppend.release W)).trans _ hR, (ih (Family.release W) hZb).2.trans hZ⟩

private theorem CastAppend.foldl {α : Type} (L : Local ep p) (xs : List α)
    (f : Local ep p → α → Local ep p)
    (hb : Corr L)
    (h : ∀ L x, Corr L → CastAppend (params L) L.node.ac (f L x).node.ac L.time ∧
      (f L x).time = L.time ∧ Corr (f L x)) :
    CastAppend (params L) L.node.ac (xs.foldl f L).node.ac L.time ∧
      (xs.foldl f L).time = L.time := by
  induction xs generalizing L with
  | nil => exact ⟨.of_eq _ rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hc, ht, hb'⟩ := h L x hb
    exact ⟨hc.trans _ (ht ▸ (ih (f L x) hb').1), (ih (f L x) hb').2.trans ht⟩

private theorem noteProposals_receipts (L : Local ep p) (os : List (Wire.Object p.n))
    (ds : List (Wire.Item p.n × Nat)) :
    L.node.ac.proposalReceipts ⊆ (Family.noteProposals L os ds).node.ac.proposalReceipts := by
  classical
  unfold Family.noteProposals
  dsimp only
  apply List.foldlRecOn (motive := fun xs => L.node.ac.proposalReceipts ⊆ xs)
  · exact List.Subset.refl _
  · intro acc h o _
    split <;> (try split) <;> (try split)
    all_goals first | exact h | exact List.Subset.trans h (List.subset_insert _ _)

private theorem CastAppend.process (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (hb : Corr L) :
    CastAppend (params L) L.node.ac (process L o ds).node.ac L.time ∧
      (process L o ds).time = L.time := by
  let R := Family.noteProposals L o.parts ds
  have hr : Corr R := corr_congr hb
  have hbase : CastAppend (params L) L.node.ac R.node.ac L.time :=
    .of_eq _ rfl (hr := noteProposals_receipts L o.parts ds)
  have h := foldl R o.parts.reverse (fun U x =>
    let W := Family.release (Family.ingest U x ds)
    Family.retry W.pending.length W) hr fun U x hu => by
    let W := Family.ingest U x ds
    let Z := Family.release W
    have hW : W.time = U.time := ingest_time U _ _
    have hZ : Z.time = U.time := (release_time W).trans hW
    have hZb : Corr Z := (hu.ingest x ds).release
    have hR := retry Z Z.pending.length hZb
    exact ⟨((ingest U x ds hu).trans _ (hW ▸ release W)).trans _ (hZ ▸ hR.1),
      hR.2.trans hZ, hZb.retry _⟩
  exact ⟨hbase.trans _ h.1, h.2⟩

set_option backward.isDefEq.respectTransparency false in
private theorem CastAppend.recordOwn (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (hb : Corr L) :
    CastAppend (params L) L.node.ac (Family.recordOwn L o ds).node.ac L.time := by
  let R := Family.noteProposals L [o] ds
  have hr : Corr R := corr_congr hb
  have hbase : CastAppend (params L) L.node.ac R.node.ac L.time :=
    .of_eq _ rfl (hr := noteProposals_receipts L [o] ds)
  let W := Family.ingest R o ds
  let Z := Family.release W
  have hW : W.time = L.time := ingest_time R _ _
  have hZ : Z.time = L.time := (release_time W).trans hW
  have hZb : Corr Z := (hr.ingest o ds).release
  have hp : CastAppend (params L) L.node.ac
      (Family.retry (if L.atTick then 0 else Z.pending.length) Z).node.ac L.time :=
    ((hbase.trans _ (ingest R o ds hr)).trans _ (hW ▸ release W)).trans _
      (hZ ▸ (retry Z (if L.atTick then 0 else Z.pending.length) hZb).1)
  unfold Family.recordOwn
  dsimp only
  cases hm : o.msg with
  | item _ => exact hp
  | data b =>
    cases b with
    | ac m =>
      cases m <;> try exact hp
      case envelope e =>
        dsimp only
        let U := Family.retry (if L.atTick then 0 else Z.pending.length) Z
        by_cases he : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
            ∃ B u, (B,u) ∈ U.node.ac.blocks ∧ e.Binds B id
        · rw [ite_eq_left he]
          let m : Message p.n := Message.observation ⟨e.slot,e.root,e.payload⟩
          let T := Family.publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)
          have hUb : Corr U := hZb.retry _
          have hU : U.time = L.time :=
            (retry Z (if L.atTick then 0 else Z.pending.length) hZb).2.trans hZ
          have hT : T.time = L.time := hU
          exact (hp.trans _ (hU ▸ onMessage U m hUb)).trans _
            (hT ▸ (retry T (if L.atTick then 0 else T.pending.length) (hUb.onMessage m)).1)
        · rw [ite_eq_right he]
          exact hp
    | _ => exact hp

set_option maxHeartbeats 800000 in
-- The duty cases reduce both the AC adapter and the dependent node projections.
set_option backward.isDefEq.respectTransparency false in
private theorem CastAppend.act (L : Local ep p) (d : Duty) (hb : Corr L) :
    CastAppend (params L) L.node.ac (Family.act L d).1.node.ac
      (match d with | .receive t | .tick t => t | _ => L.time) := by
  cases d with
  | propose s =>
      have h : CastAppend (params L) L.node.ac
          (Goldilocks.Node.acProposal L.node L.time).1.ac L.time := by
        change CastAppend (params L) L.node.ac (AC.proposal (params L) (eraseState L.node.ac)
          (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1 L.time
        unfold AC.proposal
        dsimp only
        split <;> dsimp only
        · exact .of_eq _ rfl
        · refine ⟨BlocksKept.erase _ (List.Subset.refl _),
            List.Subset.refl _,List.Subset.refl _,List.Subset.refl _,PayloadKept.refl _,rfl,
            LockMoved.of_locks _ rfl,[_],rfl,?_⟩
          intro q hq
          obtain rfl := List.mem_singleton.mp hq
          exact ⟨castInput_none _ rfl,fun hn => (hn rfl).elim⟩
      simp only [Family.act]
      split <;> exact h
  | tick t =>
      change CastAppend (params L) L.node.ac (AC.tick (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).1 t
      exact (CastAppend.of_eq _ (U := eraseState L.node.ac) (A := L.node.ac) (t := t) rfl
        (hb := BlocksKept.erase _ (List.Subset.refl _))).trans _
        (CastAppend.tick (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) t L.key (anch_of_chain hb.2.2)
          (erased_frame_root_unique L) hb.1.F_mem
          (fun B hB => hb.1.erase.symm ▸ hb.1.frame hB)
          (fun _ _ hB _ hD hr => hb.1.frame_eq (hb.1.erase ▸ hB) hD hr)
          (fun B hB => hb.2.1.frame hB))
  | receive t =>
      let U := {L with time := t, inbox := []}
      exact (foldl U L.inbox (fun W (o, ds) => Family.process W o ds) (corr_congr hb)
        (fun W (o, ds) h => ⟨(process W o ds h).1, (process W o ds h).2,h.process o ds⟩)).1
  | retry => exact (CastAppend.retry L _ hb).1
  | release => exact CastAppend.release _
  | offer s =>
      simp only [Family.act]
      by_cases h : ep.bidValue L.key.val ≤ ep.collateral L.key.val
      · rw [ite_eq_left h]; exact .of_eq _ rfl
      · rw [ite_eq_right h]; exact .of_eq _ rfl
  | attest =>
      simp only [Family.act]
      have hAC : (Goldilocks.Node.acToFG L.node L.time).1.ac.tallies = L.node.ac.tallies := rfl
      by_cases h : (params L).toParams.IsPublic L.time
      · rw [ite_eq_right (not_not_intro h)]
        cases hb : (Goldilocks.Node.acToFG L.node L.time).2.2 with
        | none => exact .of_eq _ hAC
        | some B =>
          dsimp only
          cases ha : (Goldilocks.Node.acToFG L.node L.time).1.fg.attest
            (Goldilocks.Node.acToFG L.node L.time).1.record L.key B with
          | none => exact .of_eq _ hAC
          | some ar => exact .of_eq _ hAC
      · rw [ite_eq_left h]
        exact .of_eq _ rfl

end Family

section Run

open Model
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
variable (r : (epbsSystem ep V).Run)

private theorem castAppend_tick (nd : Model.Node (RunProto r)) (v : V) (t : Time)
    (hb : Corr nd.st) :
    CastAppend (Family.params nd.st) nd.st.node.ac (r.2.tick nd v t).1.st.node.ac t := by
  suffices hh : CastAppend (Family.params nd.st) nd.st.node.ac (r.2.tick nd v t).1.st.node.ac t ∧
      (r.2.tick nd v t).1.st.time = t ∧ Corr (r.2.tick nd v t).1.st from hh.1
  apply r.2.tick_invariant (fun U =>
    CastAppend (Family.params nd.st) nd.st.node.ac U.node.ac t ∧ U.time = t ∧ Corr U)
  · intro U d hd h
    have ht : ∀ u, (d = .tick u ∨ d = .receive u) → u = t := by
      intro u he
      change List.Mem d ([Duty.tick t] ++ (if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then
        [Duty.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
        (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then
          [Duty.offer ((t / (4 * r.1.ΔAC)).toNat + 1)] else []) ++
        [.receive t,.release,.attest,.retry]) at hd
      rcases he with rfl | rfl <;> split_ifs at hd <;>
        simp only [List.cons_append, List.nil_append] at hd <;>
        (repeat first | rfl | contradiction | cases ‹List.Mem _ _›)
    have ha := CastAppend.act U d h.2.2
    have hc := congrArg Prod.snd (Family.act_key_time U d)
    refine ⟨h.1.trans _ ?_, hc.trans ?_,h.2.2.act d⟩
    · cases d <;> first
      | exact h.2.1 ▸ ha
      | exact ht _ (Or.inl rfl) ▸ ha
      | exact ht _ (Or.inr rfl) ▸ ha
    · cases d <;> first | exact h.2.1 | exact ht _ (Or.inr rfl)
  · intro U o ds _ h
    exact ⟨h.1.trans _ (h.2.1 ▸ CastAppend.recordOwn U o ds h.2.2),
      (congrArg Prod.snd (Family.recordOwn_key_time U o ds)).trans h.2.1,h.2.2.recordOwn o ds⟩
  · exact ⟨.of_eq _ rfl,rfl,corr_congr hb⟩

private theorem castAppend_deliver (hv : (epbsSystem ep V).Valid r)
    (nd : Model.Node (RunProto r)) (v : V)
    (o : Wire.Object (Fintype.card V)) (t : Time) (hb : Corr nd.st) :
    CastAppend (Family.params nd.st) nd.st.node.ac (r.2.deliver nd v o t).1.st.node.ac t := by
  -- The only change of clock in this event is the first duty, before it processes the packet.
  let wire : (RunProto r).Object := o
  let part : Wire.Object (pubOf r.1).n := o
  let ds : List (Wire.Item (pubOf r.1).n × Nat) := Model.digests r.2.hash wire
  let pre : Model.Node (RunProto r) := ⟨{nd.st with
    atTick := false
    relay := []
    inbox := nd.st.inbox ++ [(part,ds)]}, nd.seen ++ [wire]⟩
  let mid := (r.2.dutyStep v pre (.receive t)).1
  let Q := fun U : Family.Local ep (pubOf r.1) =>
    CastAppend (Family.params nd.st) nd.st.node.ac U.node.ac t ∧ U.time = t ∧ Corr U
  have hr : ∀ U x ds, Q U → Q (Family.recordOwn U x ds) := fun U x ds h =>
    ⟨h.1.trans _ (h.2.1 ▸ CastAppend.recordOwn U x ds h.2.2),
      (congrArg Prod.snd (Family.recordOwn_key_time U x ds)).trans h.2.1,h.2.2.recordOwn x ds⟩
  have hm : Q mid.st := by
    change Q (r.2.dutyStep v pre (.receive t)).1.st
    have hsel : r.2.ownKey v ∈ r.2.sel ((RunProto r).role (.receive t)) := by
      change r.2.ownKey v ∈ r.2.sel .localDuty
      rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
      exact Finset.mem_univ _
    rw (config := {transparency := .default}) [r.2.dutyStep_eq]
    rw [ite_eq_left hsel]
    apply releaseAll_invariant (P := RunProto r) Q _ _ _ _ (fun U x ds _ => hr U x ds)
    exact ⟨CastAppend.act pre.st (.receive t) (corr_congr hb),
      congrArg Prod.snd (Family.act_key_time pre.st (.receive t)),
      Corr.act (L := pre.st) (corr_congr hb) (.receive t)⟩
  have hpost : Q (r.2.deliver nd v o t).1.st := by
    change Q (releaseAll (RunProto r) r.2.hash (r.2.ownKey v)
      (r.2.runDuties v pre [.receive t,.release]).1 _).1.st
    apply releaseAll_invariant (P := RunProto r) Q _ _ _ _ (fun U x ds _ => hr U x ds)
    rw (config := {transparency := .default}) [r.2.runDuties_cons]
    refine r.2.runDuties_invariant Q v [.release] mid ?_ (fun U x ds _ => hr U x ds) hm
    intro U d hd h
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨h.1.trans _ (h.2.1 ▸ CastAppend.act U .release h.2.2),
      (congrArg Prod.snd (Family.act_key_time U .release)).trans h.2.1,h.2.2.act .release⟩
  exact hpost.1

private theorem castAppend_cut (hv : (epbsSystem ep V).Valid r) (v : V) (j : Nat) :
    ∃ qs, (Reads.atCut r v (j+1)).node.ac.tallies = qs ++ (Reads.atCut r v j).node.ac.tallies ∧
      ∀ q ∈ qs,
        CastInput (Family.params (Reads.atCut r v j)) (Reads.atCut r v j).node.ac
          (Reads.atCut r v (j+1)).node.ac q ∧
          (q.emittedHead ≠ none → q.time = r.2.cutTime (j+1)) := by
  change ∃ qs, (r.2.stateBefore (j+1) v).st.node.ac.tallies =
      qs ++ (r.2.stateBefore j v).st.node.ac.tallies ∧ ∀ q ∈ qs,
      CastInput (Family.params (r.2.stateBefore j v).st) (r.2.stateBefore j v).st.node.ac
        (r.2.stateBefore (j+1) v).st.node.ac q ∧
        (q.emittedHead ≠ none → q.time = r.2.cutTime (j+1))
  cases he : r.2.events[j]? with
  | none =>
    have hlen : r.2.events.length ≤ j := List.getElem?_eq_none_iff.mp he
    refine ⟨[],?_,by simp⟩
    change (r.2.stateBefore (j+1) v).st.node.ac.tallies = (r.2.stateBefore j v).st.node.ac.tallies
    unfold Run.stateBefore
    rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ j))]
  | some e =>
    rw [r.2.stateBefore_succ he]
    rw [show r.2.cutTime (j+1) = e.time from by simp [Run.cutTime,he]]
    cases e with
    | tick w t =>
      by_cases hw : w = v
      · subst w
        rw [Run.step, Function.update_self]
        exact (castAppend_tick r (r.2.stateBefore j v) v t
          ⟨blockCorrespondence_atCut r v j, declCorrespondence_atCut r v j,
            Family.nodeChain_atCut r v j⟩).2.2.2.2.2.2.2
      · refine ⟨[],?_,by simp⟩
        rw [Run.step, Function.update_of_ne (Ne.symm hw)]
        rfl
    | deliver w o t =>
      by_cases hw : w = v
      · subst w
        rw [Run.step, Function.update_self]
        exact (castAppend_deliver r hv (r.2.stateBefore j v) v o t
          ⟨blockCorrespondence_atCut r v j, declCorrespondence_atCut r v j,
            Family.nodeChain_atCut r v j⟩).2.2.2.2.2.2.2
      · refine ⟨[],?_,by simp⟩
        rw [Run.step, Function.update_of_ne (Ne.symm hw)]
        rfl
    | restart w t =>
      by_cases hw : w = v
      · subst w
        refine ⟨[],?_,by simp⟩
        rw [Run.step, Function.update_self]
        rfl
      · refine ⟨[],?_,by simp⟩
        rw [Run.step, Function.update_of_ne (Ne.symm hw)]
        rfl

private theorem castInput_atCut (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) :
    CastInput (Family.params (Reads.atCut r v j)) (Reads.atCut r v j).node.ac
          (Reads.atCut r v (j+1)).node.ac q ∧
      (q.emittedHead ≠ none → q.time = r.2.cutTime (j+1)) := by
  obtain ⟨qs, hqs, hcast⟩ := castAppend_cut r hv v j
  simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
    List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
  exact hcast q (List.mem_reverse.mp hq)

theorem cast_event (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    ∃ e, r.2.events[j]? = some e ∧ e.time = q.time := by
  have ht := (castInput_atCut r hv hq).2 (by simp [hh])
  cases he : r.2.events[j]? with
  | some e => exact ⟨e, rfl, by simpa [Run.cutTime, he] using ht.symm⟩
  | none =>
    have hlen : r.2.events.length ≤ j := List.getElem?_eq_none_iff.mp he
    have hcuts : r.2.stateBefore (j+1) = r.2.stateBefore j := by
      unfold Run.stateBefore
      rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ j))]
    unfold Reads.talliesAt at hq
    change q ∈ (((r.2.stateBefore (j+1) v).st.node.ac.tallies.take
      ((r.2.stateBefore (j+1) v).st.node.ac.tallies.length -
        (r.2.stateBefore j v).st.node.ac.tallies.length)).reverse) at hq
    rw [hcuts, Nat.sub_self, List.take_zero, List.reverse_nil] at hq
    exact (List.not_mem_nil hq).elim

/-- The actual HEAD input retains all stamped envelopes and observations from before
the event, including when a cast follows earlier duties or received parts in that event. -/
theorem walkInput_of_head_cast_retains_payload (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    ∃ A, q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput sp q false A ∧ A.heads ⊆ (Reads.atCut r v (j+1)).node.ac.heads ∧
      A.ptc ⊆ (Reads.atCut r v (j+1)).node.ac.ptc ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
      (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      A.proposalReceipts ⊆ (Reads.atCut r v (j+1)).node.ac.proposalReceipts ∧
      (Reads.atCut r v j).node.ac.envelopes ⊆ A.envelopes ∧
      (Reads.atCut r v j).node.ac.observations ⊆ A.observations :=
  let ⟨A, _, h1, h2, h3, h4, h5, _, h6, h7, h8, h9, h10, h11, _, hR, hS, _, _⟩ :=
    (castInput_atCut r hv hq).1 h hh
  ⟨A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hR, hS⟩

/-- The emitted HEAD in an event tally comes from a concrete pre-cast walk, even when
the event subsequently processes other parts or retries. -/
theorem walkInput_of_head_cast (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    ∃ A, q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput sp q false A ∧ A.heads ⊆ (Reads.atCut r v (j+1)).node.ac.heads ∧
      A.ptc ⊆ (Reads.atCut r v (j+1)).node.ac.ptc ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
      (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      A.proposalReceipts ⊆ (Reads.atCut r v (j+1)).node.ac.proposalReceipts :=
  let ⟨A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hR, _⟩ :=
    walkInput_of_head_cast_retains_payload r hv hq hh
  ⟨A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hR⟩

/-- **The pre-cast state keeps the cut's pools.** `walkInput_of_head_cast`, with the state `A`
that the emitting `tryHead` reads also holding the voter's HEAD pool, AC blocks (possibly with
payment evidence erased), envelopes and observations at the cut before the event. -/
theorem walkInput_of_head_cast_lower (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    ∃ A, (L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
      (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations) ∧
      q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput sp q false A ∧ A.heads ⊆ (Reads.atCut r v (j+1)).node.ac.heads ∧
      A.ptc ⊆ (Reads.atCut r v (j+1)).node.ac.ptc ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
      (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      A.proposalReceipts ⊆ (Reads.atCut r v (j+1)).node.ac.proposalReceipts :=
  let ⟨A, ⟨l1, l2⟩, h1, h2, h3, h4, h5, _, h6, h7, h8, h9, h10, h11, _, hR, ⟨l3, l4⟩, _, _⟩ :=
    (castInput_atCut r hv hq).1 h hh
  ⟨A, ⟨l1, l2, fun _ hx => l3 hx, fun _ hx => l4 hx⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, hR⟩

/-- The envelope and sample pools used by the actual HEAD survive its event. -/
theorem head_cast_payload_at_next_cut (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    ∃ (A : State sp.n) (self : Fin sp.n) (e : AC.Em sp),
      e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h ∧
      A.envelopes ⊆ (Reads.atCut r v (j + 1)).node.ac.envelopes ∧
      A.observations ⊆ (Reads.atCut r v (j + 1)).node.ac.observations :=
  let ⟨A, _, _, _, _, _, _, _, _, _, _, _, _, ⟨self, e, he, hm⟩, _, _, _, hE, _⟩ :=
    (castInput_atCut r hv hq).1 h hh
  ⟨A, self, e, he, hm, hE⟩

/-- **The whole pre-cast witness.** For an emitted HEAD's tally, one state `A` that its
`tryHead` reads: `walkInput_of_head_cast_lower`'s facts, the payload evidence kept from the cut
before the event into `A` and from `A` into the next cut, and at the root of every block of the
cast frame the declaration that block's proposal header carries (`declOf`,
`DeclCorrespondence`). -/
theorem walkInput_of_head_cast_decl (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    let L' := (Reads.atCut r v (j+1)).node.ac
    ∃ A, (L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
      (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations) ∧
      q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput sp q false A ∧ A.heads ⊆ L'.heads ∧ A.ptc ⊆ L'.ptc ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
      (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      A.proposalReceipts ⊆ L'.proposalReceipts ∧
      A.envelopes ⊆ L'.envelopes ∧ A.observations ⊆ L'.observations ∧
      ∀ B ∈ q.frame.tree, A.declarations B.root = declOf B :=
  let ⟨A, ⟨l1, l2⟩, h1, h2, h3, h4, h5, _, h6, h7, h8, h9, h10, h11, _, hR, ⟨l3, l4⟩,
    ⟨p1, p2⟩, hD, _⟩ := (castInput_atCut r hv hq).1 h hh
  ⟨A, ⟨l1, l2, fun _ hx => l3 hx, fun _ hx => l4 hx⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, hR, p1, p2, hD⟩

/-- **The pre-cast locks.** `walkInput_of_head_cast_decl`'s witness `A` has not yet voted in
the cast's slot, and each of its locks is a lock of the voter at the cut before the event moved
down in the store at the next cut (same slot, kind and expiry), or lies in that store below a
confirmation of a regular or optimistic read appended in this event, whose frame's blocks the
store at the next cut holds (up to payment evidence) and whose counted ballots `A` pools. `A`
keeps the cut's HEAD permissions. -/
theorem walkInput_of_head_cast_locks (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    let L' := (Reads.atCut r v (j+1)).node.ac
    ∃ A, (L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
      (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations) ∧
      q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput sp q false A ∧ A.heads ⊆ L'.heads ∧ A.ptc ⊆ L'.ptc ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
      (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      A.proposalReceipts ⊆ L'.proposalReceipts ∧
      A.envelopes ⊆ L'.envelopes ∧ A.observations ⊆ L'.observations ∧
      (∀ B ∈ q.frame.tree, A.declarations B.root = declOf B) ∧
      A.voted ≠ (sp.slot q.time : Int) ∧
      (∀ l ∈ A.locks,
        (∃ l₀ ∈ L.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
          LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
        ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
          (∃ x, Compat.Confirms sp q' x ∧
            LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
          (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
            eraseBlock D = eraseBlock B) ∧
          ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads) ∧
      A.mayHead = L.mayHead := by
  intro sp L L'
  obtain ⟨A, ⟨l1, l2⟩, h1, h2, h3, h4, h5, _, h6, h7, h8, h9, h10, h11, hK, hR, ⟨l3, l4⟩,
    ⟨p1, p2⟩, hD, ⟨xs, hxs⟩, ⟨ys, hys⟩, hvot, hlm, hmay, -⟩ :=
    (castInput_atCut r hv hq).1 h hh
  have hbc := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v (j+1))).2.1
  have hΨ : ∀ B t, (B, t) ∈ L'.blocks → ∃ B' ∈ (Reads.atCut r v (j+1)).node.fg.tree,
      eraseBlock B' = eraseBlock B := by
    intro B t hB
    obtain ⟨D, hD, rfl⟩ := hbc B t hB
    exact ⟨D, hD, (eraseBlock_idem D).symm⟩
  have hloc : ∀ {x y : Node}, BExt sp A x y →
      LocalExtends (Reads.atCut r v (j+1)) x y := fun hx =>
    localExtends_iff.mpr ((hx.mono sp hK) ⟨_, _, ∅⟩ hΨ)
  refine ⟨A, ⟨l1, l2, fun _ hx => l3 hx, fun _ hx => l4 hx⟩, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, h11, hR, p1, p2, hD, hvot, fun l hl => ?_, hmay⟩
  rcases hlm l hl with
    ⟨l₀, hl₀, hs, hf, hx, he⟩ | ⟨zs, hzs, q', hq', hs, hko, ⟨x, hc, hx⟩, hlog, hp⟩
  · exact Or.inl ⟨l₀, hl₀, hs, hf, he, hloc hx⟩
  · have hz : zs = xs := List.append_cancel_right (hzs.symm.trans hxs)
    subst hz
    have hmem : q' ∈ Reads.talliesAt r v j := by
      have hL' : L'.tallies = (ys ++ zs) ++ L.tallies := by rw [hys, hzs, List.append_assoc]
      simp only [Reads.talliesAt]
      change q' ∈ (L'.tallies.take (L'.tallies.length - L.tallies.length)).reverse
      rw [hL', List.length_append, Nat.add_sub_cancel, List.take_left, List.mem_reverse]
      exact List.mem_append_right _ hq'
    refine Or.inr ⟨q', hmem, hs, hko, ⟨x, hc, hloc hx⟩, fun B hB => ?_, hp⟩
    obtain ⟨e, he, hee⟩ := (hlog.mono sp hK) B hB
    obtain ⟨D, hD', hDe⟩ := hΨ e.1 e.2 he
    exact ⟨D, hD', hDe.trans hee⟩

/-- **The pre-cast state keeps the cut's PTC pool.** `walkInput_of_head_cast_locks`, with the
voter's PTC pool at the cut before the event also in the pool of the state `A` that the emitting
`tryHead` reads. -/
theorem walkInput_of_head_cast_ptc (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    let L' := (Reads.atCut r v (j+1)).node.ac
    ∃ A, (L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
      (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations) ∧
      q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput sp q false A ∧ A.heads ⊆ L'.heads ∧ A.ptc ⊆ L'.ptc ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
      (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      A.proposalReceipts ⊆ L'.proposalReceipts ∧
      A.envelopes ⊆ L'.envelopes ∧ A.observations ⊆ L'.observations ∧
      (∀ B ∈ q.frame.tree, A.declarations B.root = declOf B) ∧
      A.voted ≠ (sp.slot q.time : Int) ∧
      (∀ l ∈ A.locks,
        (∃ l₀ ∈ L.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
          LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
        ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
          (∃ x, Compat.Confirms sp q' x ∧
            LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
          (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
            eraseBlock D = eraseBlock B) ∧
          ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads) ∧
      A.mayHead = L.mayHead ∧ L.ptc ⊆ A.ptc := by
  intro sp L L'
  obtain ⟨A, ⟨l1, l2⟩, h1, h2, h3, h4, h5, _, h6, h7, h8, h9, h10, h11, hK, hR, ⟨l3, l4⟩,
    ⟨p1, p2⟩, hD, ⟨xs, hxs⟩, ⟨ys, hys⟩, hvot, hlm, hmay, hpp⟩ :=
    (castInput_atCut r hv hq).1 h hh
  have hbc := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v (j+1))).2.1
  have hΨ : ∀ B t, (B, t) ∈ L'.blocks → ∃ B' ∈ (Reads.atCut r v (j+1)).node.fg.tree,
      eraseBlock B' = eraseBlock B := by
    intro B t hB
    obtain ⟨D, hD, rfl⟩ := hbc B t hB
    exact ⟨D, hD, (eraseBlock_idem D).symm⟩
  have hloc : ∀ {x y : Node}, BExt sp A x y →
      LocalExtends (Reads.atCut r v (j+1)) x y := fun hx =>
    localExtends_iff.mpr ((hx.mono sp hK) ⟨_, _, ∅⟩ hΨ)
  refine ⟨A, ⟨l1, l2, fun _ hx => l3 hx, fun _ hx => l4 hx⟩, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, h11, hR, p1, p2, hD, hvot, fun l hl => ?_, hmay, hpp⟩
  rcases hlm l hl with
    ⟨l₀, hl₀, hs, hf, hx, he⟩ | ⟨zs, hzs, q', hq', hs, hko, ⟨x, hc, hx⟩, hlog, hp⟩
  · exact Or.inl ⟨l₀, hl₀, hs, hf, he, hloc hx⟩
  · have hz : zs = xs := List.append_cancel_right (hzs.symm.trans hxs)
    subst hz
    have hmem : q' ∈ Reads.talliesAt r v j := by
      have hL' : L'.tallies = (ys ++ zs) ++ L.tallies := by rw [hys, hzs, List.append_assoc]
      simp only [Reads.talliesAt]
      change q' ∈ (L'.tallies.take (L'.tallies.length - L.tallies.length)).reverse
      rw [hL', List.length_append, Nat.add_sub_cancel, List.take_left, List.mem_reverse]
      exact List.mem_append_right _ hq'
    refine Or.inr ⟨q', hmem, hs, hko, ⟨x, hc, hloc hx⟩, fun B hB => ?_, hp⟩
    obtain ⟨e, he, hee⟩ := (hlog.mono sp hK) B hB
    obtain ⟨D, hD', hDe⟩ := hΨ e.1 e.2 he
    exact ⟨D, hD', hDe.trans hee⟩

/-- **A cast frame holds its root.** The frame of an emitted HEAD's tally is the erased frame
of the voter's store at the call, which holds its finalized block. -/
theorem cast_frame_F_mem (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) : q.frame.F ∈ q.frame.tree :=
  let ⟨_, _, _, _, _, _, _, hF, _⟩ := (castInput_atCut r hv hq).1 h hh
  hF

/-- **A cast frame's blocks are held at the next cut.** Every block of the frame of an
emitted HEAD's tally is held, possibly erased, by the voter's AC state at the next cut. -/
theorem cast_frame_blocks (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    ∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ (Reads.atCut r v (j+1)).node.ac.blocks ∨
      (eraseBlock B,t) ∈ (Reads.atCut r v (j+1)).node.ac.blocks := by
  intro B hB
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, hBl, -, -, hK, -, -, -, -⟩ :=
    (castInput_atCut r hv hq).1 h hh
  obtain ⟨t, ht⟩ := hBl B hB
  exact ⟨t, hK _ ht⟩

end Run

end Consensus.EpbsGoldilocks

end
