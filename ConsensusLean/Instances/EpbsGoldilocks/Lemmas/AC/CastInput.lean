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
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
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

-- The cast exports share the private `castInput_atCut` destructuring.
set_option linter.style.longFile 2600

public section

namespace Consensus.EpbsGoldilocks

variable (sp : Goldilocks.AC.ACParams)

private theorem optimistic_tallies (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    ∃ qs, (AC.optimistic sp A Φ t).tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.emittedHead = none ∧ q.frame = Φ ∧ q.heads = A.headView Φ (sp.slot t) ⊤ := by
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
      ∀ q ∈ qs, q.emittedHead = none ∧ q.kind = .regular := by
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

/-- **The receipts behind an optimistic read.** For an optimistic tally `q`, each ballot its
read supports has: a block of `q`'s frame at its target root, of slot at most the ballot's (and
below it unless the target is PENDING); a block of `P`'s log at that root, possibly with its
payment evidence erased; and, for a FULL target, an envelope of `P` binding such a block. These
are the `headStamp < ⊤` conditions of the unbounded read, kept as the log grows. -/
def OptReceipts (P : State sp.n) (q : Tally sp.n) : Prop :=
  q.kind = .optimistic → ∀ a ∈ q.heads.support,
    (∃ B ∈ q.frame.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
      (B.slot = a.slot → a.target.status = .pending)) ∧
    (∃ B u, ((B, u) ∈ P.blocks ∨ (eraseBlock B, u) ∈ P.blocks) ∧ B.root = a.target.root) ∧
    (a.target.status = .full → ∃ E u, (E, u) ∈ P.envelopes ∧ ∃ B w,
      ((B, w) ∈ P.blocks ∨ (eraseBlock B, w) ∈ P.blocks) ∧ B.root = a.target.root ∧
        E.Binds B id)

theorem optReceipts_iff (P : State sp.n) (q : Tally sp.n) : OptReceipts sp P q ↔
    (q.kind = .optimistic → ∀ a ∈ q.heads.support,
      (∃ B ∈ q.frame.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
        (B.slot = a.slot → a.target.status = .pending)) ∧
      (∃ B u, ((B, u) ∈ P.blocks ∨ (eraseBlock B, u) ∈ P.blocks) ∧ B.root = a.target.root) ∧
      (a.target.status = .full → ∃ E u, (E, u) ∈ P.envelopes ∧ ∃ B w,
        ((B, w) ∈ P.blocks ∨ (eraseBlock B, w) ∈ P.blocks) ∧ B.root = a.target.root ∧
          E.Binds B id)) := Iff.rfl

private theorem OptReceipts.of_kind {P : State sp.n} {q : Tally sp.n}
    (h : q.kind ≠ .optimistic) : OptReceipts sp P q := fun hk => (h hk).elim

private theorem stamp_lt_iff {α : Type} {entries : List (α × Time)} {ok : α → Prop}
    {cut : Goldilocks.AC.ETime} :
    State.stamp entries ok < cut ↔ ∃ e ∈ entries, ok e.1 ∧ Goldilocks.AC.ETime.of e.2 < cut := by
  classical
  have fold (u : Goldilocks.AC.ETime) :
      entries.foldl (fun u e => if ok e.1 then min u (Goldilocks.AC.ETime.of e.2) else u) u < cut ↔
        u < cut ∨ ∃ e ∈ entries, ok e.1 ∧ Goldilocks.AC.ETime.of e.2 < cut := by
    induction entries generalizing u with
    | nil => simp
    | cons e es ih =>
      simp only [List.foldl_cons, ih, List.mem_cons, exists_eq_or_imp]
      by_cases h : ok e.1
      · simp [h, min_lt_iff, or_assoc]
      · simp [h]
  simpa only [State.stamp, not_top_lt, false_or] using fold ⊤

/-- A ballot supported by an unbounded HEAD read has its receipts in the reading state. -/
private theorem headView_receipts (A : State sp.n) (Φ : Frame sp.n) (s : Nat) (a : HeadVote sp.n)
    (ha : a ∈ (A.headView Φ s ⊤).support) :
    (∃ B ∈ Φ.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
      (B.slot = a.slot → a.target.status = .pending)) ∧
    (∃ B u, (B, u) ∈ A.blocks ∧ B.root = a.target.root) ∧
    (a.target.status = .full → ∃ E u, (E, u) ∈ A.envelopes ∧ ∃ B w,
      (B, w) ∈ A.blocks ∧ B.root = a.target.root ∧ E.Binds B id) := by
  classical
  have h : A.headStamp Φ a < ⊤ := by
    unfold State.headView Pool.read at ha
    exact (Finset.mem_filter.mp ha).2
  unfold State.headStamp State.targetStamp at h
  split at h
  · rename_i hshape
    refine ⟨hshape, ?_, ?_⟩
    · split_ifs at h with hs
      · obtain ⟨⟨B, u⟩, hB, hr, -⟩ := stamp_lt_iff.mp (max_lt_iff.mp h).1
        exact ⟨B, u, hB, hr⟩
      · obtain ⟨⟨B, u⟩, hB, hr, -⟩ := stamp_lt_iff.mp h
        exact ⟨B, u, hB, hr⟩
    · intro hf
      rw [ite_eq_left hf] at h
      obtain ⟨⟨E, u⟩, hE, ⟨B, w, hB, hr, hb⟩, -⟩ := stamp_lt_iff.mp (max_lt_iff.mp h).2
      exact ⟨E, u, hE, B, w, hB, hr, hb⟩
  · exact absurd h (lt_irrefl _)

private theorem OptReceipts.mono {P P' : State sp.n} {q : Tally sp.n}
    (hK : ∀ e ∈ P.blocks, e ∈ P'.blocks ∨ (eraseBlock e.1, e.2) ∈ P'.blocks)
    (hE : P.envelopes ⊆ P'.envelopes) (h : OptReceipts sp P q) : OptReceipts sp P' q := by
  have lift : ∀ {B : Beacon sp.n} {u : Time}, ((B, u) ∈ P.blocks ∨ (eraseBlock B, u) ∈ P.blocks) →
      (B, u) ∈ P'.blocks ∨ (eraseBlock B, u) ∈ P'.blocks := by
    intro B u hB
    rcases hB with hB | hB
    · exact hK _ hB
    · rcases hK _ hB with h' | h'
      · exact Or.inr h'
      · exact Or.inr (by cases B; exact h')
  intro hk a ha
  obtain ⟨h1, ⟨B, u, hB, hr⟩, h3⟩ := h hk a ha
  refine ⟨h1, ⟨B, u, lift hB, hr⟩, fun hf => ?_⟩
  obtain ⟨E, u, hE', B, w, hB, hr, hb⟩ := h3 hf
  exact ⟨E, u, hE hE', B, w, lift hB, hr, hb⟩

/-- An optimistic read of `A`, after which the log keeps `A`'s blocks and envelopes. -/
private theorem OptReceipts.of_view {A P : State sp.n} {q : Tally sp.n} {s : Nat}
    (hq : q.heads = A.headView q.frame s ⊤)
    (hK : ∀ e ∈ A.blocks, e ∈ P.blocks ∨ (eraseBlock e.1, e.2) ∈ P.blocks)
    (hE : A.envelopes ⊆ P.envelopes) : OptReceipts sp P q := by
  refine OptReceipts.mono sp hK hE ?_
  intro _ a ha
  rw [hq] at ha
  obtain ⟨h1, ⟨B, u, hB, hr⟩, h3⟩ := headView_receipts sp A q.frame s a ha
  refine ⟨h1, ⟨B, u, Or.inl hB, hr⟩, fun hf => ?_⟩
  obtain ⟨E, u, hE', B, w, hB, hr, hb⟩ := h3 hf
  exact ⟨E, u, hE', B, w, Or.inl hB, hr, hb⟩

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
  rcases hS l hl with ⟨l₀, hl₀, hf, hs, hx, he⟩ | ⟨q, hq, hqΦ, hqs₁, hko, hw, -, hp⟩
  · exact Or.inl ⟨l₀, hl₀, hs, hf, (BExt.of_extends sp hΦ hx).mono sp hK, he⟩
  · obtain ⟨x, hx, hc⟩ := Compat.writes_iff.mp hw
    exact Or.inr ⟨qs, hqs, q, hq, hqs₁, hko,
      ⟨x, hc, (BExt.of_extends sp hΦ (hqΦ ▸ hx)).mono sp hK⟩,
      InLog.mono sp hK (hqΦ ▸ fun B hB => let ⟨t, ht⟩ := hΦ B hB; ⟨(B, t), ht, rfl⟩), hp⟩

/-- Every HEAD entry of `post` is one of `pre`, has a source in `M`, or names a slot at most
`post`'s voting guard. -/
private def HeadsFrom (M : HeadVote sp.n → Prop) (pre post : State sp.n) : Prop :=
  ∀ x ∈ post.heads, x ∈ pre.heads ∨ M x.1 ∨ (x.1.slot : Int) ≤ post.voted

/-- From a guard at most the slot of `t`: the guard grows and stays at most that slot, and the
new HEAD entries are sourced (`HeadsFrom`). -/
private def Guard (M : HeadVote sp.n → Prop) (pre post : State sp.n) (t : Time) : Prop :=
  pre.voted ≤ sp.slot t → pre.voted ≤ post.voted ∧ post.voted ≤ sp.slot t ∧ HeadsFrom sp M pre post

private theorem Guard.refl (M : HeadVote sp.n → Prop) (A : State sp.n) (t : Time) :
    Guard sp M A A t := fun h => ⟨le_rfl, h, fun _ hx => Or.inl hx⟩

private theorem Guard.of_eq {M : HeadVote sp.n → Prop} {A U : State sp.n} {t : Time}
    (hv : U.voted = A.voted) (hh : U.heads ⊆ A.heads) : Guard sp M A U t := fun h =>
  ⟨hv.ge, hv ▸ h, fun _ hx => Or.inl (hh hx)⟩

private theorem Guard.trans {M : HeadVote sp.n → Prop} {A U W : State sp.n} {t : Time}
    (h₁ : Guard sp M A U t) (h₂ : Guard sp M U W t) : Guard sp M A W t := by
  intro hA
  obtain ⟨a1, a2, a3⟩ := h₁ hA
  obtain ⟨b1, b2, b3⟩ := h₂ a2
  refine ⟨a1.trans b1, b2, fun x hx => ?_⟩
  rcases b3 x hx with hU | hM | hs
  · rcases a3 x hU with hA | hM | hs
    · exact Or.inl hA
    · exact Or.inr (Or.inl hM)
    · exact Or.inr (Or.inr (hs.trans b1))
  · exact Or.inr (Or.inl hM)
  · exact Or.inr (Or.inr hs)

/-- The pre-cast state of a HEAD emitted between `pre` and `post`: everything below holds of the
state `A` that the emitting `tryHead` reads, which keeps `pre`'s pools and blocks, and whose
payload evidence is kept from `pre` and into `post`. -/
private def CastInput (M : HeadVote sp.n → Prop) (pre post : State sp.n) (q : Tally sp.n) :
    Prop :=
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
    (∃ qs, A.tallies = qs ++ pre.tallies ∧ ∀ q' ∈ qs, q'.emittedHead = none ∧
      (q'.kind = .optimistic → ∀ c ∈ q'.heads.support, ∃ u, (c, u) ∈ A.heads)) ∧
    (∃ qs, post.tallies = qs ++ q :: A.tallies ∧ ∀ q' ∈ qs, q'.emittedHead = none) ∧
    A.voted ≠ (sp.slot q.time : Int) ∧ LockMoved sp pre A ∧ A.mayHead = pre.mayHead ∧
    Guard sp M pre A q.time ∧ pre.ptc ⊆ A.ptc

private theorem castInput_none {M : HeadVote sp.n → Prop} {A U : State sp.n} {q : Tally sp.n}
    (h : q.emittedHead = none) : CastInput sp M A U q := by
  intro b hb
  rw [h] at hb
  cases hb

/-- A tally appended before `post` that emitted fixed `post`'s guard at the slot of `t`, and an
optimistic one has its support pooled in `post`. -/
private def Settled (post : State sp.n) (t : Time) (q : Tally sp.n) : Prop :=
  (q.emittedHead ≠ none → post.voted = sp.slot t) ∧
    (q.kind = .optimistic → ∀ c ∈ q.heads.support, ∃ u, (c, u) ∈ post.heads)

private theorem Settled.none {P : State sp.n} {t : Time} {q : Tally sp.n}
    (hn : q.emittedHead = none) (hk : q.kind ≠ .optimistic) : Settled sp P t q :=
  ⟨fun h => (h hn).elim, fun h => (hk h).elim⟩

private theorem Settled.mono {M : HeadVote sp.n → Prop} {U W : State sp.n} {t : Time}
    {q : Tally sp.n} (h : Settled sp U t q) (hg : Guard sp M U W t) (hH : U.heads ⊆ W.heads) :
    Settled sp W t q := by
  refine ⟨fun he => ?_, fun hk c hc => ?_⟩
  · have hU := h.1 he
    obtain ⟨g1, g2, -⟩ := hg (le_of_eq hU)
    exact le_antisymm g2 (hU ▸ g1)
  · obtain ⟨u, hu⟩ := h.2 hk c hc
    exact ⟨u, hH hu⟩

private def CastAppend (M : HeadVote sp.n → Prop) (pre post : State sp.n) (t : Time) : Prop :=
  BlocksKept sp pre post ∧ pre.heads ⊆ post.heads ∧ pre.ptc ⊆ post.ptc ∧
    pre.proposalReceipts ⊆ post.proposalReceipts ∧ PayloadKept pre post ∧
    post.mayHead = pre.mayHead ∧ LockMoved sp pre post ∧ Guard sp M pre post t ∧
    ∃ qs, post.tallies = qs ++ pre.tallies ∧
      ∀ q ∈ qs, CastInput sp M pre post q ∧ (q.emittedHead ≠ none → q.time = t) ∧
        OptReceipts sp post q ∧ Settled sp post t q

private theorem CastAppend.of_eq {M : HeadVote sp.n → Prop} {A U : State sp.n} {t : Time}
    (h : U.tallies = A.tallies)
    (hh : U.heads = A.heads := by rfl) (hp : U.ptc = A.ptc := by rfl)
    (hb : BlocksKept sp A U := by
      first
      | exact BlocksKept.of_sub _ (List.Subset.refl _)
      | exact BlocksKept.erase _ (List.Subset.refl _))
    (hr : A.proposalReceipts ⊆ U.proposalReceipts := by exact List.Subset.refl _)
    (hPayload : PayloadKept A U := by exact PayloadKept.refl _)
    (hl : LockMoved sp A U := by exact LockMoved.of_locks _ rfl)
    (hm : U.mayHead = A.mayHead := by rfl) (hv : U.voted = A.voted := by rfl) :
    CastAppend sp M A U t :=
  ⟨hb, hh ▸ List.Subset.refl _, hp ▸ List.Subset.refl _, hr, hPayload, hm, hl,
    Guard.of_eq sp hv (hh ▸ List.Subset.refl _), [], h, by simp⟩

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

private theorem receive_heads (A : State sp.n) (t : Time) (m : Message sp.n) :
    ∀ x ∈ (AC.receive sp A t m).heads, x ∈ A.heads ∨ ∃ a, m = .head a ∧ x.1 = a := by
  classical
  intro x hx
  cases m with
  | head a =>
    simp only [AC.receive] at hx
    unfold Pool.receive at hx
    dsimp only at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr ⟨a, rfl, rfl⟩
      · exact Or.inl hx
    · exact Or.inl hx
  | ptc _ => exact Or.inl hx
  | bid _ | envelope _ | observation _ =>
    simp only [AC.receive] at hx
    split at hx <;> exact Or.inl hx

private theorem receive_voted (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).voted = A.voted := by
  cases m <;> simp only [AC.receive] <;> (try split) <;> rfl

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
  dsimp -zeta only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.blocks = A.blocks := by
    rw [← show (AC.walk sp A Φ t false).1.blocks = A.blocks from rfl, hw]
  extract_lets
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

private theorem CastAppend.trans {M : HeadVote sp.n → Prop} {A U W : State sp.n} {t : Time}
    (h₁ : CastAppend sp M A U t) (h₂ : CastAppend sp M U W t) : CastAppend sp M A W t := by
  obtain ⟨hAK,hAH,hAP,hAR,hAS,hAM,hAL,hAG,xs,hx,hxs⟩ := h₁
  obtain ⟨hUK,hUH,hUP,hUR,hUS,hUM,hUL,hUG,ys,hy,hys⟩ := h₂
  refine ⟨hAK.trans sp hUK, List.Subset.trans hAH hUH, List.Subset.trans hAP hUP,
    List.Subset.trans hAR hUR, hAS.trans hUS, hUM.trans hAM,
    hAL.trans sp hUL hUK hUH ⟨xs,hx⟩ ⟨ys,hy⟩, hAG.trans sp hUG,
    ys ++ xs, by rw [hy,hx,List.append_assoc], ?_⟩
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · refine ⟨?_,(hys q hq).2.1,(hys q hq).2.2.1,(hys q hq).2.2.2⟩
    intro h hh
    have ht : q.time = t := (hys q hq).2.1 (by simp [hh])
    obtain ⟨S,⟨hlH,hlK⟩,hk,hs,ht',hj,hr,hF,hw,hH,hP,hB,hT,he,hK,hR,hS,hE,hD,⟨zs,hz,hzn⟩,hpost,hv,
      hlm,hmh,hg,hpp⟩ := (hys q hq).1 h hh
    have hpre : ∀ q' ∈ zs ++ xs, q'.emittedHead = none ∧
        (q'.kind = .optimistic → ∀ c ∈ q'.heads.support, ∃ u, (c, u) ∈ S.heads) := by
      intro q' hq'
      rcases List.mem_append.mp hq' with hq' | hq'
      · exact hzn q' hq'
      refine ⟨?_, fun hk' c hc => ?_⟩
      · by_contra hne
        have hU := ((hxs q' hq').2.2.2).1 hne
        rw [← ht] at hU
        obtain ⟨g1, g2, -⟩ := hg (le_of_eq hU)
        exact hv (le_antisymm g2 (hU ▸ g1))
      · obtain ⟨u, hu⟩ := ((hxs q' hq').2.2.2).2 hk' c hc
        exact ⟨u, hlH hu⟩
    exact ⟨S,⟨List.Subset.trans hAH hlH,hAK.trans sp hlK⟩,hk,hs,ht',hj,hr,hF,hw,hH,hP,hB,hT,he,
      hK,hR,hAS.trans hS,hE,hD,⟨zs ++ xs, by rw [hz,hx,List.append_assoc], hpre⟩,hpost,hv,
      hAL.trans sp hlm hlK hlH ⟨xs,hx⟩ ⟨zs,hz⟩,hmh.trans hAM,(ht ▸ hAG).trans sp hg,
      List.Subset.trans hAP hpp⟩
  · refine ⟨?_,(hxs q hq).2.1,OptReceipts.mono sp hUK hUS.1 (hxs q hq).2.2.1,
      (hxs q hq).2.2.2.mono sp hUG hUH⟩
    intro h hh
    have hUv : U.voted = sp.slot t := ((hxs q hq).2.2.2).1 (by simp [hh])
    obtain ⟨S,hl,hk,hs,ht,hj,hr,hF,hw,hH,hP,hB,hT,he,hK,hR,hS,hE,hD,hpre,⟨zs,hz,hzn⟩,hv,hlm,hmh,
      hg,hpp⟩ := (hxs q hq).1 h hh
    have hpost : ∀ q' ∈ ys ++ zs, q'.emittedHead = none := by
      intro q' hq'
      rcases List.mem_append.mp hq' with hq' | hq'
      · by_contra hne
        obtain ⟨h', hh'⟩ := Option.ne_none_iff_exists'.mp hne
        have ht₂ : q'.time = t := (hys q' hq').2.1 hne
        obtain ⟨S₂,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,hv₂,-,-,hg₂,-⟩ := (hys q' hq').1 h' hh'
        rw [← ht₂] at hUv
        obtain ⟨g1, g2, -⟩ := hg₂ (le_of_eq hUv)
        exact hv₂ (le_antisymm g2 (hUv ▸ g1))
      · exact hzn q' hq'
    exact ⟨S,hl,hk,hs,ht,hj,hr,hF,hw,List.Subset.trans hH hUH,List.Subset.trans hP hUP,hB,hT,he,
      hK.trans sp hUK,List.Subset.trans hR hUR,hS,hE.trans hUS,hD,hpre,
      ⟨ys ++ zs, by rw [hy,hz,List.append_assoc], hpost⟩,hv,hlm,hmh,hg,hpp⟩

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

private theorem optimistic_voted' (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).voted = A.voted := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

/-- A HEAD attempt pools only its own ballot, of the slot its guard then reaches. -/
private theorem tryHead_heads (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    ∀ x ∈ (AC.tryHead sp A Φ t k).1.heads, x ∈ A.heads ∨
      (x.1.slot : Int) ≤ (AC.tryHead sp A Φ t k).1.voted := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · exact fun x hx => Or.inl hx
  split
  · exact fun x hx => Or.inl hx
  split
  · exact fun x hx => Or.inl hx
  · rw [optimistic_voted', receive_voted]
    simp only [(optimistic_pools sp _ Φ t).1]
    intro x hx
    rcases receive_heads sp _ _ _ x hx with hx | ⟨a, ha, hxa⟩
    · exact Or.inl hx
    · cases ha
      rw [hxa]
      exact Or.inr le_rfl

private theorem tryHead_guard (M : HeadVote sp.n → Prop) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) : Guard sp M A (AC.tryHead sp A Φ t k).1 t := by
  intro h
  have hv : (AC.tryHead sp A Φ t k).1.voted = A.voted ∨
      (AC.tryHead sp A Φ t k).1.voted = sp.slot t := by
    classical
    unfold AC.tryHead
    dsimp only
    split
    · exact Or.inl rfl
    split
    · exact Or.inl rfl
    split
    · exact Or.inr rfl
    · rw [optimistic_voted', receive_voted]
      exact Or.inr rfl
  have h1 : A.voted ≤ (AC.tryHead sp A Φ t k).1.voted := by rcases hv with hv | hv <;> omega
  have h2 : (AC.tryHead sp A Φ t k).1.voted ≤ sp.slot t := by rcases hv with hv | hv <;> omega
  exact ⟨h1, h2, fun x hx =>
    (tryHead_heads sp A Φ t k x hx).elim Or.inl (fun h => Or.inr (Or.inr h))⟩

/-- An optimistic read on a state whose newest tally is not optimistic. -/
private theorem optimistic_cons_receipts (X : State sp.n) (Φ : Frame sp.n) (t : Time)
    (q₀ : Tally sp.n) (R : List (Tally sp.n)) (hX : X.tallies = q₀ :: R)
    (hk : q₀.kind ≠ .optimistic) :
    ∃ qs, (AC.optimistic sp X Φ t).tallies = qs ++ R ∧
      ∀ q ∈ qs, OptReceipts sp (AC.optimistic sp X Φ t) q := by
  obtain ⟨qs, hqs, hopt⟩ := optimistic_tallies sp X Φ t
  refine ⟨qs ++ [q₀], by rw [hqs, hX, List.append_assoc]; rfl, fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨-, hf, hv⟩ := hopt q hq
    exact OptReceipts.of_view sp (s := sp.slot t) (hf ▸ hv)
      (fun e he => Or.inl (optimistic_blocks sp X Φ t ▸ he)) (optimistic_payload sp X Φ t).1
  · obtain rfl := List.mem_singleton.mp hq
    exact OptReceipts.of_kind sp hk

/-- The optimistic reads a HEAD attempt appends have their receipts. -/
private theorem tryHead_optReceipts (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    ∃ qs, (AC.tryHead sp A Φ t k).1.tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, OptReceipts sp (AC.tryHead sp A Φ t k).1 q := by
  classical
  unfold AC.tryHead
  dsimp -zeta only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  extract_lets
  split
  · exact ⟨[], rfl, by simp⟩
  have hT := congrArg (fun w : State sp.n × Node × _ => w.1.tallies) hw
  have hshape : ∃ q, U.tallies = q :: A.tallies ∧ q.kind = .voter := by
    rw [← hT]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨q₀, hU, hk⟩ := hshape
  have hk' : q₀.kind ≠ .optimistic := by rw [hk]; decide
  split
  · exact ⟨[], rfl, by simp⟩
  split
  · exact ⟨[q₀], hU, fun q hq => by
      obtain rfl := List.mem_singleton.mp hq
      exact OptReceipts.of_kind sp hk'⟩
  · refine optimistic_cons_receipts sp _ Φ t ?q A.tallies ?hX ?hk
    case hX =>
      rw [receive_tallies]
      change List.modifyHead _ U.tallies = _
      rw [hU]
      rfl
    case hk => exact hk'

private theorem headView_pooled (A : State sp.n) (Φ : Frame sp.n) (s : Nat)
    (cut : Goldilocks.AC.ETime) {a : HeadVote sp.n} (ha : a ∈ (A.headView Φ s cut).support) :
    ∃ u, (a, u) ∈ A.heads := by
  classical
  unfold State.headView Pool.read at ha
  have h := (Finset.mem_filter.mp ha).1
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨b, u⟩, ⟨hm, -⟩, rfl⟩ := h
  exact ⟨u, hm⟩

/-- An optimistic read on a state at the slot's guard whose newest tally is not optimistic: only
that tally may emit, and the reads' supports are pooled. -/
private theorem optimistic_cons_order (X : State sp.n) (Φ : Frame sp.n) (t : Time)
    (q₀ : Tally sp.n) (R : List (Tally sp.n)) (hX : X.tallies = q₀ :: R)
    (hk : q₀.kind ≠ .optimistic) (hv : X.voted = sp.slot t) :
    ∃ qs, (AC.optimistic sp X Φ t).tallies = qs ++ R ∧
      (∀ q ∈ qs, q.emittedHead ≠ none →
        ∃ rest, qs = rest ++ [q] ∧ ∀ q' ∈ rest, q'.emittedHead = none) ∧
      ∀ q ∈ qs, Settled sp (AC.optimistic sp X Φ t) t q := by
  obtain ⟨qs, hqs, hopt⟩ := optimistic_tallies sp X Φ t
  refine ⟨qs ++ [q₀], by rw [hqs, hX, List.append_assoc]; rfl, fun q hq hne => ?_, fun q hq => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact (hne (hopt q hq).1).elim
    · obtain rfl := List.mem_singleton.mp hq
      exact ⟨qs, rfl, fun q' h' => (hopt q' h').1⟩
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨hn, -, hh⟩ := hopt q hq
      refine ⟨fun hne => (hne hn).elim, fun _ c hc => ?_⟩
      rw [hh] at hc
      obtain ⟨u, hu⟩ := headView_pooled sp X Φ _ _ hc
      exact ⟨u, by rw [(optimistic_pools sp X Φ t).1]; exact hu⟩
    · obtain rfl := List.mem_singleton.mp hq
      exact ⟨fun _ => by rw [optimistic_voted']; exact hv, fun hk' => (hk hk').elim⟩

/-- The tallies a HEAD attempt appends: only the last may emit, and then the guard is at the
slot; the optimistic reads' supports are pooled. -/
private theorem tryHead_order (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    ∃ qs, (AC.tryHead sp A Φ t k).1.tallies = qs ++ A.tallies ∧
      (∀ q ∈ qs, q.emittedHead ≠ none →
        ∃ rest, qs = rest ++ [q] ∧ ∀ q' ∈ rest, q'.emittedHead = none) ∧
      ∀ q ∈ qs, Settled sp (AC.tryHead sp A Φ t k).1 t q := by
  classical
  unfold AC.tryHead
  dsimp -zeta only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  extract_lets
  split
  · exact ⟨[], rfl, by simp, by simp⟩
  have hT := congrArg (fun w : State sp.n × Node × _ => w.1.tallies) hw
  have hshape : ∃ q, U.tallies = q :: A.tallies ∧ q.kind = .voter ∧ q.emittedHead = none := by
    rw [← hT]
    exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨q₀, hU, hk, hn⟩ := hshape
  have hk' : q₀.kind ≠ .optimistic := by rw [hk]; decide
  split
  · exact ⟨[], rfl, by simp, by simp⟩
  split
  · refine ⟨[q₀], hU, fun q hq hne => ?_, fun q hq => ?_⟩
    · obtain rfl := List.mem_singleton.mp hq
      exact (hne hn).elim
    · obtain rfl := List.mem_singleton.mp hq
      exact Settled.none sp hn hk'
  · refine optimistic_cons_order sp _ Φ t ?q A.tallies ?hX ?hk ?hv
    case hX =>
      rw [receive_tallies]
      change List.modifyHead _ U.tallies = _
      rw [hU]
      rfl
    case hk => exact hk'
    case hv => rw [receive_voted]

private theorem CastAppend.tryHead {M : HeadVote sp.n → Prop} (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n)
    (hanch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (hr : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree)
    (hB : ∀ B ∈ Φ.tree, ∃ u, (B, u) ∈ A.blocks)
    (hT : ∀ B u, (B, u) ∈ A.blocks → ∀ D ∈ Φ.tree, D.root = B.root → D = B)
    (hD : ∀ B ∈ Φ.tree, A.declarations B.root = declOf B) :
    CastAppend sp M A (AC.tryHead sp A Φ t k).1 t := by
  obtain ⟨qs, hqs, hcast⟩ := tryHead_cast sp A Φ t k
  obtain ⟨hH,hP⟩ := tryHead_pools sp A Φ t k
  have hK : BlocksKept sp A (AC.tryHead sp A Φ t k).1 :=
    BlocksKept.of_sub sp (tryHead_blocks sp A Φ t k ▸ List.Subset.refl _)
  have hR : A.proposalReceipts ⊆ (AC.tryHead sp A Φ t k).1.proposalReceipts :=
    tryHead_receipts sp A Φ t k ▸ List.Subset.refl _
  refine ⟨hK,hH,hP,hR,tryHead_payload sp A Φ t k,Compat.tryHead_mayHead A Φ t k,
    LockMoved.of_writeStep sp (Compat.writeStep_tryHead hanch A k) hB hK,
    tryHead_guard sp M A Φ t k,qs,hqs,?_⟩
  obtain ⟨zs, hzs, hopt⟩ := tryHead_optReceipts sp A Φ t k
  have hz : zs = qs := List.append_cancel_right (hzs.symm.trans hqs)
  obtain ⟨ws, hws, hord, hset⟩ := tryHead_order sp A Φ t k
  have hwq : ws = qs := List.append_cancel_right (hws.symm.trans hqs)
  subst hz hwq
  intro q hq
  refine ⟨?_,?_,hopt q hq,hset q hq⟩
  · intro h hh
    have hE := tryHead_payload sp A Φ t k
    obtain ⟨rest, hrest, hrn⟩ := hord q hq (by simp [hh])
    obtain ⟨hk,rfl,rfl,hs,ht,hj,hw,e,he,hm⟩ := hcast q hq h hh
    exact ⟨A,⟨List.Subset.refl _,BlocksKept.of_sub sp (List.Subset.refl _)⟩,
      hk,hs,ht,hj,hr,hF,hw,hH,hP,hB,hT,⟨k,e,he,hm⟩,hK,hR,PayloadKept.refl A,hE,hD,
      ⟨[],rfl,by simp⟩,
      ⟨rest,by rw [hws, hrest, List.append_assoc]; rfl,hrn⟩,tryHead_voted sp he,
      LockMoved.of_locks sp rfl,rfl,Guard.refl sp M A _,
      List.Subset.refl _⟩
  · intro hem
    cases hh : q.emittedHead with
    | none => exact (hem hh).elim
    | some h => exact (hcast q hq h hh).2.2.1

private theorem CastAppend.optimistic {M : HeadVote sp.n → Prop} (A : State sp.n)
    (Φ : Frame sp.n) (t u : Time) (hB : ∀ B ∈ Φ.tree, ∃ u, (B, u) ∈ A.blocks) :
    CastAppend sp M A (AC.optimistic sp A Φ t) u := by
  obtain ⟨qs,hqs,hnone⟩ := optimistic_tallies sp A Φ t
  obtain ⟨hh,hp⟩ := optimistic_pools sp A Φ t
  have hK : BlocksKept sp A (AC.optimistic sp A Φ t) :=
    BlocksKept.of_sub sp (optimistic_blocks sp A Φ t ▸ List.Subset.refl _)
  exact ⟨hK, hh ▸ List.Subset.refl _,hp ▸ List.Subset.refl _,
    optimistic_receipts sp A Φ t ▸ List.Subset.refl _,optimistic_payload sp A Φ t,
    Compat.optimistic_mayHead A Φ t,
    LockMoved.of_writeStep sp (Compat.writeStep_optimistic (t := t) A) hB hK,
    Guard.of_eq sp (optimistic_voted' sp A Φ t) (hh ▸ List.Subset.refl _),qs,hqs,
    fun q hq => ⟨castInput_none sp (hnone q hq).1, fun h => (h (hnone q hq).1).elim,
      OptReceipts.of_view sp (s := sp.slot t) ((hnone q hq).2.1 ▸ (hnone q hq).2.2)
        (fun e he => Or.inl (optimistic_blocks sp A Φ t ▸ he)) (optimistic_payload sp A Φ t).1,
      fun h => (h (hnone q hq).1).elim, fun _ c hc => by
        rw [(hnone q hq).2.2] at hc
        obtain ⟨u, hu⟩ := headView_pooled sp A Φ _ _ hc
        exact ⟨u, hh ▸ hu⟩⟩⟩

private theorem CastAppend.regular {M : HeadVote sp.n → Prop} (A : State sp.n)
    (Φ : Frame sp.n) (t u : Time) (s : Nat) (hs : s = sp.slot t - 1)
    (hB : ∀ B ∈ Φ.tree, ∃ u, (B, u) ∈ A.blocks) :
    CastAppend sp M A (AC.regular sp A Φ t s) u := by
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
  have hv : (AC.regular sp A Φ t s).voted = A.voted := by
    unfold AC.regular AC.record
    dsimp only
    split <;> (try split_ifs) <;> rfl
  exact ⟨hK, hh ▸ List.Subset.refl _,hp ▸ List.Subset.refl _,
    regular_receipts sp A Φ t s ▸ List.Subset.refl _,hPayload,hmh,
    LockMoved.of_writeStep sp hW hB hK,Guard.of_eq sp hv (hh ▸ List.Subset.refl _),qs,hqs,
    fun q hq => ⟨castInput_none sp (hnone q hq).1, fun h => (h (hnone q hq).1).elim,
      OptReceipts.of_kind sp (by rw [(hnone q hq).2]; decide),
      Settled.none sp (hnone q hq).1 (by rw [(hnone q hq).2]; decide)⟩⟩

private theorem CastAppend.tick {M : HeadVote sp.n → Prop} (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n)
    (hanch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (hr : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree)
    (hB : ∀ B ∈ Φ.tree, ∃ u, (B, u) ∈ A.blocks)
    (hT : ∀ B u, (B, u) ∈ A.blocks → ∀ D ∈ Φ.tree, D.root = B.root → D = B)
    (hD : ∀ B ∈ Φ.tree, A.declarations B.root = declOf B) :
    CastAppend sp M A (AC.tick sp A Φ t k).1 t := by
  classical
  unfold AC.tick
  dsimp only
  split
  · exact .of_eq _ rfl
  split
  · exact .tryHead _ _ _ _ _ hanch hr hF hB hT hD
  split
  · generalize hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U
    have h₀ : CastAppend sp M A U t := by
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
        LockMoved.of_locks sp (AC.receive_locks _).1,
        Guard.of_eq sp rfl (List.Subset.refl _),[_],rfl,?_⟩
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨castInput_none sp rfl, fun hn => (hn rfl).elim, OptReceipts.of_kind sp (by simp),
        Settled.none sp rfl (by simp)⟩
    · exact .of_eq _ rfl
  · exact .of_eq _ rfl

section Family

open Family
variable {ep : EpbsParams} {p : Model.Public} {M : HeadVote p.n → Prop}

/-- The block correspondence reads only the store and the AC block log. -/
private theorem bc_congr {L U : Local ep p} (h : BlockCorrespondence L)
    (hf : U.node.fg = L.node.fg := by rfl) (hb : U.node.ac.blocks = L.node.ac.blocks := by rfl) :
    BlockCorrespondence U := by
  rw [blockCorrespondence_iff] at h ⊢
  rw [hf, hb]
  exact h

/-- The block and declaration correspondences, the node chain, and block-item deferrals. -/
private def Corr (L : Local ep p) : Prop :=
  BlockCorrespondence L ∧ DeclCorrespondence L ∧ AC.NodeChain (sp := params L) L.node ∧
    DeferredItems L

private theorem corr_congr {L U : Local ep p} (h : Corr L)
    (hf : U.node.fg = L.node.fg := by rfl) (hb : U.node.ac.blocks = L.node.ac.blocks := by rfl)
    (hd : U.node.ac.declarations = L.node.ac.declarations := by rfl)
    (hl : U.node.ac.locks = L.node.ac.locks := by rfl)
    (hp : ∀ x ∈ U.pending, x ∈ L.pending := by exact fun _ h => h) : Corr U :=
  ⟨bc_congr h.1 hf hb, h.2.1.keep (by rw [hf]) hd, AC.nodeChain_keep h.2.2.1 hf hl,
    (deferredItems_iff _).mpr fun x hx => (deferredItems_iff _).mp h.2.2.2 x (hp x hx)⟩

private theorem Corr.ingest {L : Local ep p} (h : Corr L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : Corr (Family.ingest L o ds) :=
  ⟨h.1.ingest o ds, h.2.1.ingest o ds, nodeChain_ingest h.2.2.1 o ds, h.2.2.2.ingest o ds⟩

private theorem Corr.release {L : Local ep p} (h : Corr L) : Corr (Family.release L) :=
  ⟨h.1.release, h.2.1.release, nodeChain_release h.2.2.1, h.2.2.2.release⟩

private theorem Corr.retry {L : Local ep p} (h : Corr L) (k : Nat) : Corr (Family.retry k L) :=
  ⟨h.1.retry k, h.2.1.retry k, nodeChain_retry h.2.2.1 k, h.2.2.2.retry k⟩

private theorem Corr.process {L : Local ep p} (h : Corr L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : Corr (Family.process L o ds) :=
  ⟨h.1.process o ds, h.2.1.process o ds, nodeChain_process h.2.2.1 o ds, h.2.2.2.process o ds⟩

private theorem Corr.onMessage {L : Local ep p} {origin : Option (Wire.Object p.n)} (h : Corr L)
    (m : Message p.n) :
    Corr (Family.publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) :=
  ⟨h.1.onMessage m, h.2.1.onMessage m, AC.nodeChain_acCall h.2.2.1 L.key L.time (.message m),
    h.2.2.2.publish _ _⟩

private theorem Corr.act {L : Local ep p} (h : Corr L) (d : Duty) : Corr (Family.act L d).1 :=
  ⟨h.1.act d, h.2.1.act d, nodeChain_act h.2.2.1 d, h.2.2.2.act d⟩

private theorem Corr.recordOwn {L : Local ep p} (h : Corr L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : Corr (Family.recordOwn L o ds) :=
  ⟨h.1.recordOwn o ds, h.2.1.recordOwn o ds, nodeChain_recordOwn h.2.2.1 o ds,
    h.2.2.2.recordOwn o ds⟩

/-- The erased frame of a node with the node chain is anchored at its root. -/
private theorem anch_of_chain {sp : Goldilocks.AC.ACParams}
    {nd : Goldilocks.NodeState (epbsAC sp)} (h : AC.NodeChain nd) (y : Node)
    (hy : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame nd)).tree, B.root = y.root) :
    Extends (eraseFrame (Goldilocks.Node.frame nd))
      ⟨(eraseFrame (Goldilocks.Node.frame nd)).F.root, .pending⟩ y :=
  AC.erase_anchored (AC.nodeChain_iff.mp h).2.1 y hy

private theorem CastAppend.onMessage (L : Local ep p)
    (m : Message p.n) (hb : Corr L)
    (hm : ∀ a, m = .head a → M a ∨ (a.slot : Int) ≤ L.node.ac.voted) :
    CastAppend (params L) M L.node.ac
      (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac L.time := by
  let sp := params L
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let A := AC.receive sp (eraseState L.node.ac) L.time m
  change CastAppend sp M L.node.ac
    (AC.tryHead sp (AC.optimistic sp A Φ L.time) Φ L.time L.key).1 L.time
  have h := receive_pools sp (eraseState L.node.ac) L.time m
  have hv : A.voted = L.node.ac.voted := receive_voted sp _ _ _
  have hG : Guard sp M L.node.ac A L.time := fun hle => ⟨hv.ge, hv ▸ hle, fun x hx => by
    rcases receive_heads sp _ _ _ x hx with hx | ⟨a, rfl, hxa⟩
    · exact Or.inl hx
    · rw [hxa]
      rcases hm a rfl with hM | hs
      · exact Or.inr (Or.inl hM)
      · exact Or.inr (Or.inr (hv ▸ hs))⟩
  have hr : CastAppend sp M L.node.ac A L.time :=
    ⟨BlocksKept.erase sp (receive_blocks sp _ L.time m ▸ List.Subset.refl _),
      h.1,h.2,receive_receipts sp (eraseState L.node.ac) L.time m ▸ List.Subset.refl _,
      receive_payload sp (eraseState L.node.ac) L.time m,
      Compat.receive_mayHead (eraseState L.node.ac) L.time m,
      LockMoved.of_locks sp (show (AC.receive sp (eraseState L.node.ac) L.time m).locks =
        (eraseState L.node.ac).locks from
          (AC.receive_locks (sp := sp) (A := eraseState L.node.ac) (t := L.time) m).1),hG,[],
      receive_tallies sp _ _ _,by simp⟩
  have hBA : ∀ B ∈ Φ.tree, ∃ t, (B,t) ∈ A.blocks := fun B hB => by
    change ∃ t, (B,t) ∈ (AC.receive sp (eraseState L.node.ac) L.time m).blocks
    rw (config := {transparency := .default}) [receive_blocks, hb.1.erase]
    exact hb.1.frame hB
  exact (hr.trans sp
    (.optimistic sp A Φ L.time L.time hBA)).trans sp
      (.tryHead sp _ Φ L.time L.key (anch_of_chain hb.2.2.1) (erased_frame_root_unique L)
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
    CastAppend (params L) M L.node.ac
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
    change CastAppend sp M L.node.ac
      (AC.tryHead sp (AC.optimistic sp U Φ L.time) Φ L.time L.key).1 L.time
    have hU : CastAppend sp M L.node.ac U L.time := by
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
    have hpostN := AC.nodeChain_fgBlock hb.2.2.1 hfg hbind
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
    (ds : List (Wire.Item p.n × Nat)) (hb : Corr L)
    (hsrc : ∀ a, o.msg = .data (.ac (.head a)) → Wire.authentic o (.head a) →
      M a ∨ (a.slot : Int) ≤ L.node.ac.voted) :
    CastAppend (params L) M L.node.ac (Family.ingest L o ds).node.ac L.time := by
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
        exact CastAppend.onMessage L m hb (fun a ham => hsrc a (by rw [hm, ham]) (ham ▸ ha))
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
          · have go (U : Local ep p) (hU : CastAppend sp M L.node.ac U.node.ac L.time)
                (b : Prop) (db : Decidable b) (rl : List (Wire.Object p.n))
                (certs : List (Nat × PaymentEvidence p.n))
                (reservations : List (Bid p.n × Nat)) : CastAppend sp M L.node.ac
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
              AC.nodeChain_keep hb.2.2.1 rfl rfl,
              (deferredItems_iff _).mpr ((deferredItems_iff L).mp hb.2.2.2)⟩ ?_ ?_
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
    CastAppend (params L) M L.node.ac (Family.release L).node.ac L.time := by
  simp only [Family.release]
  split <;> exact .of_eq _ rfl

private theorem CastAppend.retry (L : Local ep p) (k : Nat) (hb : Corr L) :
    CastAppend (params L) M L.node.ac (retry k L).node.ac L.time ∧ (retry k L).time = L.time := by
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
      have hUb : Corr U := corr_congr hb (hp := fun x hx => List.erase_subset hx)
      have hZb : Corr (Family.release W) := (hUb.ingest _ _).release
      have hR := (ih (Family.release W) hZb).1
      rw [hZ] at hR
      have hsrc : ∀ a, e.1.msg = .data (.ac (.head a)) → Wire.authentic e.1 (.head a) →
          M a ∨ (a.slot : Int) ≤ U.node.ac.voted := by
        intro a h _
        obtain ⟨i, hi⟩ := (deferredItems_iff _).mp hb.2.2.2 e (List.mem_of_find?_eq_some he)
        rw [hi] at h
        cases h
      exact ⟨((CastAppend.ingest U e.1 e.2 hUb hsrc).trans _
          (hW ▸ CastAppend.release W)).trans _ hR, (ih (Family.release W) hZb).2.trans hZ⟩

private theorem CastAppend.foldl {α : Type} (L : Local ep p) (xs : List α)
    (f : Local ep p → α → Local ep p)
    (hb : Corr L)
    (h : ∀ L, ∀ x ∈ xs, Corr L → CastAppend (params L) M L.node.ac (f L x).node.ac L.time ∧
      (f L x).time = L.time ∧ Corr (f L x)) :
    CastAppend (params L) M L.node.ac (xs.foldl f L).node.ac L.time ∧
      (xs.foldl f L).time = L.time := by
  induction xs generalizing L with
  | nil => exact ⟨.of_eq _ rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hc, ht, hb'⟩ := h L x List.mem_cons_self hb
    have ih' := ih (f L x) hb' (fun L y hy => h L y (List.mem_cons_of_mem _ hy))
    exact ⟨hc.trans _ (ht ▸ ih'.1), ih'.2.trans ht⟩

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
    (ds : List (Wire.Item p.n × Nat)) (hb : Corr L)
    (hparts : ∀ x ∈ o.parts, ∀ a, x.msg = .data (.ac (.head a)) → Wire.authentic x (.head a) →
      M a) :
    CastAppend (params L) M L.node.ac (process L o ds).node.ac L.time ∧
      (process L o ds).time = L.time := by
  let R := Family.noteProposals L o.parts ds
  have hr : Corr R := corr_congr hb
  have hbase : CastAppend (params L) M L.node.ac R.node.ac L.time :=
    .of_eq _ rfl (hr := noteProposals_receipts L o.parts ds)
  have h := foldl R o.parts.reverse (fun U x =>
    let W := Family.release (Family.ingest U x ds)
    Family.retry W.pending.length W) hr fun U x hx hu => by
    let W := Family.ingest U x ds
    let Z := Family.release W
    have hW : W.time = U.time := ingest_time U _ _
    have hZ : Z.time = U.time := (release_time W).trans hW
    have hZb : Corr Z := (hu.ingest x ds).release
    have hR := retry (M := M) Z Z.pending.length hZb
    have hsrc : ∀ a, x.msg = .data (.ac (.head a)) → Wire.authentic x (.head a) →
        M a ∨ (a.slot : Int) ≤ U.node.ac.voted :=
      fun a h1 h2 => Or.inl (hparts x (List.mem_reverse.mp hx) a h1 h2)
    exact ⟨((ingest U x ds hu hsrc).trans _ (hW ▸ release W)).trans _ (hZ ▸ hR.1),
      hR.2.trans hZ, hZb.retry _⟩
  exact ⟨hbase.trans _ h.1, h.2⟩

set_option backward.isDefEq.respectTransparency false in
private theorem CastAppend.recordOwn (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (hb : Corr L)
    (hown : ∀ a, o.msg = .data (.ac (.head a)) → Wire.authentic o (.head a) →
      (a.slot : Int) ≤ L.node.ac.voted) :
    CastAppend (params L) M L.node.ac (Family.recordOwn L o ds).node.ac L.time := by
  let R := Family.noteProposals L [o] ds
  have hr : Corr R := corr_congr hb
  have hbase : CastAppend (params L) M L.node.ac R.node.ac L.time :=
    .of_eq _ rfl (hr := noteProposals_receipts L [o] ds)
  let W := Family.ingest R o ds
  let Z := Family.release W
  have hW : W.time = L.time := ingest_time R _ _
  have hZ : Z.time = L.time := (release_time W).trans hW
  have hZb : Corr Z := (hr.ingest o ds).release
  have hp : CastAppend (params L) M L.node.ac
      (Family.retry (if L.atTick then 0 else Z.pending.length) Z).node.ac L.time :=
    ((hbase.trans _ (ingest R o ds hr fun a h1 h2 => Or.inr (hown a h1 h2))).trans _
      (hW ▸ release W)).trans _
      (hZ ▸ (retry (M := M) Z (if L.atTick then 0 else Z.pending.length) hZb).1)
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
            (retry (M := M) Z (if L.atTick then 0 else Z.pending.length) hZb).2.trans hZ
          have hT : T.time = L.time := hU
          exact (hp.trans _ (hU ▸ onMessage U m hUb
            fun a h => by simp [m] at h)).trans _
            (hT ▸ (retry (M := M) T (if L.atTick then 0 else T.pending.length)
              (hUb.onMessage m)).1)
        · rw [ite_eq_right he]
          exact hp
    | _ => exact hp

set_option maxHeartbeats 800000 in
-- The duty cases reduce both the AC adapter and the dependent node projections.
set_option backward.isDefEq.respectTransparency false in
private theorem CastAppend.act (L : Local ep p) (d : Duty) (hb : Corr L)
    (hrecv : ∀ t, d = .receive t → ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, ∀ a,
      x.msg = .data (.ac (.head a)) → Wire.authentic x (.head a) → M a) :
    CastAppend (params L) M L.node.ac (Family.act L d).1.node.ac
      (match d with | .receive t | .tick t => t | _ => L.time) := by
  cases d with
  | propose s =>
      have h : CastAppend (params L) M L.node.ac
          (Goldilocks.Node.acProposal L.node L.time).1.ac L.time := by
        change CastAppend (params L) M L.node.ac (AC.proposal (params L) (eraseState L.node.ac)
          (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1 L.time
        unfold AC.proposal
        dsimp only
        split <;> dsimp only
        · exact .of_eq _ rfl
        · refine ⟨BlocksKept.erase _ (List.Subset.refl _),
            List.Subset.refl _,List.Subset.refl _,List.Subset.refl _,PayloadKept.refl _,rfl,
            LockMoved.of_locks _ rfl,Guard.of_eq _ rfl (List.Subset.refl _),[_],rfl,?_⟩
          intro q hq
          obtain rfl := List.mem_singleton.mp hq
          exact ⟨castInput_none _ rfl,fun hn => (hn rfl).elim,OptReceipts.of_kind _ (by simp),
            Settled.none _ rfl (by simp)⟩
      simp only [Family.act]
      split <;> exact h
  | tick t =>
      change CastAppend (params L) M L.node.ac (AC.tick (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).1 t
      exact (CastAppend.of_eq _ (U := eraseState L.node.ac) (A := L.node.ac) (t := t) rfl
        (hb := BlocksKept.erase _ (List.Subset.refl _))).trans _
        (CastAppend.tick (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) t L.key (anch_of_chain hb.2.2.1)
          (erased_frame_root_unique L) hb.1.F_mem
          (fun B hB => hb.1.erase.symm ▸ hb.1.frame hB)
          (fun _ _ hB _ hD hr => hb.1.frame_eq (hb.1.erase ▸ hB) hD hr)
          (fun B hB => hb.2.1.frame hB))
  | receive t =>
      let U := {L with time := t, inbox := []}
      exact (foldl U L.inbox (fun W (o, ds) => Family.process W o ds) (corr_congr hb)
        (fun W (o, ds) hmem h => ⟨(process W o ds h (hrecv t rfl _ hmem)).1,
          (process W o ds h (hrecv t rfl _ hmem)).2, h.process o ds⟩)).1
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

/-- The HEAD sources of event `j` of `v` at `t`: authentic HEAD parts of a packet that the
event delivers to `v` at `t`. -/
private def EventHeads (v : V) (j : Nat) (t : Time) (a : HeadVote (Fintype.card V)) : Prop :=
  ∃ o x, r.2.events[j]? = some (.deliver v o t) ∧ x ∈ o.parts ∧
    x.msg = .data (.ac (.head a)) ∧ Wire.authentic x (.head a)

/-- The invariant of an event's local steps from `L₀` at `t`: the AC state grows by
`CastAppend`, the clock reads `t`, the voting guard is within the slot of `t`, own queued HEADs
are covered by it, and every HEAD part still to be received is sourced by `M`. -/
private def Inv (L₀ : Family.Local ep (pubOf r.1)) (M : HeadVote (Fintype.card V) → Prop)
    (t : Time) (U : Family.Local ep (pubOf r.1)) : Prop :=
  CastAppend (Family.params L₀) M L₀.node.ac U.node.ac t ∧ U.time = t ∧ Corr U ∧
    U.node.ac.voted ≤ ((Family.params U).slot t : Int) ∧ Family.QueuedHeads U ∧
    ∀ e ∈ U.inbox, ∀ x ∈ e.1.parts, ∀ a, x.msg = .data (.ac (.head a)) →
      Wire.authentic x (.head a) → M a

/-- Recording own objects whose HEADs are at most `b ≤` the guard keeps the invariant and the
bound. -/
private theorem inv_releaseAll {L₀ : Family.Local ep (pubOf r.1)}
    {M : HeadVote (Fintype.card V) → Prop} {t : Time} (v : V) (nd : Model.Node (RunProto r))
    (cs : List (RunProto r).Object) (b : Int)
    (hcs : ∀ o ∈ cs, ∀ a, o.msg = .data (.ac (.head a)) → Wire.authentic o (.head a) →
      (a.slot : Int) ≤ b)
    (h : Inv r L₀ M t nd.st ∧ b ≤ nd.st.node.ac.voted) :
    Inv r L₀ M t (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).1.st := by
  refine (releaseAll_invariant (P := RunProto r)
    (fun U => Inv r L₀ M t U ∧ b ≤ U.node.ac.voted) _ _ nd cs ?_ h).1
  intro U o ds ho hU
  obtain ⟨hc, ht, hcorr, hvs, hq, hin⟩ := hU.1
  have hown : ∀ a, o.msg = .data (.ac (.head a)) → Wire.authentic o (.head a) →
      (a.slot : Int) ≤ U.node.ac.voted := fun a h1 h2 =>
    (hcs o (releaseAll_subset _ _ _ _ o ho) a h1 h2).trans hU.2
  have hvs' : U.node.ac.voted ≤ (Family.params U).slot U.time := ht ▸ hvs
  obtain ⟨hmono, hvs'', hq'⟩ := Family.recordOwn_queuedHeads hq hvs' o ds
  have ht' : (Family.recordOwn U o ds).time = t :=
    (congrArg Prod.snd (Family.recordOwn_key_time U o ds)).trans ht
  refine ⟨⟨hc.trans _ (ht ▸ CastAppend.recordOwn U o ds hcorr hown), ht', hcorr.recordOwn o ds,
    ht' ▸ hvs'', hq', fun e he => hin e (inbox_recordOwn U o ds ▸ he)⟩,
    hU.2.trans hmono⟩

/-- One duty of the event from a state whose clock is at most `t`, which is `t` unless the duty
is the delivery's `.receive t`. -/
private theorem inv_dutyStep (hv : (epbsSystem ep V).Valid r) {L₀ : Family.Local ep (pubOf r.1)}
    {M : HeadVote (Fintype.card V) → Prop} {t : Time} (v : V) (nd : Model.Node (RunProto r))
    (d : Duty)
    (hc : CastAppend (Family.params L₀) M L₀.node.ac nd.st.node.ac t) (hcorr : Corr nd.st)
    (hvs : nd.st.node.ac.voted ≤ ((Family.params nd.st).slot nd.st.time : Int))
    (hslot : (Family.params nd.st).slot nd.st.time ≤ (Family.params nd.st).slot t)
    (hq : Family.QueuedHeads nd.st)
    (hin : ∀ e ∈ nd.st.inbox, ∀ x ∈ e.1.parts, ∀ a, x.msg = .data (.ac (.head a)) →
      Wire.authentic x (.head a) → M a)
    (hd : d = .receive t ∨ (nd.st.time = t ∧ (∀ u, d = .receive u → u = t) ∧
      ∀ u, d = .tick u → u = t)) :
    Inv r L₀ M t (r.2.dutyStep v nd d).1.st := by
  have hva : Family.VotedAt nd.st nd.st.node.ac.voted :=
    (Family.votedAt_iff _ _).mpr ⟨le_rfl, hvs, hq⟩
  obtain ⟨hva', hcand⟩ := hva.act d
    (fun u hu => by
      rcases hd with rfl | ⟨-, hr, -⟩
      · cases hu; exact hslot
      · exact hr u hu ▸ hslot)
    (fun u hu => by
      rcases hd with rfl | ⟨htm, -, htk⟩
      · cases hu
      · exact (htk u hu).trans htm.symm)
  obtain ⟨-, hva1, hva2⟩ := (Family.votedAt_iff _ _).mp hva'
  have htime : (Family.act nd.st d).1.time = t := by
    refine (congrArg Prod.snd (Family.act_key_time nd.st d)).trans ?_
    rcases hd with rfl | ⟨htm, hr, -⟩
    · rfl
    · cases d <;> first | exact htm | exact hr _ rfl
  have hca : CastAppend (Family.params L₀) M L₀.node.ac (Family.act nd.st d).1.node.ac t := by
    have ha := CastAppend.act nd.st d hcorr (fun u _ => hin)
    refine hc.trans _ ?_
    rcases hd with rfl | ⟨htm, hr, htk⟩
    · exact ha
    · cases d <;> first | exact htm ▸ ha | exact hr _ rfl ▸ ha | exact htk _ rfl ▸ ha
  have hsel : r.2.ownKey v ∈ r.2.sel ((RunProto r).role d) ∨ nd.st.time = t := by
    rcases hd with rfl | ⟨htm, -⟩
    · left
      change r.2.ownKey v ∈ r.2.sel .localDuty
      rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
      exact Finset.mem_univ _
    · exact Or.inr htm
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  by_cases hk : r.2.ownKey v ∈ r.2.sel ((RunProto r).role d)
  · rw [ite_eq_left hk]
    refine inv_releaseAll r v _ _ (Family.act nd.st d).1.node.ac.voted ?_ ⟨⟨hca, htime,
      hcorr.act d, htime ▸ hva1, hva2, fun e he x hx a h1 h2 => ?_⟩, le_rfl⟩
    · intro o ho a h1 _
      obtain ⟨m, cs, hmc, -, -, rfl⟩ := r.2.mem_signedCandidate.mp ho
      exact hcand (m, cs) hmc a h1
    · change e ∈ (Family.act nd.st d).1.inbox at he
      rw (config := {transparency := .default}) [inbox_act] at he
      cases d <;> first | cases he | exact hin e he x hx a h1 h2
  · rw [ite_eq_right hk]
    have htm : nd.st.time = t := hsel.resolve_left hk
    exact ⟨hc, htm, hcorr, htm ▸ hvs, hq, hin⟩

private theorem inv_runDuties (hv : (epbsSystem ep V).Valid r) {L₀ : Family.Local ep (pubOf r.1)}
    {M : HeadVote (Fintype.card V) → Prop} {t : Time} (v : V) (ds : List Duty)
    (hds : ∀ d ∈ ds, (∀ u, d = .receive u → u = t) ∧ ∀ u, d = .tick u → u = t)
    (nd : Model.Node (RunProto r)) (h : Inv r L₀ M t nd.st) :
    Inv r L₀ M t (r.2.runDuties v nd ds).1.st := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    rw (config := {transparency := .default}) [r.2.runDuties_cons]
    refine ih (fun d hd => hds d (List.mem_cons_of_mem _ hd)) _ ?_
    obtain ⟨hc, ht, hcorr, hvs, hq, hin⟩ := h
    exact inv_dutyStep r hv v nd d hc hcorr (ht ▸ hvs) (ht ▸ le_rfl) hq hin
      (Or.inr ⟨ht, (hds d List.mem_cons_self).1, (hds d List.mem_cons_self).2⟩)

/-- Gossip releases only forwarded wrappers, which carry no HEAD of their own. -/
private theorem inv_gossip {L₀ : Family.Local ep (pubOf r.1)}
    {M : HeadVote (Fintype.card V) → Prop} {t : Time} (v : V) (nd : Model.Node (RunProto r))
    (u : Time) (h : Inv r L₀ M t nd.st) :
    Inv r L₀ M t (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd
      (gossipCandidates (RunProto r) nd.st u)).1.st := by
  refine inv_releaseAll r v nd _ nd.st.node.ac.voted ?_ ⟨h, le_rfl⟩
  intro o ho a h1 _
  obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp ho
  change mc ∈ (if nd.st.relay.isEmpty then [] else [(Msg.data Wire.Body.forwarded, nd.st.relay)] :
    List (Family.Candidate (Fintype.card V))) at hmc
  split at hmc
  · cases hmc
  · obtain rfl := List.mem_singleton.mp hmc
    cases h1

private theorem duties_times {t : Time} :
    ∀ d ∈ (RunProto r).duties t, (∀ u, d = .receive u → u = t) ∧ ∀ u, d = .tick u → u = t := by
  intro d hd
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
  exact ⟨fun u hu => ht u (Or.inr hu), fun u hu => ht u (Or.inl hu)⟩

/-- The state before an event satisfies the invariant's guard facts. -/
private theorem cut_facts (hv : (epbsSystem ep V).Valid r) (v : V) {j : Nat}
    (hj : j < r.2.events.length) :
    let L := (r.2.stateBefore j v).st
    0 ≤ L.time ∧ (Family.params L).slot L.time ≤ (Family.params L).slot (r.2.cutTime (j+1)) ∧
      L.node.ac.voted ≤ (Family.params L).slot L.time ∧ Family.QueuedHeads L ∧ Corr L ∧
        L.inbox = [] := by
  intro L
  obtain ⟨-, h0, ht, hvs, hq⟩ := Family.key_time_queuedHeads r hv v hj.le
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    j (j + 1) (Nat.le_succ j) hj
  exact ⟨h0, ProtocolBlocks.slot_mono _ h0 (ht.trans hmono), hvs, hq,
    ⟨blockCorrespondence_atCut r v j, declCorrespondence_atCut r v j,
      Family.nodeChain_atCut r v j, (inputs_atCut r hv v j).1⟩, (inputs_atCut r hv v j).2⟩

private theorem castAppend_tick (hv : (epbsSystem ep V).Valid r) (v : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t)) :
    let nd := r.2.stateBefore j v
    CastAppend (Family.params nd.st) (EventHeads r v j t) nd.st.node.ac
      (r.2.tick nd v t).1.st.node.ac t := by
  intro nd
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j+1) = t := by simp only [Run.cutTime, he]; rfl
  obtain ⟨h0, hslot, hvs, hq, hcorr, hin⟩ := cut_facts r hv v hj
  rw [hcut] at hslot
  let c : Model.Node (RunProto r) := ⟨(RunProto r).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
  have hc : Inv r nd.st (EventHeads r v j t) t c.st :=
    ⟨.of_eq _ rfl, rfl, corr_congr hcorr, hvs.trans (Int.ofNat_le.mpr hslot),
      (Family.queuedHeads_iff _).mpr ((Family.queuedHeads_iff nd.st).mp hq),
      fun e he' => by
        change e ∈ nd.st.inbox at he'
        rw [hin] at he'
        cases he'⟩
  cases hw : r.1.awake v t
  · rw (config := {transparency := .default}) [r.2.tick_of_asleep _ _ _ hw]
    exact hc.1
  · rw (config := {transparency := .default}) [r.2.tick_of_awake _ _ _ hw]
    exact (inv_gossip r v _ t (inv_runDuties r hv v _ (duties_times r) c hc)).1

private theorem castAppend_deliver (hv : (epbsSystem ep V).Valid r) (v : V) {j : Nat}
    {o : Wire.Object (Fintype.card V)} {t : Time}
    (he : r.2.events[j]? = some (.deliver v o t)) :
    let nd := r.2.stateBefore j v
    CastAppend (Family.params nd.st) (EventHeads r v j t) nd.st.node.ac
      (r.2.deliver nd v o t).1.st.node.ac t := by
  intro nd
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j+1) = t := by simp only [Run.cutTime, he]; rfl
  obtain ⟨h0, hslot, hvs, hq, hcorr, hin⟩ := cut_facts r hv v hj
  rw [hcut] at hslot
  let wire : (RunProto r).Object := o
  let pre : Model.Node (RunProto r) :=
    ⟨(RunProto r).process nd.st wire (digests r.2.hash wire), nd.seen ++ [wire]⟩
  have hmid : Inv r nd.st (EventHeads r v j t) t (r.2.dutyStep v pre (.receive t)).1.st := by
    refine inv_dutyStep r hv v pre (.receive t) (.of_eq _ rfl) (corr_congr hcorr) hvs hslot
      ((Family.queuedHeads_iff _).mpr ((Family.queuedHeads_iff nd.st).mp hq)) ?_ (Or.inl rfl)
    intro e he' x hx a h1 h2
    let entry : Wire.Object (Fintype.card V) × List (Wire.Item (Fintype.card V) × Nat) :=
      (o, digests r.2.hash wire)
    change e ∈ nd.st.inbox ++ [entry] at he'
    rw [hin, List.nil_append, List.mem_singleton] at he'
    subst he'
    exact ⟨o, x, he, hx, h1, h2⟩
  rw (config := {transparency := .default}) [r.2.deliver_eq nd v o t]
  refine (inv_gossip r v _ t ?_).1
  change Inv r nd.st (EventHeads r v j t) t (r.2.runDuties v pre [.receive t, .release]).1.st
  rw (config := {transparency := .default}) [r.2.runDuties_cons]
  refine inv_runDuties r hv v [.release] (fun d hd => ?_) _ hmid
  obtain rfl := List.mem_singleton.mp hd
  exact ⟨fun u h => Duty.noConfusion h, fun u h => Duty.noConfusion h⟩

private theorem castAppend_cut (hv : (epbsSystem ep V).Valid r) (v : V) (j : Nat) :
    ∃ qs, (Reads.atCut r v (j+1)).node.ac.tallies = qs ++ (Reads.atCut r v j).node.ac.tallies ∧
      ∀ q ∈ qs,
        CastInput (Family.params (Reads.atCut r v j)) (EventHeads r v j (r.2.cutTime (j+1)))
          (Reads.atCut r v j).node.ac (Reads.atCut r v (j+1)).node.ac q ∧
          (q.emittedHead ≠ none → q.time = r.2.cutTime (j+1)) ∧
          OptReceipts (Family.params (Reads.atCut r v j)) (Reads.atCut r v (j+1)).node.ac q ∧
          Settled (Family.params (Reads.atCut r v j)) (Reads.atCut r v (j+1)).node.ac
            (r.2.cutTime (j+1)) q := by
  change ∃ qs, (r.2.stateBefore (j+1) v).st.node.ac.tallies =
      qs ++ (r.2.stateBefore j v).st.node.ac.tallies ∧ ∀ q ∈ qs,
      CastInput (Family.params (r.2.stateBefore j v).st) (EventHeads r v j (r.2.cutTime (j+1)))
        (r.2.stateBefore j v).st.node.ac (r.2.stateBefore (j+1) v).st.node.ac q ∧
        (q.emittedHead ≠ none → q.time = r.2.cutTime (j+1)) ∧
        OptReceipts (Family.params (r.2.stateBefore j v).st)
          (r.2.stateBefore (j+1) v).st.node.ac q ∧
        Settled (Family.params (r.2.stateBefore j v).st) (r.2.stateBefore (j+1) v).st.node.ac
          (r.2.cutTime (j+1)) q
  cases he : r.2.events[j]? with
  | none =>
    have hlen : r.2.events.length ≤ j := List.getElem?_eq_none_iff.mp he
    have hs : r.2.stateBefore (j+1) v = r.2.stateBefore j v := by
      unfold Run.stateBefore
      rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ j))]
    rw [hs]
    exact ⟨[], rfl, by simp⟩
  | some e =>
    rw [r.2.stateBefore_succ he]
    rw [show r.2.cutTime (j+1) = e.time from by simp [Run.cutTime,he]]
    cases e with
    | tick w t =>
      by_cases hw : w = v
      · subst w
        rw [Run.step, Function.update_self]
        exact (castAppend_tick r hv v he).2.2.2.2.2.2.2.2
      · rw [Run.step, Function.update_of_ne (Ne.symm hw)]
        exact ⟨[], rfl, by simp⟩
    | deliver w o t =>
      by_cases hw : w = v
      · subst w
        rw [Run.step, Function.update_self]
        exact (castAppend_deliver r hv v he).2.2.2.2.2.2.2.2
      · rw [Run.step, Function.update_of_ne (Ne.symm hw)]
        exact ⟨[], rfl, by simp⟩
    | restart w t =>
      by_cases hw : w = v
      · subst w
        refine ⟨[], ?_, by simp⟩
        rw [Run.step, Function.update_self]
        rfl
      · rw [Run.step, Function.update_of_ne (Ne.symm hw)]
        exact ⟨[], rfl, by simp⟩

private theorem castInput_atCut (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) :
    CastInput (Family.params (Reads.atCut r v j)) (EventHeads r v j (r.2.cutTime (j+1)))
          (Reads.atCut r v j).node.ac (Reads.atCut r v (j+1)).node.ac q ∧
      (q.emittedHead ≠ none → q.time = r.2.cutTime (j+1)) := by
  obtain ⟨qs, hqs, hcast⟩ := castAppend_cut r hv v j
  simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
    List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
  exact ⟨(hcast q (List.mem_reverse.mp hq)).1, (hcast q (List.mem_reverse.mp hq)).2.1⟩

/-- **An optimistic read's receipts.** Every optimistic tally appended in event `j` has, for each
ballot its read supports, a frame block at its target root of the right shape, a block at that
root in the voter's AC log at the next cut (possibly with payment evidence erased), and for a
FULL target an envelope there binding such a block (`OptReceipts`). -/
theorem optimistic_tally_receipts (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j) :
    OptReceipts (Family.params (Reads.atCut r v j)) (Reads.atCut r v (j+1)).node.ac q := by
  obtain ⟨qs, hqs, hcast⟩ := castAppend_cut r hv v j
  simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
    List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
  exact (hcast q (List.mem_reverse.mp hq)).2.2.1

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

/-- **The pre-cast state's blocks are kept at the next cut.** `walkInput_of_head_cast`, adding
that every AC block of the state `A` that the emitting `tryHead` reads is held by the voter's AC
state at the next cut, possibly with its payment evidence erased (last conjunct). With the
receipts inclusion, `uniqueProposal_of_castReceipts` (`Transfer/Refined.lean`) gives
`AC.uniqueProposal` for this `A`. -/
theorem walkInput_of_head_cast_blocks (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L' := (Reads.atCut r v (j+1)).node.ac
    ∃ A, q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput sp q false A ∧ A.heads ⊆ L'.heads ∧ A.ptc ⊆ L'.ptc ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
      (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      A.proposalReceipts ⊆ L'.proposalReceipts ∧
      ∀ e ∈ A.blocks, e ∈ L'.blocks ∨ (eraseBlock e.1, e.2) ∈ L'.blocks :=
  let ⟨A, _, h1, h2, h3, h4, h5, _, h6, h7, h8, h9, h10, h11, hK, hR, _⟩ :=
    (castInput_atCut r hv hq).1 h hh
  ⟨A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hR, hK⟩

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

/-- **The pre-cast state between the two cuts.** `walkInput_of_head_cast_lower`, with every AC
block of the state `A` that the emitting `tryHead` reads also held by the voter's AC state at
the next cut, possibly with its payment evidence erased (last conjunct). -/
theorem walkInput_of_head_cast_kept (hv : (epbsSystem ep V).Valid r)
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
      ∀ e ∈ A.blocks, e ∈ L'.blocks ∨ (eraseBlock e.1, e.2) ∈ L'.blocks :=
  let ⟨A, ⟨l1, l2⟩, h1, h2, h3, h4, h5, _, h6, h7, h8, h9, h10, h11, hK, hR, ⟨l3, l4⟩, _, _⟩ :=
    (castInput_atCut r hv hq).1 h hh
  ⟨A, ⟨l1, l2, fun _ hx => l3 hx, fun _ hx => l4 hx⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, hR, hK⟩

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

/-- `walkInput_of_head_cast_fresh` with the cut's PTC pool kept in `A`. -/
private theorem head_cast_fresh_ptc (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    let L' := (Reads.atCut r v (j+1)).node.ac
    ∃ A, L.ptc ⊆ A.ptc ∧
      ((L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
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
        A.mayHead = L.mayHead) ∧
      L.voted ≤ A.voted ∧ A.voted ≤ (sp.slot q.time : Int) ∧
      ∀ x ∈ A.heads, x ∈ L.heads ∨
        (∃ o x', r.2.events[j]? = some (.deliver v o q.time) ∧ x' ∈ o.parts ∧
          x'.msg = .data (.ac (.head x.1)) ∧ Wire.authentic x' (.head x.1)) ∨
        (x.1.slot : Int) ≤ A.voted := by
  intro sp L L'
  obtain ⟨A, ⟨l1, l2⟩, h1, h2, h3, h4, h5, _, h6, h7, h8, h9, h10, h11, hK, hR, ⟨l3, l4⟩,
    ⟨p1, p2⟩, hD, ⟨xs, hxs, -⟩, ⟨ys₀, hys₀, -⟩, hvot, hlm, hmay, hg, hpp⟩ :=
    (castInput_atCut r hv hq).1 h hh
  have hys₁ : L'.tallies = ys₀ ++ List.cons (α := Tally sp.n) q A.tallies := hys₀
  obtain ⟨ys, hys⟩ : ∃ ys, L'.tallies = ys ++ A.tallies :=
    ⟨ys₀ ++ List.cons (α := Tally sp.n) q [], by rw [hys₁, List.append_assoc]; rfl⟩
  have hbc := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v (j+1))).2.1
  have hΨ : ∀ B t, (B, t) ∈ L'.blocks → ∃ B' ∈ (Reads.atCut r v (j+1)).node.fg.tree,
      eraseBlock B' = eraseBlock B := by
    intro B t hB
    obtain ⟨D, hD, rfl⟩ := hbc B t hB
    exact ⟨D, hD, (eraseBlock_idem D).symm⟩
  have hloc : ∀ {x y : Node}, BExt sp A x y →
      LocalExtends (Reads.atCut r v (j+1)) x y := fun hx =>
    localExtends_iff.mpr ((hx.mono sp hK) ⟨_, _, ∅⟩ hΨ)
  have htq : r.2.cutTime (j+1) = q.time := ((castInput_atCut r hv hq).2 (by simp [hh])).symm
  obtain ⟨e, he, -⟩ := cast_event r hv hq hh
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨-, hslot, hvs, -⟩ := cut_facts r hv v hj
  rw [htq] at hslot hg
  obtain ⟨g1, g2, g3⟩ := hg (hvs.trans (Int.ofNat_le.mpr hslot))
  refine ⟨A, hpp, ⟨⟨l1, l2, fun _ hx => l3 hx, fun _ hx => l4 hx⟩, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, h11, hR, p1, p2, hD, hvot, fun l hl => ?_, hmay⟩, g1, g2, fun x hx => ?_⟩
  swap
  · rcases g3 x hx with hx | ⟨o, x', ho, hx', hm, ha⟩ | hs
    · exact Or.inl hx
    · exact Or.inr (Or.inl ⟨o, x', ho, hx', hm, ha⟩)
    · exact Or.inr (Or.inr hs)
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

/-- **One cast witness with its PTC lower bound, cast-state facts and kept blocks.** -/
theorem walkInput_of_head_cast_ptc_kept (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) : let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac; let L' := (Reads.atCut r v (j+1)).node.ac
    ∃ A, L.ptc ⊆ A.ptc ∧ ((L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨
      (eraseBlock e.1, e.2) ∈ A.blocks) ∧ (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧
      ∀ x ∈ L.observations, x ∈ A.observations) ∧ q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧ WalkInput sp q false A ∧ A.heads ⊆ L'.heads ∧
      A.ptc ⊆ L'.ptc ∧ (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧ (∀ B t, (B,t) ∈ A.blocks →
      ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧ (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time
      self).2 ∧ e.msg = .head h) ∧ A.proposalReceipts ⊆ L'.proposalReceipts ∧
      A.envelopes ⊆ L'.envelopes ∧ A.observations ⊆ L'.observations ∧
      ∀ B ∈ q.frame.tree, A.declarations B.root = declOf B) ∧
      ∀ e ∈ A.blocks, e ∈ L'.blocks ∨ (eraseBlock e.1, e.2) ∈ L'.blocks :=
  let ⟨A, ⟨l1, l2⟩, h1, h2, h3, h4, h5, _, h6, h7, h8, h9, h10, h11, hK, hR, ⟨l3, l4⟩, ⟨p1, p2⟩, hD,
    _, _, _, _, _, _, hpp⟩ := (castInput_atCut r hv hq).1 h hh
  ⟨A, hpp, ⟨⟨l1, l2, fun _ hx => l3 hx, fun _ hx => l4 hx⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, hR, p1, p2, hD⟩, hK⟩

/-- **One cast witness with its PTC lower bound, cast-state facts, kept blocks, voting guard,
pool sources and pre-cast locks**: `walkInput_of_head_cast_ptc_kept`'s witness with the rest of
`walkInput_of_head_cast_fresh`'s tuple. -/
theorem walkInput_of_head_cast_ptc_locks (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) : let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac; let L' := (Reads.atCut r v (j+1)).node.ac
    ∃ A, L.ptc ⊆ A.ptc ∧ ((L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨
      (eraseBlock e.1, e.2) ∈ A.blocks) ∧ (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧
      ∀ x ∈ L.observations, x ∈ A.observations) ∧ q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧ WalkInput sp q false A ∧ A.heads ⊆ L'.heads ∧
      A.ptc ⊆ L'.ptc ∧ (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧ (∀ B t, (B,t) ∈ A.blocks →
      ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧ (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time
      self).2 ∧ e.msg = .head h) ∧ A.proposalReceipts ⊆ L'.proposalReceipts ∧
      A.envelopes ⊆ L'.envelopes ∧ A.observations ⊆ L'.observations ∧
      ∀ B ∈ q.frame.tree, A.declarations B.root = declOf B) ∧
      (∀ e ∈ A.blocks, e ∈ L'.blocks ∨ (eraseBlock e.1, e.2) ∈ L'.blocks) ∧
      A.voted ≠ (sp.slot q.time : Int) ∧ L.voted ≤ A.voted ∧ A.voted ≤ (sp.slot q.time : Int) ∧
      (∀ x ∈ A.heads, x ∈ L.heads ∨
        (∃ o x', r.2.events[j]? = some (.deliver v o q.time) ∧ x' ∈ o.parts ∧
          x'.msg = .data (.ac (.head x.1)) ∧ Wire.authentic x' (.head x.1)) ∨
        (x.1.slot : Int) ≤ A.voted) ∧
      ∀ l ∈ A.locks,
        (∃ l₀ ∈ L.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
          LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
        ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
          (∃ x, Compat.Confirms sp q' x ∧ LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
          (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
            eraseBlock D = eraseBlock B) ∧
          ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads := by
  intro sp L L'
  obtain ⟨A, ⟨l1, l2⟩, h1, h2, h3, h4, h5, _, h6, h7, h8, h9, h10, h11, hK, hR, ⟨l3, l4⟩,
    ⟨p1, p2⟩, hD, ⟨xs, hxs, -⟩, ⟨ys₀, hys₀, -⟩, hvot, hlm, -, hg, hpp⟩ :=
    (castInput_atCut r hv hq).1 h hh
  have hys₁ : L'.tallies = ys₀ ++ List.cons (α := Tally sp.n) q A.tallies := hys₀
  obtain ⟨ys, hys⟩ : ∃ ys, L'.tallies = ys ++ A.tallies :=
    ⟨ys₀ ++ List.cons (α := Tally sp.n) q [], by rw [hys₁, List.append_assoc]; rfl⟩
  have hbc := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v (j+1))).2.1
  have hΨ : ∀ B t, (B, t) ∈ L'.blocks → ∃ B' ∈ (Reads.atCut r v (j+1)).node.fg.tree,
      eraseBlock B' = eraseBlock B := by
    intro B t hB
    obtain ⟨D, hD, rfl⟩ := hbc B t hB
    exact ⟨D, hD, (eraseBlock_idem D).symm⟩
  have hloc : ∀ {x y : Node}, BExt sp A x y →
      LocalExtends (Reads.atCut r v (j+1)) x y := fun hx =>
    localExtends_iff.mpr ((hx.mono sp hK) ⟨_, _, ∅⟩ hΨ)
  have htq : r.2.cutTime (j+1) = q.time := ((castInput_atCut r hv hq).2 (by simp [hh])).symm
  obtain ⟨e, he, -⟩ := cast_event r hv hq hh
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨-, hslot, hvs, -⟩ := cut_facts r hv v hj
  rw [htq] at hslot hg
  obtain ⟨g1, g2, g3⟩ := hg (hvs.trans (Int.ofNat_le.mpr hslot))
  refine ⟨A, hpp, ⟨⟨l1, l2, fun _ hx => l3 hx, fun _ hx => l4 hx⟩, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, h11, hR, p1, p2, hD⟩, hK, hvot, g1, g2, fun x hx => ?_, fun l hl => ?_⟩
  · rcases g3 x hx with hx | ⟨o, x', ho, hx', hm, ha⟩ | hs
    · exact Or.inl hx
    · exact Or.inr (Or.inl ⟨o, x', ho, hx', hm, ha⟩)
    · exact Or.inr (Or.inr hs)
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

/-- **The pre-cast locks and pool sources.** `walkInput_of_head_cast_locks`'s tuple for one
witness `A`, which also has the voting guard at least the guard at the cut before the event and
at most the cast's slot, and each of whose HEAD pool entries is in the voter's pool at that cut,
is an authentic HEAD part of a packet that this event delivers to the voter, or names a slot at
most `A`'s guard. -/
theorem walkInput_of_head_cast_fresh (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    let L' := (Reads.atCut r v (j+1)).node.ac
    ∃ A, ((L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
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
        A.mayHead = L.mayHead) ∧
      L.voted ≤ A.voted ∧ A.voted ≤ (sp.slot q.time : Int) ∧
      ∀ x ∈ A.heads, x ∈ L.heads ∨
        (∃ o x', r.2.events[j]? = some (.deliver v o q.time) ∧ x' ∈ o.parts ∧
          x'.msg = .data (.ac (.head x.1)) ∧ Wire.authentic x' (.head x.1)) ∨
        (x.1.slot : Int) ≤ A.voted :=
  let ⟨A, _, hA⟩ := head_cast_fresh_ptc r hv hq hh
  ⟨A, hA⟩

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
      A.mayHead = L.mayHead :=
  let ⟨A, hA, _⟩ := walkInput_of_head_cast_fresh r hv hq hh
  ⟨A, hA⟩

private theorem cons_shape {α : Type} (ys xs R : List α) (q : α) :
    ys ++ q :: (xs ++ R) = (ys ++ q :: xs) ++ R := by simp

private theorem cons_reverse {α : Type} (ys xs : List α) (q : α) :
    (ys ++ q :: xs).reverse = xs.reverse ++ q :: ys.reverse := by simp

/-- **The pre-cast state in event order.** For a HEAD cast from tally `q` appended in event `j`:
`q` sits at position `i` of the event's tallies (in append order), the only position whose tally
emits a HEAD. The state `A` that the emitting `tryHead` reads has `q` as walk input and emits the
HEAD, and each of its locks is a lock of the voter at the cut before the event moved down in the
store at the next cut (same slot, kind and expiry), or lies in that store below a confirmation
of a tally `q'` appended earlier in the same event (position `i' < i`), whose frame's blocks that
store holds (up to payment evidence) and whose counted ballots `A` pools. Every optimistic tally
before position `i` has its support pooled in `A`. `A`'s guard is at least the cut's and below
the cast's slot, and each HEAD pool entry of `A` is in the cut's pool, is an authentic HEAD part
of a packet this event delivers to the voter, or names a slot at most `A`'s guard. The same `A`
retains the cut's blocks (possibly erased), envelopes and observations. -/
theorem walkInput_of_head_cast_emit_order_retained (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    ∃ A, ∃ i : Nat, (Reads.talliesAt r v j)[i]? = some q ∧ WalkInput sp q false A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      (∀ l ∈ A.locks,
        (∃ l₀ ∈ L.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
          LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
        ∃ (i' : Nat) (q' : Tally (Fintype.card V)),
          (Reads.talliesAt r v j)[i']? = some q' ∧ i' < i ∧
          q'.slot = l.slot ∧
          (q'.kind = .optimistic → l.fast = true) ∧
          (∃ x, Compat.Confirms sp q' x ∧
            LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
          (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
            eraseBlock D = eraseBlock B) ∧
          ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads) ∧
      (∀ (i' : Nat) (q' : Tally (Fintype.card V)), (Reads.talliesAt r v j)[i']? = some q' →
        q'.emittedHead ≠ none → i' = i) ∧
      (∀ (i' : Nat) (q' : Tally (Fintype.card V)), (Reads.talliesAt r v j)[i']? = some q' →
        i' < i → q'.kind = .optimistic → ∀ c ∈ q'.heads.support, ∃ u, (c, u) ∈ A.heads) ∧
      L.voted ≤ A.voted ∧ A.voted < (sp.slot q.time : Int) ∧
      (∀ x ∈ A.heads, x ∈ L.heads ∨
        (∃ o x', r.2.events[j]? = some (.deliver v o q.time) ∧ x' ∈ o.parts ∧
          x'.msg = .data (.ac (.head x.1)) ∧ Wire.authentic x' (.head x.1)) ∨
        (x.1.slot : Int) ≤ A.voted) ∧
      (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
      (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations := by
  intro sp L
  obtain ⟨A, ⟨_, hblocks⟩, -, -, -, -, -, -, h6, -, -, -, -, h11, hK, _, ⟨henv, hobs⟩,
    -, -, ⟨xs, hxs, hxn⟩, ⟨ys, hys, hyn⟩, hvot, hlm, -, hg, -⟩ := (castInput_atCut r hv hq).1 h hh
  let L' := (Reads.atCut r v (j+1)).node.ac
  have hbc := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v (j+1))).2.1
  have hΨ : ∀ B t, (B, t) ∈ L'.blocks → ∃ B' ∈ (Reads.atCut r v (j+1)).node.fg.tree,
      eraseBlock B' = eraseBlock B := by
    intro B t hB
    obtain ⟨D, hD, rfl⟩ := hbc B t hB
    exact ⟨D, hD, (eraseBlock_idem D).symm⟩
  have hloc : ∀ {x y : Node}, BExt sp A x y →
      LocalExtends (Reads.atCut r v (j+1)) x y := fun hx =>
    localExtends_iff.mpr ((hx.mono sp hK) ⟨_, _, ∅⟩ hΨ)
  have hT : Reads.talliesAt r v j = xs.reverse ++ List.cons (α := Tally sp.n) q ys.reverse := by
    have hys' : L'.tallies = ys ++ List.cons (α := Tally sp.n) q A.tallies := hys
    have hL' : L'.tallies = (ys ++ List.cons (α := Tally sp.n) q xs) ++ L.tallies := by
      rw [hys', hxs]
      exact cons_shape ys xs L.tallies q
    simp only [Reads.talliesAt]
    change (L'.tallies.take (L'.tallies.length - L.tallies.length)).reverse = _
    rw [hL', List.length_append, Nat.add_sub_cancel, List.take_left]
    exact cons_reverse ys xs q
  have hbefore : ∀ {i' : Nat} {q' : Tally (Fintype.card V)},
      (Reads.talliesAt r v j)[i']? = some q' → i' < xs.length → q' ∈ xs := by
    intro i' q' hi' hlt
    rw [hT, List.getElem?_append_left (by simpa using hlt)] at hi'
    exact List.mem_reverse.mp (List.mem_of_getElem? hi')
  have htq : r.2.cutTime (j+1) = q.time := ((castInput_atCut r hv hq).2 (by simp [hh])).symm
  obtain ⟨e, he, -⟩ := cast_event r hv hq hh
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨-, hslot, hvs, -⟩ := cut_facts r hv v hj
  rw [htq] at hslot hg
  obtain ⟨g1, g2, g3⟩ := hg (hvs.trans (Int.ofNat_le.mpr hslot))
  refine ⟨A, xs.length, ?_, h6, h11, fun l hl => ?_, fun i' q' hi' hne => ?_,
    fun i' q' hi' hlt hk c hc => (hxn q' (hbefore hi' hlt)).2 hk c hc, g1,
    lt_of_le_of_ne g2 hvot, (fun x hx => ?_), hblocks, (fun _ hx => henv hx), fun _ hx => hobs hx⟩
  · rw [hT, List.getElem?_append_right (by simp)]
    simp only [List.length_reverse, Nat.sub_self]
    rfl
  · rcases hlm l hl with
      ⟨l₀, hl₀, hs, hf, hx, he⟩ | ⟨zs, hzs, q', hq', hs, hko, ⟨x, hc, hx⟩, hlog, hp⟩
    · exact Or.inl ⟨l₀, hl₀, hs, hf, he, hloc hx⟩
    · have hz : zs = xs := List.append_cancel_right (hzs.symm.trans hxs)
      subst hz
      obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr hq')
      have hlt : k' < zs.length := by
        simpa using (List.getElem?_eq_some_iff.mp hk').1
      refine Or.inr ⟨k', q', ?_, hlt, hs, hko, ⟨x, hc, hloc hx⟩, fun B hB => ?_, hp⟩
      · rw [hT, List.getElem?_append_left (by simpa using hlt)]
        exact hk'
      obtain ⟨e, he, hee⟩ := (hlog.mono sp hK) B hB
      obtain ⟨D, hD', hDe⟩ := hΨ e.1 e.2 he
      exact ⟨D, hD', hDe.trans hee⟩
  · rcases lt_trichotomy i' xs.length with hlt | heq | hgt
    · exact (hne (hxn q' (hbefore hi' hlt)).1).elim
    · exact heq
    · rw [hT, List.getElem?_append_right (by simp; omega)] at hi'
      obtain ⟨m, hm⟩ : ∃ m, i' - xs.reverse.length = m + 1 :=
        ⟨i' - xs.length - 1, by simp; omega⟩
      rw [hm] at hi'
      replace hi' : ys.reverse[m]? = some q' := hi'
      exact (hne (hyn q' (List.mem_reverse.mp (List.mem_of_getElem? hi')))).elim
  · rcases g3 x hx with hx | ⟨o, x', ho, hx', hm, ha⟩ | hs
    · exact Or.inl hx
    · exact Or.inr (Or.inl ⟨o, x', ho, hx', hm, ha⟩)
    · exact Or.inr (Or.inr hs)

/-- The emitting input, its event-ordered lock origins and its HEAD sources. -/
theorem walkInput_of_head_cast_emit_order (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    ∃ A, ∃ i : Nat, (Reads.talliesAt r v j)[i]? = some q ∧ WalkInput sp q false A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      (∀ l ∈ A.locks,
        (∃ l₀ ∈ L.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
          LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
        ∃ (i' : Nat) (q' : Tally (Fintype.card V)),
          (Reads.talliesAt r v j)[i']? = some q' ∧ i' < i ∧
          q'.slot = l.slot ∧
          (q'.kind = .optimistic → l.fast = true) ∧
          (∃ x, Compat.Confirms sp q' x ∧
            LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
          (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
            eraseBlock D = eraseBlock B) ∧
          ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads) ∧
      (∀ (i' : Nat) (q' : Tally (Fintype.card V)), (Reads.talliesAt r v j)[i']? = some q' →
        q'.emittedHead ≠ none → i' = i) ∧
      (∀ (i' : Nat) (q' : Tally (Fintype.card V)), (Reads.talliesAt r v j)[i']? = some q' →
        i' < i → q'.kind = .optimistic → ∀ c ∈ q'.heads.support, ∃ u, (c, u) ∈ A.heads) ∧
      L.voted ≤ A.voted ∧ A.voted < (sp.slot q.time : Int) ∧
      ∀ x ∈ A.heads, x ∈ L.heads ∨
        (∃ o x', r.2.events[j]? = some (.deliver v o q.time) ∧ x' ∈ o.parts ∧
          x'.msg = .data (.ac (.head x.1)) ∧ Wire.authentic x' (.head x.1)) ∨
        (x.1.slot : Int) ≤ A.voted :=
  let ⟨A, i, hi, hW, hEm, hLock, hUnique, hOpt, hLo, hHi, hHead, _⟩ :=
    walkInput_of_head_cast_emit_order_retained r hv hq hh
  ⟨A, i, hi, hW, hEm, hLock, hUnique, hOpt, hLo, hHi, hHead⟩

/-- **The pre-cast locks in event order.** `walkInput_of_head_cast_emit_order` without the
emission uniqueness, the pooled optimistic supports and the guard: for a HEAD cast from tally
`q` at position `i` of event `j`'s tallies, the state `A` that the emitting `tryHead` reads has
`q` as walk input and emits the HEAD, and each of its locks is a cut lock moved down or lies
below a confirmation of a tally at a position `i' < i` of the same event. -/
theorem walkInput_of_head_cast_lock_order (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    ∃ A, ∃ i : Nat, (Reads.talliesAt r v j)[i]? = some q ∧ WalkInput sp q false A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      ∀ l ∈ A.locks,
        (∃ l₀ ∈ L.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
          LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
        ∃ (i' : Nat) (q' : Tally (Fintype.card V)),
          (Reads.talliesAt r v j)[i']? = some q' ∧ i' < i ∧
          q'.slot = l.slot ∧
          (q'.kind = .optimistic → l.fast = true) ∧
          (∃ x, Compat.Confirms sp q' x ∧
            LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
          (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
            eraseBlock D = eraseBlock B) ∧
          ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads :=
  let ⟨A, i, h1, h2, h3, h4, _⟩ := walkInput_of_head_cast_emit_order r hv hq hh
  ⟨A, i, h1, h2, h3, h4⟩

/-- **The pre-cast state keeps the cut's PTC pool.** `walkInput_of_head_cast_locks`, with the
voter's PTC pool at the cut before the event also in the pool of the state `A` that the emitting
`tryHead` reads (first conjunct). -/
theorem walkInput_of_head_cast_ptc (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    let L' := (Reads.atCut r v (j+1)).node.ac
    ∃ A, L.ptc ⊆ A.ptc ∧
      (L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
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
      A.mayHead = L.mayHead :=
  let ⟨A, hpp, hA, _⟩ := head_cast_fresh_ptc r hv hq hh
  ⟨A, hpp, hA⟩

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
