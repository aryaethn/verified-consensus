module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # Fast locks of one slot, compared through their writing reads

Every lock of the joint family lies below the confirmation of a read of its slot, recorded by its
holder at an earlier event (`jointLock_writer`, from `writer_atCut` and `writer_tickPre`). Two
locks of one slot written by regular reads are then comparable: the two regular confirmations are
(`regularReads_comparable_of_relayed`), and both locks lie below the larger one
(`regular_written_comparable`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The writing read of a lock**: a tally of the lock's slot recorded by an honest node `v` at
event `j < n`, confirming `x`, with the lock's target below `x` in the honest tree. -/
def WrittenBy (r : (epbsSystem ep V).Run) (l : Lock) (n : Nat) (v : V) (j : Nat)
    (q : Tally (Fintype.card V)) (x : Node) : Prop :=
  j < n ∧ j < r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime (j + 1)) ∧
    q ∈ Reads.talliesAt r v j ∧ q.slot = l.slot ∧ ReadPooled r v j q ∧
    Compat.Confirms (Family.params (Reads.atCut r v j)) q x ∧ RunExtends r l.target x

theorem writtenBy_iff {l : Lock} {n : Nat} {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    {x : Node} : WrittenBy r l n v j q x ↔ j < n ∧ j < r.2.events.length ∧
      r.2.point.HonestAt v (r.2.cutTime (j + 1)) ∧ q ∈ Reads.talliesAt r v j ∧
      q.slot = l.slot ∧ ReadPooled r v j q ∧
      Compat.Confirms (Family.params (Reads.atCut r v j)) q x ∧ RunExtends r l.target x := Iff.rfl

private theorem cutTime_mono' (hv : (epbsSystem ep V).Valid r) {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ r.2.events.length) : r.2.cutTime a ≤ r.2.cutTime b :=
  ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono a b hab hb

/-- **Every lock held at a cut by an honest node has a writing read**, fast or slow (a slow lock
is written by `AC.regular`'s `z` path below the regular confirmation, as the fast `f` path is). An
optimistic writer writes only fast locks. -/
theorem lock_writer_atCut (hv : (epbsSystem ep V).Valid r) {l : Lock} {n : Nat} {v : V}
    (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hl : l ∈ (Reads.atCut r v n).node.ac.locks) :
    ∃ v j q x, WrittenBy r l n v j q x ∧ (q.kind = .optimistic → l.fast = true) := by
  obtain ⟨j, hj, q, hq, hqs, hse, hko, x, hc, hx⟩ := writer_atCut v n l hl
  have hsub := store_subset_honestBlocks hv hn hvn
  obtain ⟨R, hR, -⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v n)).2.2.1 l hl
  exact ⟨v, j, q, x, ⟨hj, by omega, fun hf' => hvn (r.2.faultyAt_mono
    (cutTime_mono' hv (by omega) hn) hf'), hq, hqs, hse, hc,
    runExtends_of_local hsub (hsub hR) hx⟩, hko⟩

/-- **Every joint lock has a writing read.** -/
theorem jointLock_writer (hv : (epbsSystem ep V).Valid r) {σ : Nat} {l : Lock} {n : Nat}
    (h : JointLock r σ l n) :
    ∃ v j q x, WrittenBy r l n v j q x ∧ (q.kind = .optimistic → l.fast = true) := by
  rcases jointLock_iff.mp h with h | ⟨v, j, t, pre, post, rfl, he, hw, hds, hvH, hl, -, -⟩
  · obtain ⟨hn, v, hvn, hl, -, -⟩ := honestFastLock_iff.mp h
    exact lock_writer_atCut hv hn hvn hl
  · have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨j', hj', q, hq, hqs, hse, hko, x, hc, hx⟩ := writer_tickPre v he hw hds l hl
    have hte : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
    have hvt : r.2.point.HonestAt v (r.2.cutTime (j + 1)) := hte ▸ hvH
    have hsub := (tickPre_store_sub hv he hw hds).trans (store_subset_honestBlocks hv hj hvt)
    have hc' := (Family.nodeStepOn_tickPre r (Compat.grows_step _ _ fun _ => True) v he hw trivial
      hds (Compat.grows_refl _)).2.1
    obtain ⟨R, hR, -⟩ := (AC.nodeChain_iff.mp hc').2.2.1 l hl
    exact ⟨v, j', q, x, ⟨hj', by omega, fun hf' => hvt (r.2.faultyAt_mono
      (cutTime_mono' hv (by omega) hj) hf'), hq, hqs, hse, hc,
      runExtends_of_local hsub (hsub hR) hx⟩, hko⟩

/-- **The fast threshold of a regular writer** (stock's counted supporters at the first
transfer, `hfast.half_fastCounted`, Goldilocks/Lemmas/Growing/AC/Transfer.lean:154-158): a
fast lock written by a regular read lies, in the honest tree, below a node `f` of the read's
frame that is below the read's confirmation `x'` there, with at least half the committee in the
read's score at `f`. -/
def FastWriter (r : (epbsSystem ep V).Run) (l : Lock) (v : V) (j : Nat)
    (q : Tally (Fintype.card V)) : Prop :=
  q.kind = .regular → l.fast = true → ∃ f x', RunExtends r l.target f ∧ Extends q.frame f x' ∧
    Compat.Confirms (Family.params (Reads.atCut r v j)) q x' ∧
    (Family.params (Reads.atCut r v j)).committeeSize ≤ 2 * q.heads.score (Extends q.frame f) ∧
    (∃ B ∈ q.frame.tree, B.root = f.root) ∧
    f.root ≠ (Family.params (Reads.atCut r v j)).genesisRoot

theorem fastWriter_iff {l : Lock} {v : V} {j : Nat} {q : Tally (Fintype.card V)} :
    FastWriter r l v j q ↔ (q.kind = .regular → l.fast = true → ∃ f x',
      RunExtends r l.target f ∧ Extends q.frame f x' ∧
      Compat.Confirms (Family.params (Reads.atCut r v j)) q x' ∧
      (Family.params (Reads.atCut r v j)).committeeSize ≤
        2 * q.heads.score (Extends q.frame f) ∧
      (∃ B ∈ q.frame.tree, B.root = f.root) ∧
      f.root ≠ (Family.params (Reads.atCut r v j)).genesisRoot) := Iff.rfl

/-- `lock_writer_atCut` with the fast threshold of a regular writer (`FastWriter`). -/
theorem lock_writer_atCut_fast (hv : (epbsSystem ep V).Valid r) {l : Lock} {n : Nat} {v : V}
    (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hl : l ∈ (Reads.atCut r v n).node.ac.locks) :
    ∃ v j q x, WrittenBy r l n v j q x ∧ (q.kind = .optimistic → l.fast = true) ∧
      FastWriter r l v j q := by
  obtain ⟨j, hj, q, hq, hqs, hse, hko, ⟨x, hc, hx⟩, hfw⟩ := writer_atCut_fast v n l hl
  have hsub := store_subset_honestBlocks hv hn hvn
  obtain ⟨R, hR, -⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v n)).2.2.1 l hl
  refine ⟨v, j, q, x, ⟨hj, by omega, fun hf' => hvn (r.2.faultyAt_mono
    (cutTime_mono' hv (by omega) hn) hf'), hq, hqs, hse, hc,
    runExtends_of_local hsub (hsub hR) hx⟩, hko, fun hk hf => ?_⟩
  obtain ⟨f, x', hf', hfx, hc', hsc, hfB, hfg⟩ := hfw hk hf
  exact ⟨f, x', runExtends_of_local hsub (hsub hR) hf', hfx, hc', hsc, hfB, hfg⟩

/-- **Every joint lock has a writing read**, with the fast threshold of a regular writer. -/
theorem jointLock_writer_fast (hv : (epbsSystem ep V).Valid r) {σ : Nat} {l : Lock} {n : Nat}
    (h : JointLock r σ l n) :
    ∃ v j q x, WrittenBy r l n v j q x ∧ (q.kind = .optimistic → l.fast = true) ∧
      FastWriter r l v j q := by
  rcases jointLock_iff.mp h with h | ⟨v, j, t, pre, post, rfl, he, hw, hds, hvH, hl, -, -⟩
  · obtain ⟨hn, v, hvn, hl, -, -⟩ := honestFastLock_iff.mp h
    exact lock_writer_atCut_fast hv hn hvn hl
  · have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨j', hj', q, hq, hqs, hse, hko, ⟨x, hc, hx⟩, hfw⟩ := writer_tickPre_fast v he hw hds l hl
    have hte : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
    have hvt : r.2.point.HonestAt v (r.2.cutTime (j + 1)) := hte ▸ hvH
    have hsub := (tickPre_store_sub hv he hw hds).trans (store_subset_honestBlocks hv hj hvt)
    have hc' := (Family.nodeStepOn_tickPre r (Compat.grows_step _ _ fun _ => True) v he hw trivial
      hds (Compat.grows_refl _)).2.1
    obtain ⟨R, hR, -⟩ := (AC.nodeChain_iff.mp hc').2.2.1 l hl
    refine ⟨v, j', q, x, ⟨hj', by omega, fun hf' => hvt (r.2.faultyAt_mono
      (cutTime_mono' hv (by omega) hj) hf'), hq, hqs, hse, hc,
      runExtends_of_local hsub (hsub hR) hx⟩, hko, fun hk hf => ?_⟩
    obtain ⟨f, x', hf', hfx, hc'', hsc, hfB, hfg⟩ := hfw hk hf
    exact ⟨f, x', runExtends_of_local hsub (hsub hR) hf', hfx, hc'', hsc, hfB, hfg⟩

/-- **The source family**: the joint locks, and every lock (fast or slow) of slot at least `σ`
held at a cut by a node honest at the cut. `AC.anchor` ranges over all live locks, slow ones
included. -/
def SourceLock (r : (epbsSystem ep V).Run) (σ : Nat) (l : Lock) (n : Nat) : Prop :=
  JointLock r σ l n ∨ (n ≤ r.2.events.length ∧ ∃ v, r.2.point.HonestAt v (r.2.cutTime n) ∧
    l ∈ (Reads.atCut r v n).node.ac.locks ∧ σ ≤ l.slot)

theorem sourceLock_iff {σ : Nat} {l : Lock} {n : Nat} : SourceLock r σ l n ↔
    JointLock r σ l n ∨ (n ≤ r.2.events.length ∧ ∃ v, r.2.point.HonestAt v (r.2.cutTime n) ∧
      l ∈ (Reads.atCut r v n).node.ac.locks ∧ σ ≤ l.slot) := Iff.rfl

/-- A fast source lock is a joint lock. -/
theorem SourceLock.joint_of_fast {σ : Nat} {l : Lock} {n : Nat} (h : SourceLock r σ l n)
    (hf : l.fast = true) : JointLock r σ l n := by
  rcases sourceLock_iff.mp h with h | ⟨hn, v, hvn, hl, hσ⟩
  · exact h
  · exact jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr ⟨hn, v, hvn, hl, hf, hσ⟩))

theorem SourceLock.slot_ge {σ : Nat} {l : Lock} {n : Nat} (h : SourceLock r σ l n) :
    σ ≤ l.slot := by
  rcases sourceLock_iff.mp h with h | ⟨-, -, -, -, hσ⟩
  · rcases jointLock_iff.mp h with h | ⟨-, -, -, -, -, -, -, -, -, -, -, -, hσ⟩
    · obtain ⟨-, -, -, -, -, hσ⟩ := honestFastLock_iff.mp h
      exact hσ
    · exact hσ
  · exact hσ

/-- **Every source lock has a writing read.** -/
theorem sourceLock_writer (hv : (epbsSystem ep V).Valid r) {σ : Nat} {l : Lock} {n : Nat}
    (h : SourceLock r σ l n) :
    ∃ v j q x, WrittenBy r l n v j q x ∧ (q.kind = .optimistic → l.fast = true) := by
  rcases sourceLock_iff.mp h with h | ⟨hn, v, hvn, hl, -⟩
  · exact jointLock_writer hv h
  · exact lock_writer_atCut hv hn hvn hl

/-- **Two locks of one slot written by regular reads are comparable**, given the relay of regular
reads (`RegularRelayed`), a slot after the GST and reads by the service horizon. -/
theorem regular_written_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hR : RegularRelayed r g z)
    {l₁ l₂ : Lock} {n₁ n₂ : Nat} {v₁ v₂ : V} {j₁ j₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {x₁ x₂ : Node} (h₁ : WrittenBy r l₁ n₁ v₁ j₁ q₁ x₁) (h₂ : WrittenBy r l₂ n₂ v₂ j₂ q₂ x₂)
    (hk₁ : q₁.kind = .regular) (hk₂ : q₂.kind = .regular) (hs : l₁.slot = l₂.slot)
    (hg : g ≤ 4 * r.1.ΔAC * l₁.slot) (hsz : 4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z) :
    NodesComparable r l₁.target l₂.target := by
  obtain ⟨-, hj₁, hv₁, hq₁, hqs₁, -, hc₁, hx₁⟩ := h₁
  obtain ⟨-, hj₂, hv₂, hq₂, hqs₂, -, hc₂, hx₂⟩ := h₂
  have reg : ∀ {q : Tally (Fintype.card V)} {x : Node} {L : Family.Local ep (Model.pubOf r.1)},
      q.kind = .regular → Compat.Confirms (Family.params L) q x →
      Confirmation.getConfirmation q.frame q.slot q.heads = some x := by
    intro q x L hk hc
    rcases Compat.confirms_iff.mp hc with ⟨-, h⟩ | ⟨hk', -⟩
    · exact h
    · rw [hk] at hk'; cases hk'
  have hr₁ : RegularRead r v₁ j₁ q₁ l₁.slot x₁ :=
    regularRead_iff.mpr ⟨hj₁, hv₁, hq₁, hk₁, hqs₁, hqs₁ ▸ reg hk₁ hc₁⟩
  have hr₂ : RegularRead r v₂ j₂ q₂ l₁.slot x₂ :=
    regularRead_iff.mpr ⟨hj₂, hv₂, hq₂, hk₂, hqs₂.trans hs.symm, (hqs₂.trans hs.symm) ▸ reg hk₂ hc₂⟩
  rcases nodesComparable_iff.mp
    (regularReads_comparable_of_relayed hv hnc hR hr₁ hr₂ hg hsz) with h | h
  · exact nodesComparable_of_common hv hnc (runExtends_trans hx₁ h) hx₂
  · exact nodesComparable_of_common hv hnc hx₁ (runExtends_trans hx₂ h)

/-! ### Optimistic writers (fix (a′): the quorum counts resolved support) -/

/-- **Named input: optimistic reads are relayed to regular reads.** Every resolved supporter of an
honest optimistic read of slot `s` is held, or equivocated, by every honest regular read of slot
`s`: the optimistic read is before `ts(s) + 2Δ`, so its supporters were admitted before it, and
the regular read is at `ts(s) + 6Δ`, after the freeze `ts(s) + 3Δ` (F2's
`head_held_before_freeze`, as for `RegularRelayed`). -/
def OptimisticRelayed (r : (epbsSystem ep V).Run) (g z : Time) : Prop :=
  ∀ v₁ i₁ (q₁ : Tally (Fintype.card V)) v₂ i₂ q₂ s x₂, i₁ < r.2.events.length →
    r.2.point.HonestAt v₁ (r.2.cutTime (i₁ + 1)) → q₁ ∈ Reads.talliesAt r v₁ i₁ →
    q₁.kind = .optimistic → q₁.slot = s → RegularRead r v₂ i₂ q₂ s x₂ →
    g ≤ 4 * r.1.ΔAC * s → 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
    ∀ v ∈ q₁.heads.support, HoldsOrEquivocates q₂.heads v

theorem optimisticRelayed_iff {g z : Time} : OptimisticRelayed r g z ↔
    ∀ v₁ i₁ (q₁ : Tally (Fintype.card V)) v₂ i₂ q₂ s x₂, i₁ < r.2.events.length →
      r.2.point.HonestAt v₁ (r.2.cutTime (i₁ + 1)) → q₁ ∈ Reads.talliesAt r v₁ i₁ →
      q₁.kind = .optimistic → q₁.slot = s → RegularRead r v₂ i₂ q₂ s x₂ →
      g ≤ 4 * r.1.ΔAC * s → 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
      ∀ v ∈ q₁.heads.support, HoldsOrEquivocates q₂.heads v := Iff.rfl

/-- **Named input: an honest signer emits one HEAD ballot per slot** (`AC.tryHead` sets `voted`;
it votes only when joined, so a restart cannot reopen the slot). -/
def HonestEmitsOnce (r : (epbsSystem ep V).Run) : Prop :=
  ∀ a b : HeadVote (Fintype.card V), ∀ j j', EmittedAt r a j → EmittedAt r b j' →
    a.signer = b.signer → a.slot = b.slot → a = b

theorem honestEmitsOnce_iff : HonestEmitsOnce r ↔
    ∀ a b : HeadVote (Fintype.card V), ∀ j j', EmittedAt r a j → EmittedAt r b j' →
      a.signer = b.signer → a.slot = b.slot → a = b := Iff.rfl

/-- The resolved supporters of an optimistic read extending its selection. -/
noncomputable def optimisticSupporters (q : Tally (Fintype.card V)) (x : Node) :
    Finset (HeadVote (Fintype.card V)) := by
  classical
  exact q.heads.support.filter fun v => Extends q.frame x v.target ∧
    ∃ B ∈ q.frame.tree, B.root = v.target.root

omit [DecidableEq V] in
theorem mem_optimisticSupporters {q : Tally (Fintype.card V)} {x : Node}
    {b : HeadVote (Fintype.card V)} : b ∈ optimisticSupporters q x ↔
      b ∈ q.heads.support ∧ Extends q.frame x b.target ∧
        ∃ B ∈ q.frame.tree, B.root = b.target.root := by
  classical
  unfold optimisticSupporters
  exact Finset.mem_filter

set_option linter.unusedSectionVars false in
/-- An optimistic writer's supporters: a three-quarter quorum of the committee, of resolved
ballots of the read extending its selection (fix (a′)). -/
theorem optimistic_quorum {L : Family.Local ep (Model.pubOf r.1)}
    {q : Tally (Fintype.card V)} {x : Node} (hk : q.kind = .optimistic)
    (hc : Compat.Confirms (Family.params L) q x) :
    3 * min (Fintype.card V) ep.headSeats ≤
      4 * ((optimisticSupporters q x).image Ballot.signer).card ∧
      ∀ b ∈ optimisticSupporters q x, b ∈ q.heads.support ∧ Extends q.frame x b.target := by
  classical
  rcases Compat.confirms_iff.mp hc with ⟨hk', -⟩ | ⟨-, jn, ve, hsel⟩
  · rw [hk] at hk'; cases hk'
  have hq := Confirmation.actual_quorum_of_optimisticSelect hsel .refl
  refine ⟨?_, fun b hb => ?_⟩
  · have he : Confirmation.actual q.frame ⟨q.heads.support, q.heads.support⟩ x =
        (optimisticSupporters q x).image Ballot.signer := by
      unfold Confirmation.actual optimisticSupporters
      rfl
    exact hq.trans_eq (congrArg (fun S : Finset (Fin (Fintype.card V)) => 4 * S.card) he)
  · obtain ⟨hbs, hx, -⟩ := Finset.mem_filter.mp hb
    exact ⟨hbs, hx⟩

/-- The participants of a pooled read are at most the committee. -/
private theorem participants_le (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (h : ReadPooled r v j q) :
    q.heads.participants.card ≤ min (Fintype.card V) ep.headSeats := by
  classical
  have hsub : q.heads.participants ⊆ r.2.sel (.c1 q.slot) := by
    intro i hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
    exact h.seated hv b (Finset.mem_union_left _ hb)
  have hcard := hv.selValid (.c1 q.slot)
  change (r.2.sel (.c1 q.slot)).card = min ep.headSeats (Fintype.card V) at hcard
  rw [min_comm, ← hcard]
  exact Finset.card_le_card hsub

set_option linter.unusedSectionVars false in
private theorem regular_majority {L : Family.Local ep (Model.pubOf r.1)}
    {q : Tally (Fintype.card V)} {x : Node} (hk : q.kind = .regular)
    (hc : Compat.Confirms (Family.params L) q x) :
    q.heads.participants.card < 2 * q.heads.score (Extends q.frame x) := by
  rcases Compat.confirms_iff.mp hc with ⟨-, h⟩ | ⟨hk', -⟩
  · exact (Confirmation.deepest_spec h).1.2
  · rw [hk] at hk'; cases hk'

/-- **An optimistic and a regular writer of one slot are comparable**: the optimistic quorum,
relayed to the regular read, meets the regular majority in a counted ballot above both
confirmations. -/
theorem optimistic_regular_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hO : OptimisticRelayed r g z)
    {l₁ l₂ : Lock} {n₁ n₂ : Nat} {v₁ v₂ : V} {j₁ j₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {x₁ x₂ : Node} (h₁ : WrittenBy r l₁ n₁ v₁ j₁ q₁ x₁) (h₂ : WrittenBy r l₂ n₂ v₂ j₂ q₂ x₂)
    (hk₁ : q₁.kind = .optimistic) (hk₂ : q₂.kind = .regular) (hs : l₁.slot = l₂.slot)
    (hg : g ≤ 4 * r.1.ΔAC * l₁.slot) (hsz : 4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z) :
    NodesComparable r l₁.target l₂.target := by
  obtain ⟨-, hj₁, hv₁, hq₁, hqs₁, hp₁, hc₁, hx₁⟩ := h₁
  obtain ⟨-, hj₂, hv₂, hq₂, hqs₂, hp₂, hc₂, hx₂⟩ := h₂
  obtain ⟨hX, hXs⟩ := optimistic_quorum hk₁ hc₁
  have hr₂ : RegularRead r v₂ j₂ q₂ l₁.slot x₂ := by
    refine regularRead_iff.mpr ⟨hj₂, hv₂, hq₂, hk₂, hqs₂.trans hs.symm, ?_⟩
    rcases Compat.confirms_iff.mp hc₂ with ⟨-, h⟩ | ⟨hk', -⟩
    · exact (hqs₂.trans hs.symm) ▸ h
    · rw [hk₂] at hk'; cases hk'
  obtain ⟨b, -, hb₁, hb₂⟩ := quorum_meets_majority q₂.heads (optimisticSupporters q₁ x₁)
    (Extends q₁.frame x₁ ·) (Extends q₂.frame x₂ ·) _ (fun b hb => (hXs b hb).2)
    (fun b hb => optimisticRelayed_iff.mp hO _ _ _ _ _ _ _ _ hj₁ hv₁ hq₁ hk₁ hqs₁ hr₂ hg hsz b
      (hXs b hb).1) hX (participants_le hv hp₂) (regular_majority hk₂ hc₂)
  exact nodesComparable_of_common hv hnc
    (runExtends_trans hx₁ (runExtends_of_tally hv hj₁ hv₁ hq₁ hb₁))
    (runExtends_trans hx₂ (runExtends_of_tally hv hj₂ hv₂ hq₂ hb₂))

/-- **Two optimistic writers of one slot are comparable** (X4's `same_slot_impossible`): their
three-quarter quorums meet in a seat honest at the horizon, whose single ballot is above both
selections. -/
theorem optimistic_optimistic_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {σ : Nat} (hF : CommitteeHonestHalf r σ)
    (hE : HonestEmitsOnce r)
    {l₁ l₂ : Lock} {n₁ n₂ : Nat} {v₁ v₂ : V} {j₁ j₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {x₁ x₂ : Node} (h₁ : WrittenBy r l₁ n₁ v₁ j₁ q₁ x₁) (h₂ : WrittenBy r l₂ n₂ v₂ j₂ q₂ x₂)
    (hk₁ : q₁.kind = .optimistic) (hk₂ : q₂.kind = .optimistic) (hs : l₁.slot = l₂.slot)
    (hσ : σ ≤ l₁.slot) (hH : 4 * r.1.ΔAC * l₁.slot ≤ r.2.horizon) :
    NodesComparable r l₁.target l₂.target := by
  classical
  obtain ⟨-, hj₁, hv₁, hq₁, hqs₁, hp₁, hc₁, hx₁⟩ := h₁
  obtain ⟨-, hj₂, hv₂, hq₂, hqs₂, hp₂, hc₂, hx₂⟩ := h₂
  obtain ⟨hX, hXs⟩ := optimistic_quorum hk₁ hc₁
  obtain ⟨hY, hYs⟩ := optimistic_quorum hk₂ hc₂
  set C := r.2.sel (.c1 l₁.slot)
  set F := C.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon
  have seat : ∀ {v j} {q : Tally (Fintype.card V)}, ReadPooled r v j q → q.slot = l₁.slot →
      ∀ b ∈ q.heads.support, b.signer ∈ C := fun hp hqs b hb => by
    have h := hp.seated hv b (Finset.mem_union_right _ hb)
    rw [hqs] at h
    exact h
  have hcard := hv.selValid (.c1 l₁.slot)
  change C.card = min ep.headSeats (Fintype.card V) at hcard
  have hHon : ∀ {v j} {q : Tally (Fintype.card V)}, j < r.2.events.length →
      ReadPooled r v j q → ∀ b ∈ q.heads.support,
      r.2.point.HonestAt (r.2.key b.signer) r.2.horizon → ∃ j', EmittedAt r b j' := by
    intro v j q hj hp b hb hbh
    obtain ⟨-, u, hu⟩ := readPooled_iff.mp hp b (Finset.mem_union_right _ hb)
    have hτ : r.2.cutTime (j + 1) ≤ r.2.horizon := by
      have hv' : r.2.ExecutionValid := hv
      simp only [Model.Run.cutTime, List.getElem?_eq_getElem hj]
      exact (hv'.in_horizon _ (List.getElem_mem hj)).2
    obtain ⟨j', -, he⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hj) hu
      fun hf => hbh (r.2.faultyAt_mono hτ hf)
    exact ⟨j', he⟩
  obtain ⟨b, hb₁, hb₂⟩ := quorums_share_ballot (optimisticSupporters q₁ x₁)
    (optimisticSupporters q₂ x₂)
    (Extends q₁.frame x₁ ·) (Extends q₂.frame x₂ ·) C F _ (fun b hb => (hXs b hb).2)
    (fun b hb => (hYs b hb).2)
    (fun i hi => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
      exact seat hp₁ hqs₁ b (hXs b hb).1)
    (fun i hi => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
      exact seat hp₂ (hqs₂.trans hs.symm) b (hYs b hb).1)
    (by rw [hcard, min_comm])
    (by
      rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      exact committeeHonestHalf_iff.mp hF l₁.slot hσ hH)
    hX hY
    (fun a ha b hb hab haF => by
      have haC : a.signer ∈ C := seat hp₁ hqs₁ a (hXs a ha).1
      have hah : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := by
        by_contra h
        exact haF (Finset.mem_filter.mpr ⟨haC, h⟩)
      obtain ⟨ja, hea⟩ := hHon hj₁ hp₁ a (hXs a ha).1 hah
      obtain ⟨jb, heb⟩ := hHon hj₂ hp₂ b (hYs b hb).1 (hab ▸ hah)
      have has : a.slot = l₁.slot :=
        ((readPooled_iff.mp hp₁ a (Finset.mem_union_right _ (hXs a ha).1)).1).trans hqs₁
      have hbs : b.slot = l₁.slot :=
        ((readPooled_iff.mp hp₂ b (Finset.mem_union_right _ (hYs b hb).1)).1).trans
          (hqs₂.trans hs.symm)
      exact honestEmitsOnce_iff.mp hE a b ja jb hea heb hab (has.trans hbs.symm))
  exact nodesComparable_of_common hv hnc
    (runExtends_trans hx₁ (runExtends_of_tally hv hj₁ hv₁ hq₁ hb₁))
    (runExtends_trans hx₂ (runExtends_of_tally hv hj₂ hv₂ hq₂ hb₂))

/-! ### The relay of regular reads, from the network service -/

/-- **`RegularRelayed` holds under the network service** (F2's `regular_supporters_relayed'`,
from `head_held_before_freeze`). -/
theorem regularRelayed_of_netService (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) : RegularRelayed r g z := by
  rw [regularRelayed_iff]
  intro v₁ i₁ q₁ v₂ i₂ q₂ s x₁ x₂ h₁ h₂ hg hsz
  obtain ⟨-, hh₁, hq₁, hk₁, hs₁, -⟩ := regularRead_iff.mp h₁
  obtain ⟨-, hh₂, hq₂, hk₂, hs₂, -⟩ := regularRead_iff.mp h₂
  exact fun a ha => holdsOrEquivocates_iff.mpr
    (regular_supporters_relayed' hv hnet hq₁ hk₁ hs₁ hh₁ hq₂ hk₂ hs₂ hh₂ hg hsz a ha)

/-- **`OptimisticRelayed` holds under the network service** (F2's
`optimistic_supporters_relayed'`). -/
theorem optimisticRelayed_of_netService (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) : OptimisticRelayed r g z := by
  rw [optimisticRelayed_iff]
  intro v₁ i₁ q₁ v₂ i₂ q₂ s x₂ hl₁ hh₁ hq₁ hk₁ hs₁ h₂ hg hsz
  obtain ⟨-, hh₂, hq₂, hk₂, hs₂, -⟩ := regularRead_iff.mp h₂
  exact fun a ha => holdsOrEquivocates_iff.mpr
    (optimistic_supporters_relayed' hv hnet hl₁ hh₁ hq₁ hk₁ hs₁ hq₂ hk₂ hs₂ hh₂ hg hsz a ha)

/-! ### Same-slot comparability of the joint locks -/

/-- **Source locks of one slot are comparable** when the slot's relay deadline is within the
service horizon. Each lock lies below the confirmation of its writing read; each pair of reads,
regular or optimistic, gives comparable locks (`regular_written_comparable`,
`optimistic_regular_comparable`, `optimistic_optimistic_comparable`; two optimistic writers write
fast locks, which are joint locks). The floor `σ` starts after the GST. The locks may be held,
and their regular reads made, after `z`. -/
theorem sourceLocks_sameSlot (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} {σ : Nat} (hR : RegularRelayed r g z)
    (hO : OptimisticRelayed r g z) (hF : CommitteeHonestHalf r σ) (hE : HonestEmitsOnce r)
    (hg : g ≤ 4 * r.1.ΔAC * σ) :
    ∀ l₁ n₁ l₂ n₂, SourceLock r σ l₁ n₁ → SourceLock r σ l₂ n₂ → l₁.slot = l₂.slot →
      4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z → NodesComparable r l₁.target l₂.target := by
  intro l₁ n₁ l₂ n₂ h₁ h₂ hs hsz
  have hgl : g ≤ 4 * r.1.ΔAC * l₁.slot := by
    have hσ : (σ : Time) ≤ l₁.slot := by exact_mod_cast h₁.slot_ge
    have hΔ : (0 : Time) ≤ 4 * r.1.ΔAC := Int.mul_nonneg (by decide) r.1.ΔAC_pos.le
    exact hg.trans (mul_le_mul_of_nonneg_left hσ hΔ)
  obtain ⟨v₁, j₁, q₁, x₁, hw₁, hko₁⟩ := sourceLock_writer hv h₁
  obtain ⟨v₂, j₂, q₂, x₂, hw₂, hko₂⟩ := sourceLock_writer hv h₂
  have kind : ∀ {l n v j q x}, WrittenBy r l n v j q x →
      q.kind = .regular ∨ q.kind = .optimistic := by
    intro l n v j q x hw
    rcases Compat.confirms_iff.mp (writtenBy_iff.mp hw).2.2.2.2.2.2.1 with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  rcases kind hw₁ with hk₁ | hk₁ <;> rcases kind hw₂ with hk₂ | hk₂
  · exact regular_written_comparable hv hnc hR hw₁ hw₂ hk₁ hk₂ hs hgl hsz
  · exact nodesComparable_iff.mpr (nodesComparable_iff.mp
      (optimistic_regular_comparable hv hnc hO hw₂ hw₁ hk₂ hk₁ hs.symm (hs ▸ hgl)
        (hs ▸ hsz))).symm
  · exact optimistic_regular_comparable hv hnc hO hw₁ hw₂ hk₁ hk₂ hs hgl hsz
  · exact optimistic_optimistic_comparable hv hnc hF hE hw₁ hw₂ hk₁ hk₂ hs h₁.slot_ge
      (jointLock_slot_le_horizon hv (h₁.joint_of_fast (hko₁ hk₁)))

/-- **Joint locks of one slot are comparable** (`sourceLocks_sameSlot` on joint locks). -/
theorem jointLocks_sameSlot (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} {σ : Nat} (hR : RegularRelayed r g z)
    (hO : OptimisticRelayed r g z) (hF : CommitteeHonestHalf r σ) (hE : HonestEmitsOnce r)
    (hg : g ≤ 4 * r.1.ΔAC * σ) :
    ∀ l₁ n₁ l₂ n₂, JointLock r σ l₁ n₁ → JointLock r σ l₂ n₂ → l₁.slot = l₂.slot →
      4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z → NodesComparable r l₁.target l₂.target :=
  fun l₁ n₁ l₂ n₂ h₁ h₂ => sourceLocks_sameSlot hv hnc hR hO hF hE hg l₁ n₁ l₂ n₂ (Or.inl h₁)
    (Or.inl h₂)

/-- **The same at the beacon level** (Joint's same-slot input, with the deadline premise). -/
theorem jointLocks_sameSlot_roots (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} {σ : Nat} (hR : RegularRelayed r g z)
    (hO : OptimisticRelayed r g z) (hF : CommitteeHonestHalf r σ) (hE : HonestEmitsOnce r)
    (hg : g ≤ 4 * r.1.ΔAC * σ) :
    ∀ l₁ n₁ l₂ n₂, JointLock r σ l₁ n₁ → JointLock r σ l₂ n₂ → l₁.slot = l₂.slot →
      4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z →
      RootsComparable r l₁.target.root l₂.target.root := by
  intro l₁ n₁ l₂ n₂ h₁ h₂ hs hsz
  have hC := refinedCountedBefore_iff.mp (refinedCountedBefore_of_run hv hF)
  exact rootsComparable_of_nodesComparable hv hnc (hC l₁ n₁ h₁).1 (hC l₂ n₂ h₂).1
    (jointLocks_sameSlot hv hnc hR hO hF hE hg l₁ n₁ l₂ n₂ h₁ h₂ hs hsz)

end Consensus.EpbsGoldilocks

end
