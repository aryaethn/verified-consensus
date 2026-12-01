module
public import ConsensusLean.ProtocolBlocks.Lemmas.AC.Start
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Premises
public import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
public import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
public import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry
public import Mathlib.Order.Preorder.Finite

public section

/-! # Goldilocks AC: shared helpers for the AC proofs

Blocks by root (`lookup`, `InTree`, `AncR`), ancestry in a frame, and the extended time line.
The viable ancestor of claims G0.4 (frame) (`viableAncestor_spec`, `viableAncestor_self`, for
every AC payload type) is proved here: `Lemmas.Common` cannot import `Spec.Frame`. A successful
optimistic selection is guarded by its slot and time and picks a block of the tree
(`optimisticSelect_guard`, `optimisticSelect_mem_tree`). -/

namespace Consensus.Goldilocks.AC

variable {n : Nat} {FGP : Type} {ACP : Type}

/-- The characterisation of a start up to the vote permission (`VoteStart`,
`Milestones/Spec/AC/Premises`). The AC invariants of the initial state that do not read `mayVote`
hold at every such start. -/
theorem voteStart_iff {g : Nat} {s : ACState n} :
    VoteStart g s ↔ ∃ m, s = { ACState.initial g with mayVote := m } :=
  Iff.rfl

/-- The pools of a start up to the vote permission are empty. -/
theorem VoteStart.pool {g : Nat} {s : ACState n} (h : VoteStart g s) (σ : Nat) :
    s.pool σ = [] := by
  obtain ⟨m, rfl⟩ := h
  rfl

/-- F.2 (b) for blocks of the AC (`Anc.total`). -/
theorem anc_total {S : Set (Blk n FGP)} {A A' C : Blk n FGP} (hS : Coherent S)
    (h : Anc S A C) (h' : Anc S A' C) : Anc S A A' ∨ Anc S A' A :=
  h.total hS h'

/-- `viableAncestor B` is an ancestor of `B` in the tree, in any frame. -/
theorem anc_viableAncestor (Φ : Frm n FGP) (B : Blk n FGP) : Φ.Anc (Φ.viableAncestor B) B := by
  classical
  unfold Frame.viableAncestor
  split_ifs with h
  · exact h.choose_spec.1
  · exact Relation.ReflTransGen.refl

/-- The viable ancestor of a block of a well-formed frame is in the tree, below the block. -/
theorem viableAncestor_anc {Φ : Frm n FGP} (hΦ : FrameOK Φ) {B : Blk n FGP} (hB : B ∈ Φ.tree) :
    Φ.viableAncestor B ∈ Φ.tree ∧ Φ.Anc (Φ.viableAncestor B) B := by
  have _ := hΦ
  have ha := anc_viableAncestor Φ B
  exact ⟨mem_of_anc ha hB, ha⟩

open Classical in
theorem lookup_eq_some {Φ : Frm n FGP} {r : Nat} {H : Blk n FGP} (h : lookup Φ r = some H) :
    H ∈ Φ.tree ∧ H.root = r := by
  unfold lookup at h
  split_ifs at h with hr
  cases h
  exact hr.choose_spec

open Classical in
theorem lookup_eq_none {Φ : Frm n FGP} {r : Nat} (h : lookup Φ r = none) : ¬ InTree Φ r := by
  unfold lookup at h
  split_ifs at h with hr
  exact hr

/-- A resolved vote (finite resolution time) has its head in the tree. -/
theorem inTree_of_resolutionTime_ne_top {A : ACState n} {Φ : Frm n FGP} {v : Vote n}
    (h : resolutionTime A Φ v ≠ ⊤) : InTree Φ v.head := by
  unfold resolutionTime at h
  split at h
  · exact absurd rfl h
  · rename_i H hH
    obtain ⟨hm, hr⟩ := lookup_eq_some hH
    exact ⟨H, hm, hr⟩

/-- In a rooted frame, every block of the tree is compatible with `Φ.F`. -/
theorem compatible_F {Φ : Frm n FGP} (hΦ : FrameOK Φ) {H : Blk n FGP} (hH : H ∈ Φ.tree) :
    Compatible Φ.tree H Φ.F :=
  Or.inr (hΦ.rooted.2 H hH)

section Optimistic

variable {sp : ACParams}

open Classical in
/-- A successful optimistic selection is made by a joined node. -/
theorem optimisticSelect_joined {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time}
    {B : Blk sp.n FGP} (h : optimisticSelect sp A Φ t = some B) : joined sp A t := by
  unfold optimisticSelect at h
  dsimp only at h
  split_ifs at h with hc
  simp_all only [not_or, not_not, not_le, Bool.not_eq_false]

open Classical in
/-- A successful optimistic selection has a nonzero slot. -/
theorem optimisticSelect_slot_ne_zero {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time}
    {B : Blk sp.n FGP} (h : optimisticSelect sp A Φ t = some B) : sp.slot t ≠ 0 := by
  unfold optimisticSelect at h
  dsimp only at h
  split_ifs at h with hc
  simp only [not_or, not_not, not_le, Bool.not_eq_false] at hc
  exact hc.2.1

open Classical in
/-- A successful optimistic selection precedes its slot's early cutoff. -/
theorem optimisticSelect_time_lt {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time}
    {B : Blk sp.n FGP} (h : optimisticSelect sp A Φ t = some B) :
    t < sp.ts (sp.slot t) + 2 * sp.Δ := by
  unfold optimisticSelect at h
  dsimp only at h
  split_ifs at h with hc
  simp_all only [not_or, not_not, not_le, Bool.not_eq_false]

open Classical in
/-- A successful optimistic selection requires optimistic confirmation to be enabled. -/
theorem optimisticSelect_optimistic {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time}
    {B : Blk sp.n FGP} (h : optimisticSelect sp A Φ t = some B) : sp.optimistic = true := by
  unfold optimisticSelect at h
  dsimp only at h
  split_ifs at h with hc
  simp_all only [not_or, not_not, not_le, Bool.not_eq_false]

/-- A successful optimistic selection at `t` is made by a joined node, in a slot `slot(t) > 0`,
before `t_{slot(t)} + 2Δ`, with optimistic confirmation enabled. -/
theorem optimisticSelect_guard {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time}
    {B : Blk sp.n FGP} (h : optimisticSelect sp A Φ t = some B) :
    joined sp A t ∧ sp.slot t ≠ 0 ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ ∧
      sp.optimistic = true :=
  ⟨optimisticSelect_joined h, optimisticSelect_slot_ne_zero h,
    optimisticSelect_time_lt h, optimisticSelect_optimistic h⟩

open Classical in
/-- The block of a successful optimistic selection is in the frame's tree. -/
theorem optimisticSelect_mem_tree {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time}
    {B : Blk sp.n FGP} (h : optimisticSelect sp A Φ t = some B) : B ∈ Φ.tree := by
  unfold optimisticSelect at h
  dsimp only at h
  split_ifs at h
  exact (deepest_mem h).1.1

open Classical in
/-- A block an optimistic check selects passes the three-quarter test of the check's slot. -/
theorem optimisticSelect_pass {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} {B : Blk sp.n FGP} (h : optimisticSelect sp A Φ t = some B) :
    3 * sp.committeeSize ≤ 4 * (optimisticVoters sp A Φ (sp.slot t) B).ncard := by
  unfold optimisticSelect at h
  dsimp only at h
  split_ifs at h
  exact (deepest_mem h).1.2.1

open Classical in
/-- A successful optimistic selection does not conflict with the current lock. -/
theorem optimisticSelect_not_conflicts {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} {B : Blk sp.n FGP} (h : optimisticSelect sp A Φ t = some B) :
    ¬ conflictsWithLock sp A.locks Φ t B := by
  unfold optimisticSelect at h
  dsimp only at h
  split_ifs at h
  exact (deepest_mem h).1.2.2

end Optimistic

end Consensus.Goldilocks.AC

end
