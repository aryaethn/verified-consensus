module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Inv
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Highest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Walk
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks

public section

/-! # Goldilocks AC: the live locks, the anchor and the record (A0.4 (a), (b), (f), A0.5)

Under the lock invariant (`LockInv`) every live lock block is the viable ancestor of a stored
lock block, so it is a candidate of `viable_ancestor` (viable or at or below `F`) and an
ancestor of the record's block, which is then in the tree: the live lock blocks lie on one
chain with `F`, the anchor (the deepest of them) extends each, and the effective record
extends each. -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type} {U : Set (Blk sp.n FGP)}

/-- A live lock block is the viable ancestor of the block of a stored live lock. -/
theorem mem_liveLockBlocks {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {L : Set Lock} {t : Time}
    {B : Blk sp.n FGP} (hB : B ∈ liveLockBlocks sp L Φ t) :
    ∃ l ∈ L, ∃ B₀ ∈ Φ.tree, B₀.root = l.block ∧ l.LiveAt sp t ∧
      B = Φ.viableAncestor B₀ := by
  obtain ⟨hBt, l', ⟨l, hl, B₀, hB₀, hB₀r, hlive, rfl⟩, hr⟩ := hB
  exact ⟨l, hl, B₀, hB₀, hB₀r, hlive,
    hΦ.coherent.1 hBt (viableAncestor_anc hΦ hB₀).1 hr.symm⟩

/-- Under the lock invariant, the effective record extends every live lock block. -/
theorem LockInv.liveBlock_anc (hU : Coherent U) {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    (hΦU : Φ.tree ⊆ U) {A : ACState sp.n} (h : LockInv U A Φ) {t : Time} {B : Blk sp.n FGP}
    (hB : B ∈ liveLockBlocks sp A.locks Φ t) :
    ∃ E ∈ Φ.tree, E.root = A.latestConfirmed ∧ Φ.Anc B E := by
  obtain ⟨E, hE, hEr, hEt, hlE⟩ := lockInv_iff.1 h
  obtain ⟨l, hl, B₀, hB₀, hB₀r, -, rfl⟩ := mem_liveLockBlocks hΦ hB
  obtain ⟨hvt, hva⟩ := viableAncestor_anc hΦ hB₀
  have hBE : Anc U (Φ.viableAncestor B₀) E := (Anc.mono hΦU hva).trans (hlE l hl B₀ (hΦU hB₀) hB₀r)
  have hEt' := hEt ((Anc.mono hΦU (hΦ.rooted.2 _ hvt)).trans hBE)
  exact ⟨E, hEt', hEr, ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hvt hBE hEt'⟩

/-- Under the lock invariant, the live lock blocks lie on one chain. -/
theorem LockInv.liveBlocks_chain (hU : Coherent U) {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    (hΦU : Φ.tree ⊆ U) {A : ACState sp.n} (h : LockInv U A Φ) {t : Time} :
    ∀ B ∈ liveLockBlocks sp A.locks Φ t, ∀ C ∈ liveLockBlocks sp A.locks Φ t,
      Compatible Φ.tree B C := by
  intro B hB C hC
  obtain ⟨E, hE, hEr, hBE⟩ := h.liveBlock_anc hU hΦ hΦU hB
  obtain ⟨E', hE', hE'r, hCE⟩ := h.liveBlock_anc hU hΦ hΦU hC
  obtain rfl : E = E' := hΦ.coherent.1 hE hE' (hEr.trans hE'r.symm)
  exact anc_total hΦ.coherent hBE hCE

/-- In a chain of blocks of the tree, the deepest block extends every block. -/
theorem anc_deepest {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {S : Set (Blk sp.n FGP)}
    (hS : S ⊆ Φ.tree) (hch : ∀ B ∈ S, ∀ C ∈ S, Compatible Φ.tree B C) {D : Blk sp.n FGP}
    (hD : deepest Φ S = some D) : ∀ X ∈ S, Φ.Anc X D := by
  intro X hX
  have hD' := deepest_mem hD
  refine (hch X hX D hD'.1).elim id fun hDX => ?_
  by_cases hne : D = X
  · exact hne ▸ Relation.ReflTransGen.refl
  · rcases hD'.2 X hX (Ne.symm hne) with h | ⟨h, -⟩ <;>
      have := depth_lt_of_anc hΦ hDX hne (hS hX) <;> omega

/-- The unlock target extends every ancestor in the tree with few opponents. -/
theorem anc_unlockTarget_of_few {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {V : View sp.n} {s : Int}
    {X B : Blk sp.n FGP} (hX : X ∈ Φ.tree) (h : Φ.Anc X B)
    (hf : 2 * (opponents sp Φ V s X).ncard < sp.committeeSize) :
    Φ.Anc X (unlockTarget sp Φ V s B) := by
  obtain ⟨D, hD⟩ := exists_deepest hΦ
    (S := {Y | Y ∈ Φ.tree ∧ Φ.Anc Y B ∧ 2 * (opponents sp Φ V s Y).ncard < sp.committeeSize})
    (fun _ hY => hY.1) ⟨X, hX, h, hf⟩
  unfold unlockTarget
  rw [hD]
  exact anc_deepest hΦ (fun _ hY => hY.1)
    (fun _ ha _ hb => anc_total hΦ.coherent ha.2.1 hb.2.1) hD X ⟨hX, h, hf⟩

/-- **The anchor.** When the live lock blocks lie on one chain, the anchor is in the tree and
extends every live lock block and `F`. -/
theorem anc_getAnchor {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {A : ACState sp.n} {t : Time}
    (hch : ∀ B ∈ liveLockBlocks sp A.locks Φ t, ∀ C ∈ liveLockBlocks sp A.locks Φ t,
      Compatible Φ.tree B C) :
    getAnchor sp A Φ t ∈ Φ.tree ∧
      ∀ X ∈ liveLockBlocks sp A.locks Φ t ∪ {Φ.F}, Φ.Anc X (getAnchor sp A Φ t) := by
  have hS : liveLockBlocks sp A.locks Φ t ∪ {Φ.F} ⊆ Φ.tree := by
    rintro X (hX | hX)
    · exact hX.1
    · exact (Set.mem_singleton_iff.1 hX) ▸ hΦ.rooted.1
  have hfc : ∀ B ∈ liveLockBlocks sp A.locks Φ t, Compatible Φ.tree B Φ.F := fun B hB =>
    compatible_F hΦ hB.1
  have hch' : ∀ B ∈ liveLockBlocks sp A.locks Φ t ∪ {Φ.F},
      ∀ C ∈ liveLockBlocks sp A.locks Φ t ∪ {Φ.F}, Compatible Φ.tree B C := by
    rintro B (hB | hB) C (hC | hC)
    · exact hch B hB C hC
    · exact (Set.mem_singleton_iff.1 hC) ▸ hfc B hB
    · exact (Set.mem_singleton_iff.1 hB) ▸ (hfc C hC).symm
    · rw [Set.mem_singleton_iff.1 hB, Set.mem_singleton_iff.1 hC]
      exact Or.inl Relation.ReflTransGen.refl
  obtain ⟨D, hD⟩ := exists_deepest hΦ hS ⟨Φ.F, Or.inr rfl⟩
  have hA : getAnchor sp A Φ t = D := by
    rw [getAnchor_eq_deepest_union hΦ, hD]
    rfl
  rw [hA]
  exact ⟨hS (deepest_mem hD).1, anc_deepest hΦ hS hch' hD⟩

variable (sp)

/-- **A0.4 (f).** -/
theorem candidates_chain : CandidatesChain sp := by
  intro FGP x U hU A Φ t₀ hr t
  obtain ⟨⟨hΦ, hΦU⟩, -, h⟩ := lockInv_of_reachable hU (voteStart_initial _) hr
  have hsub : toFGCandidates sp A Φ t ⊆ liveLockBlocks sp A.locks Φ t := by
    rintro B ⟨hB, l, hl, hlb, -⟩
    exact ⟨hB.1, l, hl, hlb⟩
  exact ⟨fun B hB C hC => h.liveBlocks_chain hU hΦ hΦU B (hsub hB) C (hsub hC),
    fun B hB => (anc_getAnchor hΦ (h.liveBlocks_chain hU hΦ hΦU)).2 B (Or.inl (hsub hB))⟩

/-- **A0.5.** -/
theorem lock_to_tip : LockToTip sp := by
  intro FGP x U hU A Φ t₀ hr t B hB
  obtain ⟨⟨hΦ, hΦU⟩, -, h⟩ := lockInv_of_reachable hU (voteStart_initial _) hr
  obtain ⟨E, hE, hEr, hBE⟩ := h.liveBlock_anc hU hΦ hΦU hB
  have : lookup Φ A.latestConfirmed = some E := by
    rw [← hEr]
    cases hl : lookup Φ E.root with
    | none => exact absurd ⟨E, hE, rfl⟩ (lookup_eq_none hl)
    | some E' => exact congrArg some (hΦ.coherent.1 (lookup_eq_some hl).1 hE (lookup_eq_some hl).2)
  rw [this]
  exact hBE

end Consensus.Goldilocks.AC

end
