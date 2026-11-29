module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ToFG.Stable
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation.Specific
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation.Stable
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.OnTick.Specific
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Proposal.Specific
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields

public section

/-! # Goldilocks AC: the stored locks sit below the record

The invariant behind A0.4 (a), (b), (f) and A0.5: at a reachable state with frame `Φ` inside
`U`, the stored record `latest_confirmed` names a block `E` of `U`, the block of every stored
lock is an ancestor of `E` inside `U`, and `E` is in the tree whenever it extends `Φ.F`. The lock
functions only move locks back; a new lock is on an ancestor of the block that the record then
names, and that block does not conflict with any live lock, so a live lock that the record
leaves behind would put the old record, and with it the new block, below it. Frame steps keep
the invariant, since a block that extends the new `Φ.F` stays in the tree. -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-- **The lock invariant** of a state `A` with frame `Φ` inside `U`. -/
def LockInv (U : Set (Blk sp.n FGP)) (A : ACState sp.n) (Φ : Frm sp.n FGP) : Prop :=
  ∃ E ∈ U, E.root = A.latestConfirmed ∧ (Anc U Φ.F E → E ∈ Φ.tree) ∧
    ∀ l ∈ A.locks, ∀ X ∈ U, X.root = l.block → Anc U X E

variable {U : Set (Blk sp.n FGP)}

theorem lockInv_iff {A : ACState sp.n} {Φ : Frm sp.n FGP} :
    LockInv U A Φ ↔ ∃ E ∈ U, E.root = A.latestConfirmed ∧ (Anc U Φ.F E → E ∈ Φ.tree) ∧
      ∀ l ∈ A.locks, ∀ X ∈ U, X.root = l.block → Anc U X E :=
  Iff.rfl

/-- Locks that move back stay below the record. -/
theorem LockInv.movesBack (hU : Coherent U) {Φ : Frm sp.n FGP} (hΦU : Φ.tree ⊆ U)
    {A A' : ACState sp.n} (h : LockInv U A Φ) (hm : MovesBack sp Φ A.locks A'.locks)
    (hl : A'.latestConfirmed = A.latestConfirmed) : LockInv U A' Φ := by
  obtain ⟨E, hE, hEr, hEt, hlE⟩ := h
  refine ⟨E, hE, hEr.trans hl.symm, hEt, fun l' hl' X hX hXr => ?_⟩
  obtain ⟨l, hl, -, -, -, B, hB, hBr, B', hB', hB'r, hA⟩ := hm l' hl'
  obtain rfl : X = B' := hU.1 hX (hΦU hB') (hXr.trans hB'r.symm)
  exact (Anc.mono hΦU hA).trans (hlE l hl B (hΦU hB) hBr)

/-- A conflicting member of a chain of live lock blocks witnesses a lock conflict. -/
private theorem conflictsWithLock_of_mem {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    {L : Set Lock} {t : Time}
    (hch : ∀ B ∈ liveLockBlocks sp L Φ t, ∀ D ∈ liveLockBlocks sp L Φ t,
      Compatible Φ.tree B D) {C B : Blk sp.n FGP}
    (hB : B ∈ liveLockBlocks sp L Φ t) (hCB : ¬ Compatible Φ.tree C B) :
    conflictsWithLock sp L Φ t C := by
  obtain ⟨D, hD⟩ := exists_deepest hΦ (fun _ h => h.1) ⟨B, hB⟩
  have hd := deepest_mem hD
  have hBD : Φ.Anc B D := by
    rcases hch B hB D hd.1 with h | h
    · exact h
    · by_cases he : D = B
      · exact he ▸ Relation.ReflTransGen.refl
      · have hlt := depth_lt_of_anc hΦ h he hB.1
        rcases hd.2 B hB (Ne.symm he) with hb | ⟨hb, -⟩ <;> omega
  refine ⟨D, hD, fun hc => hCB ?_⟩
  rcases hc with hCD | hDC
  · exact anc_total hΦ.coherent hCD hBD
  · exact Or.inr (hBD.trans hDC)

open Classical in
/-- **New locks below a new record.** The record moves to `C` (unless `C` is below it), and the
stored locks become the live locks of the old ones with new ones on ancestors of `C`; when `C` is
in the tree and conflicts with no live lock, the invariant holds after. -/
theorem LockInv.addLocks (hU : Coherent U) {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    (hΦU : Φ.tree ⊆ U) {A A' : ACState sp.n} (h : LockInv U A Φ) {t : Time} {s : Nat}
    {N : Set (Nat × Bool × Nat)} {C : Blk sp.n FGP} (hC : C ∈ Φ.tree)
    (hconf : ¬ conflictsWithLock sp A.locks Φ t C)
    (hlocks : A'.locks = AC.addLocks sp A.locks Φ t s N)
    (hN : ∀ p ∈ N, ∃ Y ∈ Φ.tree, Y.root = p.1 ∧ Φ.Anc Y C)
    (hrec : A'.latestConfirmed =
      if AncR Φ C A.latestConfirmed then A.latestConfirmed else C.root) :
    LockInv U A' Φ := by
  have hchain : ∀ B ∈ liveLockBlocks sp A.locks Φ t,
      ∀ D ∈ liveLockBlocks sp A.locks Φ t, Compatible Φ.tree B D := by
    obtain ⟨E, hE, hEr, hEt, hlE⟩ := h
    have below : ∀ B ∈ liveLockBlocks sp A.locks Φ t, Anc U B E := by
      rintro B ⟨hB, l', ⟨l, hl, B₀, hB₀, hB₀r, -, rfl⟩, hBr⟩
      obtain ⟨hvt, hva⟩ := viableAncestor_anc hΦ hB₀
      obtain rfl : B = Φ.viableAncestor B₀ := hΦ.coherent.1 hB hvt hBr.symm
      exact (Anc.mono hΦU hva).trans (hlE l hl B₀ (hΦU hB₀) hB₀r)
    intro B hB D hD
    have hEt' := hEt ((Anc.mono hΦU (hΦ.rooted.2 B hB.1)).trans (below B hB))
    exact anc_total hΦ.coherent
      (anc_tree_of_anc_U hU hΦ hΦU hB.1 (below B hB) hEt')
      (anc_tree_of_anc_U hU hΦ hΦU hD.1 (below D hD) hEt')
  obtain ⟨E, hE, hEr, hEt, hlE⟩ := h
  -- a lock of the new set: the live lock of an old one, or of a new one
  have key : ∀ l' ∈ A'.locks, ∀ X ∈ U, X.root = l'.block →
      X ∈ Φ.tree ∧ ((X ∈ liveLockBlocks sp A.locks Φ t ∧ Anc U X E) ∨ Φ.Anc X C) := by
    intro l' hl' X hX hXr
    rw [hlocks] at hl'
    obtain ⟨l, hl, B, hB, hBr, hlive, rfl⟩ := hl'
    obtain ⟨hvt, hva⟩ := viableAncestor_anc hΦ hB
    obtain rfl : X = Φ.viableAncestor B := hU.1 hX (hΦU hvt) hXr
    refine ⟨hvt, ?_⟩
    rcases hl with hl | ⟨p, hp, rfl⟩
    · exact Or.inl ⟨⟨hvt, _, ⟨l, hl, B, hB, hBr, hlive, rfl⟩, rfl⟩,
        (Anc.mono hΦU hva).trans (hlE l hl B (hΦU hB) hBr)⟩
    · obtain ⟨Y, hY, hYr, hYC⟩ := hN p hp
      obtain rfl : B = Y := hΦ.coherent.1 hB hY (hBr.trans hYr.symm)
      exact Or.inr (hva.trans hYC)
  by_cases hA : AncR Φ C A.latestConfirmed
  · simp only [hA, ↓reduceIte] at hrec
    obtain ⟨R, hR, hRr, hCR⟩ := hA
    obtain rfl : R = E := hU.1 (hΦU hR) hE (hRr.trans hEr.symm)
    refine ⟨R, hE, hEr.trans hrec.symm, hEt, fun l' hl' X hX hXr => ?_⟩
    obtain ⟨-, (⟨-, hYE⟩ | hYC)⟩ := key l' hl' X hX hXr
    · exact hYE
    · exact Anc.mono hΦU (hYC.trans hCR)
  · simp only [hA, ↓reduceIte] at hrec
    refine ⟨C, hΦU hC, hrec.symm, fun _ => hC, fun l' hl' X hX hXr => ?_⟩
    obtain ⟨hY, (⟨hYl, hYE⟩ | hYC)⟩ := key l' hl' X hX hXr
    · -- `C` is compatible with the live lock block `X`
      have hcomp : Compatible Φ.tree C X := by
        by_contra hnc
        exact hconf (conflictsWithLock_of_mem hΦ hchain hYl hnc)
      rcases hcomp with hCY | hYC
      · -- `C ⪯ X ⪯ E`: then `E` is in the tree and the record does not move
        exfalso
        have hEt' : E ∈ Φ.tree := hEt ((Anc.mono hΦU (hΦ.rooted.2 X hY)).trans hYE)
        exact hA ⟨E, hEt', hEr, hCY.trans (anc_tree_of_anc_U hU hΦ hΦU hY hYE hEt')⟩
      · exact Anc.mono hΦU hYC
    · exact Anc.mono hΦU hYC

/-- **New locks below a live lock, the record kept.** When every new lock is on a block below a
live lock block, and the record does not move, the invariant holds after: the live lock blocks are
below the record. -/
theorem LockInv.addLocks_below (hU : Coherent U) {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    (hΦU : Φ.tree ⊆ U) {A A' : ACState sp.n} (h : LockInv U A Φ) {t : Time} {s : Nat}
    {N : Set (Nat × Bool × Nat)} (hlocks : A'.locks = AC.addLocks sp A.locks Φ t s N)
    (hN : ∀ p ∈ N, ∃ Y ∈ Φ.tree, Y.root = p.1 ∧
      ∃ L ∈ liveLockBlocks sp A.locks Φ t, Φ.Anc Y L)
    (hrec : A'.latestConfirmed = A.latestConfirmed) : LockInv U A' Φ := by
  obtain ⟨E, hE, hEr, hEt, hlE⟩ := h
  have hLE : ∀ L ∈ liveLockBlocks sp A.locks Φ t, Anc U L E := by
    rintro L ⟨hL, l', ⟨l, hl, B, hB, hBr, -, rfl⟩, hLr⟩
    obtain ⟨hvt, hva⟩ := viableAncestor_anc hΦ hB
    obtain rfl : L = Φ.viableAncestor B := hΦ.coherent.1 hL hvt hLr.symm
    exact (Anc.mono hΦU hva).trans (hlE l hl B (hΦU hB) hBr)
  refine ⟨E, hE, hEr.trans hrec.symm, hEt, fun l' hl' X hX hXr => ?_⟩
  rw [hlocks] at hl'
  obtain ⟨l, hl, B, hB, hBr, -, rfl⟩ := hl'
  obtain ⟨hvt, hva⟩ := viableAncestor_anc hΦ hB
  obtain rfl : X = Φ.viableAncestor B := hU.1 hX (hΦU hvt) hXr
  rcases hl with hl | ⟨p, hp, rfl⟩
  · exact (Anc.mono hΦU hva).trans (hlE l hl B (hΦU hB) hBr)
  · obtain ⟨Y, hY, hYr, L, hL, hYL⟩ := hN p hp
    obtain rfl : B = Y := hΦ.coherent.1 hB hY (hBr.trans hYr.symm)
    exact (Anc.mono hΦU (hva.trans hYL)).trans (hLE L hL)

/-! ### Each AC function keeps the invariant -/

theorem LockInv.of_eq {Φ : Frm sp.n FGP} {A A' : ACState sp.n} (h : LockInv U A Φ)
    (hl : A'.locks = A.locks) (hr : A'.latestConfirmed = A.latestConfirmed) : LockInv U A' Φ := by
  obtain ⟨E, hE, hEr, hEt, hlE⟩ := h
  exact ⟨E, hE, hEr.trans hr.symm, hEt, hl ▸ hlE⟩

variable (hU : Coherent U) {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ U)
include hU hΦ hΦU

theorem LockInv.unlock {A : ACState sp.n} (h : LockInv U A Φ) (t : Time) (s : Int)
    (V : View sp.n) : LockInv U { A with locks := AC.unlock sp A.locks Φ t s V } Φ :=
  h.movesBack hU hΦU (((locks_move_back sp) FGP Φ A.locks t hΦ).2.2 s V) rfl

open Classical in
theorem LockInv.optimistic {A : ACState sp.n} (h : LockInv U A Φ) (t : Time) :
    LockInv U (optimisticConfirmation sp A Φ t) Φ := by
  unfold optimisticConfirmation
  rcases hsel : optimisticSelect sp A Φ t with _ | B
  · exact h
  · have hB := hsel
    unfold optimisticSelect at hB
    dsimp only at hB
    split_ifs at hB
    obtain ⟨⟨hBt, -, hconf⟩, -⟩ := deepest_mem hB
    refine h.addLocks hU hΦ hΦU hBt hconf
      (N := {(B.root, true, fastExpiry sp A.locks Φ t (sp.slot t))}) (s := sp.slot t) ?_
      (fun p hp => ⟨B, hBt, by rw [Set.mem_singleton_iff.1 hp], .refl⟩) ?_
    · dsimp only; unfold updateLatestConfirmed; split_ifs <;> rfl
    · dsimp only; unfold updateLatestConfirmed; split_ifs <;> rfl

open Classical in
private theorem LockInv.update {A : ACState sp.n} (h : LockInv U A Φ) (t : Time) (s : Nat) :
    LockInv U (updateConfirmation sp A Φ t s) Φ := by
  rw [updateConfirmation_eq]
  rcases hC : getConfirmation sp A Φ s with _ | C
  · exact h.of_eq rfl rfl
  · dsimp only
    have hCt := (deepest_mem hC).1.1
    -- every new lock is on a block of `C`'s path that conflicts with no live lock
    have hN : ∀ (N : Set (Nat × Bool × Nat)), (∀ p ∈ N, ∃ Y, (Y ∈ confirmationPath sp Φ C ∧
        ¬ conflictsWithLock sp A.locks Φ t Y) ∧ Y.root = p.1) →
        ∀ p ∈ N, ∃ Y ∈ Φ.tree, Y.root = p.1 ∧ Φ.Anc Y C ∧ ¬ conflictsWithLock sp A.locks Φ t Y :=
      fun N hN p hp => by
        obtain ⟨Y, ⟨⟨hYt, -, hYC⟩, hnc⟩, hYr⟩ := hN p hp
        exact ⟨Y, hYt, hYr, hYC, hnc⟩
    split_ifs with hconf
    · -- vetoed: the record stays; a written path block is below the live lock `C` conflicts with
      obtain ⟨L, hL, hCL⟩ := hconf
      have hLm := (deepest_mem hL).1
      refine (h.of_eq (A' := { A with saved := Function.update A.saved s (some C.root) }) rfl rfl
        ).addLocks_below hU hΦ hΦU rfl (fun p hp => ?_) rfl
      have hp' : ∃ Y, (Y ∈ confirmationPath sp Φ C ∧ ¬ conflictsWithLock sp A.locks Φ t Y) ∧
          Y.root = p.1 := by
        rcases hp with ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩ <;> exact ⟨D, (deepest_mem hD).1.1, rfl⟩
      obtain ⟨Y, hYt, hYr, hYC, hnc⟩ :=
        hN {p} (fun q hq => (Set.mem_singleton_iff.1 hq) ▸ hp') p rfl
      refine ⟨Y, hYt, hYr, L, hLm, ?_⟩
      rcases (show Compatible Φ.tree Y L by by_contra h'; exact hnc ⟨L, hL, h'⟩) with hYL | hLY
      · exact hYL
      · exact absurd (Or.inr (hLY.trans hYC)) hCL
    · have hconf' : ¬ conflictsWithLock sp A.locks Φ t C := hconf
      simp only [updateLatestConfirmed_keeps_locks]
      refine (h.of_eq (A' := { A with saved := Function.update A.saved s (some C.root) }) rfl rfl
        ).addLocks hU hΦ hΦU hCt hconf' rfl (fun p hp => ?_) ?_
      · have hp' : ∃ Y, (Y ∈ confirmationPath sp Φ C ∧ ¬ conflictsWithLock sp A.locks Φ t Y) ∧
            Y.root = p.1 := by
          rcases hp with ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩ <;> exact ⟨D, (deepest_mem hD).1.1, rfl⟩
        obtain ⟨Y, hYt, hYr, hYC, -⟩ :=
          hN {p} (fun q hq => (Set.mem_singleton_iff.1 hq) ▸ hp') p rfl
        exact ⟨Y, hYt, hYr, hYC⟩
      · unfold updateLatestConfirmed; split_ifs <;> rfl

private theorem LockInv.tryVote {A : ACState sp.n} (h : LockInv U A Φ) (x : Fin sp.n)
    (t : Time) : LockInv U (AC.tryVote sp x A Φ t).1 Φ := by
  unfold AC.tryVote
  lift_lets
  extract_lets s V A₁ dom H A₂ vote A₃
  have hA₂ : LockInv U A₂ Φ := by
    simp only [A₂, A₁]
    split
    · exact LockInv.of_eq (h.unlock hU hΦ hΦU _ _ _) rfl rfl
    · exact LockInv.of_eq h rfl rfl
  split_ifs with h₁ h₂ h₃
  · exact h
  · exact h
  · simp only [A₃, h₃, ↓reduceIte]
    refine LockInv.optimistic hU hΦ hΦU ?_ _
    exact LockInv.of_eq hA₂ (admitVote_keeps_locks _ _ _).1 (admitVote_keeps_locks _ _ _).2
  · simpa only [A₃, h₃, Bool.false_eq_true, ↓reduceIte] using hA₂

private theorem LockInv.step {A : ACState sp.n} (h : LockInv U A Φ)
    (x : Fin sp.n) (t : Time) (ht : 0 ≤ t) (c : (goldilocksAC sp FGP).Call) :
    LockInv U ((goldilocksAC sp FGP).step x A Φ t c).1 Φ := by
  cases c with
  | tick =>
    change LockInv U (acOnTick sp x A Φ t).1 Φ
    rw [acOnTick_eq_phases]
    dsimp only
    split_ifs
    · exact (h.tryVote hU hΦ hΦU x t).update hU hΦ hΦU _ _
    · exact h.update hU hΦ hΦU _ _
    · exact h.tryVote hU hΦ hΦU x t
    · exact h
    · exact h
  | proposal =>
    change LockInv U (acProposal sp A Φ t).1 Φ
    simpa only [acProposal_state] using h
  | toFG =>
    change LockInv U (acToFG sp A Φ t).1 Φ
    simpa only [acToFG_state] using h
  | message m =>
    exact LockInv.tryVote hU hΦ hΦU (LockInv.optimistic hU hΦ hΦU
      (h.of_eq (admitVote_keeps_locks _ _ _).1 (admitVote_keeps_locks _ _ _).2) _) _ _
  | block B =>
    exact LockInv.tryVote hU hΦ hΦU (LockInv.optimistic hU hΦ hΦU
      (h.of_eq (blockReceipt_keeps_locks _ _ _).1 (blockReceipt_keeps_locks _ _ _).2) _) _ _
  | restart =>
    obtain ⟨-, hl, hr, -⟩ := (restart_state sp) FGP x A Φ t hΦ ht
    exact h.of_eq hl hr

omit hU hΦ hΦU

/-- **The lock invariant at the states reachable from a start up to the vote permission.** -/
theorem lockInv_of_reachable {x : Fin sp.n} (hU : Coherent U)
    {s₀ : ACState sp.n} (h₀ : VoteStart sp.genesisRoot s₀)
    {A : (goldilocksAC sp FGP).State} {Φ : (goldilocksAC sp FGP).Frm} {t₀ : Time}
    (hr : (goldilocksAC sp FGP).ReachableAtFrom s₀ x U A Φ t₀) :
    (goldilocksAC sp FGP).FrameIn U Φ ∧ 0 ≤ t₀ ∧ LockInv U A Φ := by
  induction hr with
  | init Φ hinit hin =>
    obtain ⟨m, rfl⟩ := voteStart_iff.1 h₀
    obtain ⟨htree, hroot, -⟩ := hinit
    have hF : Φ.F ∈ Φ.tree := htree ▸ rfl
    refine ⟨hin, le_rfl, Φ.F, hin.2 hF, hroot, fun _ => hF, fun l hl => ?_⟩
    exact absurd hl (Set.notMem_empty l)
  | step c _ ht hok ih =>
    obtain ⟨hin, ht₀, E, hE, hEr, hEt, hlE⟩ := ih
    obtain ⟨hF, hX⟩ := callOK_retains sp hU hin hok
    refine ⟨hok.1, ht₀.trans ht, LockInv.step hU hok.1.1 hok.1.2 ?_ x _ (ht₀.trans ht) c⟩
    exact ⟨E, hE, hEr, fun h => hX E (hEt (hF.trans h)) h, hlE⟩

private theorem optimistic_blockStamp (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (optimisticConfirmation sp A Φ t).blockStamp = A.blockStamp := by
  unfold optimisticConfirmation
  split
  · rfl
  · rw [updateLatestConfirmed_state]

private theorem update_blockStamp (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) (s : Nat) :
    (updateConfirmation sp A Φ t s).blockStamp = A.blockStamp := by
  rw [updateConfirmation_state]

/-- The duty head of a vote that `try_vote` emits: the walk over the viable vote domain from
the anchor of a state with the lock invariant, whose block stamps are those of the state
`try_vote` leaves. -/
private def EmitOK (U : Set (Blk sp.n FGP)) (Φ : Frm sp.n FGP) (t : Time) (post : ACState sp.n)
    (es : List (Em sp FGP)) : Prop :=
  ∀ e ∈ es, ∀ d, e.head = some d → ∃ (A₁ : ACState sp.n) (V : View sp.n) (σ : Int),
    LockInv U A₁ Φ ∧ A₁.blockStamp = post.blockStamp ∧
    d = ⟨getHead sp A₁ Φ t (Φ.viableTree (voteDomain sp A₁ Φ (sp.slot t))) V σ,
      getAnchor sp A₁ Φ t, voteDomain sp A₁ Φ (sp.slot t)⟩

include hU hΦ hΦU

private theorem LockInv.tryVote_emits {A : ACState sp.n} (h : LockInv U A Φ) (x : Fin sp.n)
    (t : Time) : EmitOK U Φ t (AC.tryVote sp x A Φ t).1 (AC.tryVote sp x A Φ t).2 := by
  unfold AC.tryVote
  lift_lets
  extract_lets s V A₁ dom H A₂ vote A₃
  have hA₁ : LockInv U A₁ Φ := by
    simp only [A₁]
    split
    · exact h.unlock hU hΦ hΦU _ _ _
    · exact h
  split_ifs with h₁ h₂ h₃
  · simp [EmitOK]
  · simp [EmitOK]
  · simp only [EmitOK, A₃, h₃, ↓reduceIte, List.mem_singleton, forall_eq, Option.some.injEq,
      forall_eq']
    exact ⟨A₁, V, _, hA₁, by rw [optimistic_blockStamp, admitVote_blockStamp], rfl⟩
  · simp [EmitOK]

/-- **The emitted duty heads of a call** from a state with the lock invariant at the call's
frame. -/
theorem LockInv.step_emits {A : ACState sp.n} (h : LockInv U A Φ)
    (x : Fin sp.n) (t : Time) (ht : 0 ≤ t) (c : (goldilocksAC sp FGP).Call) :
    ∀ e ∈ ((goldilocksAC sp FGP).step x A Φ t c).2, ∀ d, e.head = some d →
      ∃ (A₁ : ACState sp.n) (V : View sp.n) (σ : Int), LockInv U A₁ Φ ∧
        A₁.blockStamp = ((goldilocksAC sp FGP).step x A Φ t c).1.blockStamp ∧
        d = ⟨getHead sp A₁ Φ t (Φ.viableTree (voteDomain sp A₁ Φ (sp.slot t))) V σ,
          getAnchor sp A₁ Φ t, voteDomain sp A₁ Φ (sp.slot t)⟩ := by
  cases c with
  | tick =>
    change EmitOK U Φ t (acOnTick sp x A Φ t).1 (acOnTick sp x A Φ t).2
    rw [acOnTick_eq_phases]
    dsimp only
    split
    · simp only [EmitOK, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
    · split
      · split <;> dsimp only
        · intro e he d hd
          obtain ⟨A₁, V, σ, h1, h2, h3⟩ := h.tryVote_emits hU hΦ hΦU x t e he d hd
          exact ⟨A₁, V, σ, h1, h2.trans (update_blockStamp _ _ _ _).symm, h3⟩
        · simp only [EmitOK, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
      · split <;> dsimp only
        · exact h.tryVote_emits hU hΦ hΦU x t
        · simp only [EmitOK, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  | proposal => simp [ACInterface.step]
  | toFG => simp [ACInterface.step]
  | message m =>
    exact LockInv.tryVote_emits hU hΦ hΦU (LockInv.optimistic hU hΦ hΦU
      (h.of_eq (admitVote_keeps_locks _ _ _).1 (admitVote_keeps_locks _ _ _).2) _) _ _
  | block B =>
    exact LockInv.tryVote_emits hU hΦ hΦU (LockInv.optimistic hU hΦ hΦU
      (h.of_eq (blockReceipt_keeps_locks _ _ _).1 (blockReceipt_keeps_locks _ _ _).2) _) _ _
  | restart =>
    intro e he
    change e ∈ (acRestart sp x A Φ t).2 at he
    rw [((restart_state sp) FGP x A Φ t hΦ ht).1] at he
    simp at he

private theorem LockInv.tryVote_readPoint {A : ACState sp.n} (h : LockInv U A Φ) (x : Fin sp.n)
    (t : Time) : ∀ e ∈ (AC.tryVote sp x A Φ t).2, LockInv U e.readPoint Φ := by
  unfold AC.tryVote
  lift_lets
  extract_lets s V A₁ dom H A₂ vote A₃
  have hA₂ : LockInv U A₂ Φ := by
    simp only [A₂, A₁]
    split
    · exact LockInv.of_eq (h.unlock hU hΦ hΦU _ _ _) rfl rfl
    · exact LockInv.of_eq h rfl rfl
  split_ifs with h₁ h₂ h₃
  · simp
  · simp
  · intro e he
    rw [List.mem_singleton] at he
    subst he
    exact hA₂
  · simp

/-- **The read point of an emission keeps the lock invariant.** Every vote that a call emits from
a state with the lock invariant at the call's frame reads a state with the invariant: the
read point is the input of `try_vote`, after the optimistic check of a receipt and the
unlocking, with the same record. -/
theorem LockInv.step_readPoint {A : ACState sp.n}
    (h : LockInv U A Φ) (x : Fin sp.n) (t : Time) (ht : 0 ≤ t)
    (c : (goldilocksAC sp FGP).Call) :
    ∀ e ∈ ((goldilocksAC sp FGP).step x A Φ t c).2, LockInv U e.readPoint Φ := by
  cases c with
  | tick =>
    change ∀ e ∈ (acOnTick sp x A Φ t).2, LockInv U e.readPoint Φ
    rw [acOnTick_eq_phases]
    dsimp only
    split_ifs
    all_goals first
      | exact h.tryVote_readPoint hU hΦ hΦU x t
      | simp
  | proposal => simp [ACInterface.step]
  | toFG => simp [ACInterface.step]
  | message m =>
    exact LockInv.tryVote_readPoint hU hΦ hΦU (LockInv.optimistic hU hΦ hΦU
      (h.of_eq (admitVote_keeps_locks _ _ _).1 (admitVote_keeps_locks _ _ _).2) _) _ _
  | block B =>
    exact LockInv.tryVote_readPoint hU hΦ hΦU (LockInv.optimistic hU hΦ hΦU
      (h.of_eq (blockReceipt_keeps_locks _ _ _).1 (blockReceipt_keeps_locks _ _ _).2) _) _ _
  | restart =>
    intro e he
    change e ∈ (acRestart sp x A Φ t).2 at he
    rw [((restart_state sp) FGP x A Φ t hΦ ht).1] at he
    simp at he

omit hU hΦ hΦU

/-- The lock invariant passes to the frame of a lawful next call. -/
theorem LockInv.callOK (hU : Coherent U) {A : ACState sp.n}
    {Φ Φ' : Frm sp.n FGP} {t : Time} {c : (goldilocksAC sp FGP).Call}
    (hin : (goldilocksAC sp FGP).FrameIn U Φ)
    (hok : (goldilocksAC sp FGP).CallOK U Φ t c Φ') (h : LockInv U A Φ) :
    LockInv U A Φ' := by
  obtain ⟨E, hE, hEr, hEt, hlE⟩ := h
  obtain ⟨hF, hX⟩ := callOK_retains sp hU hin hok
  exact ⟨E, hE, hEr, fun h => hX E (hEt (hF.trans h)) h, hlE⟩

end Consensus.Goldilocks.AC

end
