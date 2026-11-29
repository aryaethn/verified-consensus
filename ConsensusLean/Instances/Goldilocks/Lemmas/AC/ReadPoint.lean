module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Nodes
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation

public section

/-! # Goldilocks AC: the locks at a vote's read point

The input of the `try_vote` that emits an honest vote (`vote_tryVote_inputU`), the read point's
locks (`tryVote_readPoint_locks_eq`), and that a read-point lock of a slot other than the vote's
sits below a stored lock of the same slot (`readPoint_locks_below_stored`). Public AC-level
copies of private lemmas of `Lemmas/Compose/Sleepy/Transfer`, for H.1's transfer steps. Every
read-point lock, of any slot, sits below a stored lock or below the block of the receipt's
optimistic confirmation at the same cut, the optimistic arm with its cut bound
(`readPoint_locks_provenance_strict`). -/

namespace Consensus.Goldilocks.AC

variable {wm : AC.WriteMode}

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {ini : Fin sp.n → ACState sp.n}

/-- `tryVote_readPoint_locks_eq` with the unlock given. -/
theorem tryVote_readPoint_locks_eqWith
    {L : Set Lock} {x : Fin sp.n} {A : ACState sp.n}
    {Φ : Frm sp.n FGP} {t : Time} {e : Em sp FGP} (he : e ∈ (tryVoteWithM sp wm x L A Φ t).2) :
    e.readPoint.locks = if 0 < sp.slot t then L else A.locks := by
  unfold tryVoteWithM tryVoteWith at he
  dsimp only at he
  split_ifs at he with h1 h2 h3
  · simp at he
  · simp at he
  all_goals try simp only [List.not_mem_nil] at he
  all_goals
    rw [List.mem_singleton] at he
    subst he
    split_ifs
    rfl

/-- The read point of `try_vote`'s emission holds the input's locks, unlocked against the merged
view for a slot `s > 0`. -/
theorem tryVote_readPoint_locks_eq {x : Fin sp.n} {A : ACState sp.n}
    {Φ : Frm sp.n FGP} {t : Time} {e : Em sp FGP} (he : e ∈ (tryVote sp x A Φ t).2) :
    e.readPoint.locks = if 0 < sp.slot t then
      unlock sp A.locks Φ t ((sp.slot t : Int) - 1) (mergedVoteView sp A Φ (sp.slot t))
      else A.locks := by
  unfold tryVote at he
  dsimp only at he
  split_ifs at he with h1 h2 h3
  · simp at he
  · simp at he
  all_goals try simp only [List.not_mem_nil] at he
  all_goals
    rw [List.mem_singleton] at he
    subst he
    split_ifs
    rfl

/-- The input of the `try_vote` that emits an honest vote, with the unlock given, the receipt's
optimistic check at the writes of `wm`: the cast's vote branch (`voteBranchAt_inputU`). -/
theorem vote_tryVote_inputU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) :
    ∃ P, e ∈ (tryVoteWithM sp wm y (u i) P ℓ.frame (tr.time i)).2 ∧
      P = callInputM sp wm (tr.state y i) ℓ.frame (tr.time i) ℓ.call ∧
      callViewM sp wm (tr.state y i) ℓ.frame (tr.time i) ℓ.call =
        mergedVoteView sp P ℓ.frame (sp.slot (tr.time i)) ∧ (P = tr.state y i ∨
      ∃ A : ACState sp.n, P = optimisticConfirmation sp A ℓ.frame (tr.time i) ∧
        A.locks = (tr.state y i).locks) := by
  obtain ⟨hV, -, htv⟩ := voteBranchAt_inputU hr hy (voteBranchAt_of_castAtU hr hy hc)
  refine ⟨_, by rw [htv]; exact hc.2, rfl, hV, ?_⟩
  rcases callInputM_cases (wm := wm) (tr.state y i) ℓ.frame (tr.time i) ℓ.call with
    h | ⟨A, -, h, hl⟩
  · exact Or.inl h
  · exact Or.inr ⟨A, h, hl⟩

/-- `readPoint_locks_below_stored` with the unlock given. -/
theorem readPoint_locks_below_storedU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {e : Em sp FGP} (hc : CastAt tr y i ℓ e) (hpos : 0 < sp.slot (tr.time i)) :
    ∀ l' ∈ e.readPoint.locks, l'.slot ≠ sp.slot (tr.time i) →
      ∃ l ∈ (tr.state y i).locks, l'.slot = l.slot ∧ ∃ B ∈ ℓ.frame.tree, B.root = l.block ∧
        ∃ B' ∈ ℓ.frame.tree, B'.root = l'.block ∧ ℓ.frame.Anc B' B := by
  obtain ⟨P, he, hPi, hV, hP⟩ := vote_tryVote_inputU hr hy hc
  have hΦ := (frameIn_of_callAtU hr hy hc.1).1
  have hlaw := hr.lawfulAt hy hc.1 hΦ
  rw [← hPi, hV] at hlaw
  intro l' hl' hne
  rw [tryVote_readPoint_locks_eqWith he] at hl'
  simp only [hpos, ↓reduceIte] at hl'
  obtain ⟨l₁, hl₁, hs₁, -, -, B₁, hB₁, hB₁r, B', hB', hB'r, hA⟩ := hlaw.movesBack hΦ l' hl'
  rcases hP with rfl | ⟨A, rfl, hAl⟩
  · exact ⟨l₁, hl₁, hs₁, B₁, hB₁, hB₁r, B', hB', hB'r, hA⟩
  rcases hsel : optimisticSelect sp A ℓ.frame (tr.time i) with _ | B
  · rw [optimisticConfirmation_locks_of_none hsel] at hl₁
    exact ⟨l₁, hAl ▸ hl₁, hs₁, B₁, hB₁, hB₁r, B', hB', hB'r, hA⟩
  rw [optimisticConfirmation_locks_of_some hsel] at hl₁
  obtain ⟨l₂, hl₂, hs₂, -, -, B₂, hB₂, hB₂r, B₁', hB₁', hB₁'r, hA'⟩ :=
    ((locks_move_back sp) FGP ℓ.frame A.locks (tr.time i) hΦ).2.1 _ _ l₁ hl₁
  rcases hl₂ with hl₂ | ⟨p, hp, rfl⟩
  · obtain rfl : B₁' = B₁ := hΦ.coherent.1 hB₁' hB₁ (hB₁'r.trans hB₁r.symm)
    exact ⟨l₂, hAl ▸ hl₂, hs₁.trans hs₂, B₂, hB₂, hB₂r, B', hB', hB'r, hA.trans hA'⟩
  · rw [Set.mem_singleton_iff] at hp
    subst hp
    exact absurd (hs₁.trans hs₂) hne

/-- **The read point's locks come from the stored ones.** At an honest vote of a slot `> 0`,
a lock of the read point of a slot other than the vote's sits (in the frame) below a stored
lock of the same slot: `try_vote`'s unlocking and the receipt's optimistic check only move
locks back, and the optimistic check writes locks of the vote's slot. -/
theorem readPoint_locks_below_stored (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {e : Em sp FGP} (hc : CastAt tr y i ℓ e) (hpos : 0 < sp.slot (tr.time i)) :
    ∀ l' ∈ e.readPoint.locks, l'.slot ≠ sp.slot (tr.time i) →
      ∃ l ∈ (tr.state y i).locks, l'.slot = l.slot ∧ ∃ B ∈ ℓ.frame.tree, B.root = l.block ∧
        ∃ B' ∈ ℓ.frame.tree, B'.root = l'.block ∧ ℓ.frame.Anc B' B :=
  readPoint_locks_below_storedU (hr := hr.toU) (y := y) (hy := hy) (i := i) (ℓ := ℓ) (e := e)
      (hc := hc) (hpos := hpos)

/-- The input of the `try_vote` that emits an honest vote, naming the optimistic point: after a
message or block receipt, the `try_vote` input is the optimistic confirmation of the receipt
state. -/
private theorem vote_tryVote_input_point (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {e : Em sp FGP} (hc : CastAt tr y i ℓ e) :
    ∃ P, e ∈ (tryVote sp y P ℓ.frame (tr.time i)).2 ∧ (P = tr.state y i ∨
      ∃ A : ACState sp.n, P = optimisticConfirmation sp A ℓ.frame (tr.time i) ∧
        A.locks = (tr.state y i).locks ∧ OptimisticPoint tr y i ℓ A ∧
        ((∃ m, ℓ.call = .message m ∧ A = admitVote sp (tr.state y i) (tr.time i) m) ∨
          ∃ B, ℓ.call = .block B ∧ A = blockReceipt sp (tr.state y i) (tr.time i) B)) := by
  obtain ⟨-, htv⟩ := voteBranchAt_input hr hy (voteBranchAt_of_castAtU hr.toU hy hc)
  refine ⟨callInput sp (tr.state y i) ℓ.frame (tr.time i) ℓ.call, by rw [htv]; exact hc.2, ?_⟩
  rcases callInputM_cases (wm := WriteMode.parent sp) (tr.state y i) ℓ.frame (tr.time i)
    ℓ.call with h | ⟨A, hA, h, hl⟩
  · exact Or.inl h
  · exact Or.inr ⟨A, h, hl, ⟨hc.1, hA.imp_right Or.inl⟩, hA⟩

/-- The provenance of a read-point lock, with the cut bound of the optimistic arm: the read point's
optimistic lock is written by the receipt's check (`on_message`/`on_block`, before the own vote of
the call), so its counted honest votes were cast at cuts before `i`.
From starts up to the vote permission. -/
theorem readPoint_locks_provenance_strict {proposer : Nat → Fin sp.n}
    (hrun : ACRun proposer tr H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP} (hc : CastAt tr y i ℓ e)
    (hpos : 0 < sp.slot (tr.time i)) :
    ∀ l' ∈ e.readPoint.locks, ∃ B' ∈ ℓ.frame.tree, B'.root = l'.block ∧
      ((∃ l ∈ (tr.state y i).locks, ∃ B ∈ ℓ.frame.tree, B.root = l.block ∧ ℓ.frame.Anc B' B) ∨
       ∃ B CV, OptimisticLockAt tr y i (sp.slot (tr.time i)) B CV ∧
         (∀ v ∈ CV, v.val ∈ H → ∃ j < i, ∃ e', VoteAt tr v.val j e' ∧ e'.msg = v) ∧
         ℓ.frame.Anc B' B) := by
  have hr := hrun.localRun
  obtain ⟨P, he, hP⟩ := vote_tryVote_input_point hr hy hc
  have hΦ := (frameIn_of_callAt hr hy hc.1).1
  intro l' hl'
  rw [tryVote_readPoint_locks_eq he] at hl'
  simp only [hpos, ↓reduceIte] at hl'
  obtain ⟨l₁, hl₁, -, -, -, B₁, hB₁, hB₁r, B', hB', hB'r, hA⟩ :=
    ((locks_move_back sp) FGP ℓ.frame P.locks (tr.time i) hΦ).2.2 _ _ l' hl'
  refine ⟨B', hB', hB'r, ?_⟩
  rcases hP with rfl | ⟨A, rfl, hAl, hpt, hrcpt⟩
  · exact Or.inl ⟨l₁, hl₁, B₁, hB₁, hB₁r, hA⟩
  rcases hsel : optimisticSelect sp A ℓ.frame (tr.time i) with _ | B
  · rw [optimisticConfirmation_locks_of_none hsel] at hl₁
    exact Or.inl ⟨l₁, hAl ▸ hl₁, B₁, hB₁, hB₁r, hA⟩
  rw [optimisticConfirmation_locks_of_some hsel] at hl₁
  obtain ⟨l₂, hl₂, -, -, -, B₂, hB₂, hB₂r, B₁', hB₁', hB₁'r, hA'⟩ :=
    ((locks_move_back sp) FGP ℓ.frame A.locks (tr.time i) hΦ).2.1 _ _ l₁ hl₁
  obtain rfl : B₁' = B₁ := hΦ.coherent.1 hB₁' hB₁ (hB₁'r.trans hB₁r.symm)
  rcases hl₂ with hl₂ | ⟨p, hp, rfl⟩
  · exact Or.inl ⟨l₂, hAl ▸ hl₂, B₂, hB₂, hB₂r, hA.trans hA'⟩
  · rw [Set.mem_singleton_iff] at hp
    subst hp
    have hBt : B ∈ ℓ.frame.tree := by
      exact optimisticSelect_mem_tree hsel
    obtain rfl : B₂ = B := hΦ.coherent.1 hB₂ hBt hB₂r
    exact Or.inr ⟨B₂, _, ⟨ℓ, A, hpt, rfl, hsel, rfl⟩,
      fun v hv hvH => receipt_pool_vote hrun hy hc.1 hrcpt hv.1 hvH, hA.trans hA'⟩

end Consensus.Goldilocks.AC

end
