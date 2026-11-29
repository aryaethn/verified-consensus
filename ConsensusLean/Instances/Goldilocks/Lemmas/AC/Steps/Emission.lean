module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.CommitteeRun

public section

/-! # Goldilocks AC: an honest vote

Every emission of an honest node's call is the vote of `try_vote`'s vote branch (a restart's
replay sends nothing, A0.7; `voteBranchAt_of_castAtU`): it is the node's own vote of the slot of
the call's time, cast while joined, and its head is the walk from the anchor over the viable tree
of the vote domain (the voter block tree, or the whole tree when the voter block tree has no viable
block) with the merged view against the previous slot, all read at the emission's read point (the
unlocking and `voted_slot` change nothing the walk reads but the locks). The branch's read point
and the state it leaves (`voteBranchAt_specU`, `post_of_voteBranchAtU`) hold for a node that may
not vote in the slot too. -/

namespace Consensus.Goldilocks.AC

variable {wm : WriteMode}

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {ini : Fin sp.n → ACState sp.n}

/-- The vote of `x` at frame `Φ` and time `t`, as `castAt_specU` states it. -/
private def VoteSpec (x : Fin sp.n) (Φ : Frm sp.n FGP) (t : Time) (e : Em sp FGP) : Prop :=
  e.msg.val = x ∧ e.msg.slot = sp.slot t ∧
    e.msg.head = (getHead sp e.readPoint Φ t
      (Φ.viableTree (voteDomain sp e.readPoint Φ e.msg.slot))
      (mergedVoteView sp e.readPoint Φ e.msg.slot) ((e.msg.slot : Int) - 1)).root

private theorem updateLatestConfirmed_blockStamp (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (C : Blk sp.n FGP) : (updateLatestConfirmed sp A Φ C).blockStamp = A.blockStamp := by
  unfold updateLatestConfirmed
  split_ifs <;> rfl

theorem optimistic_blockStamp (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (optimisticConfirmation sp A Φ t).blockStamp = A.blockStamp := by
  unfold optimisticConfirmation
  split
  · rfl
  · exact updateLatestConfirmed_blockStamp _ _ _

/-- Every emission of `try_vote` is a vote of `VoteSpec`. -/
private theorem tryVote_emits
    {L : Set Lock} (x : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    ∀ e ∈ (tryVoteWithM sp wm x L A Φ t).2, VoteSpec x Φ t e := by
  unfold tryVoteWithM tryVoteWith
  dsimp only
  split_ifs
  all_goals first
    | (intro e he; simp at he; done)
    | simp only [List.mem_singleton, forall_eq]
      exact ⟨rfl, rfl, rfl⟩

/-- A single call emits only its own signer's vote, without a coherent-universe premise. -/
theorem step_emission_signer (y : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) (c : (goldilocksAC sp FGP).Call) (hΦ : FrameOK Φ) (ht : 0 ≤ t)
    {e : Em sp FGP} (he : e ∈ ((goldilocksAC sp FGP).step y A Φ t c).2) :
    e.msg.val = y := by
  rw [step_eq_stepWith, ← stepWithM_parent] at he
  rcases stepWithM_voteBranch (L := parentUnlock sp A Φ t c) y hΦ ht c
      (A' := (stepWithM sp (WriteMode.parent sp) y (parentUnlock sp A Φ t c) A Φ t c).1)
      (es := (stepWithM sp (WriteMode.parent sp) y (parentUnlock sp A Φ t c) A Φ t c).2) rfl with
    ⟨hn, -⟩ | ⟨-, -, -, -, -, -, htv⟩
  · rw [hn] at he
    exact absurd he List.not_mem_nil
  · exact (tryVote_emits y _ Φ t e (by rw [htv]; exact he)).1

/-- **An honest vote.** With the unlock given. -/
theorem castAt_specU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) :
    e.msg.val = y ∧ e.msg.slot = sp.slot (tr.time i) ∧ joined sp e.readPoint (tr.time i) ∧
      e.msg.head = (getHead sp e.readPoint ℓ.frame (tr.time i)
        (ℓ.frame.viableTree (voteDomain sp e.readPoint ℓ.frame e.msg.slot))
        (mergedVoteView sp e.readPoint ℓ.frame e.msg.slot) ((e.msg.slot : Int) - 1)).root := by
  obtain ⟨-, -, htv⟩ := voteBranchAt_inputU hr hy (voteBranchAt_of_castAtU hr hy hc)
  obtain ⟨hval, hsl, hhead⟩ := tryVote_emits y _ ℓ.frame (tr.time i) e (by rw [htv]; exact hc.2)
  exact ⟨hval, hsl, (voteBranchAt_specU hr hy (voteBranchAt_of_castAtU hr hy hc)).2.1, hhead⟩

/-- The call that casts an honest vote leaves the state of the vote's own receipt: the read point
with the own vote admitted and the optimistic check run. With the unlock given. The optimistic check
is at the writes of `wm`: the cast is the emitting arm of `post_of_voteBranchAtU`. -/
theorem post_of_castAtU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) :
    tr.post i = optimisticConfirmation sp (admitVote sp e.readPoint (tr.time i) e.msg)
      ℓ.frame (tr.time i) := by
  rcases post_of_voteBranchAtU hr hy (voteBranchAt_of_castAtU hr hy hc) with
    ⟨-, hn, -⟩ | ⟨-, e', he', -, -, -, hpost⟩
  · exact absurd (hn ▸ hc.2) List.not_mem_nil
  · obtain rfl : e = e' := List.mem_singleton.1 (he' ▸ hc.2)
    exact hpost

/-- The voter block tree of an honest vote is closed under ancestors in the frame (block stamps grow
along parent edges, A0.1, at the state the call leaves, whose stamps are the read point's), from
starts up to the vote permission. With the unlock given. -/
theorem voterBlockTree_ancU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) :
    ∀ B ∈ voterBlockTree sp e.readPoint ℓ.frame e.msg.slot, ∀ X, ℓ.frame.Anc X B →
      X ∈ voterBlockTree sp e.readPoint ℓ.frame e.msg.slot := by
  intro B hB X hX
  have hsp := stamp_parentU sp FGP y U hr.coherent (hini y) _ _ _
    (localRun_reachableU sp hr hy i ℓ hc.1)
  have hle : (tr.post i).blockStamp X.root ≤ (tr.post i).blockStamp B.root := by
    clear hB
    induction hX with
    | refl => exact le_rfl
    | tail _ hp ih => exact ih.trans (hsp _ hp.2.1 _ hp.1 hp.2.2)
  rw [post_of_castAtU hr hy hc, optimistic_blockStamp,
    admitVote_blockStamp] at hle
  exact ⟨mem_of_anc hX hB.1, hB.2.imp hle.trans_lt
    fun ⟨P, hP, hPs, hBP⟩ => ⟨P, hP, hPs, hX.trans hBP⟩⟩

/-- **An honest vote whose voter block tree has a viable block**: its head is the walk over the
viable voter block tree (the vote domain is the voter block tree, `voteDomain_eq_of_viable`). With
the unlock given. -/
theorem castAt_head_of_viableU
    {ini} {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e)
    (hne : (ℓ.frame.viableTree (voterBlockTree sp e.readPoint ℓ.frame e.msg.slot)).Nonempty) :
    e.msg.head = (getHead sp e.readPoint ℓ.frame (tr.time i)
      (ℓ.frame.viableTree (voterBlockTree sp e.readPoint ℓ.frame e.msg.slot))
      (mergedVoteView sp e.readPoint ℓ.frame e.msg.slot) ((e.msg.slot : Int) - 1)).root := by
  rw [← viableTree_voteDomain_eq_of_viable hne]
  exact (castAt_specU hr hy hc).2.2.2

/-- Viability at a vote in the voter block tree gives viability in the vote domain. -/
theorem ViableAtVote.voteDomain {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP} {σ : Nat}
    {B : Blk sp.n FGP} (h : ViableAtVote ℓ e σ B) :
    B ∈ ℓ.frame.viableTree (AC.voteDomain sp e.readPoint ℓ.frame σ) ∨
      ℓ.frame.Anc B ℓ.frame.F :=
  h.imp_left fun h => viableTree_voterBlockTree_subset_voteDomain h

/-- The vote domain of an honest vote is closed under ancestors in the frame, from starts up to the
vote permission. With the unlock given. -/
theorem voteDomain_ancU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) :
    ∀ B ∈ voteDomain sp e.readPoint ℓ.frame e.msg.slot, ∀ X, ℓ.frame.Anc X B →
      X ∈ voteDomain sp e.readPoint ℓ.frame e.msg.slot :=
  voteDomain_anc_closed (voterBlockTree_ancU hr hini hy hc)

/-- An honest vote is cast by `t_s + Δ` of its slot `s`. With the unlock given. -/
theorem vote_time_leU
    {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini) {x : Fin sp.n}
    (hx : x ∈ H) {j : Nat} {e : Em sp FGP} (hv : VoteAt tr x j e) :
    tr.time j ≤ sp.ts (sp.slot (tr.time j)) + sp.Δ := by
  obtain ⟨ℓ, hc, he⟩ := hv
  exact (voteBranchAt_specU hr hx (voteBranchAt_of_castAtU hr hx ⟨hc, he⟩)).2.2

/-- An honest vote is its caster's, of the slot of its cast time. -/
theorem vote_signer_slot (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {x : Fin sp.n}
    (hx : x ∈ H) {j : Nat} {e : Em sp FGP} (hv : VoteAt tr x j e) :
    e.msg.val = x ∧ e.msg.slot = sp.slot (tr.time j) := by
  obtain ⟨ℓ, hc, he⟩ := hv
  obtain ⟨hval, hsl, -⟩ := castAt_specU hr.toU hx ⟨hc, he⟩
  exact ⟨hval, hsl⟩

end Consensus.Goldilocks.AC

end
