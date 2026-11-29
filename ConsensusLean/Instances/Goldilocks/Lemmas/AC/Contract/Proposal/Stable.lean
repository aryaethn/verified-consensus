module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Actions
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.RelTrace
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Highest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Walk

public section

/-! # Proposal contract: availability, permission and ancestry -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time}

/-- The proposal returns no data exactly when the caller has not joined. -/
theorem acProposal_none_iff : (acProposal sp A Φ t).2 = none ↔ ¬ joined sp A t := by
  unfold acProposal
  split_ifs <;> simp_all

/-- A successful proposal implies that its caller has joined. -/
theorem acProposal_joined {d : DutyHead sp.n FGP (Payload sp.n)} {pay : Payload sp.n}
    (h : (acProposal sp A Φ t).2 = some (d, pay)) : joined sp A t := by
  by_contra hn
  rw [acProposal_none_iff.mpr hn] at h
  cases h

/-- Proposal construction preserves the installed vote permission. -/
theorem acProposal_mayVote (sp : ACParams) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (acProposal sp A Φ t).1.mayVote = A.mayVote := by
  unfold acProposal
  split_ifs <;> rfl

/-- The proposal starts in the frame tree and walks to a descendant of its start. -/
theorem acProposal_ancestry (hΦ : FrameOK Φ) {d : DutyHead sp.n FGP (Payload sp.n)}
    {pay : Payload sp.n} (h : (acProposal sp A Φ t).2 = some (d, pay)) :
    d.start ∈ Φ.tree ∧ Φ.Anc d.start d.head := by
  have anchor_mem (a : ACState sp.n) : getAnchor sp a Φ t ∈ Φ.tree := by
    rw [getAnchor_eq_deepest_union hΦ]
    cases hd : deepest Φ (liveLockBlocks sp a.locks Φ t ∪ {Φ.F}) with
    | none => exact hΦ.rooted.1
    | some D =>
      rcases (deepest_mem hd).1 with hL | hF
      · exact hL.1
      · exact (Set.mem_singleton_iff.1 hF) ▸ hΦ.rooted.1
  unfold acProposal at h
  split_ifs at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨anchor_mem _, anc_ghost (fun _ h' => h'.1) _ (anchor_mem _)⟩

/-- A proposal's head belongs to its frame tree. -/
theorem acProposal_head_mem (hΦ : FrameOK Φ) {d : DutyHead sp.n FGP (Payload sp.n)}
    {pay : Payload sp.n} (h : (acProposal sp A Φ t).2 = some (d, pay)) : d.head ∈ Φ.tree := by
  obtain ⟨hs, ha⟩ := acProposal_ancestry hΦ h
  obtain he | hn := eq_or_ne d.start d.head
  · exact he ▸ hs
  · exact (Anc.mem ha hn).2

variable {d : DutyHead sp.n FGP (Payload sp.n)} {pay : Payload sp.n}

/-- The result uses the previous-slot payload and walks on unlocked locks, whether or not those
locks are written back to the state. -/
theorem acProposal_data (h : (acProposal sp A Φ t).2 = some (d, pay)) :
    let σ := (sp.slot t : Int) - 1
    let p := voteViewList A Φ σ ⊤
    let V := View.ofLists p
    let A₁ := { A with locks := unlock sp A.locks Φ t σ V }
    d = ⟨getHead sp A₁ Φ t (Φ.viableTree Φ.tree) V σ, getAnchor sp A₁ Φ t, Φ.tree⟩ ∧ pay = p := by
  unfold acProposal at h
  split_ifs at h
  exact Prod.mk.inj (Option.some.inj h.symm)

/-- The proposal payload is the caller's previous-slot view. -/
theorem acProposal_payload (h : (acProposal sp A Φ t).2 = some (d, pay)) :
    pay = voteViewList A Φ ((sp.slot t : Int) - 1) ⊤ :=
  (acProposal_data h).2

/-- Fixing the unlock input to the parent's unlock gives the same proposal data, independently of
whether the unlocked locks are written back. -/
theorem acProposal_output_eq_acProposalWith (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (acProposal sp A Φ t).2 = (acProposalWith sp
      (unlock sp A.locks Φ t ((sp.slot t : Int) - 1)
        (View.ofLists (voteViewList A Φ ((sp.slot t : Int) - 1) ⊤))) A Φ t).2 := by
  unfold acProposal acProposalWith
  split_ifs <;> rfl

/-- The proposed head is the end of the walk from the proposed start. -/
theorem acProposal_head_eq_ghost (h : (acProposal sp A Φ t).2 = some (d, pay)) :
    d.head = ghost sp (Φ.viableTree Φ.tree)
      (headScore sp Φ (View.ofLists pay) ((sp.slot t : Int) - 1))
      (headEligible sp Φ t (View.ofLists pay) ((sp.slot t : Int) - 1)) Φ.tree.ncard d.start := by
  obtain ⟨rfl, rfl⟩ := acProposal_data h
  rfl

/-- Proposal construction preserves the pool of stored votes. -/
theorem acProposal_pool (sp : ACParams) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (acProposal sp A Φ t).1.pool = A.pool := by
  unfold acProposal
  split_ifs <;> rfl

/-- Proposal construction preserves the receipt stamps of stored votes. -/
theorem acProposal_voteStamp (sp : ACParams) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (acProposal sp A Φ t).1.voteStamp = A.voteStamp := by
  unfold acProposal
  split_ifs <;> rfl

/-- Proposal construction neither votes nor restarts. -/
theorem acProposal_vote_fields (sp : ACParams) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (acProposal sp A Φ t).1.votedSlot = A.votedSlot ∧
      (acProposal sp A Φ t).1.restartTime = A.restartTime := by
  unfold acProposal
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- Proposal construction preserves the latest confirmation. -/
theorem acProposal_latestConfirmed (sp : ACParams) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (acProposal sp A Φ t).1.latestConfirmed = A.latestConfirmed := by
  unfold acProposal
  split_ifs <;> rfl

/-- Proposal construction does not change whether the caller has joined. -/
theorem acProposal_joined_post (sp : ACParams) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : joined sp (acProposal sp A Φ t).1 t ↔ joined sp A t := by
  unfold acProposal
  split_ifs <;> rfl

end Consensus.Goldilocks.AC

end
