module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Actions
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.Tree

public section

/-! # AC actions: write footprints and proposal semantics -/

namespace Consensus.Goldilocks.AC

theorem pool_append {n} (A : ACState n) (v : Vote n) (t : Time) :
    (A.append v t).pool = Function.update A.pool v.slot (A.pool v.slot ++ [v]) := by
  funext s
  by_cases h : s = v.slot <;> simp [ACState.append, ACState.pool, Function.update_apply, h]

theorem stamp_append {n} (A : ACState n) (v : Vote n) (t : Time) (h : v ∉ A.pool v.slot) :
    (A.append v t).voteStamp = Function.update A.voteStamp v (ETime.of t) := by
  have hn : (A.entries v.slot).lookup v = none := List.lookup_eq_none_iff.mpr (by
    intro p hp; simp only [bne_iff_ne]; exact fun he => h (List.mem_map.mpr ⟨p, hp, he.symm⟩))
  funext x
  by_cases hv : x = v
  · subst x; simp [ACState.append, ACState.voteStamp, List.lookup_append, hn]
  · have he : [(v,t)].lookup x = none := List.lookup_eq_none_iff.mpr (by simpa using hv)
    by_cases hs : x.slot = v.slot <;> simp [ACState.append, ACState.voteStamp, hv, hs,
      List.lookup_append, he]

/-! ## Proposal write footprint

The state footprint is independent of the proposal's output recipes. -/

section ProposalFootprint

/-- A proposal reads the state without changing it, even when no proposal is returned. -/
theorem acProposal_state (sp : ACParams) {FGP : Type}
    (a : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (AC.acProposal sp a Φ t).1 = a := by
  unfold acProposal
  split_ifs <;> rfl

variable {FGP : Type}

/-- Proposal construction preserves the installed vote permission. -/
theorem acProposal_mayVote (sp : ACParams) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (acProposal sp A Φ t).1.mayVote = A.mayVote := by
  simp only [acProposal_state]

/-- Proposal construction preserves the pool of stored votes. -/
theorem acProposal_pool (sp : ACParams) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (acProposal sp A Φ t).1.pool = A.pool := by
  simp only [acProposal_state]

/-- Proposal construction preserves the receipt stamps of stored votes. -/
theorem acProposal_voteStamp (sp : ACParams) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (acProposal sp A Φ t).1.voteStamp = A.voteStamp := by
  simp only [acProposal_state]

/-- Proposal construction neither votes nor restarts. -/
theorem acProposal_vote_fields (sp : ACParams) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (acProposal sp A Φ t).1.votedSlot = A.votedSlot ∧
      (acProposal sp A Φ t).1.restartTime = A.restartTime := by
  simp only [acProposal_state, and_self]

/-- Proposal construction preserves the latest confirmation. -/
theorem acProposal_latestConfirmed (sp : ACParams) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (acProposal sp A Φ t).1.latestConfirmed = A.latestConfirmed := by
  simp only [acProposal_state]

/-- Proposal construction does not change whether the caller has joined. -/
theorem acProposal_joined_post (sp : ACParams) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : joined sp (acProposal sp A Φ t).1 t ↔ joined sp A t := by
  simp only [acProposal_state]

end ProposalFootprint

/-! ## Stock proposal rule

The following laws describe the stock proposal rule's view, unlock, getHead, scoring and
payload recipes. They are not laws that any proposal rule must satisfy. -/

section StockProposal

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

/-- The proposal starts in the frame tree and walks to a descendant of its start. -/
theorem acProposal_ancestry (hΦ : FrameOK Φ) {d : DutyHead sp.n FGP (Payload sp.n)}
    {pay : Payload sp.n} (h : (acProposal sp A Φ t).2 = some (d, pay)) :
    d.start ∈ Φ.tree ∧ Φ.Anc d.start d.head := by
  have anchor_mem (a : ACState sp.n) : getAnchor sp a Φ t ∈ Φ.tree := by
    exact getAnchor_mem hΦ.rooted.1 a t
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

/-- The proposed head is the end of the walk from the proposed start. -/
theorem acProposal_head_eq_ghost (h : (acProposal sp A Φ t).2 = some (d, pay)) :
    d.head = ghost sp (Φ.viableTree Φ.tree)
      (headScore sp Φ (View.ofLists pay) ((sp.slot t : Int) - 1))
      (headEligible sp Φ t (View.ofLists pay) ((sp.slot t : Int) - 1)) Φ.tree.ncard d.start := by
  obtain ⟨rfl, rfl⟩ := acProposal_data h
  rfl

end StockProposal

section

variable {sp : ACParams} {FGP : Type}

/-- Admission can write only the vote pool and receipt stamps. -/
theorem admitVote_state (A : ACState sp.n) (t : Time) (v : Vote sp.n) :
    admitVote sp A t v = { A with
      entries := (admitVote sp A t v).entries } := by
  unfold admitVote
  split_ifs <;> rfl

/-- Voting can update the slot of the attempt, locks, record, pool and vote stamps. -/
theorem tryVote_state (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    let B := (tryVote sp self A Φ t).1
    B = { A with
      votedSlot := B.votedSlot, locks := B.locks,
      latestConfirmed := B.latestConfirmed, entries := B.entries } := by
  unfold tryVote
  dsimp only
  split_ifs <;> try rfl
  all_goals
    dsimp only
    unfold optimisticConfirmation
    split <;> (try rw [updateLatestConfirmed_state]) <;> rw [admitVote_state]

/-- A tick writes only the fields of the voting and confirmation phases. -/
theorem acOnTick_state (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    let B := (acOnTick sp self A Φ t).1
    B = { A with
      votedSlot := B.votedSlot, locks := B.locks, latestConfirmed := B.latestConfirmed,
      entries := B.entries, saved := B.saved } := by
  unfold acOnTick
  dsimp only
  split_ifs <;> (try rw [updateConfirmation_state]) <;> (try rw [tryVote_state]) <;> rfl

open Classical in
/-- The state effects are those of the enabled vote and confirmation phases. -/
theorem acOnTick_state_eq_phases (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (acOnTick sp self A Φ t).1 =
      if ¬ joined sp A t then A
      else
        let s := sp.slot t
        let B := if t = sp.ts s + sp.Δ then (tryVote sp self A Φ t).1 else A
        if t = sp.ts s + 2 * sp.Δ ∧ 0 < s then
          updateConfirmation sp B Φ t (s - 1) else B := by
  unfold acOnTick
  dsimp only
  split_ifs <;> rfl

open Classical in
/-- The confirmation phase does not contribute emissions. -/
theorem acOnTick_emissions_eq (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (acOnTick sp self A Φ t).2 =
      if joined sp A t ∧ t = sp.ts (sp.slot t) + sp.Δ then (tryVote sp self A Φ t).2 else [] := by
  unfold acOnTick
  by_cases hj : joined sp A t
  · rw [ite_eq_right (not_not.mpr hj)]
    dsimp only
    by_cases ht : t = sp.ts (sp.slot t) + sp.Δ
    · rw [ite_eq_left ht, ite_eq_left ⟨hj, ht⟩]
    · rw [ite_eq_right ht, ite_eq_right (fun h => ht h.2)]
  · rw [ite_eq_left hj, ite_eq_right (fun h => hj h.1)]

/-- A tick with an emission is a joined node's voting-phase tick. -/
theorem acOnTick_vote_phase {self : Fin sp.n} {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} (h : (acOnTick sp self A Φ t).2 ≠ []) :
    joined sp A t ∧ t = sp.ts (sp.slot t) + sp.Δ := by
  by_contra hn
  exact h (by rw [acOnTick_emissions_eq, ite_eq_right hn])

/-- Querying a source for FG does not write the AC state. -/
theorem acToFG_state (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (acToFG sp A Φ t).1 = A := by
  classical
  change (if ¬ joined sp A t then (A, none) else (A, fgSource sp A Φ t)).1 = A
  split <;> rfl

open Classical in
/-- Goldilocks returns the selected source only after joining. -/
theorem acToFG_result (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (acToFG sp A Φ t).2 = if ¬ joined sp A t then none else fgSource sp A Φ t := by
  change (if ¬ joined sp A t then (A, none) else (A, fgSource sp A Φ t)).2 = _
  split <;> rfl

end

end Consensus.Goldilocks.AC

end
