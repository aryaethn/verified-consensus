module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun

/-! # Source comparison at a bounded cast

The sibling lock need only belong to the induction family at the actual cast cut. This keeps
the cutoff and the live-lock bound available, without dropping any lock from the anchor test.
-/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A live lock above a sibling at a cast by `z` is an induction source, unless it is
strictly older and can be carried directly to the source slot's earlier counted ballot.
The second case allows the induction family to have a slot floor. -/
def StatusCutSourceBy (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → ∀ st', st' ≠ .pending → st' ≠ L.target.status →
    ∀ l₀ ∈ (Reads.atCut r (r.2.key c.signer) j).node.ac.locks,
      c.slot ≤ l₀.slot + (Family.params (Reads.atCut r (r.2.key c.signer) j)).k →
      RunExtends r ⟨L.target.root, st'⟩ l₀.target → Q l₀ j ∨
        (l₀.slot < L.slot ∧ ∀ a i, i < j → EmittedAt r a i → a.slot = L.slot →
          RunExtends r l₀.target a.target)

/-- At an actual cast by `z`, a stored lock above a high source's sibling status belongs to
the bounded high-source family as soon as its slot clears the floor. No fast flag is needed. -/
theorem boundedHighSource_of_sibling_at_cast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {σ H : Nat} {z : Time} {L l₀ : Lock}
    (hH : HighAt r H L.target.root) {c : HeadVote (Fintype.card V)} {j : Nat}
    (hc : EmittedAt r c j) (hjz : r.2.cutTime (j + 1) ≤ z)
    (hl₀ : l₀ ∈ (Reads.atCut r (r.2.key c.signer) j).node.ac.locks) (hσ : σ ≤ l₀.slot)
    {st' : Status} (hl₀B : RunExtends r ⟨L.target.root, st'⟩ l₀.target) :
    HighSourceLock r σ H l₀ j ∧ j ≤ r.2.events.length ∧ r.2.cutTime j ≤ z := by
  obtain ⟨q, hq, -, hHon⟩ := emittedAt_iff.mp hc
  have hj := emittedAt_lt_length hv hc
  have hqt := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hj q hq).1
  have hle := cutTime_le hv (Nat.le_succ j) hj
  have hvj : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime j) :=
    fun hf => (hqt ▸ hHon) (r.2.point.faultyAt_mono hle hf)
  obtain ⟨B, hB, hBr⟩ :=
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key c.signer) j)).2.2.1 l₀ hl₀
  exact ⟨highSourceLock_iff.mpr ⟨sourceLock_iff.mpr (Or.inr ⟨hj.le, _, hvj, hl₀, hσ⟩),
    highAt_of_runExtends hv hnc hH hl₀B hj.le hvj ⟨B, hB, hBr⟩⟩, hj.le, hle.trans hjz⟩

/-- Only a below-floor sibling lock needs independent carry. Since `L` clears the floor,
that lock is older than `L`, and only its carry to `L`'s slot is needed. -/
theorem statusCutSourceBy_bounded_highSource (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {σ H : Nat} {z : Time}
    (hEarly : ∀ L n, HighSourceLock r σ H L n → n ≤ r.2.events.length → r.2.cutTime n ≤ z →
      L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
      L.slot < c.slot → ∀ st', st' ≠ .pending → st' ≠ L.target.status →
      ∀ l₀ ∈ (Reads.atCut r (r.2.key c.signer) j).node.ac.locks,
        c.slot ≤ l₀.slot + (Family.params (Reads.atCut r (r.2.key c.signer) j)).k →
        l₀.slot < σ → RunExtends r ⟨L.target.root, st'⟩ l₀.target →
        ∀ a i, i < j → EmittedAt r a i → a.slot = L.slot → RunExtends r l₀.target a.target) :
    StatusCutSourceBy r
      (fun L n => HighSourceLock r σ H L n ∧ n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z) z := by
  intro L n hL hst c j hc hjz hlt st' hst' hne l₀ hl₀ hLive hLine
  obtain ⟨hSrc, hn, hnz⟩ := hL
  by_cases hσ : σ ≤ l₀.slot
  · exact Or.inl (boundedHighSource_of_sibling_at_cast hv hnc (highSourceLock_iff.mp hSrc).2
      hc hjz hl₀ hσ hLine)
  · have hLσ := (highSourceLock_iff.mp hSrc).1.slot_ge
    exact Or.inr ⟨by omega,
      hEarly L n hSrc hn hnz hst c j hc hjz hlt st' hst' hne l₀ hl₀ hLive (by omega) hLine⟩

/-- Source comparison only uses closure at the current cast. The older-anchor case invokes
the induction hypothesis at the source's earlier counted ballot, not at the current cast. -/
theorem statusLockNoSplit_of_sources_by (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} {z : Time}
    (hC : RefinedCountedBefore r Q) (hS : RefinedSameSlot r Q) (hQc : StatusCutSourceBy r Q z)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b)
    (hX : StatusConfirmNoSplit r Q z) : StatusLockNoSplit r Q z := by
  rw [statusLockNoSplit_iff]
  intro L n hL hst c j hc hjz hlt hab hprior st' hst' hne
  refine ⟨fun l₀ hl₀ hfl hl₀B => ?_,
    statusConfirmNoSplit_iff.mp hX L n hL hst c j hc hjz hlt hab hprior st' hst' hne⟩
  have hi := emittedAt_lt_length hv hc
  obtain ⟨⟨B, hB, hBr⟩, aL, jL, _, haL, haLs, hLaL⟩ := refinedCountedBefore_iff.mp hC L n hL
  have hLt : L.target = ⟨B.root, L.target.status⟩ := by
    cases hT : L.target; rw [hT] at hBr; simp only [Node.mk.injEq, and_true]; exact hBr.symm
  have key : ∀ y, RunExtends r L.target y → RunExtends r l₀.target y → False := fun y h₁ h₂ =>
    not_runExtends_siblings hv hnc hB hst hst' hne (hLt ▸ h₁)
      (hBr ▸ runExtends_trans hl₀B h₂)
  have hjL : jL < j := by
    have hlt' := emittedAt_time_lt hv haL hc (haLs ▸ hlt)
    by_contra hle
    exact hlt'.not_ge (cutTime_le hv (by omega : j + 1 ≤ jL + 1) (emittedAt_lt_length hv haL))
  rcases hQc L n hL hst c j hc hjz hlt st' hst' hne l₀ hl₀ hfl hl₀B with hQ₀ | ⟨_, hEarly⟩
  swap
  · exact key aL.target hLaL (hEarly aL jL hjL haL haLs)
  rcases lt_trichotomy L.slot l₀.slot with hs | hs | hs
  · obtain ⟨-, a, ja, hja, ha, has, hl₀a⟩ := refinedCountedBefore_iff.mp hC l₀ j hQ₀
    have hjaz := (cutTime_le hv (by omega : ja + 1 ≤ j) hi.le).trans (hQz l₀ j hQ₀)
    have hLa := statusPrior_iff.mp hprior L n hL hst a ja hja ha hjaz (by omega)
      (hBA L n hL (hQz L n hL) a ja ha hjaz (by omega))
    exact key a.target hLa hl₀a
  · rcases nodesComparable_iff.mp (refinedSameSlot_iff.mp hS L n l₀ j hL hQ₀ hs) with h | h
    · exact key l₀.target h ⟨B, hB, .refl⟩
    · exact key L.target ⟨B, hB, .refl⟩ h
  · have hjLz := (cutTime_le hv (by omega : jL + 1 ≤ j + 1) hi).trans hjz
    have hab₀ := hBA l₀ j hQ₀ (hQz l₀ j hQ₀) aL jL haL hjLz (by omega)
    have hl₀a : RunExtends r l₀.target aL.target := by
      by_cases hp : l₀.target.status = .pending
      · obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hab₀
        have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT aL.target.status
        rwa [hRr, hTr, ← hp] at h
      · exact statusPrior_iff.mp hprior l₀ j hQ₀ hp aL jL hjL haL hjLz (by omega) hab₀
    exact key aL.target hLaL hl₀a

end Consensus.EpbsGoldilocks

end
