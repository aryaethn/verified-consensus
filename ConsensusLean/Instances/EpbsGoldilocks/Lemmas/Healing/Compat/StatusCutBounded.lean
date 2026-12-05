module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RegularSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore

/-! # Source comparison at a bounded cast

The sibling lock need only belong to the induction family at the actual cast cut. This keeps
the cutoff and the live-lock bound available, without dropping any lock from the anchor test.
-/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A stored high lock at a node honest at reset has an absolute floor. Its writing read
confirmed a descendant of its present target, so the node already held a high block then.
A regular write can label the previous slot; an optimistic write cannot. -/
theorem highHeldLock_slot_floor (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g : Time} {v : V} {n : Nat} {l : Lock}
    (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hvr : r.2.point.HonestAt v (resetCut r g))
    (hl : l ∈ (Reads.atCut r v n).node.ac.locks) (hH : HighAt r (resetHeight r g) l.target.root) :
    (g / (4 * r.1.ΔAC)).toNat + 2 ≤ l.slot := by
  obtain ⟨j, hjn, q, hq, hqs, -, -, x, hx, hPath⟩ := writer_atCut v n l hl
  have hj : j < r.2.events.length := hjn.trans_le hn
  have hvj : r.2.point.HonestAt v (r.2.cutTime (j + 1)) :=
    fun hf => hvn (r.2.point.faultyAt_mono (cutTime_le hv (by omega) hn) hf)
  obtain ⟨hqt, hRet⟩ := tally_frame_retained r.2 (show r.2.ExecutionValid from hv) v j hj q hq
  have hc : Compat.Confirms (Family.params (Reads.atCut r v j)) q x := hx
  have hxB : ∃ B ∈ q.frame.tree, B.root = x.root := by
    rcases Compat.confirms_iff.mp hc with ⟨-, h⟩ | ⟨-, _, _, h⟩
    · obtain ⟨B, hB, -, hBr, -⟩ := (Confirmation.deepest_spec h).1.1
      exact ⟨B, hB, hBr⟩
    · unfold Confirmation.optimisticSelect at h
      dsimp only at h
      split at h <;> try contradiction
      obtain ⟨B, hB, -, hBr, -⟩ := (Confirmation.deepest_spec h).1.1
      exact ⟨B, hB, hBr⟩
  obtain ⟨B, hB, hBr⟩ := hxB
  obtain ⟨X, hX, rfl⟩ := hRet hB
  obtain ⟨F, hF, -⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v n)).2.2.1 l hl
  have hsub := store_subset_honestBlocks hv hn hvn
  have hExt : RunExtends r ⟨l.target.root, l.target.status⟩ x :=
    runExtends_of_local hsub (hsub hF) hPath
  obtain ⟨w, k, _, _, Y, hY, hYr, hYH⟩ := highAt_iff.mp
    (highAt_of_runExtends hv hnc hH hExt (Nat.succ_le_of_lt hj) hvj ⟨X, hX, hBr⟩)
  have hcoh := (heldBlocks_coherent hv hnc).1
  have held {u : V} {i : Nat} {D : Beacon (Fintype.card V)}
      (h : D ∈ (Reads.atCut r u i).node.fg.tree) : D ∈ FGProjection.RunCuts.HeldBlocks r :=
    FGProjection.RunCuts.mem_heldBlocks.mpr ⟨u, i, h⟩
  obtain rfl : Y = X := hcoh (held hY) (held hX) (hYr.trans hBr.symm)
  have hr (u : V) (i : Nat) := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r u i)).1
  rw [ProtocolBlocks.σ_eq_of_mem (hr w k) (hr v (j + 1)) hcoh
    (fun _ h => held h) (fun _ h => held h) hY hX] at hYH
  have ht := resetCut_lt_of_high hv hnc hvr (Nat.succ_le_of_lt hj) hX hYH
  rw [resetCut_eq, ← hqt] at ht
  by_contra hf
  have hΔ := r.1.ΔAC_pos
  have hs : ((l.slot + 1 : Nat) : Time) + 1 ≤
      (((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Time) := by exact_mod_cast (by omega)
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * r.1.ΔAC by positivity)
  rcases Compat.confirms_iff.mp hc with ⟨hreg, -⟩ | ⟨hopt, -⟩
  · obtain ⟨-, -, -, -, A, hA, -⟩ := Family.regular_event hv v hq hreg
    have h := (AC.regTally_iff.mp hA).1
    change q.time = 4 * r.1.ΔAC * (q.slot + 1 : Nat) + 2 * r.1.ΔAC at h
    rw [hqs] at h
    rw [mul_add, mul_one] at hmul
    linarith
  · have h := (AC.optTally_iff.mp (Family.optimistic_event hv v hq hopt)).2.1
    change q.time < 4 * r.1.ΔAC * q.slot + 2 * r.1.ΔAC at h
    rw [hqs] at h
    push_cast at hmul ht
    simp only [mul_add, mul_one] at hmul ht
    nlinarith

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

/-- At the reset floor, no boundary carry is needed. A later cast is at or after reset,
so its honest caster was honest at reset. Every sibling-line lock in its store then clears
the same absolute floor, even if it is older than the source. -/
theorem statusCutSourceBy_resetHigh (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} :
    StatusCutSourceBy r (fun L n =>
      HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n ∧
        n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z) z := by
  intro L n hL _ c j hc hjz hlt st' _ _ l₀ hl₀ _ hLine
  have hLslot := (highSourceLock_iff.mp hL.1).1.slot_ge
  have hLhigh := (highSourceLock_iff.mp hL.1).2
  have hj := emittedAt_lt_length hv hc
  obtain ⟨q, hq, -, hHon⟩ := emittedAt_iff.mp hc
  have hqt := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hj q hq).1
  have hvj : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) := hqt ▸ hHon
  have hvpre : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime j) :=
    fun hf => hvj (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hj) hf)
  have hslot : (g / (4 * r.1.ΔAC)).toNat + 3 ≤ c.slot := by omega
  have hreset : resetCut r g ≤ r.2.cutTime (j + 1) := by
    rw [resetCut_eq]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hslot)
      (show 0 ≤ 4 * r.1.ΔAC by linarith [r.1.ΔAC_pos])).trans
      (emittedAt_time hv hc).1
  have hvreset : r.2.point.HonestAt (r.2.key c.signer) (resetCut r g) :=
    fun hf => hvj (r.2.point.faultyAt_mono hreset hf)
  obtain ⟨B, hB, hBr⟩ :=
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key c.signer) j)).2.2.1 l₀ hl₀
  have hHigh := highAt_of_runExtends hv hnc hLhigh hLine hj.le hvpre ⟨B, hB, hBr⟩
  exact Or.inl (boundedHighSource_of_sibling_at_cast hv hnc hLhigh hc hjz hl₀
    (highHeldLock_slot_floor hv hnc hj.le hvpre hvreset hl₀ hHigh) hLine)

/-- High attestation provenance restricted to releases by the carry horizon. Later
releases are not used in the induction. -/
def AttSourcedByLockBy (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (H : Nat)
    (z : Time) : Prop :=
  ∀ j w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
    r.2.cutTime (j + 1) ≤ z → r.2.point.HonestAt w r.2.horizon →
    ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → H < a.h →
      ∃ l, Q l (j + 1) ∧ ∃ T ∈ FGProjection.RunCuts.HeldBlocks r, T.root = a.T ∧
        ∃ L ∈ FGProjection.RunCuts.HeldBlocks r, L.root = l.target.root ∧
          Goldilocks.Anc (FGProjection.RunCuts.HeldBlocks r) T L

theorem attSourcedByLockBy_iff {Q : Lock → Nat → Prop} {H : Nat} {z : Time} :
    AttSourcedByLockBy r Q H z ↔
      ∀ j w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
        r.2.cutTime (j + 1) ≤ z → r.2.point.HonestAt w r.2.horizon →
        ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → H < a.h →
          ∃ l, Q l (j + 1) ∧ ∃ T ∈ FGProjection.RunCuts.HeldBlocks r, T.root = a.T ∧
            ∃ L ∈ FGProjection.RunCuts.HeldBlocks r, L.root = l.target.root ∧
              Goldilocks.Anc (FGProjection.RunCuts.HeldBlocks r) T L := Iff.rfl

theorem AttSourcedByLock.byTime {Q : Lock → Nat → Prop} {H : Nat} {z : Time}
    (h : AttSourcedByLock r Q H) : AttSourcedByLockBy r Q H z :=
  fun i w t o hs ho _ => attSourcedByLock_iff.mp h i w t o hs ho

/-- High attestation releases by `z` have a fast joint source at or above the reset
label. In particular its label is at least the reset slot minus two; this bound comes
from attest-time provenance, not from the later cast that reads the attestation. -/
theorem attSourcedByLockBy_resetFast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3)) :
    AttSourcedByLockBy r
      (HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g)) (resetHeight r g) z :=
  (attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD hF)).byTime

/-- The fast attest-time witnesses also belong to the bounded mixed family. -/
theorem boundedHighSource_of_resetFast {g z : Time} {l : Lock} {n : Nat}
    (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z) :
    HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) l n ∧
      n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z := by
  have hσ : (g / (4 * r.1.ΔAC)).toNat + 2 ≤ (g / (4 * r.1.ΔAC)).toNat + 3 := by omega
  obtain ⟨hl, hh⟩ := highLock_iff.mp hl
  refine ⟨highSourceLock_iff.mpr ⟨sourceLock_iff.mpr ?_, hh⟩, hn, hnz⟩
  rcases jointLock_iff.mp hl with h | h
  · obtain ⟨hn, v, hv, hl, -, hf⟩ := honestFastLock_iff.mp h
    exact Or.inr ⟨hn, v, hv, hl, hσ.trans hf⟩
  · obtain ⟨v, i, t, pre, post, hni, he, hw, hds, hh, hlock, hf, hfl⟩ := h
    exact Or.inl (jointLock_iff.mpr (Or.inr
      ⟨v, i, t, pre, post, hni, he, hw, hds, hh, hlock, hf, hσ.trans hfl⟩))

/-- Every high attestation released by `z` comes from a fast member of the bounded
mixed family. Attestation provenance uses the attest-time state, not the post-tick store. -/
theorem attSourcedByLockBy_resetHigh (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3)) :
    AttSourcedByLockBy r (fun L n =>
      HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n ∧
        n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z) (resetHeight r g) z := by
  intro j w t o hs ho hjz hh a hm hH
  obtain ⟨l, hl, hLine⟩ := attSourcedByLockBy_iff.mp (attSourcedByLockBy_resetFast hv hnc hD hF)
    j w t o hs ho hjz hh a hm hH
  exact ⟨l, boundedHighSource_of_resetFast hl (sendsAt_time hs).2 hjz, hLine⟩

/-- Source comparison only uses closure at the current cast. Same-caster locks compare
in the local lock chain before any lookback. An older anchor that is not comparable this
way can be compared directly or carried to the source's counted ballot. -/
theorem statusLockNoSplit_of_sources_by_comp (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} {z : Time}
    (hC : RefinedCountedBefore r Q) (hS : RefinedSameSlot r Q) (hQc : StatusCutSourceBy r Q z)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b)
    (hOlder : ∀ L n, Q L n → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
      L.slot < c.slot → ∀ l₀, Q l₀ j → l₀ ∈ (Reads.atCut r (r.2.key c.signer) j).node.ac.locks →
      c.slot ≤ l₀.slot + (Family.params (Reads.atCut r (r.2.key c.signer) j)).k →
      l₀.slot < L.slot → ∀ a i, i < j → EmittedAt r a i → a.slot = L.slot →
      NodesComparable r L.target l₀.target ∨ BallotAbove r l₀.target.root a)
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
  let pre := Reads.atCut r (r.2.key c.signer) j
  let Φ := eraseFrame (Goldilocks.Node.frame pre.node)
  by_cases hLocal : L ∈ pre.node.ac.locks ∧ (∃ X ∈ Φ.tree, X.root = L.target.root) ∧
      (∃ X ∈ Φ.tree, X.root = l₀.target.root)
  · obtain ⟨hmem, hLroot, h₀root⟩ := hLocal
    obtain ⟨q, hq, -, hHon⟩ := emittedAt_iff.mp hc
    have hqt := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hi q hq).1
    have hvj : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime j) :=
      fun hf => (hqt ▸ hHon) (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hi) hf)
    have hnode := AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key c.signer) j)
    have hF := (Goldilocks.Store.cache_invariants _ _ _ _ hnode.1).1
    have hsub := store_subset_honestBlocks hv hi.le hvj
    have hchain := (Family.frame_wellFormed_atCut r (r.2.key c.signer) j).2.2.2.2
    rcases AC.locksComparable_iff.mp (AC.lockChain_iff.mp hchain) L hmem l₀ hl₀
      hLroot h₀root with h | h
    · exact key l₀.target (runExtends_of_local hsub (hsub hF) (LocalExtends.of_erase h))
        ⟨B, hB, .refl⟩
    · exact key L.target ⟨B, hB, .refl⟩
        (runExtends_of_local hsub (hsub hF) (LocalExtends.of_erase h))
  have hjL : jL < j := by
    have hlt' := emittedAt_time_lt hv haL hc (haLs ▸ hlt)
    by_contra hle
    exact hlt'.not_ge (cutTime_le hv (by omega : j + 1 ≤ jL + 1) (emittedAt_lt_length hv haL))
  rcases hQc L n hL hst c j hc hjz hlt st' hst' hne l₀ hl₀ hfl hl₀B with hQ₀ | ⟨_, hEarly⟩
  swap
  · exact key aL.target hLaL (hEarly aL jL hjL haL haLs)
  rcases lt_trichotomy L.slot l₀.slot with hs | hs | hs
  · obtain ⟨-, a, ja, hja, ha, has, hl₀a⟩ := refinedCountedBefore_iff.mp hC l₀ j hQ₀
    have hjaz := (cutTime_le hv (by omega : ja + 1 ≤ j + 1) hi).trans hjz
    have hLa := statusPrior_iff.mp hprior L n hL hst a ja hja ha hjaz (by omega)
      (hBA L n hL (hQz L n hL) a ja ha hjaz (has ▸ hs))
    exact key a.target hLa hl₀a
  · rcases nodesComparable_iff.mp (refinedSameSlot_iff.mp hS L n l₀ j hL hQ₀ hs) with h | h
    · exact key l₀.target h ⟨B, hB, .refl⟩
    · exact key L.target ⟨B, hB, .refl⟩ h
  · rcases hOlder L n hL c j hc hjz hlt l₀ hQ₀ hl₀ hfl hs aL jL hjL haL haLs with h | hab₀
    · rcases nodesComparable_iff.mp h with h | h
      · exact key l₀.target h ⟨B, hB, .refl⟩
      · exact key L.target ⟨B, hB, .refl⟩ h
    have hjLz := (cutTime_le hv (by omega : jL + 1 ≤ j + 1) hi).trans hjz
    have hl₀a : RunExtends r l₀.target aL.target := by
      by_cases hp : l₀.target.status = .pending
      · obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hab₀
        have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT aL.target.status
        rwa [hRr, hTr, ← hp] at h
      · exact statusPrior_iff.mp hprior l₀ j hQ₀ hp aL jL hjL haL hjLz (by omega) hab₀
    exact key aL.target hLaL hl₀a

/-- With beacon carry for every older source, comparison can use the earlier counted ballot. -/
theorem statusLockNoSplit_of_sources_by (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} {z : Time}
    (hC : RefinedCountedBefore r Q) (hS : RefinedSameSlot r Q) (hQc : StatusCutSourceBy r Q z)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b)
    (hX : StatusConfirmNoSplit r Q z) : StatusLockNoSplit r Q z := by
  refine statusLockNoSplit_of_sources_by_comp hv hnc hC hS hQc hQz hBA ?_ hX
  intro L n _ c j hc hjz _ l₀ hQ₀ _ _ hlt a i hi ha has
  exact Or.inr (hBA l₀ j hQ₀ (hQz l₀ j hQ₀) a i ha
    ((cutTime_le hv (Nat.succ_le_succ hi.le) (emittedAt_lt_length hv hc)).trans hjz) (has ▸ hlt))

end Consensus.EpbsGoldilocks

end
