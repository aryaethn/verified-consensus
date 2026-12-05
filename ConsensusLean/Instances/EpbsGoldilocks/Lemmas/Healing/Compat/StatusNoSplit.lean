module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusAnchor
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RegularSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter

/-! # No sibling status above the voter's live locks (`StatusLockNoSplit`, lock clause)

A live lock `l₀` of the voter at the cut before a later honest cast `c`, above a sibling
`⟨B, st'⟩` of a FULL or EMPTY source `L = ⟨B, st⟩`, is a source of `Q` too (a high lock above the
floor: `StatusCutSource`). Two sources are then compared as in `nodesComparable_of_sources`
(Refined.lean), with the carry restricted to the ballots emitted before the cast
(`StatusPrior`), which is what the induction over the emission index provides:

* same slot: `RefinedSameSlot`;
* `L.slot < l₀.slot`: `l₀`'s counted ballot is emitted before `l₀`'s cut, so before the cast, and
  the carry of `L` reaches it;
* `l₀.slot < L.slot`: `L`'s counted ballot is of a slot below the cast's, so emitted before it
  (`emittedAt_time_lt`), and the carry of `l₀` (or, for a PENDING `l₀`, its beacon ancestry)
  reaches it.

Either way one node lies above both `⟨B, st⟩` and `⟨B, st'⟩`, which the refined tree forbids. A
current-slot lock is the second case: its counted ballot precedes the cast. This mirrors stock's
comparison of an authenticated record source with the anchor's lock
(Goldilocks/Lemmas/Growing/Obligations/Healthy/CurrentSources.lean:126-150); the status clause is
the one ePBS adds. The confirmations of the cast's event remain a named input
(`StatusConfirmNoSplit`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Two refined nodes of one beacon, the lower FULL or EMPTY, are equal. -/
theorem status_eq_of_extends_same {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {B : Beacon n} (hB : B ∈ Φ.tree)
    {s₁ s₂ : Status} (hs₁ : s₁ ≠ .pending) (h : Extends Φ ⟨B.root, s₁⟩ ⟨B.root, s₂⟩) :
    s₁ = s₂ := by
  rcases root_or_slot_lt hRoot h hB rfl with ⟨-, hp | he⟩ | ⟨C, hC, hCr, hlt⟩
  · exact (hs₁ hp).elim
  · exact (Node.mk.inj he).2
  · obtain rfl := hRoot hC hB hCr
    exact (lt_irrefl _ hlt).elim

/-- **No honest refined node is above two sibling statuses.** -/
theorem not_runExtends_siblings (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    {st st' : Status} (hst : st ≠ .pending) (hst' : st' ≠ .pending) (hne : st' ≠ st) {y : Node}
    (h₁ : RunExtends r ⟨B.root, st⟩ y) (h₂ : RunExtends r ⟨B.root, st'⟩ y) : False := by
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc h₁ h₂) with h | h <;>
    obtain ⟨F, -, h⟩ := runExtends_iff.mp h
  · exact hne (status_eq_of_extends_same (Φ := ⟨HonestBlocks r, F, ∅⟩) hinj hB hst h).symm
  · exact hne (status_eq_of_extends_same (Φ := ⟨HonestBlocks r, F, ∅⟩) hinj hB hst' h)

/-- **Named input: a live lock above a sibling status is a source.** A lock held at cut `j` by a
node honest after event `j`, of a slot above `L.slot - k`, with its target above a status node of
`L`'s beacon, belongs to `Q` at `j`. For the high source family: the slot clears the floor
(`σ + k ≤ L.slot`) and the target is above `L`'s high beacon. -/
def StatusCutSource (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ v j, j < r.2.events.length →
    r.2.point.HonestAt v (r.2.cutTime (j + 1)) →
    ∀ l₀ ∈ (Reads.atCut r v j).node.ac.locks,
      L.slot < l₀.slot + (Family.params (Reads.atCut r v j)).k + 1 →
      ∀ st', RunExtends r ⟨L.target.root, st'⟩ l₀.target → Q l₀ j

theorem statusCutSource_iff {Q : Lock → Nat → Prop} : StatusCutSource r Q ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ v j, j < r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime (j + 1)) →
      ∀ l₀ ∈ (Reads.atCut r v j).node.ac.locks,
        L.slot < l₀.slot + (Family.params (Reads.atCut r v j)).k + 1 →
        ∀ st', RunExtends r ⟨L.target.root, st'⟩ l₀.target → Q l₀ j := Iff.rfl

/-- **Named input: no sibling status above the cast event's confirmations** (the confirmation
clause of `StatusLockNoSplit`). -/
def StatusConfirmNoSplit (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
    StatusPrior r Q z j → ∀ st', st' ≠ .pending → st' ≠ L.target.status →
      ∀ q' ∈ Reads.talliesAt r (r.2.key c.signer) j, c ∉ q'.heads.support → ∀ x,
        Compat.Confirms (Family.params (Reads.atCut r (r.2.key c.signer) j)) q' x →
        ¬ RunExtends r ⟨L.target.root, st'⟩ x

theorem statusConfirmNoSplit_iff {Q : Lock → Nat → Prop} {z : Time} :
    StatusConfirmNoSplit r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
      StatusPrior r Q z j → ∀ st', st' ≠ .pending → st' ≠ L.target.status →
        ∀ q' ∈ Reads.talliesAt r (r.2.key c.signer) j, c ∉ q'.heads.support → ∀ x,
          Compat.Confirms (Family.params (Reads.atCut r (r.2.key c.signer) j)) q' x →
          ¬ RunExtends r ⟨L.target.root, st'⟩ x := Iff.rfl

/-- **`StatusLockNoSplit` from the source comparison.** The lock clause holds for a family with
counted provenance, same-slot comparability, the beacon carry and the floor `σ + k ≤ L.slot`
(through `StatusCutSource`), given the carry before the cast; the confirmation clause is
`StatusConfirmNoSplit`. -/
theorem statusLockNoSplit_of_sources (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} {z : Time}
    (hC : RefinedCountedBefore r Q) (hS : RefinedSameSlot r Q) (hQc : StatusCutSource r Q)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b)
    (hX : StatusConfirmNoSplit r Q z) : StatusLockNoSplit r Q z := by
  rw [statusLockNoSplit_iff]
  intro L n hL hst c j hc hjz hlt hab hprior st' hst' hne
  refine ⟨fun l₀ hl₀ hfl hl₀B => ?_,
    statusConfirmNoSplit_iff.mp hX L n hL hst c j hc hjz hlt hab hprior st' hst' hne⟩
  have hCB := honestChildBinds hv hnc
  obtain ⟨q₀, hq₀, -, hhon⟩ := emittedAt_iff.mp hc
  have hi : j < r.2.events.length := emittedAt_lt_length hv hc
  have hqt := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hi q₀ hq₀).1
  have hvh : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) := hqt ▸ hhon
  have hQ₀ : Q l₀ j := statusCutSource_iff.mp hQc L n hL hst _ j hi hvh l₀ hl₀ (by omega) st'
    hl₀B
  have hjz' : r.2.cutTime j ≤ z := (cutTime_le hv (by omega) hi).trans hjz
  obtain ⟨⟨B, hB, hBr⟩, aL, jL, hjLn, haL, haLs, hLaL⟩ := refinedCountedBefore_iff.mp hC L n hL
  have hLt : L.target = ⟨B.root, L.target.status⟩ := by
    cases hT : L.target; rw [hT] at hBr; simp only [Node.mk.injEq, and_true]; exact hBr.symm
  -- a node above `L.target` and `l₀.target` contradicts the sibling
  have key : ∀ y, RunExtends r L.target y → RunExtends r l₀.target y → False := fun y h₁ h₂ =>
    not_runExtends_siblings hv hnc hB hst hst' hne (hLt ▸ h₁)
      (hBr ▸ runExtends_trans hl₀B h₂)
  rcases lt_trichotomy L.slot l₀.slot with hs | hs | hs
  · -- `l₀`'s counted ballot precedes the cast; the carry of `L` reaches it
    obtain ⟨-, a, ja, hja, ha, has, hl₀a⟩ := refinedCountedBefore_iff.mp hC l₀ j hQ₀
    have hjaz : r.2.cutTime (ja + 1) ≤ z := (cutTime_le hv hja (by omega)).trans hjz'
    have hLa := statusPrior_iff.mp hprior L n hL hst a ja (by omega) ha hjaz (by omega)
      (hBA L n hL (hQz L n hL) a ja ha hjaz (by omega))
    exact key a.target hLa hl₀a
  · rcases nodesComparable_iff.mp (refinedSameSlot_iff.mp hS L n l₀ j hL hQ₀ hs) with h | h
    · exact key l₀.target h ⟨B, hB, .refl⟩
    · exact key L.target ⟨B, hB, .refl⟩ h
  · -- `L`'s counted ballot is of a slot below the cast's, so it precedes the cast
    have hjL : jL < j := by
      have hlt' := emittedAt_time_lt hv haL hc (haLs ▸ hlt)
      by_contra hle
      have := cutTime_le hv (a := j + 1) (b := jL + 1) (by omega)
        (emittedAt_lt_length hv haL)
      exact absurd hlt' (not_lt.mpr this)
    have hjLz : r.2.cutTime (jL + 1) ≤ z := 
      (cutTime_le hv (a := jL + 1) (b := j + 1) (by omega) hi).trans hjz
    have hab₀ := hBA l₀ j hQ₀ (hQz l₀ j hQ₀) aL jL haL hjLz (by omega)
    have hl₀a : RunExtends r l₀.target aL.target := by
      by_cases hp : l₀.target.status = .pending
      · obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hab₀
        have h := runExtends_pending_of_anc hCB hR hRT aL.target.status
        rwa [hRr, hTr, ← hp] at h
      · exact statusPrior_iff.mp hprior l₀ j hQ₀ hp aL jL hjL haL hjLz (by omega) hab₀
    exact key aL.target hLaL hl₀a

/-! ### The high source family -/

/-- **A node above a status node of a high beacon is high**, at any honest cut store holding its
root: heights grow along store ancestry and agree across stores. -/
theorem highAt_of_runExtends (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {H ρ : Nat} (hH : HighAt r H ρ) {s : Status} {y : Node}
    (h : RunExtends r ⟨ρ, s⟩ y) {v : V} {j : Nat} (hj : j ≤ r.2.events.length)
    (hvj : r.2.point.HonestAt v (r.2.cutTime j))
    (hy : ∃ Y ∈ (Reads.atCut r v j).node.fg.tree, Y.root = y.root) : HighAt r H y.root := by
  have hcoh := heldBlocks_coherent hv hnc
  have hsub := honestBlocks_subset_held (r := r)
  have hinj := hcoh.1.mono hsub
  have hreach (w : V) (m : Nat) := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w m)).1
  have hheld (w : V) (m : Nat) :
      (Reads.atCut r w m).node.fg.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, m, h⟩
  obtain ⟨x, i, hi, hxi, X, hX, hXr, hXh⟩ := highAt_iff.mp hH
  have hXH : X ∈ HonestBlocks r := store_subset_honestBlocks hv hi hxi hX
  obtain ⟨F, -, h⟩ := runExtends_iff.mp h
  obtain ⟨C, hC, hCr, hXC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hinj hXH
    (i := s) (y := y) (by rw [hXr]; exact h)
  obtain ⟨Y, hY, hYr⟩ := hy
  obtain rfl : Y = C := hcoh.1 (hheld v j hY) (hsub hC) (hYr.trans hCr.symm)
  have hXY := store_anc_of_held_anc hcoh (Goldilocks.Anc.mono hsub hXC) hY
  have hXv : X ∈ (Reads.atCut r v j).node.fg.tree := by
    rcases Relation.ReflTransGen.cases_head hXY with rfl | ⟨_, hp, _⟩
    · exact hY
    · exact hp.1
  rw [ProtocolBlocks.σ_eq_of_mem (hreach x i) (hreach v j) hcoh.1 (hheld x i) (hheld v j) hX
    hXv] at hXh
  exact highAt_iff.mpr ⟨v, j, hj, hvj, Y, hY, hYr,
    hXh.trans_le (Goldilocks.Healing.h_le_of_store_anc (hreach v j) hXY)⟩

/-- **`StatusCutSource` for the high source family**, given the floor `σ + k ≤ L.slot`: a live
lock of a node honest at the cut, above a status node of `L`'s high beacon, is a slow source
lock above the floor with a high target. -/
theorem statusCutSource_highSourceLock (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {σ H : Nat}
    (hfl : ∀ L n, HighSourceLock r σ H L n → σ + ep.k ≤ L.slot) :
    StatusCutSource r (HighSourceLock r σ H) := by
  rw [statusCutSource_iff]
  intro L n hL _ v j hj hvj l₀ hl₀ hsl st' hB
  have hk : (Family.params (Reads.atCut r v j)).k = ep.k := rfl
  have hfL := hfl L n hL
  have hvj' : r.2.point.HonestAt v (r.2.cutTime j) :=
    fun hf => hvj (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hj) hf)
  obtain ⟨R, hR, hRr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).2.2.1 l₀ hl₀
  refine highSourceLock_iff.mpr ⟨sourceLock_iff.mpr (Or.inr ⟨hj.le, v, hvj', hl₀, by omega⟩), ?_⟩
  exact highAt_of_runExtends hv hnc (highSourceLock_iff.mp hL).2 hB hj.le hvj' ⟨R, hR, hRr⟩

/-! ### The confirmations of the cast's event -/

/-- **Named input: the cast event's confirmations have an earlier honest supporter of a later
slot.** A confirmation `x` of a read the voter makes in the event of a later honest cast `c` is
below the target of an honest ballot of a slot above `L.slot`, emitted before the cast. The reads
of a cast event before the cast are optimistic reads of the cast's slot (`AC.tick` casts at
`ts + Δ` and reads regularly only at `ts + 2Δ`; a message event runs `optimistic` before
`tryHead`), so the supporter is a member of a slot-`c.slot` quorum other than the voter, whose
own slot-`c.slot` ballot does not exist yet (`A.voted ≠ c.slot`). -/
def StatusEventSupport (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → L.slot < c.slot →
    ∀ q' ∈ Reads.talliesAt r (r.2.key c.signer) j, c ∉ q'.heads.support → ∀ x,
      Compat.Confirms (Family.params (Reads.atCut r (r.2.key c.signer) j)) q' x →
      ∃ a j', j' < j ∧ EmittedAt r a j' ∧ L.slot < a.slot ∧ RunExtends r x a.target

theorem statusEventSupport_iff {Q : Lock → Nat → Prop} {z : Time} : StatusEventSupport r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot < c.slot →
      ∀ q' ∈ Reads.talliesAt r (r.2.key c.signer) j, c ∉ q'.heads.support → ∀ x,
        Compat.Confirms (Family.params (Reads.atCut r (r.2.key c.signer) j)) q' x →
        ∃ a j', j' < j ∧ EmittedAt r a j' ∧ L.slot < a.slot ∧ RunExtends r x a.target := Iff.rfl

/-- **`StatusConfirmNoSplit` from the earlier supporter**: the carry before the cast takes `L` to
the supporter, which is then above `⟨B, st⟩` and, through `x`, above `⟨B, st'⟩`. -/
theorem statusConfirmNoSplit_of_support (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} {z : Time}
    (hC : RefinedCountedBefore r Q) (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b)
    (hE : StatusEventSupport r Q z) : StatusConfirmNoSplit r Q z := by
  rw [statusConfirmNoSplit_iff]
  intro L n hL hst c j hc hjz hlt _ hprior st' hst' hne q' hq' hcq x hx hxB
  obtain ⟨a, j', hj', ha, has, hxa⟩ :=
    statusEventSupport_iff.mp hE L n hL hst c j hc hjz hlt q' hq' hcq x hx
  have hi : j < r.2.events.length := emittedAt_lt_length hv hc
  have hj'z : r.2.cutTime (j' + 1) ≤ z := (cutTime_le hv (by omega) hi).trans hjz
  have hLa := statusPrior_iff.mp hprior L n hL hst a j' hj' ha hj'z has
    (hBA L n hL (hQz L n hL) a j' ha hj'z has)
  obtain ⟨⟨B, hB, hBr⟩, -⟩ := refinedCountedBefore_iff.mp hC L n hL
  have hLt : L.target = ⟨B.root, L.target.status⟩ := by
    cases hT : L.target; rw [hT] at hBr; simp only [Node.mk.injEq, and_true]; exact hBr.symm
  exact not_runExtends_siblings hv hnc hB hst hst' hne (hLt ▸ hLa)
    (hBr ▸ runExtends_trans hxB hxa)

/-- **The reads of a cast event are optimistic reads of the cast's slot.** Every tally of an event
carries the event's time (`tally_frame_retained`). A regular tally's time is `ts(s + 1) + 2Δ`
(`regular_event`), never in the cast's window `[ts c, ts c + Δ]` (`emittedAt_time`); an
optimistic tally reads the slot of its time (`optimistic_event`), the cast's slot. -/
theorem castEvent_read (hv : (epbsSystem ep V).Valid r) {c : HeadVote (Fintype.card V)}
    {j : Nat} (hc : EmittedAt r c j) {q' : Tally (Fintype.card V)}
    (hq' : q' ∈ Reads.talliesAt r (r.2.key c.signer) j) {x : Node}
    (hx : Compat.Confirms (Family.params (Reads.atCut r (r.2.key c.signer) j)) q' x) :
    q'.kind = .optimistic ∧ q'.slot = c.slot := by
  have hi : j < r.2.events.length := emittedAt_lt_length hv hc
  have hqt := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hi q' hq').1
  obtain ⟨hlo, hhi⟩ := emittedAt_time hv hc
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  rcases Compat.confirms_iff.mp hx with ⟨hk, -⟩ | ⟨hk, -⟩
  · exfalso
    obtain ⟨-, -, -, -, A, hA, -⟩ := Family.regular_event hv _ hq' hk
    obtain ⟨hts, -⟩ := AC.regTally_iff.mp hA
    have ht : r.2.cutTime (j + 1) = 4 * r.1.ΔAC * ((q'.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC :=
      hqt ▸ hts
    rw [ht] at hlo hhi
    by_cases hs : q'.slot + 1 < c.slot
    · have h3 : ((q'.slot + 1 : Nat) : Int) + 1 ≤ c.slot := by exact_mod_cast hs
      have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
      linarith
    · have h3 : (c.slot : Int) ≤ ((q'.slot + 1 : Nat) : Int) := by
        exact_mod_cast Nat.le_of_not_lt hs
      have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
      linarith
  · refine ⟨hk, ?_⟩
    obtain ⟨hs, -⟩ := AC.optTally_iff.mp (Family.optimistic_event hv _ hq' hk)
    obtain ⟨q, hq, hqe, -⟩ := emittedAt_iff.mp hc
    obtain ⟨-, -, hcs, -⟩ := walkInput_of_head_cast r hv hq hqe
    have hqt₀ := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hi q hq).1
    rw [hs, hcs, hqt, hqt₀]

/-- Only the node of an event records tallies at it. -/
theorem talliesAt_node {y : V} {i : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y i) : ∀ ev, r.2.events[i]? = some ev → ev.node = y := by
  intro ev hev
  by_contra hne
  obtain ⟨h1, -⟩ := Family.atCut_succ_other (r := r) y (i := i)
    (fun ev' h => by rw [hev] at h; cases h; exact hne)
  have hnil : Reads.talliesAt r y i = [] := by
    unfold Reads.talliesAt
    rw [h1]
    simp
  rw [hnil] at hq
  cases hq

/-- **Named input: an optimistic confirmation has a three-quarter quorum of supporters**
(`optimistic_quorum`, SameSlotRun.lean, with its supporter set `optimisticSupporters` as the
witness): ballots of the read's support extending the confirmation, whose signers make three
quarters of the committee. -/
def OptimisticQuorum (r : (epbsSystem ep V).Run) : Prop :=
  ∀ (L : Family.Local ep (Model.pubOf r.1)) (q : Tally (Fintype.card V)) (x : Node),
    q.kind = .optimistic → Compat.Confirms (Family.params L) q x →
    ∃ S : Finset (HeadVote (Fintype.card V)),
      3 * min (Fintype.card V) ep.headSeats ≤ 4 * (S.image Ballot.signer).card ∧
      ∀ b ∈ S, b ∈ q.heads.support ∧ Extends q.frame x b.target

theorem optimisticQuorum_iff : OptimisticQuorum r ↔
    ∀ (L : Family.Local ep (Model.pubOf r.1)) (q : Tally (Fintype.card V)) (x : Node),
      q.kind = .optimistic → Compat.Confirms (Family.params L) q x →
      ∃ S : Finset (HeadVote (Fintype.card V)),
        3 * min (Fintype.card V) ep.headSeats ≤ 4 * (S.image Ballot.signer).card ∧
        ∀ b ∈ S, b ∈ q.heads.support ∧ Extends q.frame x b.target := Iff.rfl

/-- `OptimisticQuorum` holds in every run (`optimistic_quorum`). -/
theorem optimisticQuorum_of_run : OptimisticQuorum r :=
  fun _ _ _ hk hc => ⟨optimisticSupporters _ _, optimistic_quorum hk hc⟩

/-- **`StatusEventSupport` from the optimistic quorum.** The read is optimistic, of the cast's
slot (`castEvent_read`); under the committee fault bound at the horizon it has an honest
supporter emitted at the event or before (`optimistic_supporter_emitted`); at the event itself it
would be the cast (one ballot per signer and slot, `HonestEmitsOnce`), which a pre-cast read does
not hold. -/
theorem statusEventSupport_of_quorum (hv : (epbsSystem ep V).Valid r)
    {Q : Lock → Nat → Prop} {z : Time} {σ : Nat} (hF : CommitteeHonestHalf r σ)
    (hσ : ∀ L n, Q L n → σ ≤ L.slot) (hE : HonestEmitsOnce r) (hOQ : OptimisticQuorum r) :
    StatusEventSupport r Q z := by
  rw [statusEventSupport_iff]
  intro L n hL _ c j hc _ hlt q' hq' hcq x hx
  obtain ⟨hk, hqs⟩ := castEvent_read hv hc hq' hx
  obtain ⟨S, hS3, hSm⟩ := optimisticQuorum_iff.mp hOQ _ q' x hk hx
  have hi : j < r.2.events.length := emittedAt_lt_length hv hc
  have hjH : r.2.cutTime (j + 1) ≤ r.2.horizon := by
    have hv' : r.2.ExecutionValid := hv
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hi]
    exact (hv'.in_horizon _ (List.getElem_mem hi)).2
  obtain ⟨hlo, -⟩ := emittedAt_time hv hc
  have hvh : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) := by
    obtain ⟨q₀, hq₀, -, hhon⟩ := emittedAt_iff.mp hc
    have hqt := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hi q₀ hq₀).1
    exact hqt ▸ hhon
  obtain ⟨b, j', hj', hbe, hbs, hxb, hbq, -⟩ := optimistic_supporter_emitted hv hi hvh hq' hk
    hjH (hqs ▸ committeeHonestHalf_iff.mp hF c.slot (by have := hσ L n hL; omega)
      (hlo.trans hjH)) hS3 hSm
  refine ⟨b, j', ?_, hbe, by omega, hxb⟩
  rcases Nat.lt_or_eq_of_le hj' with h | rfl
  · exact h
  · exfalso
    -- emitted at the cast's event: the event's node is both signers'
    obtain ⟨qb, hqb, -, -⟩ := emittedAt_iff.mp hbe
    obtain ⟨ev, hev⟩ : ∃ ev, r.2.events[j']? = some ev := ⟨_, List.getElem?_eq_getElem hi⟩
    have hsig : b.signer = c.signer :=
      r.2.key.injective ((talliesAt_node hqb ev hev).symm.trans (talliesAt_node hq' ev hev))
    exact hcq (honestEmitsOnce_iff.mp hE b c j' j' hbe hc hsig (hbs.trans hqs) ▸ hbq)

/-! ### Sources compared before an event -/

/-- **Two sources are comparable given the carry before an event** (the comparison of
`statusLockNoSplit_of_sources` with a source `L'` held by the event's cut): for a FULL or EMPTY
source `L` below a cast `c` at event `j` and a source `L'` held at a cut `n' ≤ j`, the targets
are comparable: by same-slot comparability, by the carry of `L` to `L'`'s counted ballot (emitted
before `n'`), or by the carry of `L'` (or its beacon ancestry) to `L`'s counted ballot (of a slot
below `c`'s, so emitted before `j`). The form of `nodesComparable_of_sources` (Refined.lean)
inside the induction. -/
theorem sourcesComparable_before (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} {z : Time}
    (hC : RefinedCountedBefore r Q) (hS : RefinedSameSlot r Q)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b)
    {L : Lock} {n : Nat} (hL : Q L n) (hst : L.target.status ≠ .pending)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hlt : L.slot < c.slot) (hprior : StatusPrior r Q z j)
    {L' : Lock} {n' : Nat} (hL' : Q L' n') (hn' : n' ≤ j) :
    NodesComparable r L.target L'.target := by
  have hCB := honestChildBinds hv hnc
  have hi : j < r.2.events.length := emittedAt_lt_length hv hc
  obtain ⟨-, aL, jL, hjLn, haL, haLs, hLaL⟩ := refinedCountedBefore_iff.mp hC L n hL
  rcases lt_trichotomy L.slot L'.slot with hs | hs | hs
  · obtain ⟨-, a, ja, hja, ha, has, hl₀a⟩ := refinedCountedBefore_iff.mp hC L' n' hL'
    have hjaz : r.2.cutTime (ja + 1) ≤ z := (cutTime_le hv (by omega) hi).trans hjz
    have hLa := statusPrior_iff.mp hprior L n hL hst a ja (by omega) ha hjaz (by omega)
      (hBA L n hL (hQz L n hL) a ja ha hjaz (by omega))
    exact nodesComparable_of_common hv hnc hLa hl₀a
  · exact refinedSameSlot_iff.mp hS L n L' n' hL hL' hs
  · have hjL : jL < j := by
      have hlt' := emittedAt_time_lt hv haL hc (haLs ▸ hlt)
      by_contra hle
      have := cutTime_le hv (a := j + 1) (b := jL + 1) (by omega)
        (emittedAt_lt_length hv haL)
      exact absurd hlt' (not_lt.mpr this)
    have hjLz : r.2.cutTime (jL + 1) ≤ z :=
      (cutTime_le hv (a := jL + 1) (b := j + 1) (by omega) hi).trans hjz
    have hn'z : r.2.cutTime n' ≤ z := hQz L' n' hL'
    have hab₀ := hBA L' n' hL' hn'z aL jL haL hjLz (by omega)
    have hl₀a : RunExtends r L'.target aL.target := by
      by_cases hp : L'.target.status = .pending
      · obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hab₀
        have h := runExtends_pending_of_anc hCB hR hRT aL.target.status
        rwa [hRr, hTr, ← hp] at h
      · exact statusPrior_iff.mp hprior L' n' hL' hp aL jL hjL haL hjLz (by omega) hab₀
    exact nodesComparable_of_common hv hnc hLaL hl₀a

end Consensus.EpbsGoldilocks

end
