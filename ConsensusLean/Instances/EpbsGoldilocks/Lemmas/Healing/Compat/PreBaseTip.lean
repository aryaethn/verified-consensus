module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSources
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined

/-! # Confirmed tips whose record predates the opening's regular read

`PreBaseTipCovered` (`HealedSources`) at the base `d = ts(B.slot) + 6Δ`, the time of the regular
read of the opening's slot. A ready reader's record evolves after `d` only by confirmation writes
at events after `d`, which are post-base confirmation outputs (`ConfRecord`); so its record is
either such an output or its record at the last cut before those events. That record extends the
opening `⟨B, PENDING⟩` (`AfterOpening`) and is below a reset source (`BelowResetSource`).
`preBaseTipCovered_of_parts` composes these; it covers every non-floor tip, whatever its record's
writer. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: the record after the opening's regular read extends the opening.** For a ready
reader at a cut in `(d, z]`, the cut `N` at or before it that splits its events at `d` (those
before `N` at or before `d`, those from `N` up to the reader's cut after `d`) has a record
extending `⟨B, PENDING⟩`. -/
def AfterOpening (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) (d z : Time) : Prop :=
  ∀ v i, ReadyCut r v i → d < r.2.cutTime i → r.2.cutTime i ≤ z →
    ∃ N ≤ i, (∀ k < N, evtTime r k ≤ d) ∧ (∀ k, N ≤ k → k < i → d < evtTime r k) ∧
      RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r v N).node.ac.latestConfirmed

theorem afterOpening_iff {B : Beacon (Fintype.card V)} {d z : Time} :
    AfterOpening r B d z ↔ ∀ v i, ReadyCut r v i → d < r.2.cutTime i → r.2.cutTime i ≤ z →
      ∃ N ≤ i, (∀ k < N, evtTime r k ≤ d) ∧ (∀ k, N ≤ k → k < i → d < evtTime r k) ∧
        RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r v N).node.ac.latestConfirmed := Iff.rfl

/-- **Named input: a record extending the opening is below a reset source.** At an honest cut
whose events are all at or before `d`, a record extending `⟨B, PENDING⟩` is below the target of a
reset-family source (`ResetSources`). -/
def BelowResetSource (r : (epbsSystem ep V).Run) (g : Time) (B : Beacon (Fintype.card V))
    (d z : Time) : Prop :=
  ∀ v N, HonestCut r v N → (∀ k < N, evtTime r k ≤ d) →
    RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r v N).node.ac.latestConfirmed →
    RefinedSourceOf r (ResetSources r g z) (Reads.atCut r v N).node.ac.latestConfirmed

theorem belowResetSource_iff {g : Time} {B : Beacon (Fintype.card V)} {d z : Time} :
    BelowResetSource r g B d z ↔ ∀ v N, HonestCut r v N → (∀ k < N, evtTime r k ≤ d) →
      RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r v N).node.ac.latestConfirmed →
      RefinedSourceOf r (ResetSources r g z) (Reads.atCut r v N).node.ac.latestConfirmed :=
  Iff.rfl

/-- A record write is a confirmation event of its writer. -/
private theorem confirmedEventAt_of_write {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))} {ℓ} (he : (eventLog r v a)[p]? = some en)
    (hc : en.cut = .ac ℓ) {x : Node} (hw : Compat.RecordWrite en ℓ (evtTime r a) x) :
    ∃ m, ConfirmedEventAt r v a p x m := by
  rcases (Compat.recordWrite_iff.mp hw).2 with ⟨U, hU, hsel, -⟩ | ⟨q, hq, hk, -, hsel, -, -⟩
  · exact ⟨_, confirmedEventAt_iff.mpr ⟨en, he, ℓ, hc, Or.inr ⟨rfl, U, hU, hsel⟩⟩⟩
  · exact ⟨q.slot, confirmedEventAt_iff.mpr ⟨en, he, ℓ, hc, Or.inl ⟨q, hq, hk, rfl, hsel⟩⟩⟩

/-- **After `N`, the record is unchanged or a post-base confirmation output.** -/
private theorem record_after (hv : (epbsSystem ep V).Valid r) {d z : Time} {v : V} {N : Nat} :
    ∀ k, N ≤ k → k ≤ r.2.events.length → r.2.cutTime k ≤ z →
      r.2.point.HonestAt v (r.2.cutTime k) → (∀ m, N ≤ m → m < k → d < evtTime r m) →
      (Reads.atCut r v k).node.ac.latestConfirmed = (Reads.atCut r v N).node.ac.latestConfirmed ∨
        ConfRecord r d z (fun _ _ => True) (Reads.atCut r v k).node.ac.latestConfirmed := by
  intro k hNk
  induction k, hNk using Nat.le_induction with
  | base => exact fun _ _ _ _ => Or.inl rfl
  | succ k hNk ih =>
    intro hk hkz hvk hd
    have hle : r.2.cutTime k ≤ r.2.cutTime (k + 1) := cutTime_le hv (Nat.le_succ k) hk
    rcases Compat.lastWrite_atCut r hv v k with h | ⟨p, en, he, ℓ, hc, hw⟩
    · rw [h]
      exact ih (by omega) (hle.trans hkz) (fun hf => hvk (r.2.point.faultyAt_mono hle hf))
        (fun m h1 h2 => hd m h1 (by omega))
    · right
      obtain ⟨m, hm⟩ := confirmedEventAt_of_write he hc hw
      exact confRecord_iff.mpr ⟨v, k, p, m, hm, hd k hNk (by omega), hkz, hvk, trivial⟩

set_option backward.isDefEq.respectTransparency false in
/-- **`PreBaseTipCovered` at the opening's regular read** from `AfterOpening` and
`BelowResetSource`: the tip is below its record (`confirmedReadAtCut_record_or_floor`), which is
a post-base confirmation output or the record at `N`, below a reset source. -/
theorem preBaseTipCovered_of_parts (hv : (epbsSystem ep V).Valid r) {g d z : Time}
    {B : Beacon (Fintype.card V)} (hA : AfterOpening r B d z) (hS : BelowResetSource r g B d z) :
    PreBaseTipCovered r g d z d (fun _ _ => True) := by
  refine preBaseTipCovered_iff.mpr ?_
  intro v i hvi hd hiz hne _
  have hcut : HonestCut r v i := ⟨hvi.1, hvi.2.1⟩
  have hrec := (confirmedReadAtCut_record_or_floor r v i).2.resolve_left hne
  have hx := runExtends_of_honestCut hv hcut hrec
  obtain ⟨N, hNi, hbefore, hafter, hBN⟩ := hA v i hvi hd hiz
  rcases record_after hv (d := d) (z := z) (N := N) i hNi hvi.1 hiz hvi.2.1 hafter with
    heq | hconf
  · have hNle : r.2.cutTime N ≤ r.2.cutTime i := cutTime_le hv hNi hvi.1
    have hNcut : HonestCut r v N :=
      ⟨hNi.trans hvi.1, fun hf => hvi.2.1 (r.2.point.faultyAt_mono hNle hf)⟩
    refine ⟨_, healedQ_iff.mpr (Or.inl (hS v N hNcut hbefore hBN)), ?_⟩
    rw [← heq]
    exact hx
  · exact ⟨_, healedQ_iff.mpr (Or.inr hconf), hx⟩

end Consensus.EpbsGoldilocks

end
