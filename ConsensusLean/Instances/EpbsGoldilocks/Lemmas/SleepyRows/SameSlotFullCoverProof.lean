module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotFullPreCutoff
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SleepyInvariantAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWildcardQuorum
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry

/-! # The same-slot FULL record cover, by the read's clock

`SameSlotFullCover` in three windows of the read cut `k`, split first on the reader's clock and
then on the cut's time: before the slot's support cutoff `ts(s) + 2Δ` the record's lock covers it
(`sameSlotFull_cover_before_cutoff`); from the cutoff while the cut is before `ts(s + 1) + 2Δ` the
score view scores the selection's optimistic tally (`sameSlotRead_wildcard_between_cutoffs`);
afterwards the named input `SameSlotFullAfterCutoff`. With it the Sleepy invariant follows
(`sleepyInvariant_of_afterCutoff`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Named input: the same-slot FULL record cover after both cutoffs**: `SameSlotFullCover` at a
read cut whose clock is at least `ts(s) + 2Δ` and whose time is at least `ts(s + 1) + 2Δ`. -/
def SameSlotFullAfterCutoff (r : (epbsSystem ep V).Run) : Prop :=
  ∀ y i k, i ≤ k → ReadyCut r y i → ReadyCut r y k →
    ∀ j₀ q s, j₀ < i →
      SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
      s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) →
    let x := confirmedReadAtCut r y i
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    x = (Reads.atCut r y i).node.ac.latestConfirmed → x.status = .full →
    (Family.params L).slot L.time ≤ s + 1 → ¬ RunExtends r x ⟨Φ.F.root, .pending⟩ →
    4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ L.time → 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ r.2.cutTime k →
      (∃ l₀ : Lock, l₀ ∈ L.node.ac.locks ∧ (Family.params L).slot L.time ≤ l₀.expiry ∧
        (∃ C ∈ Φ.tree, C.root = l₀.target.root) ∧ Extends Φ x l₀.target) ∨
      ReadWildcardCover r y k x

theorem sameSlotFullAfterCutoff_iff {r : (epbsSystem ep V).Run} : SameSlotFullAfterCutoff r ↔
    ∀ y i k, i ≤ k → ReadyCut r y i → ReadyCut r y k →
      ∀ j₀ q s, j₀ < i →
        SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
        s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) →
      let x := confirmedReadAtCut r y i
      let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      x = (Reads.atCut r y i).node.ac.latestConfirmed → x.status = .full →
      (Family.params L).slot L.time ≤ s + 1 → ¬ RunExtends r x ⟨Φ.F.root, .pending⟩ →
      4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ L.time → 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ r.2.cutTime k →
        (∃ l₀ : Lock, l₀ ∈ L.node.ac.locks ∧ (Family.params L).slot L.time ≤ l₀.expiry ∧
          (∃ C ∈ Φ.tree, C.root = l₀.target.root) ∧ Extends Φ x l₀.target) ∨
        ReadWildcardCover r y k x := Iff.rfl

variable {r : (epbsSystem ep V).Run}

/-- **`SameSlotFullCover` on the Sleepy path**, from the after-cutoff case. -/
theorem sameSlotFullCover_of_sleepy (hrun : SleepyRun r) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    (hpost : SameSlotFullAfterCutoff r) : SameSlotFullCover r := by
  rw [sameSlotFullCover_iff]
  intro y i k hik hi hk j₀ q s hj₀ hS hopt x L Φ hx hfull hsl hF
  by_cases hpre : (Reads.atCut r y k).time < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC
  · exact sameSlotFull_cover_before_cutoff hrun hfr hsafe hik hi hk hj₀ hS hopt hx hfull hsl hF
      hpre
  by_cases hmid : r.2.cutTime k < 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
  · refine Or.inr (sameSlotRead_wildcard_between_cutoffs hrun hfr hsafe hj₀ hik hi hk
      (hx ▸ hS) hopt (not_lt.mp hpre) hmid hF)
  · exact sameSlotFullAfterCutoff_iff.mp hpost y i k hik hi hk j₀ q s hj₀ hS hopt hx hfull hsl hF
      (not_lt.mp hpre) (not_lt.mp hmid)

/-- **The Sleepy invariant** from the after-cutoff case of the same-slot FULL record cover. -/
theorem sleepyInvariant_of_afterCutoff (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hpost : SameSlotFullAfterCutoff r) : SleepyInvariant r :=
  sleepyInvariant_of_fullCover hrun hsvc hfr
    (sameSlotFullCover_of_sleepy hrun hfr (sleepy_eventSafety hrun hsvc hfr) hpost)

end Consensus.EpbsGoldilocks

end
