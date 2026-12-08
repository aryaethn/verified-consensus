module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined

/-! # Directional read extension from event safety and head cover

The `extension` field of `SleepyInvariant` asks that a reader's confirmed read at a ready cut
`i` lie below its confirmed read at any later ready cut `k`. The earlier read is below the
finalized floor or below an earlier honest confirmation event
(`confirmed_read_below_floor_or_event`). Below the floor, the floor only advances. Below an event
`c`, event safety makes every confirmation of the reader in `[i, k)` comparable with `c`, hence
with the read (ancestors of `c` form a chain), and `confirmed_forward_of_comparable_writes` moves
the read forward once the later cut's head covers it. That head cover is the remaining named
input (`ReadHeadCover`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Named input: the later ready cut's head covers the earlier confirmed read.** For a reader
ready at cuts `i ≤ k`, the read at `i` is below the finalized root at `k`, or below the output
head at `k` in the frame at `k`. -/
def ReadHeadCover (r : (epbsSystem ep V).Run) : Prop :=
  ∀ y i k, i ≤ k → ReadyCut r y i → ReadyCut r y k →
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let x := confirmedReadAtCut r y i
    RunExtends r x ⟨Φ.F.root, .pending⟩ ∨ Extends Φ x (headReadAtCut r y k)

theorem readHeadCover_iff {r : (epbsSystem ep V).Run} : ReadHeadCover r ↔
    ∀ y i k, i ≤ k → ReadyCut r y i → ReadyCut r y k →
      let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      let x := confirmedReadAtCut r y i
      RunExtends r x ⟨Φ.F.root, .pending⟩ ∨ Extends Φ x (headReadAtCut r y k) := Iff.rfl

private theorem honestCut_of_ready {r : (epbsSystem ep V).Run} {y : V} {i : Nat}
    (h : ReadyCut r y i) : HonestCut r y i := ⟨h.1, h.2.1⟩

/-- **Directional read extension** (the `extension` field of `SleepyInvariant`), from event
safety (`SleepyInvariant.eventSafety`, taken verbatim) and the later cut's head cover. -/
theorem read_extension_of_headCover {r : (epbsSystem ep V).Run} (hclean : CleanRun r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length →
      EventWithin r i x → EventWithin r i y → CompatibleNodes r x y)
    (hcover : ReadHeadCover r) :
    ∀ y i j, i ≤ j → ReadyCut r y i → ReadyCut r y j →
      RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j) := by
  intro y i k hik hi hk
  have hv := hclean.1
  have hci := honestCut_of_ready hi
  have hck := honestCut_of_ready hk
  rcases confirmed_read_below_floor_or_event hv hci with hF | ⟨c, hc, hxc⟩
  · exact source_extends_confirmed_of_honestCut hv hck
      (Or.inl (floor_coverage_mono hclean hik hck hF))
  refine confirmed_forward_of_comparable_writes hclean hik hck ?_
    (healedHeadCovers_iff.mpr (hcover y i k hik hi hk))
  intro l hil hlk p x hx
  -- the write is an event within `k`, as is `c`
  have hll : l < r.2.events.length := lt_of_lt_of_le hlk hck.1
  have hhon : r.2.point.HonestAt y (evtTime r l) := by
    have h := (honestCut_of_le hv (Nat.succ_le_of_lt hlk) hck).2
    simpa only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hll] using h
  have hxE : EventWithin r k x := ⟨y, l, p, hlk, hhon, hx⟩
  obtain ⟨y', l', p', hl', hh', hc'⟩ := hc
  have hcE : EventWithin r k c := ⟨y', l', p', lt_of_lt_of_le hl' hik, hh', hc'⟩
  rcases hsafe k c x hck.1 hcE hxE with hcx | hxc'
  · exact nodesComparable_iff.mpr (Or.inl (runExtends_trans hxc hcx))
  · exact nodesComparable_of_common hv hclean.2 hxc hxc'

end Consensus.EpbsGoldilocks

end
