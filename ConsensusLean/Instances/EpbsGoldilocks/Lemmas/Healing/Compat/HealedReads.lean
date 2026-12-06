module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedStatusFinal

/-! # The healed readers agree, with cast finality and the status final case discharged

`carriedOn_confLock_of_drained` and `healedReads_compatible_of_drained` (HealedCarry) with
cast finality and `StatusFinalCase` supplied by HealedStatusFinal, for a base `b` after
the drain slot `u` (`4Δu ≤ b`). The remaining named inputs are `ConfWalkDomain`
(P2), `ConfAnchor` (P1) and the pre-base tip coverage. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

private theorem fgAtCast_low {g z b : Time}
    (h : FGAtCast r z (ConfLock r b z fun _ _ => True)) : FGAtCastLow r g z b :=
  fgAtCastLow_iff.mpr fun l n hl _ => fgAtCast_iff.mp h l n hl

/-- **`CarriedOn` from the base `b` in a drained run**, for a base after the drain slot. -/
theorem carriedOn_confLock_healed (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b)
    (hDom : ConfWalkDomain r z (ConfLock r b z fun _ _ => True))
    (hAnc : ConfAnchor r z (ConfLock r b z fun _ _ => True)) :
    CarriedOn r g z b z fun _ _ => True :=
  carriedOn_confLock_of_drained hv hnc hD hAdm hb
    (fgAtCast_low (fgAtCast_confLock hv hnc hD hAdm hb hbu)) hDom hAnc
    (statusFinalCase_confLock hv hnc hD hAdm hb hbu)

/-- **The healed readers agree in a drained run** (the first conjunct of the healed read point),
for a base `b ≤ d ≤ z` after the drain slot with `max g 0 + 10Δ ≤ b`. -/
theorem healedReads_compatible (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b d : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b) (hbd : b ≤ d) (hdz : d ≤ z)
    (hDom : ConfWalkDomain r z (ConfLock r b z fun _ _ => True))
    (hAnc : ConfAnchor r z (ConfLock r b z fun _ _ => True))
    {b' : Time} {P' : Node → Nat → Prop} (hb'b : b' ≤ b) (hE' : CarriedOn r g z b' b P')
    (hS' : PreSameSlotComparable r b' b z P' fun _ _ => True)
    (hPre : PreBaseTipCovered r g b z d (fun _ _ => True) b' P') {y w : V} {j k : Nat}
    (hyj : ReadyCut r y j) (hwk : ReadyCut r w k) (hj : d < r.2.cutTime j)
    (hk : d < r.2.cutTime k) (hjz : r.2.cutTime j ≤ z) (hkz : r.2.cutTime k ≤ z) :
    CompatibleNodes r (confirmedReadAtCut r y j) (confirmedReadAtCut r w k) :=
  healedReads_compatible_of_drained hv hnc hD hAdm hb hbd hdz
    (fgAtCast_low (fgAtCast_confLock hv hnc hD hAdm hb hbu)) hDom hAnc
    (statusFinalCase_confLock hv hnc hD hAdm hb hbu) hb'b hE' hS' hPre hyj hwk hj hk hjz hkz

end Consensus.EpbsGoldilocks

end
