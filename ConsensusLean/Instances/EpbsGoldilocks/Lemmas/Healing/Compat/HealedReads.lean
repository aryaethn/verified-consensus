module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedStatusFinal

/-! # The healed readers agree, with the status final case discharged

`carriedOn_confLock_of_drained` and `healedReads_compatible_of_drained` (HealedCarry) with
`StatusFinalCase` supplied by `statusFinalCase_confLock` (HealedStatusFinal), for a base `b` after
the drain slot `u` (`4Δu ≤ b`). The remaining named inputs are `FGAtCastLow`, `ConfWalkDomain`
(P2), `ConfAnchor` (P1) and the pre-base tip coverage. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **`CarriedOn` from the base `b` in a drained run**, for a base after the drain slot. -/
theorem carriedOn_confLock_healed (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b)
    (hFGLow : FGAtCastLow r g z b)
    (hDom : ConfWalkDomain r z (ConfLock r b z fun _ _ => True))
    (hAnc : ConfAnchor r z (ConfLock r b z fun _ _ => True)) :
    CarriedOn r g z b z fun _ _ => True :=
  carriedOn_confLock_of_drained hv hnc hD hAdm hb hFGLow hDom hAnc
    (statusFinalCase_confLock hv hnc hD hAdm hb hbu)

/-- **The healed readers agree in a drained run** (the first conjunct of the healed read point),
for a base `b ≤ d ≤ z` after the drain slot with `max g 0 + 10Δ ≤ b`. -/
theorem healedReads_compatible (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b d : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b) (hbd : b ≤ d) (hdz : d ≤ z)
    (hFGLow : FGAtCastLow r g z b)
    (hDom : ConfWalkDomain r z (ConfLock r b z fun _ _ => True))
    (hAnc : ConfAnchor r z (ConfLock r b z fun _ _ => True))
    (hPre : PreBaseTipCovered r g b z d fun _ _ => True) {y w : V} {j k : Nat}
    (hyj : ReadyCut r y j) (hwk : ReadyCut r w k) (hj : d < r.2.cutTime j)
    (hk : d < r.2.cutTime k) (hjz : r.2.cutTime j ≤ z) (hkz : r.2.cutTime k ≤ z) :
    CompatibleNodes r (confirmedReadAtCut r y j) (confirmedReadAtCut r w k) :=
  healedReads_compatible_of_drained hv hnc hD hAdm hb hbd hdz hFGLow hDom hAnc
    (statusFinalCase_confLock hv hnc hD hAdm hb hbu) hPre hyj hwk hj hk hjz hkz

end Consensus.EpbsGoldilocks

end
