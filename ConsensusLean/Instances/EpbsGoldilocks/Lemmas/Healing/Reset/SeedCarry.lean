module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore

public section

/-! # The reset seed's carry in a drained run

`SeedCarry` (FastLocks.lean) from the joint carry. The reset signature (`IsReset`, height
`H + 1`) is sourced by a high joint lock `l` held right after it, of slot at most the
signature's slot (`highLock_of_signAt`). The seed node is `⟨l.target, PENDING⟩`: it is high, and
every honest ballot after `l`'s slot cast by `z` is above `l`'s beacon (`highCarry_of_drained`),
so it refines the ballot's target, whatever its status (honest beacon children bind a status,
`runExtends_pending_of_anc`). No status carry is needed for the seed. The proposal half is the
proposal's refinement of the seed node, the conclusion of Refined's
`runExtends_of_proposerStatusCover` at the PENDING node (named premise `hprop`). The window
`[b.slot - k, b.slot)` lies after the seed's slot because the drain is `2k + 5` slots after the
signature (`drainTime`). -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The reset seed's carry, in a drained run.** With the joint carry step and the committee
bound from `slot(g) + 3`, a drain no later than `b.slot`, `ts(b.slot) ≤ z`, and the proposal `b`
refining the PENDING node of every high joint lock of slot at most the reset signature's
(`hprop`, from `runExtends_of_proposerStatusCover`), the reset seed carries the window of `b`. -/
theorem seedCarry_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {b : Beacon (Fintype.card V)} (hu : u ≤ b.slot) (hbz : slotStart r b.slot ≤ z)
    (hprop : ∀ l n, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      l.slot ≤ (aR / (4 * r.1.ΔAC)).toNat →
      RunExtends r ⟨l.target.root, .pending⟩ ⟨b.root, .pending⟩) :
    SeedCarry r (resetHeight r g) (b.slot - ep.k) b := by
  obtain ⟨y, k, att, hy, hs, hah, hka⟩ := hD.2.2.2.1.2.1.1
  obtain ⟨l, hQ, hls, -⟩ := highLock_of_signAt hv hnc hD hF hs hy (by omega)
  rw [hka] at hls
  have hkl : k < r.2.events.length := by
    obtain ⟨q, Φ, E, ⟨e, he, -⟩, -⟩ := signAt_report hs
    exact (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hkz : r.2.cutTime (k + 1) ≤ z := by
    change evtTime r k ≤ z
    rw [hka]
    exact hD.2.2.2.1.2.2.1
  have hdr : drainTime ep r aR ≤ u := hD.2.2.2.2.1
  unfold drainTime at hdr
  refine seedCarry_iff.mpr ⟨⟨l.target.root, .pending⟩, (highLock_iff.mp hQ).2,
    hprop l (k + 1) hQ hls, fun a j ha _ _ hσ hj => ?_⟩
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp
    (highCarry_of_drained hv hnc hD hF hK l (k + 1) hQ hkl hkz a j ha
      (le_trans (le_of_lt hj) hbz) (by omega))
  have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT a.target.status
  rw [hRr, hTr] at h
  exact h

end Consensus.EpbsGoldilocks

end
