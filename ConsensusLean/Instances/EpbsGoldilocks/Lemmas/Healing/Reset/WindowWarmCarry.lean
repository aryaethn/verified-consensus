module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A warm served frame window supplies fast-lock carry without an early seed. -/
theorem windowFastCarry_of_window_warm {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} : WindowFastCarry r g b s₀ N M top J := by
  sorry

/-- An older fast lock in the warm part of a served frame window lies on the proposal's
beacon line, without assuming an early seed. -/
theorem olderFastBeaconCarry_of_window_warm {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hn : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r k Q)
    (hwarm : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot ≤ N) : OlderFastBeaconCarry r Q := by
  sorry

end Consensus.EpbsGoldilocks

end
