module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun

/-! # An honest supporter of an optimistic read

The supporters of an optimistic confirmation are pooled after the read's event and seated in the
read's slot committee; with fewer than half of that committee faulty at a time `d`, one of a
three-quarter supporter set is honest at `d`, so emitted at the event or before
(`optimistic_supporter_emitted`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- **An honest supporter of an optimistic read, emitted by its event.** For an optimistic read
of an event `j` by a node honest after it, a supporter set of the confirmation `x` whose signers
make three quarters of the committee, and fewer than half of the read's slot committee faulty at
a time `d` no earlier than the event, some supporter of the read, honest at `d`, was emitted at
`j` or before, with a target above `x` in the run. -/
theorem optimistic_supporter_emitted (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hj : j < r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j) (hk : q.kind = .optimistic)
    {d : Time} (hjd : r.2.cutTime (j + 1) ≤ d)
    (hFd : 2 * ((r.2.sel (.c1 q.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) d)).card < min (Fintype.card V) ep.headSeats)
    {x : Node} {S : Finset (HeadVote (Fintype.card V))}
    (hS3 : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * (S.image Ballot.signer).card)
    (hSm : ∀ b ∈ S, b ∈ q.heads.support ∧ Extends q.frame x b.target) :
    ∃ a j', j' ≤ j ∧ EmittedAt r a j' ∧ a.slot = q.slot ∧ RunExtends r x a.target ∧
      a ∈ q.heads.support ∧ r.2.point.HonestAt (r.2.key a.signer) d := by
  classical
  obtain ⟨-, -, hpool⟩ := AC.optTally_iff.mp (Family.optimistic_event hv _ hq hk)
  -- the supporters' signers are seated
  have hseat : S.image Ballot.signer ⊆ r.2.sel (.c1 q.slot) := by
    intro k hk'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
    obtain ⟨u, hu, hbs⟩ := hpool b (hSm b hb).1
    have := (Compat.seated_iff.mp (Compat.seated_atCut hv _ (j + 1))).2 _ hu
    rwa [hbs] at this
  have hF' : 2 * (r.2.sel (.c1 q.slot) ∩ (r.2.sel (.c1 q.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) d)).card <
      min (Fintype.card V) ep.headSeats := by
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    exact hFd
  obtain ⟨k, hk', hkF⟩ := Compat.half_quorum_honest hseat (by omega) hF'
  have hkd : r.2.point.HonestAt (r.2.key k) d := by
    by_contra h
    exact hkF (Finset.mem_filter.mpr ⟨hseat hk', h⟩)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
  obtain ⟨hbq, hxb⟩ := hSm b hb
  obtain ⟨u, hu, hbs⟩ := hpool b hbq
  obtain ⟨j', hj', hbe⟩ := pool_ballot_emitted hv (by omega) hu
    (fun hf => hkd (r.2.point.faultyAt_mono hjd hf))
  exact ⟨b, j', by omega, hbe, hbs, runExtends_of_tally hv hj hy hq hxb, hbq, hkd⟩

end Consensus.EpbsGoldilocks

end
