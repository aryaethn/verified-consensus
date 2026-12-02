module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Oracles
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model

public section

/-! # The node run model cannot represent ePBS builder bids

The engine signs the builder's offer outside the AC interface, but the receiver's AC
processes it as a message. The two-node witness rules out a faithful `Growing.LocalRun`.
-/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks

variable {sp : Goldilocks.AC.ACParams}

private theorem tryHead_no_bid (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (y : Fin sp.n) (b : Bid sp.n) (e : AC.Em sp) :
    e ∈ (AC.tryHead sp A Φ t y).2 → e.msg ≠ .bid b := by
  classical
  unfold AC.tryHead
  dsimp only
  split <;> try exact fun h => (List.not_mem_nil h).elim
  split <;> try exact fun h => (List.not_mem_nil h).elim
  split <;> intro he hb
  · exact List.not_mem_nil he
  · rw [List.mem_singleton] at he
    cases he
    cases hb

private theorem step_no_bid (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (y : Fin sp.n) (c : (epbsAC sp).Call) (b : Bid sp.n) (e : AC.Em sp) :
    e ∈ ((epbsAC sp).step y A Φ t c).2 → e.msg ≠ .bid b := by
  classical
  cases c with
  | message m => exact tryHead_no_bid _ _ _ _ _ _
  | block B => exact tryHead_no_bid _ _ _ _ _ _
  | proposal | toFG | restart => exact fun h => (List.not_mem_nil h).elim
  | tick =>
    change e ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t y).2 → _
    unfold AC.tick
    dsimp only
    split <;> try exact fun h => (List.not_mem_nil h).elim
    split
    · exact tryHead_no_bid _ _ _ _ _ _
    · split <;> try exact fun h => (List.not_mem_nil h).elim
      generalize (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U
      split <;> intro he hb
      · rw [List.mem_singleton] at he
        cases he
        cases hb
      · exact List.not_mem_nil he

/-- No AC handler can have emitted the bid that the run law requires for this receipt. -/
theorem no_bid_call_in_all_honest_localRun
    (tr : RunTrace (epbsAC sp)) (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (Header sp.n))
    (sg : Message sp.n → Fin sp.n) (ini : Fin sp.n → State sp.n)
    (h : Growing.LocalRun proposer dg (fun _ => Set.univ) sg tr ini)
    (y : Fin sp.n) (i : Nat) (b : Bid sp.n) : ¬ tr.MsgCallAt y i (.bid b) := by
  intro hc
  obtain ⟨j, -, ℓ, hℓ, e, he, hb⟩ :=
    h.msg_unforgeable y i (.bid b) (Set.mem_univ _) hc (Set.mem_univ _)
  have hs := (h.cutLaw _ _ _ hℓ (Set.mem_univ _)).2.1
  refine step_no_bid (tr.state (sg (.bid b)) j).ac ℓ.frame (tr.time j)
    (sg (.bid b)) ℓ.call b e ?_ hb
  rwa [hs]

/-- The valid collision-free eager run has a bid delivery, but its all-honest node trace
cannot contain the corresponding AC message call. -/
theorem eager_bid_obstructs_faithful_localRun :
    (epbsSystem ep2 V2).Valid R2 ∧ ¬ (epbsSystem ep2 V2).Excuse R2 ∧
    oBidE ∈ run2.releasesAt 5 ∧ run2.events[6]? = some (.deliver 0 oBidE 2) ∧
    ¬ ∃ (tr : RunTrace ac2) (proposer : Nat → Fin pub2.n)
        (dg : Digest (List (FG.Att pub2.n)) (Header pub2.n))
        (sg : Message pub2.n → Fin pub2.n) (ini : Fin pub2.n → State pub2.n),
      Growing.LocalRun proposer dg (fun t => {k | run2.point.HonestAt (run2.key k) t}) sg tr ini ∧
        ∃ i, tr.MsgCallAt k0 i (.bid bid1) := by
  refine ⟨run2_valid, run2_noExcuse, oBid_released, e6 restC, ?_⟩
  rintro ⟨tr, proposer, dg, sg, ini, h, i, hi⟩
  have he : (fun t => {k | run2.point.HonestAt (run2.key k) t}) =
      (fun (_ : Time) => (Set.univ : Set (Fin pub2.n))) := by
    funext t
    ext k
    exact ⟨fun _ => Set.mem_univ _, fun _ => honest2 _ _⟩
  have hr := congrArg (fun H => Growing.LocalRun proposer dg H sg tr ini) he
  exact no_bid_call_in_all_honest_localRun tr proposer dg sg ini (hr.mp h) k0 i bid1 hi

end Consensus.EpbsGoldilocks.MultiNode

end
