module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics

@[expose] public section

/-! # ePBS Goldilocks M2 (lane W2): G4(b) reads

* `healthyBatch_honest_vote`: a `HealthyBatch` slot is never silent. Its fault bound leaves an
  assigned key honest through the horizon, and `PromptHeads` makes that key release, by `t + Δ`,
  a HEAD vote extending the batch candidate that every ready reader holds before `t + 2Δ`. So the
  vote-free `s+1` batch of the F10 question is outside the premises of the FULL reads of G4(b)
  (`OptimisticFullRead` and the `t + 10Δ` read both assume `HealthyBatch (s+1) _ ⟨b, FULL⟩`). -/

namespace Consensus.EpbsGoldilocks.MultiNode.Reads

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **A healthy batch has an honest HEAD vote on its candidate.** -/
theorem healthyBatch_honest_vote (r : (epbsSystem ep V).Run) (s den : Nat) (x : Node)
    (full : Option (Beacon (Fintype.card V))) (hden : 1 ≤ den)
    (hH : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ r.2.horizon)
    (h : HealthyBatch ep r s den x full) :
    ∃ k ∈ r.2.sel (.c1 s),
      r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC) ∧
      ∃ i u o, ∃ a : HeadVote (Fintype.card V), 4 * r.1.ΔAC * s ≤ u ∧
        u ≤ 4 * r.1.ΔAC * s + r.1.ΔAC ∧
        r.2.SendsAt (r.2.key k) i u ∧ o ∈ r.2.releasesAt i ∧ o.msg = .data (.ac (.head a)) ∧
        Wire.authentic o (.head a) ∧ a.signer = k ∧ a.slot = s ∧
        ∃ q ∈ Reads.talliesAt r (r.2.key k) i, q.kind = .voter ∧ q.emittedHead = some a ∧
          q.time = u ∧ Extends q.frame x a.target := by
  obtain ⟨-, hf, hp⟩ := h
  have hex : ∃ k ∈ r.2.sel (.c1 s), r.2.key k ∉ r.2.point.faultyAt r.2.horizon := by
    by_contra hno
    push Not at hno
    have hsub : (r.2.sel (.c1 s)).map r.2.key.toEmbedding ⊆ r.2.point.faultyAt r.2.horizon := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hv
      exact hno k hk
    unfold HeadFaultBound at hf
    dsimp only at hf
    rw [Finset.inter_eq_left.2 hsub] at hf
    have := Nat.le_mul_of_pos_left ((r.2.sel (.c1 s)).map r.2.key.toEmbedding).card hden
    omega
  obtain ⟨k, hk, hhon⟩ := hex
  have hon : r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :=
    fun hm => hhon (r.2.point.faultyAt_mono hH hm)
  obtain ⟨i, u, o, a, h1, h2, h3, h4, h5, h6, h7, h8, q, hq, hq1, hq2, hq3, hq4, -⟩ := hp k hk hon
  exact ⟨k, hk, hon, i, u, o, a, h1, h2, h3, h4, h5, h6, h7, h8, q, hq, hq1, hq2, hq3, hq4⟩

end Consensus.EpbsGoldilocks.MultiNode.Reads

end
