module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Vote.Stable

public section

/-! # The admission gates and the own vote emitted on a successful attempt -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-- Out-of-range, duplicate, and third votes are not admitted. -/
theorem admitVote_eq (A : ACState sp.n) (t : Time) (v : Vote sp.n) :
    admitVote sp A t v =
      if (v.slot : Int) < (sp.slot t : Int) - 1 ∨ sp.slot t < v.slot ∨ v ∈ A.pool v.slot then A
      else if 2 ≤ ((A.pool v.slot).filter (fun x => x.val = v.val)).dedup.length then A
      else { A with
        pool := Function.update A.pool v.slot (A.pool v.slot ++ [v]),
        voteStamp := Function.update A.voteStamp v (ETime.of t) } := by
  rfl

open Classical in
/-- An eligible, permitted attempt emits one vote with its read point and walk. -/
theorem tryVote_emissions_eq (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (tryVote sp self A Φ t).2 =
      let s := sp.slot t
      if ¬ joined sp A t ∨ A.votedSlot = s ∨ sp.ts s + sp.Δ < t then []
      else if t < sp.ts s + sp.Δ ∧ (s = 0 ∨ ¬ voteReady sp A Φ s) then []
      else
        let V := mergedVoteView sp A Φ s
        let A₁ := if 0 < s then { A with locks := unlock sp A.locks Φ t ((s : Int) - 1) V }
          else A
        let dom := voteDomain sp A₁ Φ s
        let H := getHead sp A₁ Φ t (Φ.viableTree dom) V ((s : Int) - 1)
        if A.mayVote s then
          [{ msg := ⟨self, s, H.root⟩, readPoint := { A₁ with votedSlot := s },
             head := some ⟨H, getAnchor sp A₁ Φ t, dom⟩ }] else [] := by
  unfold tryVote
  dsimp only
  split_ifs <;> rfl

end Consensus.Goldilocks.AC

end
