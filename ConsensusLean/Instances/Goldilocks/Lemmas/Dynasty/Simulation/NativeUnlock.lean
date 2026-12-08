module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalVotes
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem unlockView_members (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hstep : ((AC.goldilocksAC (S.params (pubOf E) hn)
      (List (FG.Att (Fintype.card V)))).step y
      ((projectedTrace S epochOf rho hn).projAC.state y k) ell.frame
      ((projectedTrace S epochOf rho hn).time k) ell.call).1 =
        (projectedTrace S epochOf rho hn).projAC.state y (k + 1)) :
    let tr := projectedTrace S epochOf rho hn
    let W := AC.unlockView (tr.projAC.state y k) ell.frame (tr.time k) ell.call
    (∀ v ∈ W.votes, v.val ∈ (voteK S epochOf rho).committee v.slot) ∧
      (∀ v ∈ W.support, v.val ∈ (voteK S epochOf rho).committee v.slot) := by
  let tr := projectedTrace S epochOf rho hn
  have hp (i s) (v : AC.Vote (Fintype.card V))
      (h : v ∈ (tr.projAC.state y i).pool s) :
      v.val ∈ (voteK S epochOf rho).committee s := by
    rw [projectedTrace_projAC] at h
    exact nativeACTrace_pool_member S epochOf rho hn hv y i s v h
  have hslot (i s) (v : AC.Vote (Fintype.card V))
      (h : v ∈ (tr.projAC.state y i).pool s) : v.slot = s := by
    rw [projectedTrace_projAC] at h
    exact (nativeACTrace_pool_cap S epochOf rho hn y i s).1 v h
  have hs := AC.unlockView_subset_post
    (sp := S.params (pubOf E) hn) (Φ := ell.frame) (t := tr.time k)
    (A := tr.projAC.state y k) (S := {v | v.val ∈ (voteK S epochOf rho).committee v.slot})
    y ell.call (fun s v h => by
      change v.val ∈ (voteK S epochOf rho).committee v.slot
      rw [hslot k s v h]
      exact hp k s v h)
    (fun s v h => by
      rw [hstep] at h
      change v.val ∈ (voteK S epochOf rho).committee v.slot
      exact (hslot (k + 1) s v h).symm ▸ hp (k + 1) s v h)
    (fun C hC hCs v hvote he => by
      rcases he with ⟨w, hw, w', hw', hne, hval, hval'⟩ | ⟨w, hw, w', hw', hne, hval, hval'⟩
      · change v.val ∈ (voteK S epochOf rho).committee v.slot
        exact hval ▸ hp k v.slot w hw
      · rw [hstep] at hw
        change v.val ∈ (voteK S epochOf rho).committee v.slot
        exact hval ▸ hp (k + 1) v.slot w hw)
  exact hs

/-- Native unlock keeps a block when the actual casts of a sufficiently large
honest set have compatible heads. Held-vote provenance and non-equivocation
are derived, including the post-call pool, rather than supplied separately. -/
theorem projectedTrace_unlock_of_vote_compat (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {k : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y k ell)
    {B : Blk (S.params (pubOf E) hn)} (hB : B ∈ ell.frame.tree)
    {G : Set (Fin (Fintype.card V))}
    (hG : ∀ x ∈ G, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hf : 2 * ((voteK S epochOf rho).committee
      ((S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time k) - 1) ∩ Gᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hcompat : ∀ x ∈ G, ∀ j e,
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e →
      (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time k →
      (e.msg.slot : Int) =
        ((S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time k) : Int) - 1 →
      ∃ D ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {z | rho.key z ∉ rho.faultyAt t}),
        D.root = e.msg.head ∧ Compatible ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {z | rho.key z ∉ rho.faultyAt t})) D B) :
    AC.unlockTarget (S.params (pubOf E) hn) ell.frame
      (AC.unlockView ((projectedTrace S epochOf rho hn).projAC.state y k) ell.frame
        ((projectedTrace S epochOf rho hn).time k) ell.call)
      (((S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time k) : Int) -
          1) B = B := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg k)
  have hc' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  have hPhi := AC.frameIn_of_callAt hr hy hc'
  have he := hac.localRun.exec k ell hc.2 (hc.1 ▸ hy)
  rw [hc.1] at he
  have he' : ((AC.goldilocksAC (S.params (pubOf E) hn)
      (List (FG.Att (Fintype.card V)))).step y
      ((projectedTrace S epochOf rho hn).projAC.state y k) ell.frame
      ((projectedTrace S epochOf rho hn).time k) ell.call).1 =
      (projectedTrace S epochOf rho hn).projAC.post k := congrArg Prod.fst he
  have hnext : (projectedTrace S epochOf rho hn).projAC.state y (k + 1) =
      (projectedTrace S epochOf rho hn).projAC.post k := by
    simp only [Trace.state, hc.1, hc.2, ne_eq, reduceCtorEq, not_false_eq_true,
      and_self, ite_true]
  have hexec := he'.trans hnext.symm
  have hstate := Trace.upTo_state (i := k) (projectedTrace S epochOf rho hn).projAC y
    (fun j hj => hac.localRun.time_mono hj.le)
  have hpost := Trace.upTo_state (i := k + 1) (projectedTrace S epochOf rho hn).projAC y
    (fun j hj => hac.localRun.time_mono (Nat.lt_succ_iff.mp hj))
  have hpool := AC.state_pool_slotU _ hr.toU hac.vstart hy k
  have hpool' := AC.state_pool_slotU _ hr.toU hac.vstart hy (k + 1)
  rw [hstate] at hpool
  rw [hpost] at hpool'
  have hmembers := unlockView_members S epochOf rho hn hv hexec
  have hmem : ∀ v ∈ AC.unlockView
      ((projectedTrace S epochOf rho hn).projAC.state y k) ell.frame
      ((projectedTrace S epochOf rho hn).time k) ell.call |>.votes,
      (v.slot : Int) =
        ((S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time k) : Int) - 1 →
      v.val ∈ (voteK S epochOf rho).committee
        ((S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time k) - 1) := by
    intro v hv hs
    have heq : v.slot = (S.params (pubOf E) hn).slot
        ((projectedTrace S epochOf rho hn).time k) - 1 := by omega
    exact heq ▸ hmembers.1 v hv
  refine AC.unlockTarget_unlockView_held_of_honest_slot_within
    (sp := S.params (pubOf E) hn) (FGP := List (FG.Att (Fintype.card V)))
    (Φ := ell.frame) (t := (projectedTrace S epochOf rho hn).time k)
    (A := (projectedTrace S epochOf rho hn).projAC.state y k)
    (A' := (projectedTrace S epochOf rho hn).projAC.state y (k + 1))
    (B := B) (Hn := G) y ell.call
    hexec
    hPhi.1 _ hB hpool hpool' (AC.frame_validPayloadU _ hr.toU hy hc')
    (fun x hx x' hx' hxG hval hs _ =>
      projectedTrace_held_votes_unique S epochOf rho hn hv hcol hy hx hx' (hG x.val hxG) hval hs)
    (fun x hx hxG hs D hD hDr => ?_) hmem ?_ hf
  · obtain ⟨j, -, e, he, ht, rfl⟩ :=
      projectedTrace_held_vote_before S epochOf rho hn hv hcol hy hx (hG x.val hxG)
    obtain ⟨D', hD', hr', hcomp⟩ := hcompat _ hxG j e he ht hs
    obtain rfl : D = D' := hac.localRun.coherent.1 (hPhi.2 hD) hD' (hDr.trans hr'.symm)
    rcases hcomp with h | h
    · exact Or.inl (ProtocolBlocks.Frame.anc_tree_of_anc_U hac.localRun.coherent
        hPhi.1 hPhi.2 hD h hB)
    · exact Or.inr (ProtocolBlocks.Frame.anc_tree_of_anc_U hac.localRun.coherent
        hPhi.1 hPhi.2 hB h hD)
  · intro v hv hs
    have heq : v.slot = (S.params (pubOf E) hn).slot
        ((projectedTrace S epochOf rho hn).time k) - 1 := by omega
    exact heq ▸ hmembers.2 v hv

end Consensus.Goldilocks.Dynasty.Simulation

end
