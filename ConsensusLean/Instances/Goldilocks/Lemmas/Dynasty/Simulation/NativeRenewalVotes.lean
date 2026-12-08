module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportCandidate
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.OpponentsHonest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Update
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Resolved native votes supply confirmation and raw fast selection through
the shared AC theorem. Majority, fault and vote-extension histories are
internal suppliers; no stock FG execution is assumed. -/
theorem projectedTrace_update_extends_of_resolved_votes (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {k s : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hu : AC.UpdateAt (projectedTrace S epochOf rho hn).projAC y k (s + 1) ell)
    {A : Blk (S.params (pubOf E) hn)} (K : AC.CommitteeDict (Fintype.card V))
    (hP : ∀ v ∈ ((projectedTrace S epochOf rho hn).projAC.state y k).pool (s + 1),
      v.val ∈ K.committee (s + 1))
    (hf : 2 * (K.committee (s + 1) ∩
      {z | rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)}ᶜ).ncard <
      (S.params (pubOf E) hn).committeeSize)
    (hext : ∀ x, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k) →
      ∀ j e, AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e →
      (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time k →
      e.msg.slot = s + 1 →
      AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t})) e.msg A)
    (hh : (S.params (pubOf E) hn).committeeSize ≤
      2 * {z | rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k) ∧
        ∃ v ∈ ((projectedTrace S epochOf rho hn).projAC.state y k).pool (s + 1),
          v.val = z}.ncard)
    (hres : ∀ v ∈ ((projectedTrace S epochOf rho hn).projAC.state y k).pool (s + 1),
      rho.key v.val ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k) →
      AC.resolutionTime ((projectedTrace S epochOf rho hn).projAC.state y k) ell.frame v <
        AC.ETime.of ((S.params (pubOf E) hn).ts (s + 1 : Nat) +
          2 * (S.params (pubOf E) hn).Δ)) :
    ∃ C, AC.getConfirmation (S.params (pubOf E) hn)
        ((projectedTrace S epochOf rho hn).projAC.state y k) ell.frame (s + 1) = some C ∧
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t})) A C ∧
      (A.root ≠ (S.params (pubOf E) hn).genesisRoot →
        ∃ D, AC.fastSelect (S.params (pubOf E) hn)
            ((projectedTrace S epochOf rho hn).projAC.state y k) ell.frame (s + 1) C = some D ∧
          Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
            (fun t => {z | rho.key z ∉ rho.faultyAt t})) A D) := by
  let tr := (projectedTrace S epochOf rho hn).projAC
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg k)
  have hst : (tr.upTo (tr.time k)).state y k = tr.state y k :=
    Trace.upTo_state tr y (fun j hj => hac.localRun.time_mono hj.le)
  change (((projectedTrace S epochOf rho hn).projAC).upTo
    ((projectedTrace S epochOf rho hn).projAC.time k)).state y k =
      (projectedTrace S epochOf rho hn).projAC.state y k at hst
  have hu' := (AC.upTo_updateAt hac.localRun.time_mono).mpr ⟨le_rfl, hu⟩
  have hP' : ∀ v ∈ ((tr.upTo (tr.time k)).state y k).pool (s + 1),
      v.val ∈ K.committee (s + 1) := by rwa [hst]
  have hh' : (S.params (pubOf E) hn).committeeSize ≤
      2 * {z | rho.key z ∉ rho.faultyAt (tr.time k) ∧
        ∃ v ∈ ((tr.upTo (tr.time k)).state y k).pool (s + 1), v.val = z}.ncard := by
    rwa [hst]
  have hres' : ∀ v ∈ ((tr.upTo (tr.time k)).state y k).pool (s + 1),
      rho.key v.val ∉ rho.faultyAt (tr.time k) →
      AC.resolutionTime ((tr.upTo (tr.time k)).state y k) ell.frame v <
        AC.ETime.of ((S.params (pubOf E) hn).ts (s + 1 : Nat) +
          2 * (S.params (pubOf E) hn).Δ) := by rwa [hst]
  have hext' : ∀ x ∈ {z | rho.key z ∉ rho.faultyAt (tr.time k)}, ∀ j e,
      AC.VoteAt (tr.upTo (tr.time k)) x j e → e.msg.slot = s + 1 →
      AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t})) e.msg A := by
    intro x hx j e hj hs
    obtain ⟨hjk, hj⟩ := AC.upTo_voteAt.mp hj
    exact hext x hx j e hj hjk hs
  have h := AC.update_extends_of_resolved_votes hr K hP' hf hext' hy hu' hh' hres'
  simpa only [hst] using h

/-- A pooled vote of a validator honest at the reader's clock was actually
cast before that pool cut. Honesty is retained at the reader, not globally. -/
theorem projectedTrace_pool_vote_before (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {i k s : Nat}
    (hik : i ≤ k + 1)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {v : AC.Vote (Fintype.card V)}
    (hp : v ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).pool s)
    (hh : rho.key v.val ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    ∃ j < i, ∃ e, AC.VoteAt (projectedTrace S epochOf rho hn).projAC v.val j e ∧
      (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time k ∧
      e.msg = v := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg k)
  have hs := Trace.upTo_state (i := i) (projectedTrace S epochOf rho hn).projAC y
    (fun j hj => hac.localRun.time_mono (show j ≤ k by omega))
  have hp' := hp
  rw [← hs] at hp'
  obtain ⟨j, hji, e, he, hm⟩ := hr.honest.pool_vote y hy i s v hp' hh
  obtain ⟨hjk, he⟩ := AC.upTo_voteAt.mp he
  exact ⟨j, hji, e, he, hjk, hm⟩

/-- Honest pooled votes agree across native stores and pool cuts when they
name the same validator and slot. Only honesty at the common horizon is used. -/
theorem projectedTrace_pool_votes_unique (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y z : Fin (Fintype.card V)} {i j k s t : Nat}
    (hik : i ≤ k + 1) (hjk : j ≤ k + 1)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {v w : AC.Vote (Fintype.card V)}
    (hvpool : v ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).pool s)
    (hwpool : w ∈ ((projectedTrace S epochOf rho hn).projAC.state z j).pool t)
    (hh : rho.key v.val ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hval : w.val = v.val) (hslot : v.slot = w.slot) : v = w := by
  obtain ⟨a, -, e, he, hat, rfl⟩ :=
    projectedTrace_pool_vote_before S epochOf rho hn hv hcol hik hy hvpool hh
  obtain ⟨b, -, f, hf, hbt, rfl⟩ :=
    projectedTrace_pool_vote_before S epochOf rho hn hv hcol hjk hz hwpool (hval ▸ hh)
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg k)
  have he' := AC.upTo_voteAt.mpr ⟨hat, he⟩
  have hf' := AC.upTo_voteAt.mpr ⟨hbt, hf⟩
  rw [hval] at hf'
  exact congrArg (fun e => e.msg)
    (AC.one_vote_per_slotU _ _ _ _ _ hr.toU _ hh a b e f he' hf' hslot).2

/-- Every honest vote counted across a native call has an actual cast in its
retained history. A declaration requiring equivocation cannot supply one. -/
theorem projectedTrace_held_vote_before (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {k : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {Phi : AC.Frm (Fintype.card V) (List (FG.Att (Fintype.card V)))}
    {v : AC.Vote (Fintype.card V)}
    (hp : v ∈ AC.heldVotes ((projectedTrace S epochOf rho hn).projAC.state y k)
      ((projectedTrace S epochOf rho hn).projAC.state y (k + 1)) Phi)
    (hh : rho.key v.val ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    ∃ j < k + 1, ∃ e, AC.VoteAt (projectedTrace S epochOf rho hn).projAC v.val j e ∧
      (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time k ∧
      e.msg = v := by
  rcases AC.mem_heldVotes.mp hp with ⟨s, hp⟩ | ⟨s, hp⟩ | ⟨-, hp⟩
  · obtain ⟨j, hj, e, he, ht, hm⟩ :=
      projectedTrace_pool_vote_before S epochOf rho hn hv hcol (Nat.le_succ k) hy hp hh
    exact ⟨j, hj.trans (Nat.lt_succ_self k), e, he, ht, hm⟩
  · exact projectedTrace_pool_vote_before S epochOf rho hn hv hcol le_rfl hy hp hh
  · obtain ⟨w, hw, w', hw', hne, hval, hval'⟩ := hp
    have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
    have hr := hac.localRun.upTo (hac.localRun.time_nonneg k)
    have hs := Trace.upTo_state (i := k + 1) (projectedTrace S epochOf rho hn).projAC y
      (fun j hj => hac.localRun.time_mono (Nat.lt_succ_iff.mp hj))
    have hpool := AC.state_pool_slotU _ hr.toU hac.vstart hy (k + 1) v.slot
    rw [hs] at hpool
    exact (hne (projectedTrace_pool_votes_unique S epochOf rho hn hv hcol le_rfl le_rfl
      hy hy hw hw' (hval ▸ hh) (hval'.trans hval.symm)
      ((hpool w hw).trans (hpool w' hw').symm))).elim

/-- Honest held votes cannot equivocate in a slot, including votes retained
in the post-call pool. This supplies the uniqueness premise of shared unlock. -/
theorem projectedTrace_held_votes_unique (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {k : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {Phi : AC.Frm (Fintype.card V) (List (FG.Att (Fintype.card V)))}
    {v w : AC.Vote (Fintype.card V)}
    (hvheld : v ∈ AC.heldVotes ((projectedTrace S epochOf rho hn).projAC.state y k)
      ((projectedTrace S epochOf rho hn).projAC.state y (k + 1)) Phi)
    (hwheld : w ∈ AC.heldVotes ((projectedTrace S epochOf rho hn).projAC.state y k)
      ((projectedTrace S epochOf rho hn).projAC.state y (k + 1)) Phi)
    (hh : rho.key v.val ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hval : w.val = v.val) (hslot : v.slot = w.slot) : v = w := by
  obtain ⟨a, -, e, he, hat, rfl⟩ :=
    projectedTrace_held_vote_before S epochOf rho hn hv hcol hy hvheld hh
  obtain ⟨b, -, f, hf, hbt, rfl⟩ :=
    projectedTrace_held_vote_before S epochOf rho hn hv hcol hy hwheld (hval ▸ hh)
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg k)
  have he' := AC.upTo_voteAt.mpr ⟨hat, he⟩
  have hf' := AC.upTo_voteAt.mpr ⟨hbt, hf⟩
  rw [hval] at hf'
  exact congrArg (fun e => e.msg)
    (AC.one_vote_per_slotU _ _ _ _ _ hr.toU _ hh a b e f he' hf' hslot).2

end Consensus.Goldilocks.Dynasty.Simulation

end
