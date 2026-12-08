module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.VoteBranch
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FreshLock
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.LockHistory

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A supporting next-slot branch clears old incompatible labels throughout
the native history, including labels retained across intervening updates.
Only honesty at the later reader is needed. -/
theorem projectedTrace_older_locks_compatible_after_unlock
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {j k u : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {R : AC.ACState (Fintype.card V)}
    (hb : AC.VoteBranchAt (projectedTrace S epochOf rho hn).projAC y j ell R)
    (hs : (S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time j) = u + 1)
    (hjk : j < k)
    {B : Blk (S.params (pubOf E) hn)} (hB : B ∈ ell.frame.tree)
    {G : Set (Fin (Fintype.card V))}
    (hG : ∀ x ∈ G,
      x ∈ AC.equivocators (AC.mergedVoteView (S.params (pubOf E) hn) R ell.frame (u + 1)).votes ∨
        ∃ v ∈ (AC.mergedVoteView (S.params (pubOf E) hn) R ell.frame (u + 1)).support,
          v.val = x ∧ (v.slot : Int) = u ∧ AC.AncR ell.frame B v.head)
    (hhalf : (S.params (pubOf E) hn).committeeSize ≤ 2 * G.ncard) :
    ∀ l ∈ ((projectedTrace S epochOf rho hn).projAC.state y k).locks, l.slot < u →
      ∀ L ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t}), L.root = l.block →
        Compatible ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {z | rho.key z ∉ rho.faultyAt t})) L B := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg k)
  have ht := hac.localRun.time_mono hjk.le
  have hb' : AC.VoteBranchAt
      ((projectedTrace S epochOf rho hn).projAC.upTo ((projectedTrace S epochOf rho hn).time k))
      y j ell R := by
    rw [AC.voteBranchAt_iff] at hb ⊢
    refine ⟨(Trace.upTo_callAt _).mpr ⟨ht, hb.1⟩, ?_⟩
    have hstate := Trace.upTo_state (projectedTrace S epochOf rho hn).projAC y (i := j)
      (d := (projectedTrace S epochOf rho hn).time k)
      (fun q hq => (hac.localRun.time_mono hq.le).trans ht)
    simpa only [hstate, Trace.upTo_time, Trace.upTo_post] using hb.2
  have hstate := Trace.upTo_state (projectedTrace S epochOf rho hn).projAC y (i := k)
    (fun q hq => hac.localRun.time_mono hq.le)
  simpa only [hstate] using
    AC.older_locks_compatible_after_unlock_branch hr.localRun hy hb' hs hjk hB hG hhalf

/-- A current-slot read lock lies below the common head of earlier honest
casts. This supplies the causal induction step without assuming future votes
or extending the reader's honesty past its own clock. -/
theorem projectedTrace_current_read_lock_below_of_earlier_heads
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e)
    {l : AC.Lock} (hl : l ∈ e.readPoint.locks) (hs : l.slot = e.msg.slot)
    (hP : AC.CommitteeP (voteK S epochOf rho)
      ((projectedTrace S epochOf rho hn).projAC.upTo ((projectedTrace S epochOf rho hn).time i))
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)})
    (hf : 4 * ((voteK S epochOf rho).committee e.msg.slot ∩
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)}ᶜ).ncard <
        3 * (S.params (pubOf E) hn).committeeSize)
    {B L : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {z | rho.key z ∉ rho.faultyAt t}))
    (hIH : ∀ x j e', j < i →
      rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e' →
      e'.msg.slot = e.msg.slot → e'.msg.head = B.root)
    (hL : L ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {z | rho.key z ∉ rho.faultyAt t})) (hLr : L.root = l.block) :
    Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {z | rho.key z ∉ rho.faultyAt t})) L B := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  exact AC.current_read_lock_below_of_earlier_heads hr hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hl hs (voteK S epochOf rho) hP hf hB
    (fun x hx j hji e' he hes => by
      obtain ⟨ht, he⟩ := AC.upTo_voteAt.mp he
      exact hIH x j e' hji (hac.localRun.antitone ht hx) he hes) hL hLr

set_option backward.isDefEq.respectTransparency false in
/-- All historical lock roots at an actual native update are compatible with
the unanimous proposal. Old labels use the preceding unlock, current slow
labels use actual confirmation, and fast labels use an honest counted vote.
The vote-head and older-unlock histories remain independent suppliers. -/
theorem projectedTrace_lock_roots_compatible_at_update
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {k u : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hu : AC.UpdateAt (projectedTrace S epochOf rho hn).projAC y k u ell)
    {B : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {z | rho.key z ∉ rho.faultyAt t}))
    (hP : AC.CommitteeP (voteK S epochOf rho)
      ((projectedTrace S epochOf rho hn).projAC.upTo ((projectedTrace S epochOf rho hn).time k))
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)})
    (hf : ∀ s, u ≤ s → s ≤ u + 1 →
      2 * ((voteK S epochOf rho).committee s ∩
        {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)}ᶜ).ncard <
          (S.params (pubOf E) hn).committeeSize)
    (hselect : ∀ r ≤ k, ∀ lr, AC.UpdateAt (projectedTrace S epochOf rho hn).projAC y r u lr →
      AC.getConfirmation (S.params (pubOf E) hn)
        ((projectedTrace S epochOf rho hn).projAC.state y r) lr.frame u = some B)
    (hun : ∀ x j e, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      AC.VoteAt (projectedTrace S epochOf rho
          hn).projAC x j e → e.msg.slot = u → e.msg.head = B.root)
    (hnext : ∀ x j e, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e →
      (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time k →
      e.msg.slot = u + 1 →
      AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t})) e.msg B)
    (hold : ∀ l ∈ ((projectedTrace S epochOf rho hn).projAC.state y k).locks, l.slot < u →
      ∀ L ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t}), L.root = l.block →
        Compatible ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {z | rho.key z ∉ rho.faultyAt t})) L B) :
    ∀ l ∈ ((projectedTrace S epochOf rho hn).projAC.state y k).locks,
      ∀ L ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t}), L.root = l.block →
        Compatible ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {z | rho.key z ∉ rho.faultyAt t})) L B := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg k)
  change AC.ACRun _ (tr.projAC.upTo (tr.time k)) _ _ _ at hr
  have hs := Trace.upTo_state tr.projAC y (i := k) (d := tr.time k)
    (fun q hq => hac.localRun.time_mono hq.le)
  rw [← hs] at hold ⊢
  apply AC.lock_roots_compatible_at_update hr hac.localRun.coherent (fun _ h => h) hy
    ((AC.upTo_updateAt hac.localRun.time_mono).mpr ⟨le_rfl, hu⟩) hB
    (voteK S epochOf rho) hP hf ?_ ?_ ?_ hold
  · intro r hrk lr hup
    have hm := hac.localRun.time_mono hrk
    have hsr := Trace.upTo_state tr.projAC y (i := r) (d := tr.time k)
      (fun q hq => (hac.localRun.time_mono hq.le).trans hm)
    rw [hsr]
    exact hselect r hrk lr ((AC.upTo_updateAt hac.localRun.time_mono).mp hup).2
  · intro x hx j e he hes
    obtain ⟨ht, he⟩ := AC.upTo_voteAt.mp he
    exact hun x j e (hac.localRun.antitone ht hx) he hes
  · intro x hx j e he hes
    obtain ⟨ht, he⟩ := AC.upTo_voteAt.mp he
    exact hnext x j e (hac.localRun.antitone ht hx) he ht hes

end Consensus.Goldilocks.Dynasty.Simulation

end
