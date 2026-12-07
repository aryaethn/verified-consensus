module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.ResetSuppliers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Restart
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Transport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Healed
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.AC.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Growing.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Next
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.ResultPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The finite latest-result induction under growing faults

`late_result_prefix_votes_before_at`: every cast at a time `≤ b`, by a node honest at its cut,
of a slot after the label `s` of a result of a writer honest at its update, extends a block `B`
below the result, given the domain and stored-lock inputs. The induction is on the cast's cut;
every writer, cast and vote is read at its own cut, and ancestry is in the blocks held while
honest. The first label `s + 1` transfers the result (its counted votes carried from the writer,
honest at its update, to the voter, honest at its cast); a later label transfers the earlier
votes of nodes honest at them, all extending `B` by induction, counted at the voter's cut.

The node-local facts of the cast are read on the prefix through the cast's time
(`castAt_facts_at`); the first transfer's carry, live locks and writer merge, and the later
transfer's carry, are the reset-form suppliers of `Clean/ResetSuppliers`. The transfers are the
growing AC layer's `result_transfer_anc` and `next_transfer`. -/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-! ### The induction -/

/-- **The finite latest-result induction**, the kernel skeleton's
`ResetPremisesUpTo.late_result_prefix_votes_before_at` with the same statement: by strong
induction on the cast's cut. -/
theorem late_result_prefix_votes_before_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x : Fin sp.n} {r s : Nat}
    (hx : x ∈ H (tr.time r))
    {B C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hres : AC.ResultAt tr.projAC x r s C CV) (hBC : Anc (tr.HonestBlocksAt H) B C)
    (_hrb : tr.time r ≤ b) (hts : cutZ sp.toParams g ≤ sp.ts s)
    (hdomain : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      tr.time i ≤ b → s < e.msg.slot →
      (∀ z q e', q < i → Compose.Growing.HVoteAt tr H z q e' →
        s < e'.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) →
      Anc (tr.HonestBlocksAt H) B ell.frame.F ∨
        B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot))
    (hstored : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      tr.time i ≤ b → e.msg.slot = s + 1 → ∀ l ∈ (tr.projAC.state y i).locks,
        sp.slot (tr.time i) ≤ l.slot + sp.k → l.slot ≤ s →
        ∀ Y ∈ tr.HonestBlocksAt H, Y.root = l.block → Compatible (tr.HonestBlocksAt H) Y B) :
    ∀ i, tr.time i ≤ b → ∀ y, y ∈ H (tr.time i) → ∀ ell e,
      AC.CastAt tr.projAC y i ell e → s < e.msg.slot →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  have hrun := hp.run
  have hnc := hp.noColl
  have hrun' := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hPK := hp.committeeFacts.hP
  have hTK := hp.committeeFacts.committeeTAt hrun hnc
  have hgsl : ∀ {u : Nat}, s ≤ u → AC.gbar g ≤ sp.ts u := fun hu =>
    Healing.gbar_le_of_cutZ_le sp (hts.trans ((AC.ts_le_iff sp).mpr (by exact_mod_cast hu)))
  apply AC.Growing.latest_result_prefix_votes hrun'
  · intro y i ell e hy hc hib hs hprior
    exact hdomain y i ell e hy hc hib hs (fun z q e' hq hv hse => by
      obtain ⟨hz, hv⟩ := Compose.Growing.hVoteAt_iff.mp hv
      exact hprior z q e' hq hz hv hse)
  · intro y i ell e hy hcast hib hfirst hFB hv hprior
    have hd := hrun.time_nonneg i
    have hsl := (castAt_facts_at hrun hnc hy hcast).2.2
    exact AC.Growing.result_transfer_anc hrun' hx hres hBC hy hcast hfirst
      (result_carry_reset_at hp hx hres hts hy hcast hfirst (hFB.trans hBC))
      (by rw [← hfirst]; exact Or.inl hv)
      (live_locks_of_stored_at hrun hnc _ hPK
        (hp.committee_cs2_at (hgsl (by omega))
          (((AC.ts_le_iff_le_slot sp hd _).mpr (by rw [← hsl, hfirst])).trans hib) hd hib)
        hy hcast hfirst hv.1.1 (hstored y i ell e hy hcast hib hfirst)
        (fun z q hq hz e' he hslot => hprior z q e' hq hz he (by omega)))
      (writer_merged_reset_at hp hx hres hts hy hcast hfirst)
  · intro y i ell e m hy hcast hib hm hsm hFB hv hprior hall
    have hd := hrun.time_nonneg i
    have hsl := (castAt_facts_at hrun hnc hy hcast).2.2
    have htime : sp.ts (m + 1 : Nat) ≤ tr.time i :=
      (AC.ts_le_iff_le_slot sp hd _).mpr (by rw [← hsl, hm])
    have hts1 : sp.ts (m + 1 : Nat) = sp.ts m + 4 * sp.Δ := by
      simp only [ACParams.ts]; push_cast; ring
    have hmts : cutZ sp.toParams g ≤ sp.ts m :=
      hts.trans ((AC.ts_le_iff sp).mpr (by clear * - hsm; omega))
    have hmi : sp.ts m ≤ tr.time i := by linarith only [htime, hts1, hΔ]
    exact AC.Growing.next_transfer_from hrun' _ hPK hTK
      hp.committeeFacts.hsize hy hcast hm hall
      (hp.half_committee_at hmts (t := tr.time i) (by linarith only [htime, hts1, hΔ]) hib)
      (honest_votes_carry_reset_at hp hy hcast hm hmts hall hFB)
      (faultBoundK_late_at hp (hgsl hsm.le) (hmi.trans hib) (hmts.trans hmi) le_rfl hib)
      (hp.committee_cs2_at (hgsl (by omega)) (htime.trans hib) hd hib)
      (by rw [← hm]; exact Or.inl hv)
      (fun z q hq hz e' he hslot => hprior z q e' hq hz he (by omega))

/-- A prefix of a healed member is extended by later votes directly from the healed frontier.
The member's label, rather than a fast-lock provenance witness, controls which votes are later.
This arm needs neither the result-prefix domain induction nor its stored-lock comparisons. -/
theorem late_result_prefix_votes_of_healed_at
    {rL rO s : Nat} {B C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hC : Compose.Growing.HealedOrigin tr H g rL rO C s b)
    (hBC : Anc (tr.HonestBlocksAt H) B C)
    (hV : ∀ m, Compose.Growing.HealedVotesBelow tr H g rL rO m b) :
    ∀ i, tr.time i ≤ b → ∀ y, y ∈ H (tr.time i) → ∀ ell e,
      AC.CastAt tr.projAC y i ell e → s < e.msg.slot →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  intro i hib y hy ell e hc hs
  obtain ⟨D, hD, hDr, hCD⟩ := Compose.Growing.healedVotesBelow_iff.mp (hV e.msg.slot)
    C s hC y i e (Compose.Growing.hVoteAt_iff.mpr ⟨hy, ell, hc⟩) hib hs le_rfl
  exact ⟨D, hD, hDr, hBC.trans hCD⟩

end Consensus.Goldilocks.Healing.Growing.KernelProof

end
