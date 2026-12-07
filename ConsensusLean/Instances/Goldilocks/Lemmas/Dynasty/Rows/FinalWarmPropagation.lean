module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWarmParent
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalClientInputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Compatibility
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Warm-parent ancestry from early-call propagation -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- The final query's native receiving services propagate an early viable call
and its next-slot votes to a later honest proposal's held parent. Healthy
wakefulness excludes in-horizon restarts after GST. The fault and
vote-committee bounds, the frame window, the early viable call and
the next-slot vote extensions stay inputs, all charged up to `hi ≤ Q.deadline`. -/
theorem final_warm_parent_of_early_call (Q : FinalQueryAt S A V cfg M)
    {lo hi : Time} {m u x : Nat} {top : Prop} {J B D X : Blk Q.params}
    (hdl : hi ≤ Q.deadline)
    (hf : ∀ t, 0 ≤ t → t ≤ hi →
      3 * ({y | Q.run.2.key y ∉ Q.run.2.faultyAt t}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ t, 0 ≤ t → t ≤ hi → ∀ r : Nat,
      AC.gbar Q.gst ≤ Q.params.ts r → Q.params.ts r ≤ t →
      2 * ((voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2).committee r ∩
        {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}ᶜ).ncard < Q.params.committeeSize)
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) lo hi m top J)
    (hg : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hlo : lo ≤ Q.params.ts (u + 1 : Nat))
    (hBD : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B D)
    {w : Fin (Fintype.card V)} {a : Nat}
    (hw : Q.run.2.key w ∉ Q.run.2.faultyAt (Q.trace.time a))
    (halo : lo ≤ Q.trace.time a) (hahi : Q.trace.time a ≤ hi)
    {ellw : ACLabel (goldilocksNode Q.params)} (ha : Q.trace.projAC.CallAt w a ellw)
    (hat : Q.trace.time a < Q.params.ts u + 2 * Q.params.Δ)
    (hvi : D ∈ ellw.frame.viableHeads)
    (hbase : ∀ y i e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i) →
      AC.VoteAt Q.trace.projAC y i e → Q.trace.time i ≤ hi → e.msg.slot = u + 1 →
      AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg B)
    (hux : u + 2 ≤ x) {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (ht : Q.trace.time (q + 1) = Q.params.ts x) (hcut : Q.trace.time (q + 1) ≤ hi) :
    let st := ((Simulation.nativeTrace S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn).state p (q + 1)).fg
    ∀ pr, X.parent = some pr →
      ∃ P ∈ st.toStore.tree, P.root = pr ∧ B ∈ st.toStore.tree ∧ st.toStore.Anc B P := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  let facts := selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget
  have crossing := selectedCrossingFacts S policy Q.run.2 Q.hn H facts
    (by funext y i pair q root j
        exact propext (selectedQuorumFacts_counted_iff S (cfg.policies M) Q.run
          Q.hn Q.valid Q.noCollision Q.observationBudget y i pair q root j))
  have hnet : Q.run.2.log.PSync Q.run.2.point Q.gst :=
    (Model.sysOf_delivers_iff Q.run.2 _ _ _).mp Q.healthy.1
  have hhorizon : ∀ horizon ∈ Q.trace.observationHorizon, hi ≤ horizon := by
    intro horizon hh
    have heq := congrArg (fun tr => tr.observationHorizon)
      (projectedTrace_projAC S policy Q.run.2 Q.hn)
    have hhor : Q.trace.observationHorizon = some Q.run.2.horizon := by
      simpa only [RunTrace.projAC, Simulation.nativeACTrace_observationHorizon_eq] using heq
    rw [hhor] at hh
    exact Option.some.inj (Option.mem_def.mp hh) ▸ hdl.trans Q.deadline_bounded
  have hnr : ∀ y j, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      Q.trace.projAC.RestartAt y j → Q.trace.time j ≤ hi →
      Q.trace.time j ≤ AC.gbar Q.gst := by
    intro y j hy hr hj
    refine le_of_not_gt fun hlt => ?_
    have hhor := hj.trans (hdl.trans Q.deadline_bounded)
    have hyt : ∀ t, t ≤ Q.trace.time j → Q.run.2.key y ∉ Q.run.2.faultyAt t :=
      fun t ht hfa => hy (Q.run.2.faultyAt_mono ht hfa)
    have awake : ∀ t, AC.gbar Q.gst ≤ t → t ≤ Q.trace.time j → Q.trace.awake y t := by
      intro t hgt ht
      rw [projectedTrace_awake, Simulation.nativeTrace_awake_iff]
      exact ⟨Q.healthy.2.1.2 _ t hgt (ht.trans hhor) (hyt t ht),
        (le_max_right Q.gst 0).trans hgt, ht.trans hhor⟩
    obtain ⟨u₀, hu₀, hu, hs, hprev⟩ := Simulation.projectedTrace_sleep_of_restart S policy
      Q.run.2 Q.hn Q.valid (Compose.projAC_restartAt.mp hr)
    have hug : u₀ < AC.gbar Q.gst := lt_of_not_ge fun h => hs (awake u₀ h hu.le)
    obtain ⟨k, ⟨l, hk, _⟩, huk, hkg⟩ := Simulation.projectedTrace_restart_at_wake S policy
      Q.run.2 Q.hn Q.valid (hyt _ hlt.le) hu₀ hug hs (awake _ le_rfl hlt.le)
    rcases lt_or_ge k j with hkj | hjk
    · exact absurd (hprev k hkj ⟨_, hk⟩) (not_lt.mpr huk.le)
    · have := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid hjk
      linarith
  have hlater := Simulation.projectedTrace_later_heads_of_early_call S policy Q.run.2 Q.hn
    Q.valid Q.noCollision hnet (hdl.trans Q.deadline_bounded)
    (fun v t hgt htb _ hv => Q.healthy.2.1.2 v t hgt htb hv)
    (fun y t hy hgt hti => by
      rw [projectedTrace_awake, Simulation.nativeTrace_awake_iff]
      have htb := hti.trans (hdl.trans Q.deadline_bounded)
      exact ⟨Q.healthy.2.1.2 _ t hgt htb hy, (le_max_right Q.gst 0).trans hgt, htb⟩)
    hf hcs hnr facts crossing
    (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid Q.noCollision)
    (fun _ _ _ _ hy hc => final_attest_input Q hy hc) win
    (heldStoreGeometry S policy Q.run.2 Q.hn hi Q.valid Q.noCollision) hhorizon
    (fun _ _ hy _ _ _ _ _ _ hc => final_counted_budget_at Q hy hc hdl)
    hg (ht ▸ hcut) hlo hBD hw halo hahi ha hat hvi hbase
  apply final_warm_parent_ancestry Q hpX ho ht
  intro ell d pay hc hcall hd
  obtain ⟨_, _, _, _, _, _, htime, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time q) := by
    rw [htime, ht]
    intro hfa
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hfa
  exact (hlater x (by omega) le_rfl).2 hux p q ell hp hc hcall (htime.trans ht)
    (htime.le.trans hcut) d pay hd

end Consensus.Goldilocks.Dynasty.FinalProgress
end
