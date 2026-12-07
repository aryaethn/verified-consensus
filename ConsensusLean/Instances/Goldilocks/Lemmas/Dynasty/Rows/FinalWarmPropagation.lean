module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWarmParent
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedQuorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ProposalCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnProposalWindow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalClientInputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceInput
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFGRun
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Warm-parent ancestry from early-call propagation -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- Conditional native composition of the existing later-head induction.
The base next-slot votes and early viable descendant are separate inputs.
The service callbacks remain intermediate obligations of native composition. -/
theorem final_warm_parent_of_early_call (Q : FinalQueryAt S A V cfg M)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {law : OnBlockLaw Q.params.toParams (AC.Payload (Fintype.card V))}
    {labels : RunTrace.EventLabels (goldilocksNode Q.params)}
    {proposer : Nat → Fin (Fintype.card V)} {ini acini}
    {ownOrigin : Fin (Fintype.card V) → Nat → Blk Q.params → Prop}
    (hrun : Growing.GoldilocksRunWith law labels proposer
      (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.trace ini ownOrigin)
    {CK : AC.CommitteeDict (Fintype.card V)}
    (hac : AC.Growing.ACRun proposer Q.trace.projAC
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) acini)
    (hPK : AC.CommitteePAt CK Q.trace.projAC
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
    (hTK : AC.CommitteeTAt CK Q.trace.projAC
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
    (hsize : ∀ s, (CK.committee s).ncard = Q.params.committeeSize)
    {lo hi g : Time} {m u x : Nat} {top : Prop} {J B D X : Blk Q.params}
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) lo hi m top J)
    (geometry : Generic.HeldStoreGeometry hi Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
    (hhorizon : ∀ horizon ∈ Q.trace.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      lo ≤ Q.trace.time j → Q.trace.time j ≤ hi →
      ∀ pair votes root k, facts.Counted y j pair votes root k → facts.LiveBudget pair hi)
    (hsync : ∀ r, u + 1 ≤ r → r + 1 ≤ x →
      SyncACAt (goldilocksNode Q.params)
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
        g (Q.params.ts r + 2 * Q.params.Δ) Q.trace.projAC)
    (hcatch : ∀ w kw C, Q.run.2.key w ∉ Q.run.2.faultyAt (Q.trace.time kw) →
      Q.trace.projAC.AcceptAt w kw C → Q.trace.time kw < AC.gbar g →
      ∀ y i ell, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i) →
      Q.trace.projAC.CallAt y i ell → AC.gbar g + 2 * Q.params.Δ ≤ Q.trace.time i →
      Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) ell.frame.F C →
      ∃ k ≤ i, Q.trace.projAC.AcceptAt y k C ∧ Q.trace.time k < AC.gbar g + 2 * Q.params.Δ)
    (hg : AC.gbar g + 4 * Q.params.Δ ≤ Q.params.ts u)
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
    (hbatch : ∀ (r i : Nat), AC.gbar g + 4 * Q.params.Δ ≤ Q.params.ts r →
      Q.params.ts r + Q.params.Δ ≤ Q.trace.time i → Q.trace.time i ≤ hi →
      (∀ z ∈ CK.committee r ∩ {y | Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i)},
        ∃ j e', AC.VoteAt Q.trace.projAC z j e' ∧ e'.msg.slot = r ∧
          Q.trace.time j ≤ Q.params.ts r + Q.params.Δ))
    (hfault : ∀ r t, t ≤ hi →
      AC.gbar g ≤ Q.params.ts ((Q.params.slot t : Int) - 1) → AC.gbar g ≤ t →
      2 * (CK.committee r ∩ {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}ᶜ).ncard <
        Q.params.committeeSize →
      AC.FaultBoundK CK r Q.trace.projAC
        {y | Q.run.2.key y ∉ Q.run.2.faultyAt t} t)
    (hhalf : ∀ (r : Nat) t, AC.gbar g ≤ Q.params.ts r → Q.params.ts r ≤ t → t ≤ hi →
      2 * (CK.committee r ∩ {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}ᶜ).ncard <
        Q.params.committeeSize)
    (hheld : ∀ r, u + 1 ≤ r → r + 1 ≤ x → ∀ y i ell,
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i) →
      Q.trace.projAC.CallAt y i ell → ell.call = .proposal →
      Q.trace.time i = Q.params.ts (r + 1 : Nat) → Q.trace.time i ≤ hi →
      ∀ d pay, (AC.acProposal Q.params (Q.trace.projAC.state y i)
        ell.frame (Q.trace.time i)).2 = some (d, pay) →
      (∀ z ∈ {y | Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i)}, ∀ j e,
        AC.VoteAt Q.trace.projAC z j e → Q.trace.time j ≤ Q.trace.time i → e.msg.slot = r →
        ∀ head ∈ Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}), head.root = e.msg.head →
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) ell.frame.F head →
        AC.HeldAtProposal (Q.trace.projAC.state y i) ell.frame r e.msg))
    (hux : u + 2 ≤ x) {p : Fin (Fintype.card V)} {q : Nat}
    (hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time (q + 1)))
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (ht : Q.trace.time (q + 1) = Q.params.ts x) (hcut : Q.trace.time (q + 1) ≤ hi) :
    let st := ((Simulation.nativeTrace S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn).state p (q + 1)).fg
    ∀ pr, X.parent = some pr →
      ∃ P ∈ st.toStore.tree, P.root = pr ∧ B ∈ st.toStore.tree ∧ st.toStore.Anc B P := by
  have hΔ := Q.params.toParams.hΔ
  have hcast : ∀ r, u + 1 ≤ r → r + 1 ≤ x → ∀ y i ell e,
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i) →
      AC.CastAt Q.trace.projAC y i ell e → e.msg.slot = r + 1 → Q.trace.time i ≤ hi →
      (∀ z ∈ CK.committee r ∩ {y | Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i)},
        ∃ j e', AC.VoteAt Q.trace.projAC z j e' ∧ e'.msg.slot = r ∧
          Q.trace.time j ≤ Q.params.ts r + Q.params.Δ) ∧
      AC.FaultBoundK CK r Q.trace.projAC
        {y | Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i)} (Q.trace.time i) ∧
      2 * (CK.committee (r + 1) ∩
        {y | Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i)}ᶜ).ncard <
          Q.params.committeeSize := by
    intro r hur _ y i ell e hy hc hs hhi
    have hr := hac.upTo (hac.localRun.time_nonneg i)
    have hslot := (AC.castAt_specU hr.localRun.toU hy
      (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1.symm.trans hs
    change Q.params.slot (Q.trace.time i) = r + 1 at hslot
    have hnonneg : 0 ≤ Q.trace.time i := hac.localRun.time_nonneg i
    have hstart : Q.params.ts (r + 1 : Nat) ≤ Q.trace.time i :=
      (AC.ts_le_iff_le_slot Q.params hnonneg
        (r + 1 : Nat)).mpr (by omega)
    have hur' := (AC.ts_le_iff Q.params).mpr (show (u : Int) ≤ r by omega)
    have hgr : AC.gbar g + 4 * Q.params.Δ ≤ Q.params.ts r := hg.trans hur'
    have hprev : AC.gbar g ≤ Q.params.ts ((Q.params.slot (Q.trace.time i) : Int) - 1) := by
      rw [hslot, show ((r + 1 : Nat) : Int) - 1 = r by omega]
      linarith
    have hnext := AC.ts_succ r (sp := Q.params)
    refine ⟨hbatch r i hgr (by linarith) hhi,
      hfault r _ hhi hprev (by linarith) (hhalf r _ (by linarith) (by linarith) hhi),
      hhalf (r + 1) _ (by linarith) hstart hhi⟩
  have hlater := later_heads_of_early_call S (fun n => (cfg.policies M n).toFGPolicy)
    Q.run.2 Q.hn Q.valid facts crossing hrun hac hPK hTK hsize
    (fun _ _ _ _ hy hc => final_attest_input Q hy hc) win geometry hhorizon
    hbudget hsync hcatch (by linarith) hlo hBD hw halo hahi ha hat hvi hbase hcast
    (fun r hur hrx y i ell hy hc hcall hti hhi => by
      change Q.trace.time i = Q.params.ts (r + 1 : Nat) at hti
      have hur' := (AC.ts_le_iff Q.params).mpr (show (u : Int) ≤ r by omega)
      have hgr : AC.gbar g + 4 * Q.params.Δ ≤ Q.params.ts r := hg.trans hur'
      have hnext := AC.ts_succ r (sp := Q.params)
      have hbatch' := hbatch r i hgr (by rw [hti]; linarith) hhi
      have hf := hhalf r (Q.trace.time i) (by linarith) (by rw [hti]; linarith) hhi
      refine ⟨?_, ?_, ?_, hheld r hur hrx y i ell hy hc hcall hti hhi⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hf
        · have hv' : v = r + 1 := Finset.mem_singleton.mp hv
          subst v
          exact hhalf (r + 1) _ (by rw [hnext]; linarith) hti.ge hhi
      · change Q.params.committeeSize ≤ 2 *
          {z | Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time i) ∧ ∃ j e,
            AC.VoteAt (Q.trace.projAC.upTo (Q.trace.time i)) z j e ∧ e.msg.slot = r}.ncard
        have hsub : CK.committee r ∩
              {z | Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time i)} ⊆
              {z | Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time i) ∧ ∃ j e,
                AC.VoteAt (Q.trace.projAC.upTo (Q.trace.time i)) z j e ∧ e.msg.slot = r} := by
          intro z hz
          obtain ⟨j, e, hv, hs, htj⟩ := hbatch' z hz
          have hji : Q.trace.projAC.time j ≤ Q.trace.time i := by
            change Q.trace.time j ≤ Q.trace.time i
            rw [hti]
            linarith
          exact ⟨hz.2, j, e, AC.upTo_voteAt.mpr ⟨hji, hv⟩, hs⟩
        have hle := Set.ncard_le_ncard hsub
        have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (CK.committee r)
          {z | Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time i)} (Set.toFinite _)
        rw [hsize r, Set.sdiff_eq_compl_inter, Set.inter_comm _ (CK.committee r)] at hsplit
        omega
      · exact hPK.1 (Q.trace.time i) y hy i
          (fun k hk => hac.localRun.time_mono hk.le) r)
  obtain ⟨ell, hc, hcall, hf, _, _, htime, hfg, d, pay, hd, hX⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hpq := hac.localRun.antitone htime.le hp
  have hc' : Q.trace.projAC.CallAt p q ell := Compose.projAC_callAt.mpr hc
  have hstate : Q.trace.projAC.state p q = (Q.trace.state p q).ac := by
    rw [projectedTrace_projAC, projectedTrace_ac_state]
  have hd' : (AC.acProposal Q.params (Q.trace.projAC.state p q)
      ell.frame (Q.trace.time q)).2 = some (d, pay) := by rwa [hstate]
  have hhead := (hlater x (by omega) le_rfl).2 hux p q ell hpq hc' hcall
    (htime.trans ht) (htime.le.trans hcut) d pay hd'
  intro st pr hpr
  have hpar : X.parent = some d.head.root := by rw [hX, Goldilocks.Node.mkBlock]
  have hPhi := Simulation.nativeACTrace_frame_ok S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn
    ((Simulation.nativeACTrace_callAt S _ Q.run.2 Q.hn _ _ _).mpr
      ((projectedTrace_callAt S _ Q.run.2 Q.hn _ _ _).mp hc))
  have hD := AC.acProposal_head_mem hPhi hd'
  rw [hf, Node.frame_eq, Goldilocks.Store.toFrame_tree] at hD
  have hDpre : d.head ∈ st.toStore.tree := by
    have h := hfg ▸ hD.1
    change d.head ∈ (Q.trace.state p (q + 1)).fg.tree at h
    rw [projectedTrace_state, Simulation.project_eq] at h
    exact h
  have sub : st.toStore.tree ⊆ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) := by
    intro C hC
    refine ⟨p, q + 1, Q.trace.time (q + 1), hac.localRun.time_nonneg _,
      fun j hj => hac.localRun.time_mono hj.le, hp, ?_⟩
    rw [projectedTrace_state, Simulation.project_eq]
    exact hC
  have hlocal := store_lift_ancestry
    (Simulation.nativeTrace_store_reachable S _ Q.run.2 Q.hn p (q + 1)) sub
    (Simulation.projectedTrace_honest_blocks_root_injective S _ Q.run.2 Q.hn
      Q.valid Q.noCollision) hhead hDpre
  refine ⟨d.head, hDpre, Option.some.inj (hpar.symm.trans hpr), ?_, hlocal⟩
  by_cases he : B = d.head
  · exact he ▸ hDpre
  · exact (hlocal.mem he).1

end Consensus.Goldilocks.Dynasty.FinalProgress
end
