module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHealedVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ResetVoterFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.ProposalStartSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Prefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProposalLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native proposal-start support

The local AC start kernel is shared with the stock instance. Native reset floors
and bounded source votes supply its three ancestry and chronology inputs.
-/

namespace Consensus.Goldilocks.Dynasty.FinalProgress

open Shape Goldilocks.AsChainShape

variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- Actual bounded casts extend the start of a drained native proposal. -/
theorem final_proposal_start_supported (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (reset : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hab : a ≤ Q.deadline)
    (hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {p : Fin (Fintype.card V)} {u i : Nat}
    (hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    {ellp : ACLabel (goldilocksNode Q.params)}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hci : Q.trace.projAC.CallAt p i ellp) (hcall : ellp.call = .proposal)
    (hd : (AC.acProposal Q.params (Q.trace.projAC.state p i) ellp.frame
      (Q.trace.time i)).2 = some (d, pay))
    (hti : Q.trace.time i = Q.params.ts u) (hib : Q.trace.time i ≤ Q.deadline)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {elly : ACLabel (goldilocksNode Q.params)}
    {e : AC.Em Q.params (List (FG.Att (Fintype.card V)))}
    (hcy : AC.CastAt Q.trace.projAC y j elly e) (hes : e.msg.slot = u)
    (hjb : Q.trace.time j ≤ Q.deadline) :
    Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) d.start
      (AC.getHead Q.params e.readPoint elly.frame (Q.trace.time j)
        (elly.frame.viableTree (AC.voteDomain Q.params e.readPoint elly.frame u))
        (AC.mergedVoteView Q.params e.readPoint elly.frame u) ((u : Int) - 1)) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hm := hr.time_mono
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have hfp := Compose.Growing.SleepyKernel.frame_of_projAC_at hr hp hci
  have hfy := Compose.Growing.SleepyKernel.frame_of_projAC_at hr hy hcy.1
  have hPhi : FrameOK ellp.frame := hfp ▸ G.frameOK p i _ (hr.time_nonneg i) hib
    (fun _ h => hm h.le) hp
  have hPsi : FrameOK elly.frame := hfy ▸ G.frameOK y j _ (hr.time_nonneg j) hjb
    (fun _ h => hm h.le) hy
  have subp : ellp.frame.tree ⊆ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) := by
    rw [hfp]
    exact fun _ h => ⟨p, i, _, hr.time_nonneg i, fun _ h => hm h.le, hp, h.1⟩
  have suby : elly.frame.tree ⊆ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) := by
    rw [hfy]
    exact fun _ h => ⟨y, j, _, hr.time_nonneg j, fun _ h => hm h.le, hy, h.1⟩
  obtain ⟨hpos, hz0, hzb, c, hsnap⟩ := final_cutZ_snapshot Q
  have hK := native_committeeFacts S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have hfloor := final_reset_slot_floor Q reset hab hqa
  have hgu : AC.gbar Q.gst ≤ Q.params.ts u := by
    have hclean := Healing.drainTime_eq (sp := Q.params) a
    have hcz := Healing.cutZ_eq (sp := Q.params) Q.gst
    have hslots := (AC.ts_le_iff Q.params).mpr
      (show ((Q.params.slot (AC.gbar Q.gst) + 3 : Nat) : Int) ≤
        ((Q.params.slot a + 2 * Q.params.k + 5 : Nat) : Int) by omega)
    rw [← hclean, ← hcz] at hslots
    have hΔ := Q.params.toParams.hΔ
    linarith [Healing.lt_cutZ Q.params Q.gst]
  obtain ⟨-, -, -, -, -, hfrac, -, -⟩ := final_native_regime Q (hi := Q.deadline) le_rfl
  have hhead := AC.getHead_mem hPsi
    (T := elly.frame.viableTree (AC.voteDomain Q.params e.readPoint elly.frame u))
    (fun _ h => AC.voteDomain_subset_tree h.1) e.readPoint (Q.trace.time j)
    (AC.mergedVoteView Q.params e.readPoint elly.frame u) ((u : Int) - 1)
  have hheadr := (AC.castAt_specU
    (hac.localRun.upTo (hr.time_nonneg j)).toU hy (AC.upTo_castAt.mpr ⟨le_rfl, hcy⟩)).2.2.2
  rw [hes] at hheadr
  have extend : ∀ B, AC.VoteExtends (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg B → Anc
      (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B
      (AC.getHead Q.params e.readPoint elly.frame (Q.trace.time j)
        (elly.frame.viableTree (AC.voteDomain Q.params e.readPoint elly.frame u))
        (AC.mergedVoteView Q.params e.readPoint elly.frame u) ((u : Int) - 1)) := by
    rintro B ⟨W, hW, hWr, hBW⟩
    obtain rfl := hac.localRun.coherent.1 hW (suby hhead) (hWr.trans hheadr)
    exact hBW
  apply Healing.Growing.proposal_start_supported_of_sources hac hac.localRun.coherent
    hp hR hd hti hPhi subp hy hcy hes hPsi suby
  · rw [hfp]
    refine (native_reset_proposal_floor S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
      Q.observationBudget.1 Q.observationBudget Q.gst a Q.deadline hz0
      (hzb.trans Q.deadline_bounded) _ _ _ _ _ _ hr.toLocalRun
      (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
      _ _ hac hK hfrac c hsnap reset hcover Q.deadline_bounded hp hci hcall hti hib hgu hR
      ?_ ?_).1
    · intro x r l O ho hrt
      have hri : r < i := lt_of_not_ge fun h => (hm h).not_gt (hrt.trans_eq hti.symm)
      have hl := native_label_lt_at_proposal S (cfg.policies M) Q.run Q.hn Q.valid
        _ (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot) _ hac hK hfrac
        hci hcall hti hgu hib
        (hr.antitone (le_max_right _ _) ho.1) hri (by
          obtain ⟨-, -, ⟨CV, ell, D, -, hf, -⟩, -⟩ := id ho
          rcases hf with ⟨ell', C, hu, -⟩ | hop
          · exact Or.inl hu.2.2.1
          · exact Or.inr ⟨D, CV, hop⟩)
      exact extend O ((final_high_origin_votes_of_cover Q hcover).1 j hjb x r l O ho
        ((hm hri.le).trans hib) y elly e hy hcy (by omega))
    · intro hc C s hC hsu
      exact extend C (hc.s2 C s hC.healedOrigin y j e
        (Compose.Growing.hVoteAt_iff.2 ⟨hy, elly, hcy⟩) hjb (by omega))
  · exact projected_proposal_locks_slot S policy Q.run.2 Q.hn Q.valid _
      (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot) hac hK.hP hp
      hci hcall hti (hfrac _ (hr.time_nonneg i) hib u hgu hti.ge)
  · intro r hri s D hsource hclean hsu
    exact final_healed_votes_of_cover Q hz0 hzb hsnap reset hab hqa hfloor hcover
      (Compose.Growing.HealedOrigin.of_lock hclean (Compose.Growing.lockWithin_iff.2
        ⟨p, r, hr.antitone (hm hri.le) hp, (hm hri.le).trans hib, hsource⟩))
      y j e (Compose.Growing.hVoteAt_iff.2 ⟨hy, elly, hcy⟩) hjb (by omega)

end Consensus.Goldilocks.Dynasty.FinalProgress

end
