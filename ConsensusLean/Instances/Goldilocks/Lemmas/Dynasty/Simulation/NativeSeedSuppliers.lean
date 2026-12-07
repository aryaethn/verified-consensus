module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.FGProjection
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.BoundedHighVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Compatibility
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Execution
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteHeads
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SelectedEventLaws
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SelectedResetRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeedHeight
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalReportBridge
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalLaterReport
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighSignSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.RoundPlacement
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

/-- A mature seed-to-child slot gap pays the actual native parent's entry age.
Only the equal-height case needs maturity; neither row placement nor a quorum
budget is needed for this supplier. -/
theorem native_seed_parent_maturity
    {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
    (hn : 1 ≤ Fintype.card V)
    {p : Fin (Fintype.card V)} {k u x : Nat}
    {B Pr X : Blk (S.params (Model.pubOf E) hn)}
    (hB : B ∈ ((projectedTrace S P rho hn).state p k).fg.tree)
    (hBP : ((projectedTrace S P rho hn).state p k).fg.Anc B Pr)
    (hBs : B.slot = u) (hXs : X.slot = x) (hgap : u + S.δt ≤ x)
    (heq : (((projectedTrace S P rho hn).state p k).fg.σ Pr.root).h =
      (((projectedTrace S P rho hn).state p k).fg.σ B.root).h) :
    (((projectedTrace S P rho hn).state p k).fg.σ Pr.root).ThSlot +
      (S.params (Model.pubOf E) hn).toParams.fg.δt ≤ X.slot := by
  rw [projectedTrace_state, Simulation.project_eq] at hB hBP heq ⊢
  have hage := ancestor_entry_age
    (Simulation.nativeTrace_store_reachable S P rho hn p k) hB hBP heq.symm
  rw [hBs] at hage
  change _ + S.δt ≤ X.slot
  rw [hXs]
  exact (Nat.add_le_add_right hage S.δt).trans hgap

namespace FinalProgress
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- The final query supplies cutoff-scoped wakefulness and the origin-window
network service. Committee data are charged only through the requested cutoff. -/
theorem final_high_origin_votes_before (Q : HealthyQueryAt S A V cfg M cap)
    {hi : Time} (hdl : hi ≤ Q.deadline)
    {c : Nat} (hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst)
    (hzb : Healing.cutZ Q.params.toParams Q.gst ≤ hi)
    (hsnap : Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst))
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst hi) :
    ∀ k, Q.trace.time k ≤ hi → ∀ x i j B,
      Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x i j B →
      Q.trace.time i ≤ hi → ∀ y ell e,
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time k) →
      AC.CastAt Q.trace.projAC y k ell e → j < e.msg.slot →
      AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg B := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨hK, hcf⟩ := final_committee_faults Q
  obtain ⟨hb, _, _, hawake, _⟩ := final_native_regime Q hdl
  exact native_high_origin_votes_before S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget.1 Q.observationBudget Q.gst hi hb
    _ _ _ _ _ _ hr.toLocalRun
    (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
    (Simulation.projectedTrace_selectedEventLaws S policy Q.run.2 Q.hn Q.valid _ _ _)
    (Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn Q.valid _ _ _)
    (NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2) (1 / 2) hac hK
    (fun t d ht hthi hd hdhi hne => hcf t d ht
      (hthi.trans (hdl.trans Q.deadline_bounded)) hd
      (hdhi.trans (hdl.trans Q.deadline_bounded)) hne)
    le_rfl (S.committeeSize_pos _ Q.hn) hawake
    c hz0 hzb hsnap hq (final_syncACAt Q le_rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The final query discharges committee, wakefulness and network service;
the signed row itself supplies the high signing-source witness above its
target. Selected accountability supplies justified-root agreement; only the
high target and predecessor floors remain mathematical inputs. -/
theorem final_high_reset_row_fields (Q : HealthyQueryAt S A V cfg M cap)
    {hi : Time} (hdl : hi ≤ Q.deadline)
    {c : Nat} (hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst)
    (hzb : Healing.cutZ Q.params.toParams Q.gst ≤ hi)
    (hsnap : Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst))
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst hi)
    {z y : Fin (Fintype.card V)} {j m : Nat} {t : Time}
    {a : FG.Att (Fintype.card V)} {C T : Blk Q.params}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time j)))
    (hjb : Q.trace.time j ≤ hi)
    (hc : Q.trace.CallAt z j (.fg (.attest C (some a))))
    (ht : 0 ≤ t) (htb : t ≤ hi) (hm : ∀ q < m, Q.trace.time q ≤ t)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    (hT : T ∈ (Q.trace.state y m).fg.tree)
    (hTe : ((Q.trace.state y m).fg.σ T.root).Th = T.root)
    (hah : a.h = ((Q.trace.state y m).fg.σ T.root).h)
    (hh : Healing.Growing.HZ Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y m).fg.σ T.root).h)
    (hprev : ((Q.trace.state y m).fg.σ T.root).previousHeightJustified →
      Healing.Growing.HZ Q.trace
        (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
          ((Q.trace.state y m).fg.σ T.root).hj)
    (haT : a.T = T.root) :
    a.timeout = false ∧
      (((Q.trace.state y m).fg.σ T.root).previousHeightJustified →
        (((Q.trace.state y m).fg.σ T.root).hj, ((Q.trace.state y m).fg.σ T.root).J) ∈
          ((Q.trace.state y m).fg.σ T.root).pending →
        a.fin = some (((Q.trace.state y m).fg.σ T.root).hj,
          ((Q.trace.state y m).fg.σ T.root).J)) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨hK, hcf⟩ := final_committee_faults Q
  obtain ⟨hb, _, _, hawake, _⟩ := final_native_regime Q hdl
  obtain ⟨D, hD, hTD⟩ := final_signed_source_above_target Q
    (fun hf => hz (Q.run.2.faultyAt_mono (le_max_right _ _) hf))
    (hjb.trans hdl) ⟨C, hc⟩ ht hm hy hT haT
  exact native_high_reset_row_fields S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget.1 Q.observationBudget Q.gst hi hb
    _ _ _ _ _ _ hr.toLocalRun
    (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
    (Simulation.projectedTrace_selectedEventLaws S policy Q.run.2 Q.hn Q.valid _ _ _)
    (Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn Q.valid _ _ _)
    (NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2) (1 / 2) hac hK
    (fun t d ht hthi hd hdhi hne => hcf t d ht
      (hthi.trans (hdl.trans Q.deadline_bounded)) hd
      (hdhi.trans (hdl.trans Q.deadline_bounded)) hne)
    le_rfl (S.committeeSize_pos _ Q.hn) hawake
    c hz0 hzb hsnap hq (final_syncACAt Q le_rfl)
    z j a C y m t T hz hjb hc ht htb hm hy hT hTe hah hh hprev
    ⟨z, j, D, a, hz, hjb, hD, hah ▸ hh, hTD⟩
    (fun _ hW _ hD he => final_signing_justified_roots_eq Q
      (fun hf => hz (Q.run.2.faultyAt_mono (le_max_right _ _) hf))
      (hjb.trans hdl) hW hD he)

set_option backward.isDefEq.respectTransparency false in
/-- A historical signed row naming the actual target has the required reset
fields once the target is two heights above the snapshot. The extra height
pays the predecessor floor, including when its finality pair is pending;
the actual signing call and source are recovered from the same signature. -/
theorem final_high_reset_signed_row_fields (Q : HealthyQueryAt S A V cfg M cap)
    {hi : Time} (hdl : hi ≤ Q.deadline)
    {c : Nat} (hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst)
    (hzb : Healing.cutZ Q.params.toParams Q.gst ≤ hi)
    (hsnap : Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst))
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst hi)
    {z y : Fin (Fintype.card V)} {j m : Nat} {t : Time}
    {a : FG.Att (Fintype.card V)} {T : Blk Q.params}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time j)))
    (hjb : Q.trace.time j ≤ hi) (hs : Q.trace.SignAt z j a)
    (ht : 0 ≤ t) (htb : t ≤ hi) (hm : ∀ q < m, Q.trace.time q ≤ t)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    (hT : T ∈ (Q.trace.state y m).fg.tree)
    (hTe : ((Q.trace.state y m).fg.σ T.root).Th = T.root)
    (hah : a.h = ((Q.trace.state y m).fg.σ T.root).h)
    (hh : Healing.Growing.HZ Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
        ((Q.trace.state y m).fg.σ T.root).h)
    (haT : a.T = T.root) :
    a.timeout = false ∧
      (((Q.trace.state y m).fg.σ T.root).previousHeightJustified →
        (((Q.trace.state y m).fg.σ T.root).hj, ((Q.trace.state y m).fg.σ T.root).J) ∈
          ((Q.trace.state y m).fg.σ T.root).pending →
        a.fin = some (((Q.trace.state y m).fg.σ T.root).hj,
          ((Q.trace.state y m).fg.σ T.root).J)) := by
  obtain ⟨C, hc⟩ := hs
  apply final_high_reset_row_fields Q hdl hz0 hzb hsnap hq hz hjb hc
    ht htb hm hy hT hTe hah (by omega) ?_ haT
  intro hprev
  obtain ⟨_, heq⟩ := hprev
  omega

set_option backward.isDefEq.respectTransparency false in
private theorem native_entry_justification
    {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
    (hn : 1 ≤ Fintype.card V) (y : Fin (Fintype.card V)) (i : Nat)
    {T W : Blk (S.params (Model.pubOf E) hn)}
    (ha : ((Simulation.nativeTrace S P rho hn).state y i).fg.toStore.Anc T W)
    (hh : (((Simulation.nativeTrace S P rho hn).state y i).fg.σ W.root).h =
      (((Simulation.nativeTrace S P rho hn).state y i).fg.σ T.root).h) :
    (((Simulation.nativeTrace S P rho hn).state y i).fg.σ W.root).J =
      (((Simulation.nativeTrace S P rho hn).state y i).fg.σ T.root).J ∧
    (((Simulation.nativeTrace S P rho hn).state y i).fg.σ W.root).hj =
      (((Simulation.nativeTrace S P rho hn).state y i).fg.σ T.root).hj ∧
    ∀ pair ∈ (((Simulation.nativeTrace S P rho hn).state y i).fg.σ W.root).pending,
      pair ∈ (((Simulation.nativeTrace S P rho hn).state y i).fg.σ T.root).pending := by
  have hr := Simulation.nativeTrace_store_reachable S P rho hn y i
  induction ha with
  | refl => exact ⟨rfl, rfl, fun _ hp => hp⟩
  | tail hAY edge ih =>
    have ht := store_execution_step hr edge.1 edge.2.1 edge.2.2
    simp only [store_execution_stateAt, store_execution_embed] at ht
    have lower := store_ancestry_height hr hAY
    have step {gp : FGParams} {s t : ChainState gp.n gp.registry.App}
        {b : FGBlock gp.n} (ht : stateTransition gp s b = some t)
        (hh : t.h = s.h) : t.J = s.J ∧ t.hj = s.hj ∧
          ∀ pair ∈ t.pending, pair ∈ s.pending := by
      obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
      have hm := countingState_fields s b
      have hj : (countingState s b).J = s.J := by
        obtain ⟨f, p, q, he⟩ := FG.ChainState.foldl_processAtt_eq
          { s.toChainState with s := b.slot } b.atts
        simp only [countingState, he]
      obtain ⟨F, hF, hf, _⟩ := finalizedCountingState_eq s.cfg (countingState s b)
      rcases heightEvents_cases gp.toFGParams s.cfg (countingState s b) with
        ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩
      · simp only [he, FG.ChainState.advance, hf] at hh
        omega
      · simp only [he, FG.ChainState.advance, hf] at hh
        omega
      · simp only [he, hf]
        refine ⟨hj, hm.2.2.1, ?_⟩
        intro pair hp
        exact hm.2.2.2.2 ▸ (List.mem_filter.mp hp).1
    have heights := stateTransition_height _ ht
    simp only [Store.chainState] at heights
    have hs := step ht (by simp only [Store.chainState]; omega)
    simp only [Store.chainState] at hs
    have prior := ih (by omega)
    exact ⟨hs.1.trans prior.1, hs.2.1.trans prior.2.1,
      fun pair hp => prior.2.2 pair (hs.2.2 pair hp)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Unanimity covers the first slot; a native high origin covers every later
slot. The alternative retains the actual higher report rather than assuming
that the origin branch was selected. -/
theorem final_post_drain_votes_extend (Q : HealthyQueryAt S A V cfg M cap)
    {hi : Time} (hdl : hi ≤ Q.deadline)
    {c u : Nat} {B : Blk Q.params}
    (hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst)
    (hzb : Healing.cutZ Q.params.toParams Q.gst ≤ hi)
    (hsnap : Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst))
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst hi)
    (hB : B ∈ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → e.msg.slot = u →
      Q.trace.time j ≤ hi → e.msg.head = B.root)
    (hor : (∃ x i, Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x i u B ∧
        Q.trace.time i ≤ hi) ∨
      ∃ x r e C, Q.run.2.key x ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
        AC.ToFGAt Q.trace.projAC x r e C ∧ Q.trace.time r ≤ hi ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C ∧
        ((Q.trace.state x r).fg.σ B.root).h < ((Q.trace.state x r).fg.σ C.root).h) :
    (∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → u ≤ e.msg.slot → Q.trace.time j ≤ hi →
      AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg B) ∨
      ∃ x r e C, Q.run.2.key x ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
        AC.ToFGAt Q.trace.projAC x r e C ∧ Q.trace.time r ≤ hi ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C ∧
        ((Q.trace.state x r).fg.σ B.root).h < ((Q.trace.state x r).fg.σ C.root).h := by
  rcases hor with ⟨x, i, ho, hib⟩ | higher
  · left
    intro y j e hy hv hu hjb
    rcases eq_or_lt_of_le hu with he | he
    · exact ⟨B, hB, (hun y j e hy hv he.symm hjb).symm, .refl⟩
    · obtain ⟨ell, hc⟩ := hv
      exact final_high_origin_votes_before Q hdl hz0 hzb hsnap hq
        j hjb x i u B ho hib y ell e hy hc he
  · exact Or.inr higher

set_option backward.isDefEq.respectTransparency false in
/-- Acquire each honest reader's report by the unchanged signing deadline.
Boundary signing uses the actual update and same-tick report placement;
strict-later signing uses exactly the reset bridge's renewal supplier. -/
theorem final_reports_of_reader_witnesses (Q : HealthyQueryAt S A V cfg M cap)
    {u : Nat} {B : Blk Q.params}
    {af bf : Time} {m : Nat} {top : Prop} {J : Blk Q.params}
    (win : Generic.FrameWindow Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) af bf m top J)
    (hbf : bf ≤ Q.deadline)
    (hlo : af ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ)
    (hhi : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤ bf)
    (hcut : Healing.cutZ Q.params.toParams Q.gst ≤
      Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ)
    (hmargin : AC.gbar Q.gst ≤ Q.params.ts u)
    (hpub : Q.params.toParams.IsPublic (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ))
    (hbound : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ ≤ Q.deadline)
    (hequality : ∀ y, Q.run.2.key y ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst)
          (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
            (A.signGap : Time) * Q.params.Δ)) →
      S.sign (Model.pubOf Q.run.1) y
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ) = true →
      ∃ k ell, AC.UpdateAt Q.trace.projAC y k u ell ∧
        Q.trace.time k = Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ∧
        B ∈ ell.frame.viableTree ell.frame.tree ∧
        AC.getConfirmation Q.params (Q.trace.projAC.state y k) ell.frame u = some B ∧
        AC.fastSelect Q.params (Q.trace.projAC.state y k) ell.frame u B = some B ∧
        ell.frame.viableAncestor B = B ∧
        ¬ AC.conflictsWithLock Q.params (Q.trace.projAC.state y k).locks
          ell.frame (Q.trace.time k) B ∧ B ∈ ell.frame.viableHeads)
    (readerWitness : ∀ y, Q.run.2.key y ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst)
          (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
            (A.signGap : Time) * Q.params.Δ)) →
      ∀ t, Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ < t →
      t ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ →
      ∀ i ell, Q.trace.projAC.CallAt y i ell → ell.call = .toFG →
      Q.trace.time i = t → ∀ r, u ≤ r →
      Q.params.ts r + 6 * Q.params.Δ < Q.trace.time i →
      ∃ j D CV, AC.FastUpdateAt Q.trace.projAC y j r D CV ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {z | Q.run.2.key z ∉ Q.run.2.faultyAt t})) B D ∧
      ∃ C X l, C ∈ ell.frame.viableTree ell.frame.tree ∧
        l ∈ (Q.trace.projAC.state y i).locks ∧ X ∈ ell.frame.tree ∧
        X.root = l.block ∧ (ell.frame.viableAncestor X).root = C.root ∧
        l.fast = true ∧ r ≤ l.slot ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {z | Q.run.2.key z ∉ Q.run.2.faultyAt t})) B C) :
    ∀ y, Q.run.2.key y ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst)
          (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
            (A.signGap : Time) * Q.params.Δ)) →
      ∃ i R, Q.run.2.key y ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time i)) ∧
        Generic.ReportAt Q.trace y i R ∧
        Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤ Q.trace.time i ∧
        Q.trace.time i ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {z | Q.run.2.key z ∉ Q.run.2.faultyAt t})) B R := by
  intro y hy
  exact final_source_by_sign_gap Q win hbf hlo hhi hcut hmargin hpub hbound hy
    (hequality y hy) (readerWitness y hy)

set_option backward.isDefEq.respectTransparency false in
/-- Report rows are selected using the actual parent's installed quorum, not
the stock numeric threshold. Row production, exact signing fields and causal
delivery are independent suppliers, each preserving the same attestation. -/
theorem final_anchor_rows_of_reports (Q : HealthyQueryAt S A V cfg M cap)
    {p : Fin (Fintype.card V)} {kX : Nat} {Pr : Blk Q.params} {c d : Time}
    (hbudget : selectedBudget Q.run.2
      ((FGExecution.dynasty { Q.params.toParams.fg with
        registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy }).index
        (((Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy)
          Q.run.2 Q.hn).state p (kX + 1)).fg.chainState Pr.root)) d)
    (hrep : ∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      ∃ r C, Generic.ReportAt Q.trace z r C ∧ Q.trace.time r ≤ c)
    (hrow : ∀ z r C, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      Generic.ReportAt Q.trace z r C → Q.trace.time r ≤ c →
      ∃ j a, Q.trace.SignAt z j a ∧ Q.trace.time j ≤ c ∧ a.val = z ∧
        a.h = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).h ∧
        a.T = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).Th)
    (hfields : ∀ z j a, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      Q.trace.SignAt z j a → Q.trace.time j ≤ c →
      a.h = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).h →
      a.T = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).Th →
      a.timeout = false ∧
        (((Q.trace.state p (kX + 1)).fg.σ Pr.root).previousHeightJustified →
          (((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj,
            ((Q.trace.state p (kX + 1)).fg.σ Pr.root).J) ∈
              ((Q.trace.state p (kX + 1)).fg.σ Pr.root).pending →
          a.fin = some (((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj,
            ((Q.trace.state p (kX + 1)).fg.σ Pr.root).J)))
    (hdeliver : ∀ z j a, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      Q.trace.SignAt z j a → Q.trace.time j ≤ c →
      ∃ i < kX, Q.trace.ProcessAttAt p i a) :
    ∃ ids : Finset (Fin (Fintype.card V)),
      ((QuorumFamily.installed (Fintype.card V)).model
        ((FGExecution.dynasty { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy }).index
          (((Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy)
            Q.run.2 Q.hn).state p (kX + 1)).fg.chainState Pr.root))).Q ids ∧
      ∀ v ∈ ids, ∃ a : FG.Att (Fintype.card V), a.val = v ∧
        (∃ i < kX, Q.trace.ProcessAttAt p i a) ∧
        a.h = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).h ∧
        a.T = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).Th ∧ a.timeout = false ∧
        (((Q.trace.state p (kX + 1)).fg.σ Pr.root).previousHeightJustified →
          (((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj,
            ((Q.trace.state p (kX + 1)).fg.σ Pr.root).J) ∈
              ((Q.trace.state p (kX + 1)).fg.σ Pr.root).pending →
          a.fin = some (((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj,
            ((Q.trace.state p (kX + 1)).fg.σ Pr.root).J)) := by
  classical
  refine ⟨Finset.univ.filter (fun z => Q.run.2.key z ∉ Q.run.2.faultyAt d),
    selectedBudget_honest_supply Q.run.2 hbudget, ?_⟩
  intro z hz
  have honest := (Finset.mem_filter.mp hz).2
  obtain ⟨r, C, hr, hrc⟩ := hrep z honest
  obtain ⟨j, a, hs, hjc, hav, hah, haT⟩ := hrow z r C honest hr hrc
  obtain ⟨hat, haf⟩ := hfields z j a honest hs hjc hah haT
  exact ⟨a, hav, hdeliver z j a honest hs hjc, hah, haT, hat, haf⟩

set_option backward.isDefEq.respectTransparency false in
/-- The installed quorum uses each report's actual historical signature.
Its fields are derived at the parent's actual self-naming entry and transported
along equal-height ancestry, including pending predecessor finality. Report
acquisition, exact target selection and causal delivery remain separate. -/
theorem final_high_anchor_rows_of_reports (Q : HealthyQueryAt S A V cfg M cap)
    {p : Fin (Fintype.card V)} {kX cZ : Nat} {Pr : Blk Q.params} {c d hi : Time}
    (hdl : hi ≤ Q.deadline)
    (hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst)
    (hzb : Healing.cutZ Q.params.toParams Q.gst ≤ hi)
    (hsnap : Healing.FirstCutAfter Q.trace cZ (Healing.cutZ Q.params.toParams Q.gst))
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst hi)
    (hcd : max (Healing.cutZ Q.params.toParams Q.gst) c ≤ d) (hci : c ≤ hi)
    (ht : 0 ≤ Q.trace.time (kX + 1)) (hti : Q.trace.time (kX + 1) ≤ hi)
    (hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time (kX + 1)))
    (hPr : Pr ∈ (Q.trace.state p (kX + 1)).fg.tree)
    (hhigh : Healing.Growing.HZ Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
        ((Q.trace.state p (kX + 1)).fg.σ Pr.root).h)
    (hbudget : selectedBudget Q.run.2
      ((FGExecution.dynasty { Q.params.toParams.fg with
        registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy }).index
        (((Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy)
          Q.run.2 Q.hn).state p (kX + 1)).fg.chainState Pr.root)) d)
    (hrep : ∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      ∃ r C, Generic.ReportAt Q.trace z r C ∧ Q.trace.time r ≤ c)
    (hrow : ∀ z r C, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      Generic.ReportAt Q.trace z r C → Q.trace.time r ≤ c →
      ∃ j a, Q.trace.SignAt z j a ∧ Q.trace.time j ≤ c ∧ a.val = z ∧
        a.h = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).h ∧
        a.T = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).Th)
    (hdeliver : ∀ z j a, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      Q.trace.SignAt z j a → Q.trace.time j ≤ c →
      ∃ i < kX, Q.trace.ProcessAttAt p i a) :
    ∃ ids : Finset (Fin (Fintype.card V)),
      ((QuorumFamily.installed (Fintype.card V)).model
        ((FGExecution.dynasty { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy }).index
          (((Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy)
            Q.run.2 Q.hn).state p (kX + 1)).fg.chainState Pr.root))).Q ids ∧
      ∀ v ∈ ids, ∃ a : FG.Att (Fintype.card V), a.val = v ∧
        (∃ i < kX, Q.trace.ProcessAttAt p i a) ∧
        a.h = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).h ∧
        a.T = ((Q.trace.state p (kX + 1)).fg.σ Pr.root).Th ∧ a.timeout = false ∧
        (((Q.trace.state p (kX + 1)).fg.σ Pr.root).previousHeightJustified →
          (((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj,
            ((Q.trace.state p (kX + 1)).fg.σ Pr.root).J) ∈
              ((Q.trace.state p (kX + 1)).fg.σ Pr.root).pending →
          a.fin = some (((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj,
            ((Q.trace.state p (kX + 1)).fg.σ Pr.root).J)) := by
  apply final_anchor_rows_of_reports Q hbudget hrep hrow ?_ hdeliver
  intro z j a hz hs hjc hah haT
  have hmono := Simulation.projectedTrace_time_mono S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid
  have G := heldStoreGeometry S (fun n => (cfg.policies M n).toFGPolicy)
    Q.run.2 Q.hn hi Q.valid Q.noCollision
  obtain ⟨⟨T, hT, hTr, hTP, hTh, hTTh⟩, _⟩ :=
    G.entry p (kX + 1) _ ht hti (fun q hq => hmono hq.le) hp Pr hPr
  have nativeAnc := hTP
  have nativeHeight := hTh.symm
  rw [projectedTrace_state, Simulation.project_eq] at nativeAnc nativeHeight
  obtain ⟨hJ, hhj, hpending⟩ := native_entry_justification S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn p (kX + 1)
    nativeAnc nativeHeight
  have projectedFields :
      ((Q.trace.state p (kX + 1)).fg.σ Pr.root).J =
        ((Q.trace.state p (kX + 1)).fg.σ T.root).J ∧
      ((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj =
        ((Q.trace.state p (kX + 1)).fg.σ T.root).hj ∧
      ∀ pair ∈ ((Q.trace.state p (kX + 1)).fg.σ Pr.root).pending,
        pair ∈ ((Q.trace.state p (kX + 1)).fg.σ T.root).pending := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact ⟨hJ, hhj, hpending⟩
  obtain ⟨hJ, hhj, hpending⟩ := projectedFields
  obtain ⟨hat, haf⟩ := final_high_reset_signed_row_fields Q hdl hz0 hzb hsnap hq
    (fun hf => hz (Q.run.2.faultyAt_mono
      ((max_le_max_left _ hjc).trans hcd) hf))
    (hjc.trans hci) hs ht hti (fun q hq => hmono hq.le) hp hT
    (hTTh.trans hTr.symm) (hah.trans hTh.symm) (hTh ▸ hhigh)
    (haT.trans hTr.symm)
  refine ⟨hat, fun hprev hpend => ?_⟩
  have htprev : ((Q.trace.state p (kX + 1)).fg.σ T.root).previousHeightJustified := by
    obtain ⟨hpos, heq⟩ := hprev
    change 0 < ((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj at hpos
    change ((Q.trace.state p (kX + 1)).fg.σ Pr.root).hj + 1 =
      ((Q.trace.state p (kX + 1)).fg.σ Pr.root).h at heq
    exact ⟨hhj ▸ hpos, by rw [← hTh, hhj] at heq; exact heq⟩
  have htp := hpending _ hpend
  rw [hJ, hhj] at htp
  simpa only [← hJ, ← hhj] using haf htprev htp

set_option backward.isDefEq.respectTransparency false in
/-- The native reset signature supplies an actual earlier high origin; no
origin-existence premise is added to the seed floor. Snapshot and quarantine
remain the chronological preconditions of the shared reset extraction. -/
theorem final_reset_high_origin (Q : HealthyQueryAt S A V cfg M cap)
    {a hi : Time} {c : Nat}
    (hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst)
    (hzb : Healing.cutZ Q.params.toParams Q.gst ≤ hi)
    (hsnap : Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst))
    (reset : Healing.Growing.IsReset Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst a)
    (ha : a ≤ hi)
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a) :
    ∃ x r m O, Healing.Growing.HighOrigin Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst x r m O ∧
      Q.trace.time r ≤ a ∧ m ≤ Q.params.slot a := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  exact Generic.selected_reset_seed_of_geometry
    (heldStoreGeometry S policy Q.run.2 Q.hn hi Q.valid Q.noCollision)
    (Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn _ hi)
    (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
    hr.toLocalRun hac.localRun hac.vstart hz0 hzb hsnap reset ha hq

set_option backward.isDefEq.respectTransparency false in
/-- A writing cut after the warm vote deadline contains an honest committee
member's actual slot vote. This is the native batch producer, charged to the
writing cut's honest set, not a separate existence argument. -/
theorem final_warm_vote_exists (Q : HealthyQueryAt S A V cfg M cap)
    {u c : Nat} {hi : Time} (hdl : hi ≤ Q.deadline)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (huc : Q.params.ts u + Q.params.Δ ≤ Q.trace.time c)
    (hchi : Q.trace.time c ≤ hi) :
    ∃ w j e, Q.run.2.key w ∉ Q.run.2.faultyAt (Q.trace.time j) ∧
      AC.VoteAt Q.trace.projAC w j e ∧ e.msg.slot = u ∧
      Q.trace.time j ≤ Q.params.ts u + Q.params.Δ := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  obtain ⟨hb, hnet, hboot, hawake, hf, hcs, hnr, _⟩ := final_native_regime Q hdl
  have h0 := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid c
  have h := hcs _ h0 hchi u (by linarith [Q.params.toParams.hΔ])
    (by linarith [Q.params.toParams.hΔ])
  change 2 * ((voteK S policy Q.run.2).committee u ∩
    {x | Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time c)}ᶜ).ncard <
      Q.params.committeeSize at h
  have hK := voteK_ncard S policy Q.run.2 Q.hn Q.valid u
  change ((voteK S policy Q.run.2).committee u).ncard = Q.params.committeeSize at hK
  obtain ⟨w, hw, hwn⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := (voteK S policy Q.run.2).committee u ∩
      {x | Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time c)}ᶜ)
    (t := (voteK S policy Q.run.2).committee u) (by rw [hK]; omega)
  have honest : Q.run.2.key w ∉ Q.run.2.faultyAt (Q.trace.time c) :=
    fun hf => hwn ⟨hw, fun hn => hn hf⟩
  obtain ⟨j, e, hvote, hes, hjt⟩ := Simulation.projectedTrace_warm_vote_batch
    S policy Q.run.2 Q.hn Q.valid Q.noCollision hnet hb hboot hawake hf hcs hnr
    hm huc hchi w ⟨hw, honest⟩
  refine ⟨w, j, e, ?_, hvote, hes, hjt⟩
  exact fun hf => honest (Q.run.2.faultyAt_mono (hjt.trans huc) hf)

set_option backward.isDefEq.respectTransparency false in
/-- A native unanimous slot lifts an earlier high origin to the actual held
seed. Vote extension is derived from the query's bounded native regime, not
from a warm frame window or an assumed stock reset execution. -/
theorem final_seed_floor_of_unanimous (Q : HealthyQueryAt S A V cfg M cap)
    {hi t : Time} {c u r k i : Nat} {O B : Blk Q.params}
    {x y : Fin (Fintype.card V)}
    (hdl : hi ≤ Q.deadline)
    (hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst)
    (hzb : Healing.cutZ Q.params.toParams Q.gst ≤ hi)
    (hsnap : Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst))
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst hi)
    (horigin : Healing.Growing.HighOrigin Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst x r k O)
    (hru : Q.trace.time r < Q.params.ts u)
    (hub : Q.params.ts u + Q.params.Δ ≤ hi)
    (hun : ∀ z j e, Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC z j e → e.msg.slot = u →
      Q.trace.time j ≤ hi → e.msg.head = B.root)
    (hvote : ∃ z j e, Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time j) ∧
      Q.trace.time j ≤ hi ∧ AC.VoteAt Q.trace.projAC z j e ∧ e.msg.slot = u)
    (ht : 0 ≤ t) (htb : t ≤ hi) (hprefix : ∀ j < i, Q.trace.time j ≤ t)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    (hB : B ∈ (Q.trace.state y i).fg.tree) :
    Anc (Q.trace.HonestBlocksAt
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t})) O B ∧
      Healing.Growing.HZ Q.trace
        (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
          ((Q.trace.state y i).fg.σ B.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have h0 := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid
  have hΔ := Q.params.toParams.hΔ
  have hrb : Q.trace.time r ≤ hi := hru.le.trans (by linarith)
  apply native_seed_floor_of_unanimous_vote S policy Q.run.2 Q.hn Q.valid Q.noCollision
    Q.gst hi _ _ _ _ _ _ hr.toLocalRun x y r k i u t O B horigin hrb
    ⟨y, i, t, ht, hprefix, hy, hB⟩ ?_ hvote hru ?_ ht htb hprefix hy hB
  · intro z j e hz hv hs
    have hjrun := (hac.upTo (h0 j)).localRun
    have vote := AC.upTo_voteAt.mpr ⟨le_rfl, hv⟩
    have hjt := AC.vote_time_leU hjrun.toU hz vote
    have hslot := (AC.vote_signer_slot hjrun hz vote).2
    rw [← hslot, hs] at hjt
    exact hun z j e hz hv hs (hjt.trans hub)
  · intro j hjb z ell e hz hc hke
    exact final_high_origin_votes_before Q hdl hz0 hzb hsnap hq
      j hjb x r k O horigin hrb z ell e hz hc hke

set_option backward.isDefEq.respectTransparency false in
/-- The reset signature supplies the earlier origin needed by the native
unanimous-slot floor. No existential origin or vote-extension premise escapes
this composition, and no warm frame window is required. -/
theorem final_seed_floor_of_reset (Q : HealthyQueryAt S A V cfg M cap)
    {a hi t : Time} {c u i : Nat} {B : Blk Q.params}
    {y : Fin (Fintype.card V)}
    (hdl : hi ≤ Q.deadline)
    (hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst)
    (hzb : Healing.cutZ Q.params.toParams Q.gst ≤ hi)
    (hsnap : Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst))
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst hi)
    (reset : Healing.Growing.IsReset Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hau : a < Q.params.ts u) (hub : Q.params.ts u + Q.params.Δ ≤ hi)
    (hun : ∀ z j e, Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC z j e → e.msg.slot = u →
      Q.trace.time j ≤ hi → e.msg.head = B.root)
    (hvote : ∃ z j e, Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time j) ∧
      Q.trace.time j ≤ hi ∧ AC.VoteAt Q.trace.projAC z j e ∧ e.msg.slot = u)
    (ht : 0 ≤ t) (htb : t ≤ hi) (hprefix : ∀ j < i, Q.trace.time j ≤ t)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    (hB : B ∈ (Q.trace.state y i).fg.tree) :
    Healing.Growing.HZ Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y i).fg.σ B.root).h := by
  have hab : a ≤ hi := hau.le.trans (by linarith [Q.params.toParams.hΔ])
  obtain ⟨x, r, k, O, ho, hra, _⟩ := final_reset_high_origin Q hz0 hzb hsnap reset hab
    (fun D hD => hab.trans (hq D hD))
  exact (final_seed_floor_of_unanimous Q hdl hz0 hzb hsnap hq ho
    (hra.trans_lt hau) hub hun hvote ht htb hprefix hy hB).2

set_option backward.isDefEq.respectTransparency false in
/-- A higher warm report forces the actual later proposal parent above the
seed. Native report passage supplies ancestry; separately honest held readers
share the seed's replay state. The conclusion is the strict growth supplier
of the selected seed-height step, at the own acceptance pre-cut. -/
theorem final_seed_parent_above_report (Q : HealthyQueryAt S A V cfg M cap)
    {s₀ u N m x : Nat} {hi : Time} {top : Prop} {J B C X : Blk Q.params}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) (Q.params.ts s₀) hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u) (hN : Q.params.ts N + Q.params.Δ ≤ hi)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hrep : Generic.ReportAt Q.trace y i C) (hBs : B.slot = u)
    (hBC : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C)
    (hC : C ∈ (Q.trace.state y i).fg.tree)
    (hhigher : ((Q.trace.state y i).fg.σ B.root).h <
      ((Q.trace.state y i).fg.σ C.root).h)
    (hihi : Q.trace.time i ≤ hi) (ht : Q.trace.time i < Q.params.ts x) (hxN : x ≤ N)
    {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x) :
    ∀ pr, X.parent = some pr →
      ((Q.trace.state p (q + 1)).fg.σ B.root).h <
        ((Q.trace.state p (q + 1)).fg.σ pr).h := by
  intro pr hpr
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  have htime := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  have h0 := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid
  have hp : p ∈ H (Q.trace.time (q + 1)) := by
    rw [htq]
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  obtain ⟨Pr, hPr, hPrr, hCp, hCPr⟩ := final_report_parent_bridge Q hdl win hm hwarm hN
    hy hrep hBs hBC hihi ht hxN hpX ho htq pr hpr
  have hPr' : Pr ∈ (Q.trace.state p (q + 1)).fg.tree := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact hPr
  have hCp' : C ∈ (Q.trace.state p (q + 1)).fg.tree := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact hCp
  have hCPr' : (Q.trace.state p (q + 1)).fg.Anc C Pr := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact hCPr
  have hxb : Q.trace.time (q + 1) ≤ hi := by
    rw [htq]
    exact ((AC.ts_le_iff Q.params).mpr (by exact_mod_cast hxN)).trans
      ((le_add_of_nonneg_right Q.params.toParams.hΔ.le).trans hN)
  have G := heldStoreGeometry S policy Q.run.2 Q.hn hi Q.valid Q.noCollision
  have localB := G.lift_anc y i (Q.trace.time i) (h0 i) hihi
    (fun j hj => htime hj.le) hy B C hBC hC
  have hBy : B ∈ (Q.trace.state y i).fg.tree := by
    by_cases he : B = C
    · exact he ▸ hC
    · exact (localB.mem he).1
  have hBCp := G.lift_anc p (q + 1) (Q.trace.time (q + 1)) (h0 _) hxb
    (fun j hj => htime hj.le) hp B C hBC hCp'
  have hBp : B ∈ (Q.trace.state p (q + 1)).fg.tree := by
    by_cases he : B = C
    · exact he ▸ hCp'
    · exact (hBCp.mem he).1
  have shared (D) (hyD : D ∈ (Q.trace.state y i).fg.tree)
      (hpD : D ∈ (Q.trace.state p (q + 1)).fg.tree) :=
    G.shared_state y i (Q.trace.time i) p (q + 1) (Q.trace.time (q + 1))
      (h0 i) hihi (fun j hj => htime hj.le) hy (h0 _) hxb
      (fun j hj => htime hj.le) hp D hyD hpD
  rw [shared B hBy hBp, shared C hC hCp'] at hhigher
  have hheight := (G.height p (q + 1) (Q.trace.time (q + 1)) (h0 _) hxb
    (fun j hj => htime hj.le) hp C Pr hCPr').1
  rw [hPrr] at hheight
  exact hhigher.trans_le hheight

set_option backward.isDefEq.respectTransparency false in
/-- The actual native own step consumes the warm higher-report and maturity
suppliers. Report acquisition, the seed floor and equal-height placed rows
remain explicit; no held-child premise is imposed on the acceptance pre-cut. -/
theorem final_seed_height_of_reports (Q : HealthyQueryAt S A V cfg M cap)
    {s₀ u N m x h : Nat} {hi c d : Time} {top : Prop} {J B Pr X : Blk Q.params}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) (Q.params.ts s₀) hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u) (hN : Q.params.ts N + Q.params.Δ ≤ hi)
    (hc : c < Q.params.ts x) (hd : d ≤ Q.run.2.horizon) (hxN : x ≤ N)
    (hBs : B.slot = u) (hgap : u + S.δt ≤ x)
    {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x)
    (hpar : X.parent = some Pr.root)
    (hB : B ∈ (Q.trace.state p (q + 1)).fg.tree)
    (hBP : (Q.trace.state p (q + 1)).fg.Anc B Pr)
    (hhigh : h + 1 ≤ ((Q.trace.state p (q + 1)).fg.σ B.root).h)
    (hcover :
      (∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
        ∃ r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
          Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
          R ∈ (Q.trace.state z r).fg.tree ∧
          Anc (Q.trace.HonestBlocksAt
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B R) ∨
      ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
        Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
        R ∈ (Q.trace.state z r).fg.tree ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B R ∧
        ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h)
    (hrows : ∀ T ∈ (Q.trace.state p (q + 1)).fg.tree,
      T.root = ((Q.trace.state p (q + 1)).fg.σ B.root).Th →
      (Q.trace.state p (q + 1)).fg.Anc T B →
      ((Q.trace.state p (q + 1)).fg.σ T.root).h =
        ((Q.trace.state p (q + 1)).fg.σ B.root).h →
      ((Q.trace.state p (q + 1)).fg.σ T.root).Th = T.root →
      ((Q.trace.state p (q + 1)).fg.σ Pr.root).h =
        ((Q.trace.state p (q + 1)).fg.σ B.root).h →
      ∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d → ∀ r R,
        Generic.ReportAt Q.trace z r R → Q.trace.time r ≤ c →
        Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) →
        R ∈ (Q.trace.state z r).fg.tree →
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) T R →
        ((Q.trace.state z r).fg.σ R.root).h =
          ((Q.trace.state p (q + 1)).fg.σ T.root).h →
        z ∈ ((Q.trace.state p (q + 1)).fg.σ Pr.root).prog ∨
          ∃ a ∈ X.fgPayload, a.val = z ∧
            a.h = ((Q.trace.state p (q + 1)).fg.σ Pr.root).h ∧
            a.T = ((Q.trace.state p (q + 1)).fg.σ Pr.root).Th) :
    h + 2 ≤ ((Q.trace.state p (q + 1 + 1)).fg.σ X.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let st := ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p (q + 1)).fg
  let E := FGExecution.dynasty { Q.params.toParams.fg with
    registry := policyRegistry (policy _) }
  have htime := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  have h0 := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.params.ts x) := by
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  have hxb : Q.params.ts x ≤ hi :=
    ((AC.ts_le_iff Q.params).mpr (by exact_mod_cast hxN)).trans
      ((le_add_of_nonneg_right Q.params.toParams.hΔ.le).trans hN)
  obtain ⟨pr, t, hpr, _, hstep, _⟩ := own_proposal_complete S policy Q.run.2 Q.hn ho
  have he : pr = Pr.root := Option.some.inj (hpr.symm.trans hpar)
  subst pr
  have view : E.view (st.chainState Pr.root) =
      (Q.trace.state p (q + 1)).fg.σ Pr.root := by
    rw [projectedTrace_state, Simulation.project_eq]
    rfl
  have hbudget := final_step_live_budget Q ho (by simpa only [hpX.slot] using htq)
    (by simpa only [hpX.slot] using hp) hd Pr.root hpar
  have result := Generic.selected_seed_height_of_reports
    (heldStoreGeometry S policy Q.run.2 Q.hn hi Q.valid Q.noCollision)
    (selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget) E hstep (hc.le.trans hxb) hbudget
    (htq ▸ h0 _) hxb (fun j hj => (htime hj.le).trans_eq htq) hp hB hBP hhigh
    (congrArg FG.ChainState.h view) hcover h0 (fun _ _ hj => htime hj.le)
    (by
      intro z r R hr hrc hz hR hBR hh
      exact final_seed_parent_above_report Q hdl win hm hwarm hN hz hr hBs hBR hR hh
        (hrc.trans (hc.le.trans hxb)) (hrc.trans_lt hc) hxN hpX ho htq Pr.root hpar)
    (by
      intro T hT hTr hTB hTh hTe heq z hz r R hr hrc hzr hR hTR hRh
      change z ∈ (E.view (st.chainState Pr.root)).prog ∨
        ∃ a ∈ X.fgPayload, a.val = z ∧
          a.h = (E.view (st.chainState Pr.root)).h ∧
          a.T = (E.view (st.chainState Pr.root)).Th
      rw [view]
      exact hrows T hT hTr hTB hTh hTe heq z hz r R hr hrc hzr hR hTR hRh)
    (by
      intro heq
      rw [view]
      exact native_seed_parent_maturity S policy Q.run.2 Q.hn hB hBP hBs hpX.slot hgap heq)
  have post := own_proposal_post_view S policy Q.run.2 Q.hn ho hpar hstep
  exact post ▸ result

end FinalProgress
end Consensus.Goldilocks.Dynasty
end
