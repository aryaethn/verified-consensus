module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ResetPivot
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativePostDrain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativePivot
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SelectedEventLaws
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.LabelTime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProposalPasses
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProposalStart
import ConsensusLean.Lemmas.Problem.Valset.Basic
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native unanimity of a post-drain slot at the final query

Every honest vote of a drained slot `u` up to `b` heads the actual proposal of slot `u`: the
native reset pivot supplies the walk certificates, the native reset floors the voter's root bound
and viability, and the after-GST suffix, membership and old-child lemmas the deadline facts.
The passage of the reset old set below the proposal's duty head, the high-origin vote extension,
the proposal-start support, the older live locks, the pair budget and the cut-snapshot facts are
inputs here. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
open Compose.Growing
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- **Post-drain unanimity from its suppliers.** For the own proposal `B` of a drained slot `u`
by its designated proposer honest through `t_u + Δ`, with `t_u + Δ ≤ b ≤ deadline`, inside the
deep quarantine or under the high-source cover through the deadline, every honest slot-`u`
vote up to `b` heads `B`. -/
theorem final_post_drain_unanimous_of (Q : FinalQueryAt S A V cfg M) {a b : Time}
    (hreset : Healing.Growing.IsReset Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a Q.deadline)
    (hb : b ≤ Q.deadline) {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hub : Q.params.ts u + Q.params.Δ ≤ b)
    {B : AsChainShape.Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    -- the inputs supplied by the other native lanes
    (ahead : Time) (hahead : 0 ≤ ahead)
    (hbP : Valset.PairBudget _ (AsChainShape.interface S (cfg.policies M)) ahead Q.run)
    (hsnapQ : 0 < Q.params.committeeSize ∧ 0 ≤ Healing.cutZ Q.params.toParams Q.gst ∧
      Healing.cutZ Q.params.toParams Q.gst ≤ Q.deadline ∧
      ∃ c, Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst))
    (hpassHigh : ∀ {p i} {ellp : ACLabel (goldilocksNode Q.params)}
      {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
        (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)},
      Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i) → Q.trace.projAC.CallAt p i ellp →
      ellp.call = .proposal →
      (AC.acProposal Q.params (Q.trace.projAC.state p i) ellp.frame (Q.trace.time i)).2 = some
        (d, pay) →
      Q.trace.time i = Q.params.ts u → Q.trace.time i ≤ Q.deadline →
      ∀ O,
        (∃ x r l, Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x r l O ∧
        Q.trace.time r < Q.params.ts u) → Anc
            (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O d.head)
    (hpassHealed : ∀ {p i} {ellp : ACLabel (goldilocksNode Q.params)}
      {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
        (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)},
      Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i) → Q.trace.projAC.CallAt p i ellp →
      ellp.call = .proposal →
      (AC.acProposal Q.params (Q.trace.projAC.state p i) ellp.frame (Q.trace.time i)).2 = some
        (d, pay) →
      Q.trace.time i = Q.params.ts u → Q.trace.time i ≤ Q.deadline →
      Healing.Growing.HighSourceCover Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a Q.deadline → ∀ C s,
      Healing.Growing.HealedMemberBefore Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a Q.deadline C s i → s < u → Anc
        (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C d.head)
    (hvotesHigh : ∀ k, Q.trace.time k ≤ Q.deadline → ∀ x r l O,
      Healing.Growing.HighOrigin Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x
        r l O → Q.trace.time r ≤ Q.deadline →
      ∀ y ell e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time k) →
      AC.CastAt Q.trace.projAC y k ell e → l < e.msg.slot → AC.VoteExtends
        (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg O)
    (hstart : ∀ {p i} {ellp : ACLabel (goldilocksNode Q.params)}
      {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
        (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)},
      Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i) → Q.trace.projAC.CallAt p i ellp →
      ellp.call = .proposal →
      (AC.acProposal Q.params (Q.trace.projAC.state p i) ellp.frame (Q.trace.time i)).2 = some
        (d, pay) →
      Q.trace.time i = Q.params.ts u → Q.trace.time i ≤ Q.deadline →
      ∀ y j ell e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.CastAt Q.trace.projAC y j ell e → e.msg.slot = u → Q.trace.time j ≤ Q.deadline →
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) d.start
        (AC.getHead Q.params e.readPoint ell.frame (Q.trace.time j)
        (ell.frame.viableTree (AC.voteDomain Q.params e.readPoint ell.frame u))
        (AC.mergedVoteView Q.params e.readPoint ell.frame u) ((u : Int) - 1)))
    (hlocks : ∀ {p i} {ellp : ACLabel (goldilocksNode Q.params)}
      {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
        (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)},
      Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i) → Q.trace.projAC.CallAt p i ellp →
      ellp.call = .proposal →
      (AC.acProposal Q.params (Q.trace.projAC.state p i) ellp.frame (Q.trace.time i)).2 = some
        (d, pay) →
      Q.trace.time i = Q.params.ts u → Q.trace.time i ≤ Q.deadline →
      ∀ y j ell e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.CastAt Q.trace.projAC y j ell e → e.msg.slot = u → Q.trace.time j ≤ Q.deadline →
      ∀ l ∈ e.readPoint.locks, l.slot ≠ u → Q.params.slot (Q.trace.time j) ≤ l.slot + Q.params.k →
      ∀ L ∈ ell.frame.tree, L.root = l.block → Anc
        (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
        (ell.frame.viableAncestor L) d.head) :
    ∀ x j e, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC x j e → e.msg.slot = u → Q.trace.time j ≤ b →
      e.msg.head = B.root := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  obtain ⟨hpos, hz0, hzd, c, hsnap⟩ := hsnapQ
  obtain ⟨hbh, hnet, hboot, -, -, hfrac, -, -⟩ := final_native_regime Q le_rfl
  have hgr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have hrun := hgr.toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hK := native_committeeFacts S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have hU := hac.localRun.coherent
  have pairing := Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn Q.trace
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
  have events := Simulation.projectedTrace_selectedEventLaws S policy Q.run.2 Q.hn Q.valid
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
  have calendar := Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn Q.valid Q.trace
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
  have hzb : Healing.cutZ Q.params.toParams Q.gst ≤ Q.run.2.horizon := hzd.trans Q.deadline_bounded
  -- the actual proposal call
  obtain ⟨i, ellp, d, pay, hc, hcall, hd, hti, hPQ, -, hBp, hpay, -⟩ :=
    ownProposalAt_honestProposal S policy Q.run.2 Q.hn ho (by rw [hBs]; exact hta)
  rw [hBs] at hti
  have hib : Q.trace.time i ≤ b := by
    rw [show Q.trace.time i = Q.params.ts u from hti]; linarith
  have hzi : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time i) :=
    hac.localRun.antitone (by rw [show Q.trace.time i = Q.params.ts u from hti]; linarith) hz
  -- timing: the drained slot is positive and after GST
  have hu0 : (S.params (Model.pubOf Q.run.1) Q.hn).slot a + 2 * Q.params.k + 5 ≤ u := by
    rw [Healing.drainTime_eq] at hR
    exact_mod_cast (AC.ts_le_iff Q.params).1 hR
  have hu : 0 < u := by omega
  have hai : a < Q.params.ts u := by
    by_cases ha0 : 0 ≤ a
    · exact (Healing.lt_drainTime (sp := Q.params) ha0).trans_le hR
    · have : (0 : Time) ≤ Q.params.ts u := by
        simp only [AC.ACParams.ts]; positivity
      linarith
  have hab : a ≤ Q.run.2.horizon := by linarith [Q.deadline_bounded]
  have hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a :=
    fun D hD => by
      rcases hcover with hq | hc
      · linarith [hq D hD]
      · have hdr := hc.drain_le D hD
        have hD0 : (0 : Time) ≤ 4 * D * Q.params.Δ := by positivity
        by_cases ha0 : 0 ≤ a
        · linarith [Healing.lt_drainTime (sp := Q.params) ha0]
        · linarith
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  obtain ⟨x₀, r₀, m₀, O₀, ho₀, hr₀, hm₀⟩ := Generic.selected_reset_seed_of_geometry G src
    pairing hrun hac.localRun hac.vstart hz0 hzb hsnap hreset hab hqa
  have hcz := Generic.selected_origin_cutZ_le_label_geometry G src hrun hac hpos ho₀
    (hr₀.trans hab) hz0 hzb hsnap
  -- GST is before the drained slot
  have hgu : AC.gbar Q.gst ≤ Q.params.ts u := by
    have h1 := Healing.lt_cutZ Q.params Q.gst
    have h2 : Q.params.ts m₀ ≤ Q.params.ts u := (AC.ts_le_iff Q.params).2 (by
      have := hm₀; omega)
    linarith
  have hstartW : AC.gbar Q.gst + 2 * Q.params.Δ ≤ Q.params.ts ((u : Int) - 1) := by
    have h1 := Healing.lt_cutZ Q.params Q.gst
    have h2 : Q.params.ts m₀ + 4 * Q.params.Δ ≤ Q.params.ts ((u : Int) - 1) := by
      have h3 : Q.params.ts ((m₀ + 1 : Nat) : Int) ≤ Q.params.ts ((u : Int) - 1) :=
        (AC.ts_le_iff Q.params).2 (by have := hm₀; push_cast; omega)
      have h4 : Q.params.ts ((m₀ + 1 : Nat) : Int) = Q.params.ts m₀ + 4 * Q.params.Δ := by
        simp only [AC.ACParams.ts]; push_cast; ring
      linarith
    linarith
  have hhor : Q.params.ts u + Q.params.Δ ≤ Q.run.2.horizon := by linarith
  -- the proposal, its duty head and their honest membership
  have hBU := projectedTrace_ownProposal_mem S policy Q.run.2 Q.hn Q.valid Q.noCollision ho
    (by rw [hBs]; exact hta) (by
      rw [hBs]; exact hac.localRun.antitone (by linarith) hz)
  have hΦp := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg i)).localRun hzi
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩)
  have hQt := Goldilocks.AC.acProposal_head_mem hΦp.1 hd
  have hQU : d.head ∈
      (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) := by
    obtain ⟨-, hsub⟩ := SleepyKernel.frameIn_at hgr hac hzi hc
    exact hsub hQt
  have edge : Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
      d.head B := .single ⟨hQU, hBU, hPQ⟩
  have passHigh := hpassHigh hzi hc hcall hd hti (hib.trans hb)
  have passHealed := hpassHealed hzi hc hcall hd hti (hib.trans hb)
  -- the reset voter floor at any block above the duty head
  have floorAt : ∀ W, Anc
      (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) d.head W → ∀ y j
      ell e,
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) → AC.CastAt Q.trace.projAC y j ell e →
      e.msg.slot = u → Q.trace.time j ≤ b →
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
        (Q.trace.state y j).fg.F W ∧
        (W ∈ (Q.trace.state y j).fg.tree → (Q.trace.state y j).fg.IsViable W) := by
    intro W hdW y j ell e hy hcy hes hjb
    have hj0 := hac.localRun.time_nonneg j
    have hr' := (hac.upTo hj0).localRun
    have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hcy)
    have hsk : e.msg.slot = Q.params.slot (Q.trace.time j) := (AC.castAt_specU hr'.toU hy hc').2.1
    have hkd : Q.trace.time j ≤ Q.params.ts e.msg.slot + Q.params.Δ :=
      (Compose.cast_head_fcRoot hr' hac.vstart hy hc').2
    rw [hes] at hsk hkd
    have htk : Q.params.ts u ≤ Q.trace.time j := (AC.ts_le_iff_le_slot Q.params hj0 _).2
        (by rw [hsk]; rfl)
    refine native_reset_voter_floor S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
      Q.observationBudget.1 Q.observationBudget ahead hahead hbP Q.gst a Q.deadline hz0 hzb _ _ _ _
          _ _
      hrun pairing events calendar _ _ hac hK (fun t ht htb r h1 h2 => hfrac t ht htb r h1 h2)
      c hsnap hreset y j hy ((hjb.trans hb).trans hbh) (hjb.trans hb) hcover hcy
          (by rw [hes]; exact hgu)
      (by linarith) (by omega) ?_ ?_
    · intro v r l O ho' hrk hl
      refine (passHigh O ⟨v, r, l, ho', ?_⟩).trans hdW
      obtain ⟨_, _, ⟨CV, ell', D', _, hfl, _⟩, _⟩ := id ho'
      have hw : Q.trace.time r = Q.params.ts l + 6 * Q.params.Δ ∨ Q.params.slot (Q.trace.time r) =
          l := by
        rcases hfl with ⟨ell'', C', hu', -⟩ | ⟨_, _, _, hsl, _⟩
        · exact Or.inl hu'.2.2.1
        · exact Or.inr hsl
      exact Healing.Growing.Outcome.time_lt_ts_of_label (hac.localRun.time_nonneg r) hw
        (hes ▸ hl) ((hac.localRun.time_mono hrk.le).trans hkd)
    · intro hcv C s hm hs
      exact (passHealed hcv C s (native_healed_member_before_proposal S (cfg.policies M) Q.run
        Q.hn _ _ hac hti hkd (hes ▸ hs) hm) (hes ▸ hs)).trans hdW
  -- the native reset pivot
  obtain ⟨D, hsD, hDQ, hviab, hcast⟩ := native_reset_pivot S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget.1 Q.observationBudget ahead hahead hbP Q.gst a Q.deadline hz0
        hzb
    _ _ _ _ _ _ hrun pairing events calendar _ _ hac hK
    (fun t ht htb r h1 h2 => hfrac t ht htb r h1 h2) hpos c hsnap hreset hcover hbh hzi
    hc hcall hd hti (hib.trans hb) hgu hR hBU hPQ passHigh passHealed hvotesHigh
    (hstart hzi hc hcall hd hti (hib.trans hb))
    (hlocks hzi hc hcall hd hti (hib.trans hb))
  -- the proposal at the deadline voter
  have hvt : ∀ y j ell e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.CastAt Q.trace.projAC y j ell e → e.msg.slot = u → Q.trace.time j ≤ b →
      Q.trace.time j = Q.params.ts u + Q.params.Δ →
      B ∈ ell.frame.viableTree (AC.voterBlockTree Q.params e.readPoint ell.frame u) := by
    intro y j ell e hy hcy hes hjb hjd
    obtain ⟨hfB, hvB⟩ := floorAt B edge y j ell e hy hcy hes hjb
    exact Simulation.projectedTrace_proposal_at_voter_after_gst S policy Q.run.2 Q.hn Q.valid
      Q.noCollision hnet hboot hu hstartW hhor hBs ho hta hz hy hcy hes hjd
      (by rw [SleepyKernel.frame_of_projAC_at hgr hy hcy.1]; exact hfB) hvB
  -- the proposal is a held viable head of the deadline voter
  have heldB : ∀ y j ell e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.CastAt Q.trace.projAC y j ell e → e.msg.slot = u → Q.trace.time j ≤ b →
      Q.trace.time j = Q.params.ts u + Q.params.Δ → B ∈ ell.frame.tree ∧ B ∈
          ell.frame.viableHeads := by
    intro y j ell e hy hcy hes hjb hjd
    have hBt : B ∈ ell.frame.tree := (hvt y j ell e hy hcy hes hjb hjd).1.1
    refine ⟨hBt, ?_⟩
    rw [SleepyKernel.frame_of_projAC_at hgr hy hcy.1] at hBt ⊢
    exact ⟨hBt.1, hBt.2, (floorAt B edge y j ell e hy hcy hes hjb).2 hBt.1⟩
  -- the duty head is viable at the proposer and at the deadline voter
  have hQp : d.head ∈ ellp.frame.viableHeads := by
    have hfl := native_reset_proposal_floor S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
      Q.observationBudget.1 Q.observationBudget Q.gst a Q.deadline hz0 hzb _ _ _ _ _ _ hrun pairing
          _ _ hac
      hK (fun t ht htb r h1 h2 => hfrac t ht htb r h1 h2) c hsnap hreset hcover hbh hzi
      hc hcall hti (hib.trans hb) hgu hR (W := d.head)
          (fun x r l O ho' hrt => passHigh O ⟨x, r, l, ho', hrt⟩)
      passHealed
    have hQt' := hQt
    rw [SleepyKernel.frame_of_projAC_at hgr hzi hc] at hQt' ⊢
    exact ⟨hQt'.1, hQt'.2, hfl.2 hQt'.1⟩
  have hQy : ∀ y j ell e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.CastAt Q.trace.projAC y j ell e → e.msg.slot = u → Q.trace.time j ≤ b →
      Q.trace.time j = Q.params.ts u + Q.params.Δ → d.head ∈ ell.frame.viableHeads := by
    intro y j ell e hy hcy hes hjb hjd
    obtain ⟨hPhi, hPhiU⟩ := SleepyKernel.frameIn_at hgr hac hy hcy.1
    have hfl := floorAt d.head .refl y j ell e hy hcy hes hjb
    have hFQ : Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
        ell.frame.F d.head := by
      rw [SleepyKernel.frame_of_projAC_at hgr hy hcy.1]; exact hfl.1
    have hQt' := AC.frame_mem_of_between Q.params hU hPhi hPhiU
        (heldB y j ell e hy hcy hes hjb hjd).1
      edge hFQ
    rw [SleepyKernel.frame_of_projAC_at hgr hy hcy.1] at hQt' ⊢
    exact ⟨hQt'.1, hQt'.2, hfl.2 hQt'.1⟩
  intro x j e hx hvote hes hjb
  refine Simulation.projectedTrace_votes_eq_proposal_of S policy Q.run.2 Q.hn Q.valid Q.noCollision
    hu hBs ho hta hdes hz (by linarith) hc hd hti hPQ hsD hDQ ?_ ?_ hvt ?_ x j e hx hvote hes hjb
  · intro y j ell e hy hcy hjb hes hjd hearly
    exact hcast y j ell e hy hcy hes (hjb.trans hb) fun x j' e' hx' hj' hv' hes' => by
      obtain ⟨ell', hc'⟩ := hv'
      exact hearly x j' e' hj' (hVoteAt_iff.2 ⟨hx', ell', hc'⟩) hes'
  · intro y j ell e hy hcy hes hjb hjd
    obtain ⟨hBt, hBv⟩ := heldB y j ell e hy hcy hes hjb hjd
    exact Simulation.projectedTrace_suffix_agree_after_gst S policy Q.run.2 Q.hn Q.valid
      Q.noCollision hnet hboot hu hstartW hhor hBs hBp hdes hz hc hcall hd hti hpay hPQ hsD hviab
      hy hcy hes hjd hBt hBv
  · intro y j ell e hy hcy hes hjb hjd
    exact Simulation.projectedTrace_old_child_ineligible_after_gst S policy Q.run.2 Q.hn Q.valid
      Q.noCollision hnet hboot hu hstartW hhor hBs hBp hdes hz hc hcall hd hti hpay hPQ hQp hy
      hcy hes hjd (heldB y j ell e hy hcy hes hjb hjd).1 (hQy y j ell e hy hcy hes hjb hjd)

set_option backward.isDefEq.respectTransparency false in
/-- **Native post-drain unanimity at the final query.** For the own proposal `B` of a drained slot
`u` (after the drain of the reset time `a`) by its designated proposer honest through `t_u + Δ`,
with `t_u + Δ ≤ b ≤ deadline`, inside the deep quarantine or under the high-source cover through
the deadline, every honest slot-`u` vote up to `b` heads `B`. The older live locks below the
proposal's duty head (`hlocks`) stay an input. -/
theorem final_post_drain_unanimous (Q : FinalQueryAt S A V cfg M) {a b : Time}
    (hreset : Healing.Growing.IsReset Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a Q.deadline)
    (hb : b ≤ Q.deadline) {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hub : Q.params.ts u + Q.params.Δ ≤ b)
    {B : AsChainShape.Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    (hlocks : ∀ {p i} {ellp : ACLabel (goldilocksNode Q.params)}
      {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
        (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)},
      Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i) → Q.trace.projAC.CallAt p i ellp →
      ellp.call = .proposal →
      (AC.acProposal Q.params (Q.trace.projAC.state p i) ellp.frame (Q.trace.time i)).2 =
        some (d, pay) →
      Q.trace.time i = Q.params.ts u → Q.trace.time i ≤ Q.deadline →
      ∀ y j ell e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.CastAt Q.trace.projAC y j ell e → e.msg.slot = u → Q.trace.time j ≤ Q.deadline →
      ∀ l ∈ e.readPoint.locks, l.slot ≠ u → Q.params.slot (Q.trace.time j) ≤ l.slot + Q.params.k →
      ∀ L ∈ ell.frame.tree, L.root = l.block → Anc
        (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
        (ell.frame.viableAncestor L) d.head) :
    ∀ x j e, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC x j e → e.msg.slot = u → Q.trace.time j ≤ b →
      e.msg.head = B.root := by
  have hΔ := Q.params.toParams.hΔ
  have hai : a < Q.params.ts u := by
    by_cases ha0 : 0 ≤ a
    · exact (Healing.lt_drainTime (sp := Q.params) ha0).trans_le hR
    · have : (0 : Time) ≤ Q.params.ts u := by
        simp only [AC.ACParams.ts]; positivity
      linarith
  have hab : a ≤ Q.deadline := by linarith
  have hz0 := (final_cutZ_snapshot Q).2.1
  have hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a := fun D hD => by
    rcases hcover with hq | hc
    · linarith [hq D hD]
    · have hdr := hc.drain_le D hD
      have hD0 : (0 : Time) ≤ 4 * D * Q.params.Δ := by positivity
      by_cases ha0 : 0 ≤ a
      · linarith [Healing.lt_drainTime (sp := Q.params) ha0]
      · linarith
  refine final_post_drain_unanimous_of Q hreset hcover hb hR hub hBs ho hta hdes hz 0 le_rfl
    (Valset.pairBudget_of_horizonBudget Q.observationBudget.1 0) (final_cutZ_snapshot Q)
    (fun hp hci hcall hd hti hib => final_high_origin_below_proposal_head_of_cover Q hcover hp hci
      hcall hd hti hib)
    (fun hp hci hcall hd hti hib hcv C s hm hs => final_healed_member_below_proposal_head Q hcv
      hreset hqa hp hR hci hcall hd hti hib hm hs)
    (final_high_origin_votes_of_cover Q hcover).1
    (fun hp hci hcall hd hti hib y j ell e hy hcy hes hjb => final_proposal_start_supported Q
      hreset hab hqa hcover hp hR hci hcall hd hti hib hy hcy hes hjb)
    hlocks

end Consensus.Goldilocks.Dynasty.FinalProgress

end
