module
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SeedCall
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SourceOrigin
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.OptimisticResult
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.RepairDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetSource
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.PSync
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionProof
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalPasses
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationInitialize
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Restart
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SlowVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.FastVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Timing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.LeftEntry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.LowFinalized
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HeldRoots
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.ViableSource
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.FinalizedSource
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Sources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SignedToFG
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.UpdateCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyRecordWriters
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.OperationalReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LockKeepGlobal
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LockKeepInterval
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Prot
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.SeedCandidate
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee

public section

/-! # Actual local writers and their retained optimistic locks, under growing faults

The growing forms of `Lemmas/Obligations/HealthyRecordWriters`: a writer is honest at its own cut,
a reader honest at a read time `t` with every earlier cut at a time `≤ t`; ancestry is in the
blocks held while honest. The node-local writer facts are the static ones on the prefix through
the cut or read time, where the node is honest throughout. -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation
open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
variable {hold : Time}

/-- The writer shape of a cut of the prefix through `d`, read back on the run. -/
private theorem writer_shape_of_upTo
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini) {d : Time}
    {y : Fin sp.n} {q : Nat} {ell : ACLabel (goldilocksNode sp)}
    {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hle : ∀ k < q + 1, tr.time k ≤ d)
    (h : (∃ s CV, AC.ResultAt (tr.upTo d).projAC y q s R CV) ∨
      ((∃ CV, AC.OptimisticLockAt (tr.upTo d).projAC y q (sp.slot ((tr.upTo d).time q)) R CV) ∧
        ∃ e, (⟨(ell.frame.viableAncestor R).root, sp.slot ((tr.upTo d).time q), true, e⟩ :
          AC.Lock) ∈ ((tr.upTo d).state y (q + 1)).ac.locks)) :
    (∃ s CV, AC.ResultAt tr.projAC y q s R CV) ∨
      ((∃ CV, AC.OptimisticLockAt tr.projAC y q (sp.slot (tr.time q)) R CV) ∧
        ∃ e, (⟨(ell.frame.viableAncestor R).root, sp.slot (tr.time q), true, e⟩ : AC.Lock) ∈
          (tr.state y (q + 1)).ac.locks) := by
  have hm := hrun.time_mono
  rw [RunTrace.upTo_projAC, Trace.upTo_state tr y hle] at h
  rcases h with ⟨s, CV, hR⟩ | ⟨⟨CV, hO⟩, e, hl⟩
  · exact Or.inl ⟨s, CV, ((AC.upTo_resultAt hm).mp hR).2⟩
  · exact Or.inr ⟨⟨CV, ((AC.upTo_optimisticLockAt hm).mp hO).2⟩, e, hl⟩

/-- A non-genesis current record of a reader honest at `t` has a last own writer, with unchanged
record roots thereafter and the actual creation lock in the optimistic case. -/
theorem last_record_writer_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {n : Nat} {t : Time} (ht0 : 0 ≤ t)
    (hnt : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t)
    {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : AC.lookup (Node.frame (tr.state y n)) (tr.state y n).ac.latestConfirmed = some R)
    (hgen : R.root ≠ sp.genesisRoot) :
    ∃ q < n, ∃ ell, tr.projAC.CallAt y q ell ∧ R ∈ ell.frame.tree ∧
      (∀ m, q < m → m ≤ n → (tr.state y m).ac.latestConfirmed = R.root) ∧
      ((∃ s CV, AC.ResultAt tr.projAC y q s R CV) ∨
        ((∃ CV, AC.OptimisticLockAt tr.projAC y q (sp.slot (tr.time q)) R CV) ∧
          ∃ e, (⟨(ell.frame.viableAncestor R).root, sp.slot (tr.time q), true, e⟩ : AC.Lock) ∈
            (tr.state y (q + 1)).ac.locks)) := by
  have hst : ∀ m ≤ n, (tr.upTo t).state y m = tr.state y m :=
    fun m hm => Trace.upTo_state tr y fun k hk => hnt k (by omega)
  obtain ⟨q, hqn, ell, hcall, hRq, hrest, hshape⟩ := Obligations.last_record_writer
    (hrun.upTo ht0) (hnc.upTo _) hy (n := n) (R := R) (by rw [hst n le_rfl]; exact hR) hgen
  have hcall' : tr.projAC.CallAt y q ell := by
    rw [RunTrace.upTo_projAC] at hcall
    exact ((Trace.upTo_callAt _).mp hcall).2
  refine ⟨q, hqn, ell, hcall', hRq, fun m hqm hmn => ?_,
    writer_shape_of_upTo hrun (fun k hk => hnt k (by omega)) hshape⟩
  rw [← hst m hmn]
  exact hrest m hqm hmn

/-- Creation-time holding plus a later finalized-floor guard keeps the writer's block in every
intervening filtered frame of a reader honest at `t`. -/
theorem writer_mem_frame_between_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {q e n : Nat} {t : Time} (ht0 : 0 ≤ t)
    (hnt : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t) (hqe : q ≤ e) (hen : e ≤ n)
    {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hRq : R ∈ (tr.state y q).fg.tree) (hRn : R ∈ (Node.frame (tr.state y n)).tree) :
    R ∈ (Node.frame (tr.state y e)).tree := by
  have hst : ∀ m ≤ n, (tr.upTo t).state y m = tr.state y m :=
    fun m hm => Trace.upTo_state tr y fun k hk => hnt k (by omega)
  have h := Obligations.writer_mem_frame_between (hrun.upTo ht0) (hnc.upTo _) hy hqe hen
    (by rw [hst q (by omega)]; exact hRq) (by rw [hst n le_rfl]; exact hRn)
  rwa [hst e hen] at h

section Reset

variable {g ΔF a b : Time}

open Healing.Growing in
/-- A clean optimistic writer, honest at its write, that remains in the final frame of a reader
honest at `t ≤ b` is an ancestor candidate at creation and every intervening cut, including the
terminal cut. -/
theorem clean_optimistic_writer_candidate_interval_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {q s n : Nat} {t : Time} {R : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (AC.Vote sp.n)} (ht0 : 0 ≤ t) (hnt : ∀ j < n, tr.time j ≤ t) (htb : t ≤ b)
    (hy : y ∈ H t) (hop : AC.OptimisticLockAt tr.projAC y q s R CV)
    (hs : Healing.cleanLabel sp a + 2 * sp.k + 1 ≤ s) (hqn : q < n)
    (hRn : R ∈ (Node.frame (tr.state y n)).tree) :
    ∀ e, q ≤ e → e ≤ n → (Node.frame (tr.state y e)).AncestorCandidate R := by
  have hrun := hp.run
  have hnc := hp.noColl
  have hm := hrun.time_mono
  have hqt := hnt q hqn
  have hqb := hqt.trans htb
  have hyq : y ∈ H (tr.time q) := hrun.antitone hqt hy
  have hst : ∀ m ≤ n, (tr.upTo t).state y m = tr.state y m :=
    fun m hm' => Trace.upTo_state tr y fun k hk => hnt k (by omega)
  have hr := Compose.Growing.acRun_upTo hrun hnc ht0
  obtain ⟨_, _, ell, _, hpoint, hRq, _, _⟩ := AC.optimisticLockAt_spec hr hy
    ((AC.upTo_optimisticLockAt hm).mpr ⟨hqt, hop⟩) (AC.CommitteeDict.full sp.n)
    (fun _ _ _ => AC.mem_full _ _)
  have hcallq : tr.projAC.CallAt y q ell := ((Trace.upTo_callAt _).mp hpoint.1).2
  have hframe := Compose.Growing.frame_of_projAC_at hrun hyq hcallq
  have hRq' : R ∈ (tr.state y q).fg.tree := (hframe ▸ hRq).1
  obtain ⟨v, r, l, S, hseed, hra, hrb, hdeliver⟩ := hp.reset_seed_held_at_call_at
  have haq : a + sp.Δ ≤ tr.time q := by
    have ha0 := (hrun.time_nonneg r).trans hra
    have hnext : a < sp.ts (sp.slot a + 1 : Nat) :=
      not_le.mp ((AC.ts_le_iff_le_slot sp ha0 ((sp.slot a + 1 : Nat) : Int)).not.mpr
        (by push_cast; omega))
    have hclean : sp.ts (sp.slot a + 2 : Nat) ≤ sp.ts s := by
      apply (AC.ts_le_iff sp).mpr
      rw [Healing.cleanLabel_eq] at hs
      exact_mod_cast (show sp.slot a + 2 ≤ s by omega)
    have htime : sp.ts s ≤ tr.time q := by
      obtain ⟨_, _, _, hslot, _⟩ := hop
      exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg q) s).mpr (by
        change sp.slot (tr.time q) = s at hslot
        omega)
    have hΔ := sp.toParams.hΔ
    simp only [AC.ACParams.ts] at hnext hclean htime
    push_cast at hnext hclean htime
    linarith
  intro e hqe hen
  have hRe := writer_mem_frame_between_at hrun hnc ht0 hnt hy hqe hen hRq' hRn
  apply hp.guarded_seed_ancestor_candidate_at_state_covered_at ht0
    (fun j hj => hnt j (lt_of_lt_of_le hj hen)) hy htb hRe hseed hrb
  · intro hFS
    have hFq : Anc (tr.HonestBlocksAt H) ell.frame.F S := by
      rw [hframe]
      exact (Consensus.Goldilocks.Growing.LocalRun.finalized_mono_on_prefix
        hrun.toLocalRun ht0 hy hqe (fun k hk => hnt k (hk.trans_le hen))).trans hFS
    have hSq := hdeliver y q ell hyq hcallq haq hqb hFq
    have h := Compose.tree_mono (hrun.upTo ht0).toLocalRun hy hqe
    rw [hst q (by omega), hst e hen] at h
    exact h (hframe ▸ hSq).1
  · exact hp.clean_source_compatible_high_origin_at hyq (Or.inr hop) hs hqb hseed hrb
  · refine Healing.Growing.ResetPremisesUpTo.compatibleWithOrigins_iff.2 ⟨?_, ?_⟩
    · intro x j u B hje ho
      exact hp.clean_source_compatible_high_origin_at hyq (Or.inr hop) hs hqb ho
        ((hnt j (lt_of_lt_of_le hje hen)).trans htb)
    · exact fun hc _ _ hD _ =>
        hp.clean_source_compatible_healed_at hyq (Or.inr hop) hs hqb .refl hc hD.healedOrigin

open Healing.Growing in
/-- Even a retained writer before the repair update was created no earlier than the opening slot:
its held block extends the operational proposal. A writer after the update satisfies the same
bound directly by time monotonicity. -/
theorem retained_writer_slot_after_update_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {p : Fin sp.n} {k u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hhold : p ∈ H (sp.ts u + sp.Δ)) (hdesignated : p = proposer u)
    (hactual : tr.ProposesAt p k P) (hPs : P.slot = u) (hR : Healing.drainTime sp a ≤ sp.ts u)
    (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u) (hTb : sp.ts u + 6 * sp.Δ ≤ b)
    {y : Fin sp.n} {j n q : Nat} {t : Time}
    {ell ellq : ACLabel (goldilocksNode sp)} (ht0 : 0 ≤ t) (hnt : ∀ k < n, tr.time k ≤ t)
    (hy : y ∈ H t) (hup : AC.UpdateAt tr.projAC y j u ell) (hjn : j < n)
    {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hlookup : AC.lookup (Node.frame (tr.state y n)) (tr.state y n).ac.latestConfirmed = some R)
    (hcall : tr.projAC.CallAt y q ellq) (hRq : R ∈ ellq.frame.tree)
    (hrest : ∀ m, q < m → m ≤ n → (tr.state y m).ac.latestConfirmed = R.root) :
    u ≤ sp.slot (tr.time q) := by
  have hrun := hp.run
  have hnc := hp.noColl
  have hm := hrun.time_mono
  have hU := Compose.Growing.honest_blocks_coherent hrun hnc
  by_cases hqj : q < j
  · have hyj : y ∈ H (tr.time j) := hrun.antitone (hnt j hjn) hy
    have hyq : y ∈ H (tr.time q) := hrun.antitone (hnt q (by omega)) hy
    have hcallj := Compose.projAC_callAt.mp hup.1
    have hframe : Node.frame (tr.state y (j + 1)) = ell.frame := by
      obtain ⟨hfr, _, hfg, _⟩ := hrun.cutLaw y j _ hcallj hyj
      rw [tr.state_succ_of_call hcallj, hfr]
      exact congrArg Store.toFrame hfg
    have hpost : tr.projAC.post j = (tr.state y (j + 1)).ac := by
      have h := Compose.projAC_state (hrun.upTo ht0).toLocalRun hy (j + 1)
      rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC y (fun k hk => hnt k (by omega)),
        Trace.upTo_state tr y (fun k hk => hnt k (by omega)),
        tr.projAC.state_succ_of_call hup.1] at h
      exact h
    have hRj := writer_mem_frame_between_at hrun hnc ht0 hnt hy (by omega : q ≤ j + 1)
      (by omega : j + 1 ≤ n)
      ((Compose.Growing.frame_of_projAC_at hrun hyq hcall ▸ hRq).1)
      (AC.lookup_eq_some hlookup).1
    obtain ⟨hΦj, hΦjU⟩ := Compose.Growing.frameIn_at hrun hnc hyj hup.1
    have hlook : AC.lookup ell.frame (tr.projAC.post j).latestConfirmed = some R := by
      rw [hpost, hrest (j + 1) (by omega) (by omega)]
      rw [hframe] at hRj
      exact AC.lookup_of_mem hΦj hRj
    obtain ⟨hPt, -, -, -, -, hrecord⟩ :=
      operational_update_selection_proof_at hp hhold hdesignated hactual hPs hR hgu hTb hyj hup
    have hPR : Anc (tr.HonestBlocksAt H) P
        ((AC.lookup ell.frame (tr.projAC.post j).latestConfirmed).getD ell.frame.F) := by
      rw [hrecord]
      exact (Obligations.effective_record_update_slot_growth (sp := sp) hΦj hPt).1.mono hΦjU
    rw [hlook] at hPR
    simp only [Option.getD_some] at hPR
    have hslots := Anc.slot_le hU hPR
    rw [hPs] at hslots
    exact hslots.1.trans (Compose.Growing.frame_slot_le_at hrun hnc hyq hcall R hRq)
  · have htime : sp.ts u ≤ tr.time q := by
      have ht : tr.time j = sp.ts u + 6 * sp.Δ := hup.2.2.1
      have hmono := hm (show j ≤ q by omega)
      linarith [sp.toParams.hΔ]
    exact_mod_cast (AC.ts_le_iff_le_slot sp (hrun.time_nonneg q) u).1 htime

open Healing.Growing in
/-- At slot `s + 2`, on the prefix through a read time `t ≤ b` of a reader honest at `t`, the votes
of the actual unlock view held from validators honest at `t` extend a clean optimistic source of
slot `s` by a writer honest at its write; only validators faulty at `t` can oppose it. -/
private theorem optimistic_unlock_keeps_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {q s j : Nat} {t : Time} {R : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} (hx : x ∈ H (tr.time q))
    (hop : AC.OptimisticLockAt tr.projAC x q s R CV)
    (hs : Healing.cleanLabel sp a + 2 * sp.k + 1 ≤ s) (hqb : tr.time q ≤ b)
    (ht0 : 0 ≤ t) (htb : t ≤ b) (hy : y ∈ H t) (hjt : tr.time j ≤ t)
    (hslot : sp.slot (tr.time j) = s + 2)
    (hR : R ∈ (Node.frame ((tr.upTo t).state y j)).tree) :
    Compose.UnlockKeeps (tr.upTo t) y j R := by
  have hrun := hp.run
  have hnc := hp.noColl
  have hm := hrun.time_mono
  have hrT := hrun.upTo ht0
  have hncT := hnc.upTo t
  have hP : AC.CommitteeP (Generic.dictOfTime sp cm) (tr.upTo t).projAC (H t) := by
    rw [RunTrace.upTo_projAC]
    exact AC.CommitteePAt.upTo hm hrun.antitone hp.committeeFacts.hP t
  have hprev : sp.slot (tr.time j) - 1 = s + 1 := by omega
  have hts : sp.ts (s + 1) ≤ tr.time j :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg j) (s + 1)).2 (by omega)
  refine Compose.unlockKeeps_of_voteCompat hrT hncT hP (W := ∅) hy ?_ hR ?_
  · change 2 * ((Generic.dictOfTime sp cm).committee (sp.slot (tr.time j) - 1) ∩
      ((H t)ᶜ ∪ ∅)).ncard < sp.committeeSize
    simpa only [hprev, Set.union_empty, Set.inter_comm] using
      hp.committee_cs2_at (hp.gbar_le_ts_of_clean_at (by omega :
        Healing.cleanLabel sp a ≤ s + 1)) (hts.trans (hjt.trans htb)) ht0 htb
  · intro v hv _ k hkj e hcast hvs
    obtain ⟨Hd, hHd, hHdr, -⟩ := AC.honest_headU
      (Compose.goldilocks_ac_projection_from hrT hncT).toU hv hcast
    obtain ⟨ell, hc⟩ := hcast
    rw [RunTrace.upTo_projAC] at hc
    have hkt := (hm hkj.le).trans hjt
    obtain ⟨Hd', hHd', hHd'r, hRHd⟩ := hp.fast_source_votes_before_at hx (Or.inr hop)
      (by have := sp.two_le_k; omega) hqb k (hkt.trans htb) v (hrun.antitone hkt hv) ell e
      (AC.upTo_castAt.mp hc).2 (by
        change (e.msg.slot : Int) = (sp.slot (tr.time j) : Int) - 1 at hvs
        omega)
    have heq : Hd' = Hd := (Compose.Growing.honest_blocks_coherent hrun hnc).1 hHd'
      (RunTrace.honestBlocks_upTo_subset hm ht0 hHd) (hHd'r.trans hHdr.symm)
    rw [heq] at hRHd
    exact Compose.voteCompat_iff.2 ⟨Hd, hHd, hHdr, Or.inr
      (RunTrace.anc_upTo_of_right hrun.toLocalRun hnc ht0 hHd hRHd)⟩

open Healing.Growing in
/-- The actual slot-`s` fast lock, of expiry at least `s + 2`, survives at a reader honest at
`t ≤ b` until the next-result deadline, provided the held source remains a candidate. -/
theorem young_optimistic_lock_persists_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {q s i n : Nat} {t : Time}
    {R : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)} {e : Nat}
    (hx : x ∈ H (tr.time q)) (hop : AC.OptimisticLockAt tr.projAC x q s R CV)
    (hs : Healing.cleanLabel sp a + 2 * sp.k + 1 ≤ s) (hqb : tr.time q ≤ b)
    (hin : i ≤ n) (hread : ∀ j < n, tr.time j ≤ t) (htb : t ≤ b) (ht0 : 0 ≤ t)
    (hy : y ∈ H t) (hyoung : t ≤ sp.ts (s + 1 : Nat) + 6 * sp.Δ)
    (he : s + 2 ≤ e) (hl : (⟨R.root, s, true, e⟩ : AC.Lock) ∈ (tr.state y i).ac.locks)
    (hframe : ∀ j, i ≤ j → j < n → R ∈ (Node.frame (tr.state y j)).tree ∧
      (Node.frame (tr.state y j)).AncestorCandidate R) :
    (⟨R.root, s, true, e⟩ : AC.Lock) ∈ (tr.state y n).ac.locks := by
  have hrun := hp.run
  have hrT := hrun.upTo ht0
  have hst : ∀ m ≤ n, (tr.upTo t).state y m = tr.state y m :=
    fun m hm' => Trace.upTo_state tr y fun k hk => hread k (by omega)
  have h := Compose.lock_keep_interval_view hrT hy hin
    (by rw [hst i hin]; exact hl) (B := R) rfl (fun j hij hjn => by
      obtain ⟨hR, hcandidate⟩ := hframe j hij hjn
      have hR' : R ∈ (Node.frame ((tr.upTo t).state y j)).tree := by rw [hst j hjn.le]; exact hR
      have hslot : sp.slot (tr.time j) ≤ s + 2 := by
        have htime := hread j hjn
        have hfloor := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg j)
          (sp.slot (tr.time j))).2 le_rfl
        have hΔ := sp.toParams.hΔ
        simp only [AC.ACParams.ts] at hyoung hfloor
        push_cast at hyoung hfloor
        by_contra h
        have : (s : Int) + 3 ≤ sp.slot (tr.time j) := by omega
        linarith [mul_le_mul_of_nonneg_left this (mul_nonneg zero_le_four hΔ.le)]
      refine ⟨show sp.slot (tr.time j) ≤ e by omega, hR', ?_, ?_⟩
      · have hΦ := Compose.frameOK_state hrT.toLocalRun hy j
        rw [hst j hjn.le] at hΦ ⊢
        exact AC.viableAncestor_self hΦ hR hcandidate.symm
      · intro ell hcall
        by_cases hshort : sp.slot (tr.time j) ≤ s + 1
        · left; change (sp.slot (tr.time j) : Int) - 1 ≤ (s : Int); omega
        · right
          exact optimistic_unlock_keeps_at hp hx hop hs hqb ht0 htb hy (hread j hjn)
            (by omega) hR' ell hcall)
  rwa [hst n le_rfl] at h

open Healing.Growing in
/-- The next-result alternative at a specified update, so engine callers may choose the tick
known to precede their stored-clock observation. -/
theorem optimistic_result_or_finalized_at_update_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {r s j : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} {ell : ACLabel (goldilocksNode sp)}
    (hx : x ∈ H (tr.time r)) (hy : y ∈ H (tr.time j))
    (hop : AC.OptimisticLockAt tr.projAC x r s B CV)
    (hs : Healing.cleanLabel sp a + 2 * sp.k + 1 ≤ s) (hrb : tr.time r ≤ b)
    (hu : AC.UpdateAt tr.projAC y j (s + 1) ell)
    (hjb : tr.time j ≤ b) (hR : Healing.drainTime sp a ≤ sp.ts (s + 1 + 1 : Nat)) :
    Anc (tr.HonestBlocksAt H) B (tr.state y j).fg.F ∨
      ∃ D DV, AC.ResultAt tr.projAC y j (s + 1) D DV ∧ Anc (tr.HonestBlocksAt H) B D := by
  have hrun := hp.run
  rcases hp.finalized_compatible_clean_source_at hx (Or.inr hop) hs hrb
      (hrun.time_nonneg j) (fun q hq => hrun.time_mono hq.le) hy hjb with hFB | hBF
  · right
    have hcut := hp.clean_window_timing_at
      (show Healing.cleanLabel sp a + sp.k + 2 ≤ s by have := sp.two_le_k; omega)
      (s + 1) (by omega)
    have hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts (s + 1 : Nat) := by
      have := Healing.lt_cutZ sp g
      linarith [sp.toParams.hΔ]
    apply optimistic_next_result_of_floor_at hp hx hy hop hs hrb hu hjb hgu hR
    rw [Compose.Growing.frame_of_projAC_at hrun hy hu.1]
    exact hFB
  · exact Or.inl hBF

end Reset

section Engine

open Healing.Growing Shape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- A healthy update no later than the stored clock has actually completed, before the read point
after the node's last own event. The equality case uses the engine tick's position, not trace-time
comparison. Honesty is at the stored clock only, which is within the reset premises' bound. -/
theorem update_before_stored_clock_at (hvalid : rho.ExecutionValid) {g ΔF a b : Time}
    {cm : Time → Finset (Fin (Fintype.card V))} {βK : ℚ}
    (hp : ResetPremisesUpTo (simTraceAt S rho hn)
      (honestKeysAt S rho) (runProposer S rho hn) (digestOf S rho) g ΔF a b cm βK hold)
    (hbh : b ≤ rho.horizon)
    {v : V} {i u : Nat} (hv : v ∉ rho.faultyAt (stateAt S rho hn v i).now)
    (hslot : (S.params (Model.pubOf E) hn).ts
      ((S.params (Model.pubOf E) hn).slot (AC.gbar g) + 1 : Nat) ≤
        (S.params (Model.pubOf E) hn).ts u)
    (ht : (S.params (Model.pubOf E) hn).ts u +
      6 * (S.params (Model.pubOf E) hn).Δ ≤ (stateAt S rho hn v i).now)
    (htb : (stateAt S rho hn v i).now ≤ b) :
    ∃ j ell, AC.UpdateAt (simTraceAt S rho hn).projAC
      (rho.ownKey v) j u ell ∧
      j < cutMap S rho hn (lastOwn S rho v i) := by
  let sp := S.params (Model.pubOf E) hn
  let T := sp.ts u + 6 * sp.Δ
  have hDelta := sp.toParams.hΔ
  have hT0 : 0 < T := by
    dsimp [T, AC.ACParams.ts]
    positivity
  have hTb : T ≤ b := ht.trans htb
  have hTh : T ≤ rho.horizon := hTb.trans hbh
  have hslot' : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) ≤ sp.ts u := hslot
  have hgu : AC.gbar g ≤ sp.ts u := by
    have hnext := (AC.ts_le_iff_le_slot sp (AC.gbar_nonneg g)
      ((sp.slot (AC.gbar g) + 1 : Nat) : Int)).not.mpr (by push_cast; omega)
    exact (not_le.mp hnext).le.trans hslot'
  have hvT : v ∉ rho.faultyAt T := fun h => hv (rho.faultyAt_mono ht h)
  have hpub : sp.toParams.IsPublic T :=
    ⟨4 * (u : Int) + 6, by dsimp [T, AC.ACParams.ts]; ring⟩
  have hy : rho.ownKey v ∈ honestKeysAt S rho T := honest_ownKey_at S rho hvT hTh
  have hawake := hp.awake _ T hy (by dsimp [T]; linarith) hTb
  have hawake' : E.awake v T = true := by
    simpa only [Model.Run.ownKey, Equiv.apply_symm_apply] using
      ((simTraceAt_awake_bounds S rho hn _ T).mp hawake).1
  obtain ⟨p, he⟩ := List.mem_iff_getElem?.mp (hvalid.tick_total v T hT0.le hTh hvT hawake')
  have hnr : ∀ q < i, rho.events[q]? ≠ some (.restart v T) := by
    intro q _ hrestart
    obtain ⟨_, rec, hrec, hnode, htime, ell, hlabel, hcall⟩ :=
      restart_getElem? S rho hn hrestart
    have hrs : (simTraceAt S rho hn).RestartAt (rho.ownKey v) (cutMap S rho hn q) := by
      refine ⟨ell, ⟨?_, ?_⟩, hcall⟩
      · rw [simTraceAt_eq S rho hn, simTrace_node S rho hn, hrec]; exact hnode
      · rw [simTraceAt_eq S rho hn, simTrace_label S rho hn, hrec,
          Option.map_some, hlabel]
    have htime' : (simTraceAt S rho hn).time (cutMap S rho hn q) = T := by
      rw [simTraceAt_eq S rho hn, simTrace_time S rho hn, hrec]; exact htime
    have hbound := hp.restart_le_before_at (htime' ▸ hy) hrs (htime' ▸ hTb)
    rw [htime'] at hbound
    have hbound' : sp.ts u + 6 * sp.Δ ≤ sp.ts (sp.slot (AC.gbar g) + 1 : Nat) := hbound
    linarith
  have hpi := tick_before_stored_clock S rho hn hvalid he hT0 ht hnr
  have hpl : p + 1 ≤ lastOwn S rho v i := by
    rw [lastOwn_eq]
    exact Nat.le_findGreatest (by omega) (Or.inr ⟨_, by simpa using he, rfl⟩)
  obtain ⟨hgroup, hlen⟩ := simTraceAt_tick_public_group
    S rho hn hvalid he hpub
  have hlen0 := List.length_pos_iff.mpr hgroup.1
  obtain ⟨hnode, htime, -, -, hlabel⟩ := hgroup.2.1 0 hlen0
  have hcall : (simTraceAt S rho hn).CallAt (rho.ownKey v) (cutMap S rho hn p)
      (Node.acCall (rho.ownKey v) ((simTraceAt S rho hn).state (rho.ownKey v)
        (cutMap S rho hn p)) T .tick).2 := by
    refine ⟨hnode, ?_⟩
    have hz := Compose.onTick_getElem_zero (runProposer S rho hn) (digestOf S rho)
      (rho.ownKey v) ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn p)) T
      (Blocks.encodeTxs (Model.mempool rho.inbox v T)) (S.sign (Model.pubOf E) (rho.ownKey v) T)
    have heq := (List.getElem?_eq_some_iff.mp hz).2
    simpa only [Nat.add_zero] using hlabel.trans (congrArg some heq)
  have htime : (simTraceAt S rho hn).time (cutMap S rho hn p) = T := by
    simpa only [Nat.add_zero] using htime
  obtain ⟨ell, hcallA, hcalltick⟩ : ∃ ell,
      (simTraceAt S rho hn).projAC.CallAt (rho.ownKey v) (cutMap S rho hn p) ell ∧
        ell.call = .tick := ⟨_, Compose.projAC_callAt.2 hcall, rfl⟩
  refine ⟨cutMap S rho hn p, ell, ⟨hcallA, hcalltick, htime,
    hp.joined_at_of_ready hy hslot' le_rfl hTb htime⟩, ?_⟩
  have hmono := cutMap_mono S rho hn hpl
  omega

end Engine

end Consensus.Goldilocks.Obligations.Growing

end
