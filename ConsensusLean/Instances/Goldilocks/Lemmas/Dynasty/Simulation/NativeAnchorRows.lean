module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeSeedPassage
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Compatibility
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Execution
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeSeedSuppliers
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedRowService

/-! # Native anchor rows beyond the reset quarantine

The installed-quorum rows of an equal-height actual parent, with the counted
fields derived from the record kernel instead of the reset quarantine. -/

public section

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- Rows signed for the actual proposal parent's entry have the fields the
installed quorum counts, beyond the reset quarantine. Every signing source of
the signer at a high height is a report below the parent
(`final_report_parent_ancestry`), so earlier same-height sources agree, and the
record kernel names the parent's justification at its height. This is the
entry-field input of `final_anchor_rows_of_entry_fields`. -/
theorem final_entry_row_fields (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hsrc : Healing.Growing.HighSourceCover Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a)
    {x : Nat} {c d : Time} {Pr X : Blk Q.params}
    (hc : c < Q.params.ts x) (hxd : Q.params.ts x ≤ Q.deadline)
    (hg : AC.gbar Q.gst ≤ Q.params.ts x)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts x)
    (hzd : Healing.cutZ Q.params.toParams Q.gst ≤ d) (hcd : c ≤ d)
    {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x)
    (hpar : X.parent = some Pr.root)
    {m : Nat} {tm : Time} (htm0 : 0 ≤ tm) (htmb : tm ≤ Q.deadline)
    (hm : ∀ i < m, Q.trace.time i ≤ tm) (hpm : Q.run.2.key p ∉ Q.run.2.faultyAt tm)
    (hPr : Pr ∈ (Q.trace.state p m).fg.tree)
    (hhigh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
        ((Q.trace.state p m).fg.σ Pr.root).h) :
    ∀ T ∈ (Q.trace.state p m).fg.tree, (Q.trace.state p m).fg.Anc T Pr →
      ((Q.trace.state p m).fg.σ T.root).Th = T.root →
      ((Q.trace.state p m).fg.σ T.root).h = ((Q.trace.state p m).fg.σ Pr.root).h →
      ∀ z j att, Q.run.2.key z ∉ Q.run.2.faultyAt d →
        Q.trace.SignAt z j att → Q.trace.time j ≤ c →
        att.h = ((Q.trace.state p m).fg.σ T.root).h → att.T = T.root →
        att.timeout = false ∧
          (((Q.trace.state p m).fg.σ T.root).previousHeightJustified →
            (((Q.trace.state p m).fg.σ T.root).hj, ((Q.trace.state p m).fg.σ T.root).J) ∈
              ((Q.trace.state p m).fg.σ T.root).pending →
            att.fin = some (((Q.trace.state p m).fg.σ T.root).hj,
              ((Q.trace.state p m).fg.σ T.root).J)) := by
  intro T hT hTP hTe hTh z j att hz hs hjc hah _
  obtain ⟨C, hcall⟩ := hs
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn H Q.deadline
  have hcoh := Simulation.projectedTrace_honest_blocks_coherent S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have pre : ∀ k, ∀ i < k, Q.trace.time i ≤ Q.trace.time k := fun _ _ hi => hr.time_mono hi.le
  have hjd : Q.trace.time j ≤ Q.deadline := hjc.trans (hc.le.trans hxd)
  have hzj : z ∈ H (Q.trace.time j) := fun hf => hz (Q.run.2.faultyAt_mono (hjc.trans hcd) hf)
  have hzz : Q.run.2.key z ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time j)) := by
    rcases max_choice (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time j) with hmx | hmx
    · rw [hmx]
      exact fun hf => hz (Q.run.2.faultyAt_mono hzd hf)
    · rw [hmx]
      exact hzj
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time (q + 1)) := by
    rw [htq]
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  have hsubm : (Q.trace.state p m).fg.tree ⊆ Q.trace.HonestBlocksAt H :=
    fun W hW => ⟨p, m, tm, htm0, hm, hpm, hW⟩
  have hsub1 : (Q.trace.state p (q + 1)).fg.tree ⊆ Q.trace.HonestBlocksAt H :=
    fun W hW => ⟨p, q + 1, Q.trace.time (q + 1), hr.time_nonneg _, pre _, hp, hW⟩
  -- every high report of the signer by its signing is below the parent
  have below : ∀ k C', Q.trace.time k ≤ Q.trace.time j → Generic.ReportAt Q.trace z k C' →
      Healing.Growing.HZ Q.trace H Q.gst + 1 ≤ ((Q.trace.state z k).fg.σ C'.root).h →
      Anc (Q.trace.HonestBlocksAt H) C' Pr := by
    intro k C' hkj hrepC hhC
    have hzk : Q.run.2.key z ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time k)) :=
      fun hf => hzz (Q.run.2.faultyAt_mono (max_le_max le_rfl hkj) hf)
    obtain ⟨P, hP, hPr', _, hCP⟩ := final_report_parent_ancestry Q hsrc ha hqa hzk hrepC hhC
      hpX ho htq (hkj.trans_lt (hjc.trans_lt hc)) hxd hg hR Pr.root hpar
    have hP' : P ∈ (Q.trace.state p (q + 1)).fg.tree := by
      rw [projectedTrace_state, Simulation.project_eq]
      exact hP
    have hCP' : (Q.trace.state p (q + 1)).fg.Anc C' P := by
      rw [projectedTrace_state, Simulation.project_eq]
      exact hCP
    obtain rfl : P = Pr := hcoh.1 (hsub1 hP') (hsubm hPr) hPr'
    exact hCP'.mono hsub1
  -- so is every high signing source of the signer by its signing
  have srcBelow : ∀ k, Q.trace.time k ≤ Q.trace.time j → ∀ b B,
      Q.trace.CallAt z k (.fg (.attest B (some b))) →
      Healing.Growing.HZ Q.trace H Q.gst + 1 ≤ b.h →
      Anc (Q.trace.HonestBlocksAt H) B Pr := by
    intro k hkj b B hcB hb
    have hzk : z ∈ H (Q.trace.time k) := fun hf => hzj (Q.run.2.faultyAt_mono hkj hf)
    obtain ⟨i, rfl, hrepB, htime, hfg⟩ := src.source z _ B b hzk (hkj.trans hjd) hcB
    have hB := Generic.selected_report_held_of_geometry G src (htime ▸ hr.time_nonneg _)
      (htime ▸ (hkj.trans hjd)) (pre i) (htime ▸ hzk) hrepB
    have hBk : B ∈ (Q.trace.state z (i + 1)).fg.tree := hfg ▸ hB
    obtain ⟨⟨E, _, hEr, _, hEh, _⟩, _⟩ :=
      G.entry z (i + 1) _ (hr.time_nonneg _) (hkj.trans hjd) (pre _) hzk B hBk
    have hcl := (hr.cutLaw z _ _ hcB hzk).1
    change (Q.trace.state z (i + 1)).record.createAtt z ((Q.trace.state z (i + 1)).fg.σ
      ((Q.trace.state z (i + 1)).fg.σ B.root).Th) = some (b, _) at hcl
    obtain ⟨_, _, hbh, _⟩ := FG.Record.createAtt_some hcl
    rw [← hEr, hEh, hfg] at hbh
    exact below i B (htime ▸ hkj) hrepB (hbh ▸ hb)
  have hHZ : Healing.Growing.HZ Q.trace H Q.gst + 1 ≤ att.h := by
    change Healing.Growing.HZ Q.trace H Q.gst + 2 ≤ _ at hhigh
    omega
  have hCPr := srcBelow j le_rfl att C hcall hHZ
  have hto := Healing.Growing.selected_timeout_false_of_sign G src hcoh hr hzj hjd hcall
    (fun k hk b _ hbh B hcB => Anc.total hcoh
      (srcBelow k (pre j k hk) b B hcB (hbh ▸ hHZ)) hCPr)
  refine ⟨hto, fun hprev _ => ?_⟩
  -- the signed entry is the parent's entry, with the same state
  obtain ⟨i, rfl, hrepC, htime, hfg⟩ := src.source z _ C att hzj hjd hcall
  have hC := Generic.selected_report_held_of_geometry G src (htime ▸ hr.time_nonneg _)
    (htime ▸ hjd) (pre i) (htime ▸ hzj) hrepC
  have hCk : C ∈ (Q.trace.state z (i + 1)).fg.tree := hfg ▸ hC
  obtain ⟨⟨E, hE, hEr, _, _, hETh⟩, _⟩ :=
    G.entry z (i + 1) _ (hr.time_nonneg _) hjd (pre _) hzj C hCk
  have hcl := (hr.cutLaw z _ _ hcall hzj).1
  change (Q.trace.state z (i + 1)).record.createAtt z ((Q.trace.state z (i + 1)).fg.σ
    ((Q.trace.state z (i + 1)).fg.σ C.root).Th) = some (att, _) at hcl
  obtain ⟨_, _, _, haT', hfin, _⟩ := FG.Record.createAtt_some hcl
  rw [← hEr] at haT' hfin
  have hEsub : (Q.trace.state z (i + 1)).fg.tree ⊆ Q.trace.HonestBlocksAt H :=
    fun W hW => ⟨z, i + 1, Q.trace.time (i + 1), hr.time_nonneg _, pre _, hzj, hW⟩
  have hET : E = T := hcoh.1 (hEsub hE) (hsubm hT)
    (by rw [‹att.T = T.root›.symm, haT', hETh, hEr])
  subst hET
  have shared := G.shared_state z (i + 1) _ p m tm (hr.time_nonneg _) hjd (pre _) hzj
    htm0 htmb hm hpm E hE hT
  rw [shared] at hfin
  rw [hfin]
  -- the parent's justification is a held self-entry below the parent
  obtain ⟨Jb, hJb, hJr, hJT, hcase⟩ := G.J_entry p m tm htm0 htmb hm hpm E hT
  obtain ⟨hpos, hstep⟩ := hprev
  change 0 < ((Q.trace.state p m).fg.σ E.root).hj at hpos
  change ((Q.trace.state p m).fg.σ E.root).hj + 1 = ((Q.trace.state p m).fg.σ E.root).h at hstep
  rcases hcase with ⟨_, h0⟩ | ⟨hJh, hJself⟩
  · exact ((Nat.pos_iff_ne_zero.mp hpos) h0).elim
  have hJP : (Q.trace.state p m).fg.Anc Jb Pr := hJT.trans hTP
  have hJPr : Anc (Q.trace.HonestBlocksAt H) Jb Pr := hJP.mono hsubm
  have hhj : Healing.Growing.HZ Q.trace H Q.gst + 1 ≤ ((Q.trace.state p m).fg.σ E.root).hj := by
    change Healing.Growing.HZ Q.trace H Q.gst + 2 ≤ _ at hhigh
    omega
  have entry := fun (r : Nat) hrec => Healing.Growing.selected_record_entry_eq G src hr
    (fun W => Anc (Q.trace.HonestBlocksAt H) W Pr)
    (fun _ _ hWV hV => hWV.trans hV) (fun _ _ hW hV => Anc.total hcoh hW hV)
    (hr.time_nonneg _) hjd (pre _) hzj (r := r) hpos
    (fun k C' hk hrep hh => below k C' hk hrep (hhj.trans hh)) hrec .refl hJPr
    htm0 htmb hm hpm hJb hJh hJself
  have permits : (Q.trace.state z (i + 1)).record.permits ((Q.trace.state p m).fg.σ E.root).hj
      ((Q.trace.state p m).fg.σ E.root).J := by
    refine ⟨?_, ?_, ?_⟩
    · rcases ht : (Q.trace.state z (i + 1)).record.target ((Q.trace.state p m).fg.σ E.root).hj
        with _ | r
      · exact Or.inl rfl
      · exact Or.inr (by rw [entry r (Or.inl ht), hJr])
    · exact Healing.Growing.selected_timeout_empty_before G src hcoh hr (hr.time_nonneg _) hjd
        (pre _) hzj (fun k hk b _ hbh B hcB l hl e _ heh D hcD => Anc.total hcoh
          (srcBelow l (pre _ l (hl.trans hk)) e D hcD (heh ▸ hbh ▸ hhj))
          (srcBelow k (pre _ k hk) b B hcB (hbh ▸ hhj)))
    · rcases hl : (Q.trace.state z (i + 1)).record.lock ((Q.trace.state p m).fg.σ E.root).hj
        with _ | r
      · exact Or.inl rfl
      · exact Or.inr (by rw [entry r (Or.inr (Or.inr hl)), hJr])
  unfold FG.Record.finalityPair
  split_ifs with h1
  · rfl
  · exact (h1 ⟨hpos, hstep⟩).elim

open ProtocolBlocks in
set_option backward.isDefEq.respectTransparency false in
/-- **Native anchor rows** (M5, anchor form): at an equal-height actual parent,
the installed quorum of the parent's acceptance state has exact processed
rows. Each acquired report above the anchor is at the anchor's height (a higher
one would raise the parent), so its reporter signs the parent's entry row
(`final_seed_signatures`), with the counted fields (`final_entry_row_fields`)
and delivery before the proposal (`final_seed_row_delivery`). Report
acquisition and the parent's live budget remain explicit. -/
theorem final_anchor_rows_native (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hsrc : Healing.Growing.HighSourceCover Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a)
    {x : Nat} {c d : Time} {B Pr X : Blk Q.params}
    (hc : c < Q.params.ts x) (hxd : Q.params.ts x ≤ Q.deadline)
    (hg : AC.gbar Q.gst ≤ Q.params.ts x)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts x)
    (hzd : Healing.cutZ Q.params.toParams Q.gst ≤ d) (hcd : c ≤ d)
    (hgc : AC.gbar Q.gst ≤ c)
    (hcx : c + (Q.run.1.ΔFG + (A.releaseGap : Time) * Q.run.1.ΔAC) ≤ Q.params.ts x)
    (hdx : Q.params.ts x ≤ d)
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
    (heq : ((Q.trace.state p (q + 1)).fg.σ Pr.root).h =
      ((Q.trace.state p (q + 1)).fg.σ B.root).h)
    (hhigh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
      ((Q.trace.state p (q + 1)).fg.σ B.root).h)
    (hbudget : selectedBudget Q.run.2
      ((FGExecution.dynasty { Q.params.toParams.fg with
        registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy }).index
        (((Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy)
          Q.run.2 Q.hn).state p (q + 1 + 1)).fg.chainState Pr.root)) d)
    (hrep : ∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      ∃ r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
        Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
        R ∈ (Q.trace.state z r).fg.tree ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B R) :
    ∃ ids : Finset (Fin (Fintype.card V)),
      ((QuorumFamily.installed (Fintype.card V)).model
        ((FGExecution.dynasty { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy }).index
          (((Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy)
            Q.run.2 Q.hn).state p (q + 1 + 1)).fg.chainState Pr.root))).Q ids ∧
      ∀ v ∈ ids, ∃ a : FG.Att (Fintype.card V), a.val = v ∧
        (∃ i < q + 1, Q.trace.ProcessAttAt p i a) ∧
        a.h = ((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).h ∧
        a.T = ((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).Th ∧ a.timeout = false ∧
        (((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).previousHeightJustified →
          (((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).hj,
            ((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).J) ∈
            ((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).pending →
          a.fin = some (((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).hj,
            ((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).J)) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time (q + 1)) := by
    rw [htq]
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  have hp0 := hr.time_nonneg (q + 1)
  have hpb : Q.trace.time (q + 1) ≤ Q.deadline := htq ▸ hxd
  have hpk1 : ∀ j < q + 1, Q.trace.time j ≤ Q.trace.time (q + 1) :=
    fun j hj => hr.time_mono hj.le
  have hpk2 : ∀ j < q + 1 + 1, Q.trace.time j ≤ Q.trace.time (q + 1) :=
    fun j hj => hr.time_mono (by omega)
  have hsub1 : (Q.trace.state p (q + 1)).fg.tree ⊆ Q.trace.HonestBlocksAt H :=
    fun W hW => ⟨p, q + 1, Q.trace.time (q + 1), hp0, hpk1, hp, hW⟩
  have hPr : Pr ∈ (Q.trace.state p (q + 1)).fg.tree := by
    by_cases he : B = Pr
    · exact he ▸ hB
    · exact (Anc.mem hBP he).2
  have hPr2 : Pr ∈ (Q.trace.state p (q + 1 + 1)).fg.tree :=
    G.tree_mono p (q + 1 + 1) _ hp0 hpb hpk2 hp (q + 1) (by omega) hPr
  have shared := G.shared_state p (q + 1) _ p (q + 1 + 1) _ hp0 hpb hpk1 hp hp0 hpb hpk2 hp
    Pr hPr hPr2
  have hThPr := (G.height p (q + 1) _ hp0 hpb hpk1 hp B Pr hBP).2 heq
  obtain ⟨⟨T, hT, hTr, hTB, hTh, hTTh⟩, _⟩ := G.entry p (q + 1) _ hp0 hpb hpk1 hp B hB
  apply final_anchor_rows_of_entry_fields Q
    (fun z r R => Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
      R ∈ (Q.trace.state z r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt H) B R)
    (kX := q + 1) (hi := Q.deadline) hp0 hpb hpk2 hp hPr2 hbudget
    (fun z hz => let ⟨r, R, h1, h2, h3, h4, h5⟩ := hrep z hz; ⟨r, R, h1, h2, h3, h4, h5⟩)
  · intro z r R hz hrep' hrc ⟨hzr, hRm, hBR⟩
    have hrb : Q.trace.time r ≤ Q.deadline := hrc.trans (hc.le.trans hxd)
    have hlift := G.lift_anc z r _ (hr.time_nonneg r) hrb (fun j hj => hr.time_mono hj.le)
      hzr B R hBR hRm
    have hBz : B ∈ (Q.trace.state z r).fg.tree := by
      by_cases he : B = R
      · exact he ▸ hRm
      · exact (Anc.mem hlift he).1
    have hsharedB : ((Q.trace.state z r).fg.σ B.root).h =
        ((Q.trace.state p (q + 1)).fg.σ B.root).h :=
      congrArg FG.ChainState.h (G.shared_state z r _ p (q + 1) _ (hr.time_nonneg r) hrb
        (fun j hj => hr.time_mono hj.le) hzr hp0 hpb hpk1 hp B hBz hB)
    have hle : ((Q.trace.state z r).fg.σ B.root).h ≤ ((Q.trace.state z r).fg.σ R.root).h :=
      (G.height z r _ (hr.time_nonneg r) hrb (fun j hj => hr.time_mono hj.le) hzr B R hlift).1
    have hTh' : ((Q.trace.state p (q + 1)).fg.σ T.root).h =
        ((Q.trace.state p (q + 1)).fg.σ B.root).h := hTh
    have hRh : ((Q.trace.state z r).fg.σ R.root).h =
        ((Q.trace.state p (q + 1)).fg.σ T.root).h := by
      by_contra hne
      have hlt : ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h := by
        change ((Q.trace.state z r).fg.σ R.root).h ≠ ((Q.trace.state p (q + 1)).fg.σ T.root).h
          at hne
        omega
      have hzz : Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) := by
        rcases max_choice (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r) with hm | hm
        · rw [hm]
          exact fun hf => hz (Q.run.2.faultyAt_mono hzd hf)
        · rw [hm]
          exact hzr
      have hRhigh : Healing.Growing.HZ Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
          ((Q.trace.state z r).fg.σ R.root).h := by
        omega
      have above := final_seed_parent_above_report_of_cover Q hsrc ha hqa hzz hrep'
        hRhigh hRm hBR hlt
        hpX ho htq (hrc.trans_lt hc) hxd hg hR Pr.root hpar
      change ((Q.trace.state p (q + 1)).fg.σ B.root).h <
        ((Q.trace.state p (q + 1)).fg.σ Pr.root).h at above
      omega
    obtain ⟨j, att, hs, hjc, hav, hah, haT⟩ := final_seed_signatures Q hsrc ha hqa hc hxd hg hR
      hzd hpX ho htq hpar hB hBP (by omega) T hT hTr hTB hTh (hTTh.trans hTr.symm) heq
      z hz r R hrep' hrc hzr hRm ((hTB.mono hsub1).trans hBR) hRh
    refine ⟨j, att, hs, hjc, hav, ?_, ?_⟩
    · rw [← shared, heq, ← hTh]
      exact hah
    · rw [← shared, hThPr, ← hTr]
      exact haT
  · exact final_entry_row_fields Q hsrc ha hqa hc hxd hg hR hzd hcd hpX ho htq hpar hp0 hpb
      hpk2 hp hPr2 (by rw [← shared, heq]; exact hhigh)
  · intro z j att hz hs hjc
    obtain ⟨i, hi, hproc⟩ := final_seed_row_delivery Q hxd hgc hcx hdx hpX ho htq z j att hz hs hjc
    exact ⟨i, by omega, hproc⟩

open ProtocolBlocks in
set_option backward.isDefEq.respectTransparency false in
/-- `final_anchor_rows_native` from the report cover of the seed kernel's shape:
every reporter reports above the anchor, or some reporter reports strictly
higher above it. At an equal-height parent the second case is impossible (a
higher report raises the parent), so the first applies. Report acquisition and
the parent's live budget remain explicit. -/
theorem final_anchor_rows_native_of_cover (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hsrc : Healing.Growing.HighSourceCover Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a)
    {x : Nat} {c d : Time} {B Pr X : Blk Q.params}
    (hc : c < Q.params.ts x) (hxd : Q.params.ts x ≤ Q.deadline)
    (hg : AC.gbar Q.gst ≤ Q.params.ts x)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts x)
    (hzd : Healing.cutZ Q.params.toParams Q.gst ≤ d) (hcd : c ≤ d)
    (hgc : AC.gbar Q.gst ≤ c)
    (hcx : c + (Q.run.1.ΔFG + (A.releaseGap : Time) * Q.run.1.ΔAC) ≤ Q.params.ts x)
    (hdx : Q.params.ts x ≤ d)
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
    (heq : ((Q.trace.state p (q + 1)).fg.σ Pr.root).h =
      ((Q.trace.state p (q + 1)).fg.σ B.root).h)
    (hhigh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
      ((Q.trace.state p (q + 1)).fg.σ B.root).h)
    (hbudget : selectedBudget Q.run.2
      ((FGExecution.dynasty { Q.params.toParams.fg with
        registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy }).index
        (((Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy)
          Q.run.2 Q.hn).state p (q + 1 + 1)).fg.chainState Pr.root)) d)
    (hcover :
      (∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
        ∃ r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
          Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
          R ∈ (Q.trace.state z r).fg.tree ∧
          Anc (Q.trace.HonestBlocksAt
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B R) ∨
      ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
        Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
        R ∈ (Q.trace.state z r).fg.tree ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B R ∧
        ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h) :
    ∃ ids : Finset (Fin (Fintype.card V)),
      ((QuorumFamily.installed (Fintype.card V)).model
        ((FGExecution.dynasty { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy }).index
          (((Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy)
            Q.run.2 Q.hn).state p (q + 1 + 1)).fg.chainState Pr.root))).Q ids ∧
      ∀ v ∈ ids, ∃ a : FG.Att (Fintype.card V), a.val = v ∧
        (∃ i < q + 1, Q.trace.ProcessAttAt p i a) ∧
        a.h = ((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).h ∧
        a.T = ((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).Th ∧ a.timeout = false ∧
        (((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).previousHeightJustified →
          (((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).hj,
            ((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).J) ∈
            ((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).pending →
          a.fin = some (((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).hj,
            ((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).J)) := by
  rcases hcover with hall | ⟨z, r, R, hrep, hrc, hzz, hRm, hBR, hlt⟩
  · exact final_anchor_rows_native Q hsrc ha hqa hc hxd hg hR hzd hcd hgc hcx hdx hpX ho htq
      hpar hB hBP heq hhigh hbudget hall
  exfalso
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time (q + 1)) := by
    rw [htq]
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  have hzr : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) :=
    fun hf => hzz (Q.run.2.faultyAt_mono (le_max_right _ _) hf)
  have hrb : Q.trace.time r ≤ Q.deadline := hrc.trans (hc.le.trans hxd)
  have hlift := G.lift_anc z r _ (hr.time_nonneg r) hrb (fun j hj => hr.time_mono hj.le)
    hzr B R hBR hRm
  have hBz : B ∈ (Q.trace.state z r).fg.tree := by
    by_cases he : B = R
    · exact he ▸ hRm
    · exact (Anc.mem hlift he).1
  have hsharedB : ((Q.trace.state z r).fg.σ B.root).h =
      ((Q.trace.state p (q + 1)).fg.σ B.root).h :=
    congrArg FG.ChainState.h (G.shared_state z r _ p (q + 1) _ (hr.time_nonneg r) hrb
      (fun j hj => hr.time_mono hj.le) hzr (hr.time_nonneg _) (htq ▸ hxd)
      (fun j hj => hr.time_mono hj.le) hp B hBz hB)
  have hRhigh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state z r).fg.σ R.root).h := by
    omega
  have above := final_seed_parent_above_report_of_cover Q hsrc ha hqa hzz hrep hRhigh hRm hBR
    hlt hpX ho htq (hrc.trans_lt hc) hxd hg hR Pr.root hpar
  change ((Q.trace.state p (q + 1)).fg.σ B.root).h <
    ((Q.trace.state p (q + 1)).fg.σ Pr.root).h at above
  omega

end Consensus.Goldilocks.Dynasty.FinalProgress
end
