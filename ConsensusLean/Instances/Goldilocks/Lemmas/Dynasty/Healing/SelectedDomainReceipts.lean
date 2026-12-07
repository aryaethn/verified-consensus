module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

set_option backward.isDefEq.respectTransparency false in
/-- An actual honest supported vote supplies a head receipt no later than its
slot's vote deadline, unless that head is genesis. No frozen-domain premise
or stock FG replay is needed. -/
theorem native_supported_vote_receipt {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (acIni) (_ : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    (x : Fin sp.n) (k s : Nat) (ell : ACLabel (goldilocksNode sp))
    (e : AC.Em sp (List (FG.Att sp.n))) (B : AC.Blk sp.n (List (FG.Att sp.n)))
    (_ : x ∈ H (tr.time k)) (_ : AC.CastAt tr.projAC x k ell e)
    (_ : e.msg.slot ≤ s) (_ : AC.VoteExtends (tr.HonestBlocksAt H) e.msg B),
    ∃ W ∈ ell.frame.tree, Anc (tr.HonestBlocksAt H) B W ∧
      (W.root = sp.genesisRoot ∨
        ∃ q ≤ k, x ∈ H (tr.time q) ∧ tr.projAC.AcceptAt x q W ∧
          tr.time q ≤ sp.ts s + sp.Δ) := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun acIni hac x k s ell e B hx hc hs hext
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  have hr := hac.localRun.upTo (hrun.time_nonneg k)
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  obtain ⟨⟨W, hW, hWr, _⟩, hkt⟩ := Compose.cast_head_fcRoot hr hac.vstart hx hc'
  obtain ⟨D, hD, hDr, hBD⟩ := hext
  have hWU := (AC.frameIn_of_callAt hr hx hc'.1).2 hW
  have hDW : D = W := hac.localRun.coherent.1 hD hWU (hDr.trans hWr.symm)
  subst D
  refine ⟨W, hW, hBD, ?_⟩
  rcases Compose.frame_anc_acceptedU hr.toU hx k ell hc'.1 W hW W .refl with hg |
      ⟨q, hqk, ha⟩
  · exact Or.inl hg
  right
  have hq := hrun.time_mono hqk
  refine ⟨q, hqk, hrun.antitone hq hx, (ACTrace.upTo_acceptAt.mp ha).2, ?_⟩
  have hts : (S.params (Model.pubOf run.1) hn).ts e.msg.slot ≤
      (S.params (Model.pubOf run.1) hn).ts s := by
    change (4 * run.1.ΔAC) * (e.msg.slot : Int) ≤ (4 * run.1.ΔAC) * (s : Int)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs)
      (mul_nonneg (by norm_num) run.1.ΔAC_pos.le)
  exact hq.trans (hkt.trans (add_le_add hts le_rfl))

set_option backward.isDefEq.respectTransparency false in
/-- A supported vote above a high origin has a genuine post-snapshot receipt.
The bound uses the earlier vote's deadline, not frozen voter membership. -/
theorem native_high_vote_receipt {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (acIni) (_ : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    (g : Time) (c : Nat) (_ : 0 ≤ Healing.cutZ sp.toParams g)
    (_ : Healing.cutZ sp.toParams g ≤ run.2.horizon)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (z : Fin sp.n) (r l : Nat) (B : AC.Blk sp.n (List (FG.Att sp.n)))
    (_ : Healing.Growing.HighOrigin tr H g z r l B) (_ : tr.time r ≤ run.2.horizon)
    (x : Fin sp.n) (k s : Nat) (ell : ACLabel (goldilocksNode sp))
    (e : AC.Em sp (List (FG.Att sp.n)))
    (_ : x ∈ H (max (Healing.cutZ sp.toParams g) (tr.time k)))
    (_ : tr.time k ≤ run.2.horizon) (_ : AC.CastAt tr.projAC x k ell e)
    (_ : e.msg.slot ≤ s) (_ : AC.VoteExtends (tr.HonestBlocksAt H) e.msg B),
    ∃ W, Anc (tr.HonestBlocksAt H) B W ∧ ∃ q ≤ k,
      x ∈ H (tr.time q) ∧ tr.projAC.AcceptAt x q W ∧
      Healing.cutZ sp.toParams g < tr.time q ∧ tr.time q ≤ sp.ts s + sp.Δ := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun acIni hac g c hz0 hzb hsnap
    z r l B ho hrb x k s ell e hx hkb hc hs hext
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
    run.2 hn (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  have hxk := hrun.antitone (le_max_right _ _) hx
  have hxz := hrun.antitone (le_max_left _ _) hx
  obtain ⟨W, hW, hBW, hreceipt⟩ := native_supported_vote_receipt S P run hn law labels
    proposer dg ini ownOrigin hrun acIni hac x k s ell e B hxk hc hs hext
  have hfr := src.frame x k ell hxk hkb (Compose.projAC_callAt.mp hc.1)
  have hWk : W ∈ (tr.state x k).fg.tree := by
    rw [hfr] at hW
    rw [Goldilocks.Node.frame_eq, Store.toFrame_tree] at hW
    exact hW.1
  rcases hreceipt with hg | ⟨q, hqk, hxq, hacc, hqt⟩
  · exact (Generic.selected_not_genesis_above_origin G src hrun hac.localRun.coherent
      ho hrb hz0 hzb hsnap (hrun.time_nonneg k) hkb
      (fun _ hd => hrun.time_mono hd.le) hxk hWk hBW hg).elim
  have hqb := (hrun.time_mono hqk).trans hkb
  obtain ⟨ellq, hcq, heq⟩ := hacc
  have hcq' := (Trace.upTo_callAt tr.projAC).mpr (And.intro le_rfl hcq)
  have hWf := (AC.accept_new _ (hac.localRun.upTo (hrun.time_nonneg q)) hxq
    ⟨ellq, hcq', heq⟩).1 ellq hcq'
  have hWq : W ∈ (tr.state x q).fg.tree := by
    rw [src.frame x q ellq hxq hqb (Compose.projAC_callAt.mp hcq)] at hWf
    exact hWf.1
  have hh := Generic.selected_high_of_ancestor_geometry G src hrun ho hrb
    (hrun.time_nonneg q) hqb (fun _ hd => hrun.time_mono hd.le) hxq hWq hBW
  exact ⟨W, hBW, q, hqk, hxq, ⟨ellq, hcq, heq⟩,
    Generic.selected_snapshot_lt_of_high_geometry G hrun.time_mono hz0 hzb hsnap hxz hWq hh,
    hqt⟩

set_option backward.isDefEq.respectTransparency false in
/-- Native synchrony relays an earlier supported high-origin vote head into
the later voter's frozen domain, without assuming that domain membership. -/
theorem native_high_vote_frozen_descendant {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (acIni) (_ : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    (g : Time) (c : Nat) (_ : 0 ≤ Healing.cutZ sp.toParams g)
    (_ : Healing.cutZ sp.toParams g ≤ run.2.horizon)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (_ : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g run.2.horizon tr.projAC)
    (z : Fin sp.n) (r l : Nat) (B : AC.Blk sp.n (List (FG.Att sp.n)))
    (_ : Healing.Growing.HighOrigin tr H g z r l B) (_ : tr.time r ≤ run.2.horizon)
    (x : Fin sp.n) (k s : Nat) (ellx : ACLabel (goldilocksNode sp))
    (ex : AC.Em sp (List (FG.Att sp.n)))
    (_ : x ∈ H (max (Healing.cutZ sp.toParams g) (tr.time k)))
    (_ : tr.time k ≤ run.2.horizon) (_ : AC.CastAt tr.projAC x k ellx ex)
    (_ : ex.msg.slot ≤ s) (_ : AC.VoteExtends (tr.HonestBlocksAt H) ex.msg B)
    (y : Fin sp.n) (i : Nat) (ell : ACLabel (goldilocksNode sp))
    (e : AC.Em sp (List (FG.Att sp.n)))
    (_ : y ∈ H (tr.time i)) (_ : AC.CastAt tr.projAC y i ell e)
    (_ : s + 1 ≤ e.msg.slot) (_ : Anc (tr.HonestBlocksAt H) ell.frame.F B),
    ∃ W ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
      Anc (tr.HonestBlocksAt H) B W := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun acIni hac g c hz0 hzb hsnap hsync
    z r l B ho hrb x k s ellx ex hx hkb hcx hs hext y i ell e hy hc hslot hFB
  obtain ⟨W, hBW, q, hqk, hxq, hacc, hZq, hqt⟩ := native_high_vote_receipt S P run hn hv
    hcol law labels proposer dg ini ownOrigin hrun acIni hac g c hz0 hzb hsnap
    z r l B ho hrb x k s ellx ex hx hkb hcx hs hext
  have hgq : g ≤ (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q := by
    have := Healing.lt_cutZ (S.params (Model.pubOf run.1) hn) g
    have := AC.le_gbar g
    linarith [(S.params (Model.pubOf run.1) hn).toParams.hΔ]
  have hqt' : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q <
      (S.params (Model.pubOf run.1) hn).ts s + 2 * (S.params (Model.pubOf run.1) hn).Δ := by
    linarith [(S.params (Model.pubOf run.1) hn).toParams.hΔ]
  exact ⟨W, Generic.selected_relay_mem_voterBlockTree_at hrun hac.localRun hac.vstart hqt'
    hy hc hslot (hFB.trans hBW) (fun hd =>
      hsync.2 x q W hxq hacc hgq ((hrun.time_mono hqk).trans hkb)
        y i ell hy hc.1 hd (hFB.trans hBW)), hBW⟩

set_option backward.isDefEq.respectTransparency false in
/-- A receiving-clock committee fault bound supplies an actual supported vote
and receipt for any covered ancestor of a high origin. -/
theorem native_high_origin_supported_vote {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run) (g : Time) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (_ : Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin)
    (_ : Compose.EventPairing labels)
    (_ : Compose.SelectedEventLaws tr H labels) (_ : Compose.TickCalendar labels)
    (cm : Time → Finset (Fin sp.n)) (βK : ℚ)
    (_ : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (_ : Compose.Growing.CommitteeFacts tr H (Generic.dictOfTime sp cm))
    (_ : Generic.CommitteeFaultsUpTo (P := sp.toParams) βK cm H g run.2.horizon)
    (_ : βK ≤ 1 / 2) (_ : 0 < sp.committeeSize)
    (_ : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ run.2.horizon → tr.awake y t)
    (c : Nat) (_ : 0 ≤ Healing.cutZ sp.toParams g)
    (_ : Healing.cutZ sp.toParams g ≤ run.2.horizon)
    (_ : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (_ : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g run.2.horizon)
    (_ : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g run.2.horizon tr.projAC)
    (z : Fin sp.n) (r l : Nat) (B : AC.Blk sp.n (List (FG.Att sp.n)))
    (_ : Healing.Growing.HighOrigin tr H g z r l B) (_ : tr.time r ≤ run.2.horizon)
    (C : AC.Blk sp.n (List (FG.Att sp.n))) (_ : Anc (tr.HonestBlocksAt H) C B)
    (s : Nat) (_ : l < s) (_ : sp.ts s + sp.Δ ≤ run.2.horizon)
    (_ : AC.FaultBoundK (Generic.dictOfTime sp cm) s tr.projAC
      (H (sp.ts s + sp.Δ)) (sp.ts s + sp.Δ)),
    ∃ x k ell e, x ∈ H (tr.time k) ∧ AC.CastAt tr.projAC x k ell e ∧
      e.msg.slot = s ∧ tr.time k ≤ sp.ts s + sp.Δ ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg C ∧
      ∃ W, Anc (tr.HonestBlocksAt H) C W ∧ ∃ q ≤ k,
        x ∈ H (tr.time q) ∧ tr.projAC.AcceptAt x q W ∧
        Healing.cutZ sp.toParams g < tr.time q ∧ tr.time q ≤ sp.ts s + sp.Δ := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync z r l B ho hrb C hCB s hls hsb hfault
  let sp := S.params (Model.pubOf run.1) hn
  obtain ⟨x, hxK, hx, hw, hj⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (lt_of_le_of_lt (Nat.zero_le _) hfault)
  have hd0 : 0 ≤ sp.ts s + sp.Δ := by
    have := sp.toParams.hΔ
    simp only [AC.ACParams.ts]
    positivity
  obtain ⟨k, e, hxk, ⟨ell, hc⟩, hes, hkt⟩ := Generic.selected_vote_of_awake_joined
    hrun calendar hac hx (fun i hi => (hK.hGate _ hd0 x hx i hi s).mpr hxK)
    hw hj
  have hext := native_high_origin_votes_of_bounded_service S P run hn hv hcol hb hobs g law
    labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync k (hkt.trans hsb) z r l B ho hrb
    x ell e hxk hc (by omega)
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
    run.2 hn (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  have hcut := Generic.selected_origin_cutZ_le_label_geometry G src hrun hac hpos
    ho hrb hz0 hzb hsnap
  have hlsTime : sp.ts l ≤ sp.ts s := (AC.ts_le_iff sp).mpr (by exact_mod_cast hls.le)
  have hZs : Healing.cutZ sp.toParams g ≤ sp.ts s + sp.Δ := by
    linarith [sp.toParams.hΔ]
  obtain ⟨W, hBW, q, hqk, hxq, hacc, hZq, hqt⟩ :=
    native_high_vote_receipt S P run hn hv hcol law labels proposer dg ini ownOrigin
    hrun ini hac g c hz0 hzb hsnap z r l B ho hrb x k s ell e
    (hrun.antitone (max_le hZs hkt) hx) (hkt.trans hsb) hc hes.le hext
  obtain ⟨D, hD, hDr, hBD⟩ := hext
  exact ⟨x, k, ell, e, hxk, hc, hes, hkt, ⟨D, hD, hDr, hCB.trans hBD⟩,
    W, hCB.trans hBW, q, hqk, hxq, hacc, hZq, hqt⟩

end Consensus.Goldilocks.Dynasty
end
