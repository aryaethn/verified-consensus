module
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowLocal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.RegularBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Proposal parent viability at its own honest call -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

/-- Own-slot placement transfers a viable parent's window witness to its accepted child.
The supplier records actual proposal execution and store views, not later propagation. -/
theorem proposal_window_witness_of_placement
    {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    (htime : Monotone tr.time) {lo hi : Time} {M : Nat} {isTop : Prop}
    {J B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hwin : Generic.FrameWindow tr H lo hi M isTop J)
    {z : Fin sp.n} {kB : Nat}
    (hplacement : ∃ ip ell d pay,
      z ∈ H (tr.time ip) ∧ lo ≤ tr.time ip ∧ tr.time ip ≤ hi ∧
      tr.projAC.CallAt z ip ell ∧ ell.call = .proposal ∧
      (AC.acProposal sp (tr.projAC.state z ip) ell.frame (tr.time ip)).2 = some (d, pay) ∧
      ell.frame = Node.frame (tr.state z ip) ∧ d.head ∈ ell.frame.viableHeads ∧
      B.parent = some d.head.root ∧
      z ∈ H (tr.time kB) ∧ tr.CallAt z kB (.fg (.block B true)) ∧
      d.head ∈ (tr.state z (kB + 1)).fg.tree ∧ B ∈ (tr.state z (kB + 1)).fg.tree ∧
      (tr.state z ip).fg.σ d.head.root = (tr.state z (kB + 1)).fg.σ d.head.root ∧
      ((tr.state z (kB + 1)).fg.σ d.head.root).h ≤
        ((tr.state z (kB + 1)).fg.σ B.root).h)
    (hzero : ∀ i, 0 ≤ tr.time i) :
    M - 1 ≤ ((tr.state z (kB + 1)).fg.σ B.root).h ∧
      (isTop → ((tr.state z (kB + 1)).fg.σ B.root).h = M - 1 →
        Anc (tr.HonestBlocksAt H) J B) := by
  obtain ⟨ip, ell, d, pay, hz, hlo, hhi, _, _, _, hframe, hv, hpar,
    hzk, _, hD, hB, hσ, hheight⟩ := hplacement
  rw [hframe, Node.frame_eq, Store.toFrame_viableHeads] at hv
  obtain ⟨_, _, hv⟩ := hv
  have hM := hwin.M_eq z ip hz hlo hhi
  have hmono : ((tr.state z ip).fg.σ d.head.root).h ≤
      ((tr.state z (kB + 1)).fg.σ B.root).h := by rwa [hσ]
  have hpred : M - 1 ≤ ((tr.state z ip).fg.σ d.head.root).h := by
    rw [Store.isViable_iff] at hv
    rcases hv with h | ⟨h, _⟩ <;> omega
  refine ⟨hpred.trans hmono, ?_⟩
  intro htop heq
  have htop' := (hwin.top_iff z ip hz hlo hhi).2 htop
  have hJ := hwin.root_eq z ip hz hlo hhi htop
  have hJD : (tr.state z ip).fg.Anc J d.head := by
    rw [Store.isViable_iff] at hv
    rcases hv with h | ⟨_, hgap | hJD⟩
    · omega
    · omega
    · exact hJ ▸ hJD
  have hsub : (tr.state z (kB + 1)).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨z, kB + 1, tr.time kB, hzero kB,
      (fun q hq => htime (by omega)), hzk, h⟩
  have hsub' : (tr.state z ip).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨z, ip, tr.time ip, hzero ip, (fun q hq => htime hq.le), hz, h⟩
  exact (hJD.mono hsub').trans (.single ⟨hsub hD, hsub hB, hpar⟩)

/-- Native AC execution turns a full-frame viable witness into viability of the
successful proposal's head. The witness is established by selected cache geometry. -/
theorem proposal_parent_viable_full_frame_atWith
    {sp : ACParams} {proposer : Nat → Fin sp.n}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {ini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {i s : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hframe : ell.frame = Node.frame (tr.state y i))
    (hcall : ell.call = .proposal) (hti : tr.time i = sp.toParams.slotTime s)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hp : (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 =
      some (d, pay))
    (hfull : ∃ Q ∈ (Node.frame (tr.state y i)).tree,
      Q ∈ (Node.frame (tr.state y i)).viableHeads ∧
      (Node.frame (tr.state y i)).Anc (Node.frame (tr.state y i)).F Q) :
    d.head ∈ ell.frame.viableHeads := by
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  have hc' := (Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hc⟩
  have hs := Trace.upTo_state tr.projAC y (d := tr.projAC.time i) (i := i)
    (fun k hk => hac.localRun.time_mono hk.le)
  obtain ⟨Q, hQ, hv, hroot⟩ := hfull
  rw [← hframe] at hQ hv hroot
  apply Healing.proposal_head_viable hr.localRun hac.vstart hy hc' hcall hti
    (by rw [hs]; exact hp)
  exact Frame.mem_viableTree_iff.mpr ⟨(AC.frameIn_of_callAt hr.localRun hy hc').1.rooted.1,
    Relation.ReflTransGen.refl, Q, hQ, hv, hroot⟩

/-- Full-frame parent viability is local to the proposer's honest observation. -/
theorem proposal_parent_viable_full_frame_at
    {sp : ACParams}
    {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {y : Fin sp.n} {i s : Nat} (hy : y ∈ H (tr.time i))
    (hf : (H (tr.time i))ᶜ.ncard < 2 * sp.toParams.fg.q - sp.n)
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hcall : ell.call = .proposal) (hti : tr.time i = sp.toParams.slotTime s)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hp : (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 =
      some (d, pay)) : d.head ∈ ell.frame.viableHeads := by
  have hprefix := hrun.upTo (hrun.time_nonneg i)
  have hr := Compose.goldilocks_ac_projection_from hprefix (hnc.upTo _)
  have hc' : (tr.upTo (tr.time i)).projAC.CallAt y i ell := by
    rw [RunTrace.upTo_projAC]
    exact (Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hc⟩
  obtain ⟨Q, hQ, hv, hroot⟩ :=
    Healing.full_frame_viable_witness hprefix (hnc.upTo _) hf hy i
  rw [← Compose.frame_of_projAC hprefix hy hc'] at hQ hv hroot
  apply Healing.proposal_head_viable hr.localRun hrun.vstart hy hc' hcall hti
    (by rw [RunTrace.upTo_projAC,
      Trace.upTo_state tr.projAC y (fun k hk => hrun.time_mono hk.le)]; exact hp)
  exact Frame.mem_viableTree_iff.mpr ⟨(AC.frameIn_of_callAt hr.localRun hy hc').1.rooted.1,
    Relation.ReflTransGen.refl, Q, hQ, hv, hroot⟩

/-- A proposal remains unique through the proposer's honesty deadline, not after compromise. -/
theorem proposal_frame_unique_at
    {sp : ACParams}
    {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {p : Fin sp.n} {k u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hpH : p ∈ H (sp.ts u + sp.Δ)) (hdes : p = proposer u)
    (hactual : tr.ProposesAt p k P) (hPs : P.slot = u) (hu : 0 < u)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y j ell)
    (hjt : tr.time j ≤ sp.ts u + sp.Δ)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hQ : Q ∈ ell.frame.tree)
    (hQu : Q.slot = u) : Q = P := by
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  have htime : tr.time k = sp.ts u := by
    simpa only [sp.slotTime_eq, hPs, ACParams.ts] using hactual.2.2
  have hp : p ∈ H (tr.time k) := hrun.antitone (by rw [htime]; linarith [sp.toParams.hΔ]) hpH
  have hP' : (tr.upTo (tr.time k)).ProposesAt p k P :=
    ⟨(RunTrace.upTo_ownBlockAt _).mpr ⟨le_rfl, hactual.1⟩, hactual.2⟩
  have hpref := hrun.upTo (hrun.time_nonneg k)
  have haccept := (Healing.accept_of_proposesAt hpref (hnc.upTo _) hp hP').1
  obtain ⟨hacc, hat, -⟩ := Healing.ac_block_after hpref.toLocalRun hp haccept
  obtain ⟨ella, hca, hblock⟩ := hacc
  have hat' : tr.time (k + 1) = sp.ts u := hat.trans htime
  have ha : tr.time (k + 1) ≤ tr.time k := by rw [hat', htime]
  have hpa := hrun.antitone ha hp
  have hr := hac.upTo (hrun.time_nonneg k)
  rw [RunTrace.upTo_projAC] at hca
  have hPm := (AC.accept_new sp hr.localRun hp ⟨ella, hca, hblock⟩).1 ella hca
  have hca' : tr.projAC.CallAt p (k + 1) ella :=
    ((Trace.upTo_callAt _).mp hca).2
  have hQr : Q.root ≠ sp.genesisRoot := by
    intro hg
    have hry := hac.upTo (hrun.time_nonneg j)
    have hc' := (Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hc⟩
    have hU := hac.localRun.coherent
    have hG := Healing.Store.genesis_mem
      (Consensus.Goldilocks.Growing.LocalRun.reachable_at hrun.toLocalRun (hrun.time_nonneg j)
        (fun q hq => hrun.time_mono hq.le) hy)
    have hΦ := AC.frameIn_of_callAt hry.localRun hy hc'
    obtain rfl := hU.1 (hΦ.2 hQ)
      ⟨y, j, tr.time j, hrun.time_nonneg j,
        (fun q hq => hrun.time_mono hq.le), hy, hG⟩ hg
    simp [Params.genesisBlock] at hQu
    omega
  exact (hac.honest.one_block_before hrun.antitone hpa hca' hPm
    (by change tr.time (k + 1) ≤ _; rw [hat']; linarith [sp.toParams.hΔ]) hy hc hQ hjt
    (hactual.2.1 ▸ hpH)
    (by rw [hactual.2.1, hac.honest.proposer Q ⟨y, j, ell, hy, hc, hQ⟩ hQr, hQu, hdes])
    (hPs.trans hQu.symm)).symm

end Consensus.Goldilocks.Healing.Growing

end
