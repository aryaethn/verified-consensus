module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.GapCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastProposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Status-bearing fast-lock provenance in a frame window -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A left entry named by an honest attestation released in the window before the cast. -/
def WindowLeftEntry (r : (epbsSystem ep V).Run) (lo : Time) (j : Nat)
    (root height : Nat) : Prop :=
  ∃ (a : Goldilocks.FG.Att (Fintype.card V)) (i : Nat), i < j ∧ lo ≤ evtTime r i ∧
    r.2.point.HonestAt (r.2.key a.val) (evtTime r i) ∧ a.T = root ∧ a.h = height ∧
    ∃ t o, r.2.SendsAt (r.2.key a.val) i t ∧ o ∈ r.2.releasesAt i ∧ o.msg = .data (.fg a)

/-- A left entry with an honest window row is at or below the source beacon, or runs through
a child binding the source's status in the frozen domain. The continuation in that domain is
a common descendant of the source and the row entry. -/
def WindowStatusLeftRows (r : (epbsSystem ep V).Run) (sources : Lock → Nat → Prop)
    (lo z : Time) : Prop :=
  ∀ L n, sources L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
    StatusPrior r sources z j →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
    ∀ A, CastState r (r.2.key c.signer) j q c A →
    let sp := Family.params (Reads.atCut r (r.2.key c.signer) (j + 1))
    ∀ st : Goldilocks.Store sp.toParams (Header sp.n),
      st.Reachable (epbsAC sp).genesisPayload → q.frame = eraseFrame st.toFrame →
      let S := {X ∈ q.frame.tree | A.targetStamp ⟨X.root, .pending⟩ <
        ETime.of (freeze sp (sp.slot q.time)) ∨
        ∃ Y ∈ q.frame.tree, Y.slot = sp.slot q.time ∧ q.frame.Anc X Y}
      ∀ P ∈ st.tree, P.root = L.target.root → st.Anc st.F P → eraseBlock P ∈ S →
        ∀ E ∈ st.tree, ∀ Y ∈ st.tree, (st.σ E.root).Th = E.root →
          1 ≤ (st.σ E.root).h → st.Anc E Y → (st.σ E.root).h < (st.σ Y.root).h →
          WindowLeftEntry r lo j E.root (st.σ E.root).h →
          st.Anc E P ∨ ∃ C ∈ st.tree, st.Anc st.F C ∧ ChildBinds P C L.target.status ∧
            st.Anc C E ∧ eraseBlock C ∈ S ∧
            ∃ W ∈ st.tree, st.Anc E W ∧ eraseBlock W ∈ S

/-- Supply the callback to `castWalkDomain` from R1 and a release witness for each entry
the callback is asked to inspect. The release time is not inferred from store membership. -/
theorem windowStatus_frozenDescendant {sources : Lock → Nat → Prop} {lo z : Time}
    (hRows : WindowStatusLeftRows r sources lo z) {L n c j} (hL : sources L n)
    (hst : L.target.status ≠ .pending) (hc : EmittedAt r c j) (hjz : r.2.cutTime (j + 1) ≤ z)
    (hlt : L.slot < c.slot) (hab : BallotAbove r L.target.root c) (hp : StatusPrior r sources z j)
    {q} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j) (hqe : q.emittedHead = some c)
    {A} (hA : CastState r (r.2.key c.signer) j q c A) :
    let sp := Family.params (Reads.atCut r (r.2.key c.signer) (j + 1))
    ∀ st : Goldilocks.Store sp.toParams (Header sp.n),
      st.Reachable (epbsAC sp).genesisPayload → q.frame = eraseFrame st.toFrame →
      let S := {X ∈ q.frame.tree | A.targetStamp ⟨X.root, .pending⟩ <
        ETime.of (freeze sp (sp.slot q.time)) ∨
        ∃ Y ∈ q.frame.tree, Y.slot = sp.slot q.time ∧ q.frame.Anc X Y}
      ∀ P ∈ st.tree, P.root = L.target.root → st.Anc st.F P → eraseBlock P ∈ S →
        1 ≤ (st.σ P.root).h →
        (∀ E ∈ st.tree, ∀ Y ∈ st.tree, (st.σ E.root).Th = E.root →
          1 ≤ (st.σ E.root).h → st.Anc E Y → (st.σ E.root).h < (st.σ Y.root).h →
          ¬ st.Anc E P → WindowLeftEntry r lo j E.root (st.σ E.root).h) →
        ∃ W ∈ st.tree, eraseBlock W ∈ S ∧ st.Anc P W ∧
          eraseBlock W ∈ (eraseFrame st.toFrame).viableHeads ∧
          (W = P ∨ ∃ C ∈ st.tree, st.Anc st.F C ∧ ChildBinds P C L.target.status ∧
            st.Anc C W ∧ eraseBlock C ∈ S) := by
  intro sp st hr hfr S P hP hPr hFP hPS hPh hEntry
  let good := fun W => W = P ∨ ∃ C ∈ st.tree, st.Anc st.F C ∧
    ChildBinds P C L.target.status ∧ st.Anc C W ∧ eraseBlock C ∈ S
  obtain ⟨W, hW, hWS, hg, hPW, hWV⟩ := castWalkDomain hr hP hFP hPS
    (H := 0) hPh (good := good) (Or.inl rfl) (by
      intro E hE Y hY hET hEh hEY hltEY
      by_cases hEP : st.Anc E P
      · exact Or.inl hEP
      rcases hRows L n hL hst c j hc hjz hlt hab hp q hq hqe A hA st hr hfr P hP hPr hFP hPS
          E hE Y hY hET hEh hEY hltEY (hEntry E hE Y hY hET hEh hEY hltEY hEP) with h | h
      · exact (hEP h).elim
      obtain ⟨C, hC, hFC, hBind, hCE, hCS, W, hW, hEW, hWS⟩ := h
      have hPC : st.Anc P C := .tail .refl ⟨hP, hC, hBind.1⟩
      exact Or.inr ⟨W, hW, hWS, Or.inr ⟨C, hC, hFC, hBind, hCE.trans hEW, hCS⟩,
        hPC.trans (hCE.trans hEW), hEW⟩)
  exact ⟨W, hW, hWS, hPW, hWV, hg⟩

/-- If the source beacon is absent from a later cast's erased frame, the finalized floor
of that frame already extends the source's FULL or EMPTY node. Both the cast and the
source's counted honest ballot must be inside the window. -/
def WindowStatusFinalizedPast (r : (epbsSystem ep V).Run) (sources : Lock → Nat → Prop)
    (lo z : Time) : Prop :=
  ∀ L n, sources L n → L.target.status ≠ .pending →
    (∃ a i, i < n ∧ EmittedAt r a i ∧ a.slot = L.slot ∧ lo ≤ evtTime r i ∧
      r.2.cutTime (i + 1) ≤ z ∧ RunExtends r L.target a.target) →
    ∀ c j, EmittedAt r c j → lo ≤ evtTime r j → r.2.cutTime (j + 1) ≤ z →
    L.slot < c.slot → BallotAbove r L.target.root c →
    StatusPrior r sources z j →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (¬ ∃ B ∈ q.frame.tree, B.root = L.target.root) →
      RunExtends r L.target ⟨q.frame.F.root, .pending⟩

/-- The missing-root residual supplies the finalized branch of the status carry step. -/
theorem statusFinalCase_of_windowStatusFinalizedPast {sources : Lock → Nat → Prop} {lo z : Time}
    (h : WindowStatusFinalizedPast r sources lo z)
    (hCount : ∀ L n, sources L n → ∃ a i, i < n ∧ EmittedAt r a i ∧ a.slot = L.slot ∧
      lo ≤ evtTime r i ∧ r.2.cutTime (i + 1) ≤ z ∧ RunExtends r L.target a.target)
    (hCast : ∀ L n, sources L n → ∀ c j, EmittedAt r c j → L.slot < c.slot → lo ≤ evtTime r j) :
    StatusFinalCase r sources z := by
  refine statusFinalCase_iff.mpr fun L n hL hst c j hc hjz hlt hab hp q hq hqe => ?_
  by_cases hB : ∃ B ∈ q.frame.tree, B.root = L.target.root
  · exact Or.inl hB
  · exact Or.inr (h L n hL hst (hCount L n hL) c j hc (hCast L n hL c j hc hlt)
      hjz hlt hab hp q hq hqe hB)

/-- A recent fast lock at an honest cut before a warm proposal has a counted, horizon-honest
ballot inside the window. Keep the refined path out of the lock, not just beacon ancestry. -/
theorem olderFast_counted_in_window {g : Time} {s₀ N : Nat} (hh : HealthyRun r g)
    (hg : g ≤ slotStart r s₀) {s : Nat} (hm : s₀ + 2 * ep.k ≤ s) (hsN : s + 1 ≤ N)
    {v : V} {n : Nat} (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (ht : r.2.cutTime n < slotStart r s) {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks)
    (hf : l.fast = true) (hk : s - ep.k ≤ l.slot) (h2 : l.slot + 2 ≤ s) :
    (∃ P ∈ HonestBlocks r, P.root = l.target.root) ∧
    ∃ a j, j < n ∧ EmittedAt r a j ∧ a.slot = l.slot ∧ s₀ + ep.k ≤ a.slot ∧
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon ∧ a.signer ∈ r.2.sel (.c1 a.slot) ∧
      slotStart r s₀ ≤ evtTime r j ∧ evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC ∧
      RunExtends r l.target a.target := by
  let _ : Nonempty V := ⟨v⟩
  have hv := hh.1.1
  have hs₀ : s₀ ≤ l.slot := by omega
  have hJ : JointLock r s₀ l n := jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr
    ⟨hn, v, hvn, hl, hf, hs₀⟩))
  have hF := committeeHonestHalf_of_healthy_gst hv hh.2.2 hg
  obtain ⟨hP, a, j, hj, ha, has, hla, hah, hseat⟩ :=
    refinedCountedBefore_of_run_horizon hv hF l n hJ
  obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.mp ha
  obtain ⟨-, -, hjlo, -⟩ := head_cast_sends hv hq hqa
  have hΔ := r.1.ΔAC_pos
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hbefore : evtTime r j ≤ r.2.cutTime n := cutTime_le hv (by omega) hn
  refine ⟨hP, a, j, hj, ha, has, by omega, hah, has ▸ hseat, ?_, ?_, hla⟩
  · exact (hmono (by omega : s₀ ≤ a.slot)).trans hjlo
  · linarith only [hbefore, ht, hmono (show s ≤ N by omega), hΔ]

/-- The source and a no-later seed have the same refined upper bound: the source's
counted honest HEAD, including when that HEAD is from the seed's own slot. -/
theorem olderFast_seed_comparable {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hwindow : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (hw : s₀ ≤ B.slot) (hpos : 0 < B.slot) (hHeads : HeadsTargetProposal r B)
    {x : Node} {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hah : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon)
    (hBa : B.slot ≤ a.slot) (haN : a.slot ≤ N) (hxa : RunExtends r x a.target) :
    NodesComparable r x ⟨B.root, .pending⟩ := by
  refine nodesComparable_of_common hh.1.1 hh.1.2 hxa ?_
  rcases hBa.eq_or_lt with he | hlt
  · rw [headsTargetProposal_iff.mp hHeads a j ha he.symm]
    exact ⟨B, honestProposal_mem_honestBlocks hh.1.1 hh.1.2 hB hpos, .refl⟩
  · exact gapBallotsAbove_of_frameWindow hh hnet hb hwindow hg hNb hB hw hHeads
      a j ha hah (emittedAt_seated hh.1.1 ha) hlt haN

/-- When a non-pending source is strictly below the floor, its comparison with a window
seed above the floor has only one possible direction. The refined path to the seed
therefore already passed the floor's PENDING node. -/
theorem olderFast_statusThroughFloor (hh : CleanRun r) {x : Node}
    {P F B : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = x.root)
    (hB : B ∈ HonestBlocks r) (hPF : P.slot < F.slot)
    (hFB : Anc (HonestBlocks r) F B) (hcmp : NodesComparable r x ⟨B.root, .pending⟩) :
    RunExtends r x ⟨F.root, .pending⟩ := by
  have hcoh := honestBlocks_coherent hh
  have hGeo {U W : Beacon (Fintype.card V)} (h : ParentIn (HonestBlocks r) U W) :
      U.slot < W.slot := hcoh.2 U h.1 W h.2.1 h.2.2
  rcases nodesComparable_iff.mp hcmp with h | h
  · obtain ⟨G, hG, h⟩ := runExtends_iff.mp h
    exact ⟨G, hG, extends_through_pending (Φ := ⟨HonestBlocks r, G, ∅⟩)
      hcoh.1 hGeo h hP hPr hPF B hB rfl hFB⟩
  · obtain ⟨G, -, h⟩ := runExtends_iff.mp h
    obtain ⟨P', hP', hP'r, hBP⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hcoh.1 hB h
    have hEq : P' = P := hcoh.1 hP' hP (hP'r.trans hPr.symm)
    have hFP : Anc (HonestBlocks r) F P := hEq ▸ hFB.trans hBP
    exact (hPF.not_ge (hFP.slot_le hcoh).1).elim

/-- A seed inside the window supplies the status-bearing finalized branch, even when
the counted HEAD's own viable descendant is only related by raw beacon ancestry. -/
theorem olderFast_statusFinal_of_seed {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hwindow : FrameWindow r lo hi M top J)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hpos : 0 < B.slot)
    (hBlo : lo ≤ slotStart r B.slot) (hBhi : slotStart r B.slot ≤ hi)
    {x : Node} {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hclo : lo ≤ evtTime r j) (hchi : evtTime r j ≤ hi) (hab : BallotAbove r x.root c)
    (hcmp : NodesComparable r x ⟨B.root, .pending⟩)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqe : q.emittedHead = some c) (hmiss : ¬ ∃ P ∈ q.frame.tree, P.root = x.root) :
    RunExtends r x ⟨q.frame.F.root, .pending⟩ := by
  have hv := hh.1.1
  have hcoh := honestBlocks_coherent hh.1
  have hj := emittedAt_lt_length hv hc
  obtain ⟨q', hq', hqe', hHon⟩ := emittedAt_iff.mp hc
  have hTime := (head_cast_sends hv hq' hqe').2.1
  have hHon' : r.2.point.HonestAt (r.2.key c.signer) (evtTime r j) := hTime.symm ▸ hHon
  obtain ⟨p, e, _, he, -, -, hfr⟩ := cast_call_store hv hq hqe
  have hp := (List.getElem?_eq_some_iff.mp he).1
  let st := fgBeforeCall r (r.2.key c.signer) j p
  have hr := reachable_fgBeforeCall (r := r) (r.2.key c.signer) j p
  have hsub : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hj hHon'
  have hFB := proposal_floor_of_window hwindow hh hB hBlo hBhi hp hHon' hclo hchi
  obtain ⟨P, hP, hPr, T, hT, hTr, hPT⟩ := ballotAbove_iff.mp hab
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, ⟨self, em, hem, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hqe
  obtain ⟨D, hD, hDr⟩ := tryHead_target_root A q.frame q.time self
    (cast_frame_F_mem r hv hq hqe) em hem c hm
  rw [hfr] at hD
  obtain ⟨D₀, ⟨hD₀, hFD⟩, hD₀r⟩ := hD
  have hDT : D₀ = T := hcoh.1 (hsub hD₀) hT
    ((congrArg (fun X : Beacon _ => X.root) hD₀r).trans (hDr.trans hTr.symm))
  subst T
  have hPD : st.Anc P D₀ := ProtocolBlocks.anc_of_anc_universe hr hcoh hsub hPT hD₀
  have hPs : P ∈ st.tree := by
    rcases hPD.cases_head with he | ⟨_, hPE, -⟩
    · exact he ▸ hD₀
    · exact hPE.1
  have hnotFP : ¬ st.Anc st.F P := fun hFP =>
    hmiss ⟨eraseBlock P, hfr ▸ ⟨P, ⟨hPs, hFP⟩, rfl⟩, hPr⟩
  have hPF := (Goldilocks.Anc.total (Store.accepted_tree _ _ _ _ hr).2.1 hPD hFD).resolve_right
    hnotFP
  have hlt : P.slot < st.F.slot := (hPF.mono hsub).slot_le hcoh |>.2
    (fun he => hnotFP (he ▸ .refl))
  rw [hfr]
  change RunExtends r x ⟨st.F.root, .pending⟩
  exact olderFast_statusThroughFloor hh.1 hP hPr
    (honestProposal_mem_honestBlocks hv hh.1.2 hB hpos) hlt hFB hcmp

/-- The common seed and each source's counted honest ballot discharge the finalized
case of the status step. The current beacon carry is used only after it has been proved. -/
theorem olderFast_statusFinalCase_of_seed {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hwindow : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hpos : 0 < B.slot)
    (hw : s₀ ≤ B.slot) (hHeads : HeadsTargetProposal r B)
    {sources : Lock → Nat → Prop} {z : Time} (hz : z ≤ slotStart r N + 2 * r.1.ΔAC)
    (hCount : ∀ L n, sources L n → ∃ a k, EmittedAt r a k ∧ a.slot = L.slot ∧
      B.slot ≤ a.slot ∧ a.slot ≤ N ∧ r.2.point.HonestAt (r.2.key a.signer) r.2.horizon ∧
      RunExtends r L.target a.target) : StatusFinalCase r sources z := by
  refine statusFinalCase_iff.mpr fun L n hL _ c j hc hjz hlt hab _ q hq hqe => ?_
  by_cases hmem : ∃ P ∈ q.frame.tree, P.root = L.target.root
  · exact Or.inl hmem
  right
  obtain ⟨a, k, ha, has, hBa, haN, hah, hLa⟩ := hCount L n hL
  have hv := hh.1.1
  have hj := emittedAt_lt_length hv hc
  have htime : evtTime r j = r.2.cutTime (j + 1) := by
    simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hj]
  have hmono : Monotone (slotStart r) := fun _ _ hab =>
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hab) (by linarith only [r.1.ΔAC_pos])
  exact olderFast_statusFinal_of_seed hh hwindow hB hpos (hmono hw)
    (by linarith only [hmono (hBa.trans haN), r.1.ΔAC_pos]) hc
    ((hmono (show s₀ ≤ c.slot by omega)).trans (htime.symm ▸ (emittedAt_time hv hc).1))
    (htime ▸ hjz.trans hz) hab
    (olderFast_seed_comparable hh hnet hb hwindow hg hNb hB hw hpos hHeads ha hah hBa haN hLa)
    hq hqe hmem

/-- A source on the window-height line can itself be the frozen viable head for its status.
Only a FULL source needs the separate pre-freeze payload evidence. -/
theorem windowStatus_domain_at_viableHead {lo hi : Time} {M : Nat} {top : Prop}
    {J P : Beacon (Fintype.card V)} (hh : CleanRun r) (hW : FrameWindow r lo hi M top J)
    (hL : LineHeight r lo hi M top J P)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {v : V} {j k : Nat} {q : Tally (Fintype.card V)} {c : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) (hqe : q.emittedHead = some c)
    (hHon : r.2.point.HonestAt v (evtTime r j)) (hlo : lo ≤ evtTime r j) (hhi : evtTime r j ≤ hi)
    (hkj : k ≤ j) (hPk : P ∈ (Reads.atCut r v k).node.fg.tree)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r v j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) {status : Status} :
    let sp := Family.params (Reads.atCut r v j)
    let f := freeze sp (sp.slot q.time)
    r.2.cutTime k < f →
    (status = .full → ReadyPayload (eraseBlock P) A.holds A.sampled id ∧
      A.targetStamp ⟨P.root, .full⟩ < ETime.of f ∧
      AC.freshFullReady sp A q.frame (sp.slot q.time) ⟨P.root, .full⟩) →
    ∀ a d, (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) → d ⟨P.root, status⟩ := by
  intro sp f hk hFull a d hd
  obtain ⟨p, -, hframe, hV⟩ := fgAtCast_of_frameWindow hh.1 hW hh hL hmargin hq hqe hHon hlo hhi
  have hP := (fgBeforeCall_tree_bounds (r := r) v j p).1 (fg_blocks_mono hh.1 v hkj hPk)
  obtain ⟨hViable, -, hFP, -⟩ := hV hP
  have hPt : eraseBlock P ∈ q.frame.tree := hframe ▸ ⟨P, ⟨hP, hFP⟩, rfl⟩
  have hPh : eraseBlock P ∈ q.frame.viableHeads := hframe ▸ ⟨P, ⟨hP, hFP, hViable⟩, rfl⟩
  have hFP' : q.frame.Anc q.frame.F (eraseBlock P) := by
    rw [hframe]
    exact anc_erase (Goldilocks.Anc.restrict .refl hFP)
  have hj := (head_cast_sends hh.1 hq hqe).1.2.1
  have hStamp := cast_pending_stamp_of_early_cut hh.1 hj hkj hPk hk hKeep
  have hS : eraseBlock P ∈ {C ∈ q.frame.tree |
      A.targetStamp ⟨C.root, .pending⟩ < ETime.of f ∨
        ∃ D ∈ q.frame.tree, D.slot = sp.slot q.time ∧ q.frame.Anc C D} :=
    ⟨hPt, Or.inl hStamp⟩
  classical
  unfold AC.walk at hd
  simp only [List.head?_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨-, rfl⟩ := hd
  refine ⟨Or.inl ⟨?_, ?_⟩, Or.inr (Or.inr (Or.inl ?_))⟩
  · split
    · exact ⟨eraseBlock P, ⟨hPt, hFP', _, hPt, hPh, .refl⟩, rfl,
        Or.inr ⟨fun h => (hFull h).1, Or.inl hPh⟩⟩
    · exact ⟨eraseBlock P, ⟨hS, hFP', _, hS, hPh, .refl⟩, rfl,
        Or.inr ⟨fun h => (hFull h).1, Or.inl hPh⟩⟩
  · by_cases hf : status = .full
    · subst status
      exact Or.inr (Or.inr (Or.inl (hFull rfl).2.1))
    · exact Or.inr (Or.inl hf)
  · intro C hC hCs hEq
    have hf : status = .full := (Node.mk.inj hEq).2
    subst status
    exact (hFull rfl).2.2 C hC hCs hEq

/-- Below a frozen seed, the source already has a viable status-binding continuation. The
line's acceptance supplies the FULL checks, so no separate FULL relay is needed here. -/
theorem windowStatus_domain_below_seed {lo hi : Time} {M : Nat} {top : Prop}
    {J B : Beacon (Fintype.card V)} (hh : CleanRun r) (hW : FrameWindow r lo hi M top J)
    (hL : LineHeight r lo hi M top J B)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {v : V} {j k : Nat} {q : Tally (Fintype.card V)} {c : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) (hqe : q.emittedHead = some c)
    (hHon : r.2.point.HonestAt v (evtTime r j)) (hlo : lo ≤ evtTime r j) (hhi : evtTime r j ≤ hi)
    (hkj : k ≤ j) (hBk : B ∈ (Reads.atCut r v k).node.fg.tree) (hs : 0 < c.slot)
    (hBs : B.slot < c.slot) {x : Node} (hx : ∃ P ∈ q.frame.tree, P.root = x.root)
    (hBx : RunExtends r x ⟨B.root, .pending⟩)
    (hk : r.2.cutTime k < 4 * r.1.ΔAC * (c.slot - 1 : Nat) + 3 * r.1.ΔAC) :
    ∀ a d, q.walkDomain = some (a, d) → d x := by
  obtain ⟨p, -, hframe, hV⟩ := fgAtCast_of_frameWindow hh.1 hW hh hL hmargin hq hqe hHon hlo hhi
  have hB := (fgBeforeCall_tree_bounds (r := r) v j p).1 (fg_blocks_mono hh.1 v hkj hBk)
  obtain ⟨-, -, hFB, -⟩ := hV hB
  have hr := reachable_fgBeforeCall (r := r) v j p
  have hj := (head_cast_sends hh.1 hq hqe).1.2.1
  have hsub := fgBeforeCall_honestBlocks hh.1 (p := p) hj hHon
  have hxf : Extends q.frame x ⟨B.root, .pending⟩ := by
    rw [hframe] at hx ⊢
    exact frame_extends_of_runExtends (honestBlocks_coherent hh).1 hr hsub hx
      ⟨eraseBlock B, ⟨B, ⟨hB, hFB⟩, rfl⟩, rfl⟩ hBx
  obtain ⟨-, -, -, -, -, -, -, hAnch⟩ := castFrame_facts hh.1 hq hqe
  obtain ⟨A, hA⟩ := castState_of_tally hh.1 hq hqe
  obtain ⟨⟨-, hBlocks, hEnv, hObs⟩, -, -, -, -, -, hWalk, -⟩ := castState_iff.mp hA
  intro a d hd
  refine slowCarry_domain_of_frameWindow hh hW hL hmargin hq hqe hHon hlo hhi hkj hBk hs
    hBs hBlocks hEnv hObs ?_ a d ?_ x (hAnch x hx) hxf
  · rw [(cast_times hh.1 hq hqe hs).2.1]; exact hk
  · unfold WalkInput at hWalk
    rw [hWalk]; exact hd

/-- The status walk domain in a frame window: compare the source with the seed using its
counted ballot, then relay the appropriate line. Only the viable-head case needs the
source's own FULL payload receipts. -/
theorem windowStatusDomain_of_seed {g b z : Time} {s₀ N M : Nat} {top : Prop}
    {J B : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b) (hz : z ≤ slotStart r N + 2 * r.1.ΔAC)
    {i : Nat} (hB : HonestProposal r i B) (hpos : 0 < B.slot)
    (hw : s₀ ≤ B.slot) (hHeads : HeadsTargetProposal r B)
    {Q : Lock → Nat → Prop} (hCount : ∀ L n, Q L n → ∃ a k, EmittedAt r a k ∧
      a.slot = L.slot ∧ B.slot ≤ a.slot ∧ a.slot ≤ N ∧
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon ∧ RunExtends r L.target a.target)
    (hFull : ∀ L n, Q L n → L.target.status = .full → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot < c.slot →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        ∀ P ∈ q.frame.tree, P.root = L.target.root →
        let A := (Reads.atCut r (r.2.key c.signer) j).node.ac
        let f : Time := 4 * r.1.ΔAC * (c.slot - 1 : Nat) + 3 * r.1.ΔAC
        ∃ E : Envelope (Fintype.card V), E.Binds P id ∧
          (∃ u < f, (E, u) ∈ A.envelopes) ∧
          ∃ ρ < f, (⟨E.slot, E.root, E.payload⟩, ρ) ∈ A.observations) :
    StatusDomainInput r Q z := by
  refine statusDomainInput_iff.mpr fun L n hL hst c j hc hjz hlt _ _ q hq hqe hx a d hd => ?_
  have hv := hh.1.1
  have hnc := hh.1.2
  have hcoh := honestBlocks_coherent hh.1
  have hΔ := r.1.ΔAC_pos
  have hmono : Monotone (slotStart r) := fun _ _ hab =>
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hab) (by linarith only [hΔ])
  obtain ⟨u, k, hu, hus, hBu, huN, huh, hLu⟩ := hCount L n hL
  obtain ⟨qc, hqc, hqce, hch⟩ := emittedAt_iff.mp hc
  have hjh : r.2.point.HonestAt (r.2.key c.signer) (evtTime r j) := by
    rw [(head_cast_sends hv hqc hqce).2.1]; exact hch
  have hjl := emittedAt_lt_length hv hc
  have hjz' : evtTime r j ≤ z := hjz
  have hjlo := (hmono (show s₀ ≤ c.slot by omega)).trans (head_cast_sends hv hq hqe).2.2.1
  have hjhi := hjz'.trans hz
  have hgs : g ≤ 4 * r.1.ΔAC * (c.slot - 1 : Nat) := by
    have h := hmono (show s₀ ≤ c.slot - 1 by omega)
    simp only [slotStart] at h hg
    linarith only [h, hg, le_max_left g 0, hΔ]
  have hBlo := hmono hw
  have hBhi : slotStart r B.slot ≤ slotStart r N + 2 * r.1.ΔAC := by
    have := hmono (hBu.trans huN); linarith only [this, hΔ]
  have hheight := proposal_lineHeight hW hh hB hBlo hBhi
  have hmargin := horizon_faults_below_intersection hh.2.2.2.1.1
  obtain ⟨p, e, _, he, -, -, hfr⟩ := cast_call_store hv hq hqe
  have hp := (List.getElem?_eq_some_iff.mp he).1
  let st := fgBeforeCall r (r.2.key c.signer) j p
  have hsub : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hjl hjh
  have hpre : Anc (HonestBlocks r) (Reads.atCut r (r.2.key c.signer) j).node.fg.F st.F := by
    have h := (fgBeforeCall_mono (r := r) (r.2.key c.signer) j (Nat.zero_le p)).2
    have h0 : fgBeforeCall r (r.2.key c.signer) j 0 =
        (Reads.atCut r (r.2.key c.signer) j).node.fg := by simp [fgBeforeCall]
    rw [h0] at h
    exact h.mono hsub
  have hFB := hpre.trans (proposal_floor_of_window hW hh hB hBlo hBhi hp hjh hjlo hjhi)
  have relay {P : Beacon (Fintype.card V)} {m : Nat} (hm : m < c.slot)
      (hP : ∃ w k, k ≤ r.2.events.length ∧ r.2.point.HonestAt w (r.2.cutTime k) ∧
        P ∈ (Reads.atCut r w k).node.fg.tree ∧ r.2.cutTime k ≤ 4 * r.1.ΔAC * m + r.1.ΔAC)
      (hFP : Anc (HonestBlocks r) (Reads.atCut r (r.2.key c.signer) j).node.fg.F P) :=
    line_stored_before_cast_freeze hv hnet hjh (hjhi.trans hNb) hq hqe hgs hm hP hFP
  rcases nodesComparable_iff.mp
      (olderFast_seed_comparable hh hnet hb hW hg hNb hB hw hpos hHeads hu huh hBu huN hLu)
    with hLB | hBL
  · obtain ⟨_, _, he', -⟩ := proposal_call_logged hB.1 hpos
    have hi := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he').1).1
    have hit : evtTime r i = slotStart r B.slot := by
      simp [evtTime, Model.Run.cutTime, hB.1.1, Model.Event.time, slotStart]
    have hiH : r.2.point.HonestAt (r.2.key B.proposer) (r.2.cutTime (i + 1)) := fun hf =>
      hB.2 (r.2.point.faultyAt_mono (by change evtTime r i ≤ _; rw [hit]; linarith only [hΔ]) hf)
    obtain ⟨k', hkj, hBk, hkt⟩ := relay (show B.slot < c.slot by omega)
      ⟨_, i + 1, by omega, hiH, accept_tree hv (proposal_own_accept hv hnc hB hpos).1,
        by change evtTime r i ≤ _; rw [hit]; dsimp [slotStart]; linarith only [hΔ]⟩ hFB
    exact windowStatus_domain_below_seed hh.1 hW hheight hmargin hq hqe hjh hjlo hjhi hkj hBk
      (by omega) (by omega) hx hLB hkt a d hd
  · obtain ⟨F, -, hBL⟩ := runExtends_iff.mp hBL
    have hBH := honestProposal_mem_honestBlocks hv hnc hB hpos
    obtain ⟨P, hP, hPr, hBP⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hcoh.1 hBH hBL
    obtain ⟨F', -, hLu'⟩ := runExtends_iff.mp hLu
    have hLtarget : L.target = ⟨P.root, L.target.status⟩ := by rw [hPr]
    rw [hLtarget] at hLu'
    obtain ⟨U, hU, hUr, hPU⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F', ∅⟩) hcoh.1 hP hLu'
    obtain ⟨qu, hqu, hque, hquh⟩ := emittedAt_iff.mp hu
    have huk := emittedAt_lt_length hv hu
    have huh' : r.2.point.HonestAt (r.2.key u.signer) (r.2.cutTime (k + 1)) := by
      change r.2.point.HonestAt _ (evtTime r k)
      rw [(head_cast_sends hv hqu hque).2.1]; exact hquh
    have hsubu := store_subset_honestBlocks hv huk huh'
    obtain ⟨U', hU', hU'r⟩ := emitted_target_held hv hqu hque
    have hUeq := hcoh.1 hU (hsubu hU') (hUr.trans hU'r.symm)
    subst U'
    have hPUs := store_anc_of_honest_anc hcoh hsubu hPU hU'
    have hPk := anc_stored hv _ (le_refl (k + 1)) hU' hPUs
    obtain ⟨k', hkj, hPk', hkt⟩ := relay (show u.slot < c.slot by omega)
      ⟨_, k + 1, huk, huh', hPk, (emittedAt_time hv hu).2⟩ (hFB.trans hBP)
    have hheightP : LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J P := by
      rw [lineHeight_iff] at hheight ⊢
      intro y m t ht hy hlow hhigh hPm
      have hr := reachable_fgBeforeCall (r := r) y m t
      have hsubm := fgBeforeCall_honestBlocks hv (p := t) (isCall_of_log_index ht).1 hy
      have hBPs := ProtocolBlocks.anc_of_anc_universe hr hcoh hsubm hBP hPm
      have hBm := anc_mem_left hBPs hPm
      obtain ⟨h1, h2⟩ := hheight y m t ht hy hlow hhigh hBm
      have hle := Goldilocks.Healing.h_le_of_store_anc hr hBPs
      exact ⟨h1.trans hle, fun ht hEq => (h2 ht (by omega)).trans hBP⟩
    have hPs : P.slot < u.slot := by
      have hTS := honestTargetSlot_of_run hv hnc
      rcases root_or_slot_lt hcoh.1 hLu' (Φ := ⟨HonestBlocks r, F', ∅⟩) hP rfl with
        ⟨hr, hpend | he⟩ | ⟨D, hD, hDr, hlt⟩
      · exact (hst hpend).elim
      · obtain ⟨h1, h2⟩ := honestTargetSlot_iff.mp hTS u k hu P hP hr.symm
        exact lt_of_le_of_ne h1 fun hEq => hst ((congrArg Node.status he).trans (h2 hEq))
      · exact hlt.trans_le (honestTargetSlot_iff.mp hTS u k hu D hD hDr).1
    obtain ⟨A, hA⟩ := castState_of_tally hv hq hqe
    obtain ⟨⟨-, hKeep, hEnv, hObs⟩, -, -, -, -, -, hWalk, -⟩ := castState_iff.mp hA
    have hs : 0 < c.slot := by omega
    have hfreeze := (cast_times hv hq hqe hs).2.1
    obtain ⟨p', -, hframe, hV⟩ := fgAtCast_of_frameWindow hv hW hh.1 hheightP hmargin
      hq hqe hjh hjlo hjhi
    have hPin := (fgBeforeCall_tree_bounds (r := r) _ j p').1 (fg_blocks_mono hv _ hkj hPk')
    have hPt : eraseBlock P ∈ q.frame.tree := hframe ▸ ⟨P, ⟨hPin, (hV hPin).2.2.1⟩, rfl⟩
    have hkt' := hkt.trans_eq hfreeze.symm
    rw [hLtarget]
    refine windowStatus_domain_at_viableHead hh.1 hW hheightP hmargin hq hqe hjh hjlo hjhi
      hkj hPk' hKeep hkt' ?_ a d ?_
    · intro hf
      obtain ⟨E, hEb, ⟨t, htf, ht⟩, ρ, -, hρ⟩ :=
        hFull L n hL hf c j hc hjz hlt q hq hqe _ hPt hPr
      obtain ⟨w, hw, hwB⟩ := block_entry_of_early_cut hv hjl hkj hPk'
      have hwA : (eraseBlock P, w) ∈ A.blocks := by
        rcases hKeep _ hwB with h | h
        · exact h
        · rwa [blocks_erased hv _ j _ hwB] at h
      have htA := hEnv _ ht
      refine ⟨⟨E, ⟨t, htA⟩, hEb, ρ, hObs _ hρ⟩, ?_, ?_⟩
      · simp only [State.targetStamp, ↓reduceIte, max_lt_iff]
        exact ⟨stamp_lt_of_entry hwA rfl (hw.trans_lt hkt'),
          stamp_lt_of_entry htA ⟨_, w, hwA, rfl, hEb⟩ (htf.trans_eq hfreeze.symm)⟩
      · intro C hC hCs hEq
        obtain ⟨-, -, -, -, -, hinj, -⟩ := walkInput_of_head_cast r hv hq hqe
        have hCP : C = eraseBlock P := hinj hC hPt (congrArg Node.root hEq).symm
        rw [hCP, (cast_times hv hq hqe hs).1] at hCs
        change P.slot + 1 = c.slot at hCs
        omega
    · unfold WalkInput at hWalk
      rw [hWalk]; exact hd

/-- At an honest warm proposal, the actual proposal frame has the fast-lock beacon on its
viable prefix, or its finalized floor descends from that beacon. This is a beacon split only. -/
theorem olderFast_proposalFrame_split {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hwindow : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQN : Q.slot ≤ N)
    {l : Lock} {n : Nat} (hl : HonestFastLock r s₀ l n)
    (hbefore : r.2.cutTime n < slotStart r Q.slot) (hgap : l.slot + 2 ≤ Q.slot)
    {q : Nat} {e : LogEntry (Family.params (Reads.atCut r (r.2.key Q.proposer) i))} {ℓ}
    (he : (eventLog r (r.2.key Q.proposer) i)[q]? = some e) (hcut : e.cut = .ac ℓ) :
    ∃ P ∈ HonestBlocks r, P.root = l.target.root ∧
      (Anc (HonestBlocks r) P ℓ.frame.F ∨ P ∈ ℓ.frame.viableTree ℓ.frame.tree) := by
  have ht : evtTime r i = slotStart r Q.slot := by
    simp [evtTime, Model.Run.cutTime, hQ.1.1, Model.Event.time, slotStart]
  have hw : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [ht]; linarith only [r.1.ΔAC_pos]) hf)
  have hm : Monotone (slotStart r) := fun _ _ hab =>
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hab) (by linarith only [r.1.ΔAC_pos])
  rw [acCall_frame_eq_replay he hcut]
  exact olderFastLock_floor_or_viable_prefix hh hnet hb hwindow hg hNb hl
    (List.getElem?_eq_some_iff.mp he).1 hw (ht.symm ▸ hbefore) (ht.symm ▸ hm hgap)
    (ht.trans_le (hm hQN))

end Consensus.EpbsGoldilocks

end
