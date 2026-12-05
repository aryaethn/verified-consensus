module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.GapCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastProposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Status-bearing fast-lock provenance in a frame window -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC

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
