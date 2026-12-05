module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.GapCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.OlderHeadRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadsTargetAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # report_follow's heads supplier: the older FULL readiness in the window

At an honest deadline cast of a warm honest proposal `Q` in a frame window, the older readiness
conjunct of `heads_target_proposal_of_window` (item 10): a cast-frame split `C` of slot below `k`
on `Q`'s line passing `OlderFullWins` is ready at `Q`'s proposal read. From an earlier warm honest
proposal `L` with `HeadsTargetProposal r L` on `Q`'s line (`WarmLine`): when `C`'s parent is not
viable at the cast, `C` is at or below `L` (`L` is viable at the cast by its admission height, and
viability rises along ancestry), so the honest slot-`k` seats are above `C`
(`gapBallotsAbove_of_frameWindow`, `NextBallotsAbove.of_anc`), and `olderFull_proposalReady`
applies. -/

public section

namespace Consensus.EpbsGoldilocks

open Family Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- FG viability rises along ancestry in a reachable store. -/
private theorem isViable_of_anc {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Goldilocks.Store P ACP} (hr : st.Reachable acp₀) {X Y : Goldilocks.NodeBlock P ACP}
    (hX : st.IsViable X) (hXY : st.Anc X Y) : st.IsViable Y := by
  have hh := Goldilocks.Healing.h_le_of_store_anc hr hXY
  rcases hX with h | ⟨h1, h2⟩
  · exact Or.inl (h.trans hh)
  · by_cases hY : st.hmax ≤ (st.σ Y.root).h
    · exact Or.inl hY
    · exact Or.inr ⟨by omega, h2.imp id fun hJ => hJ.trans hXY⟩

/-- **A split whose parent is not viable at a window cast is at or below a warm honest proposal
on its line.** For an honest proposal `L` of the window (`s₀ ≤ L.slot`) and an honest cast of a
later slot up to `N`, an honest block `C` in the cast frame sharing a descendant `Q` with `L`
among the honest blocks is at or below `L` when its parent is not viable in the cast frame: `L`
is a viable head of the cast's store (`gap_cast_window_line`), so a parent at or above `L` would
be viable too (`isViable_of_anc`). -/
theorem below_warm_of_not_parentViable {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {L : Beacon (Fintype.card V)} (hL : HonestProposal r i L) (hs : s₀ ≤ L.slot)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) (hLa : L.slot < a.slot)
    (haN : a.slot ≤ N) (hy : r.2.point.HonestAt v (evtTime r j))
    {C Q : Beacon (Fintype.card V)} (hC : C ∈ HonestBlocks r) (hCq : eraseBlock C ∈ q.frame.tree)
    (hCQ : Goldilocks.Anc (HonestBlocks r) C Q) (hLQ : Goldilocks.Anc (HonestBlocks r) L Q)
    (hpv : ¬ ForkChoice.parentViable q.frame (eraseBlock C)) :
    Goldilocks.Anc (HonestBlocks r) C L := by
  have hv := hh.1.1
  have hnc := hh.1.2
  obtain ⟨-, -, -, -, m, hf, hLV⟩ := gap_cast_window_line hh hnet hW hg hNb hL hs hq ha hLa haN hy
  have hr := reachable_fgBeforeCall (r := r) v j m
  have hcohH : Goldilocks.Coherent (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).mono honestBlocks_subset_held
  have hinj := hcohH.1
  have hjl : j < r.2.events.length := (head_cast_sends hv hq ha).1.2.1
  have hsub : (fgBeforeCall r v j m).tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hjl hy
  rcases anc_comparable_of_common hinj hCQ hLQ with h | h
  · exact h
  rcases h.cases_tail with he | ⟨P₀, hLP, hPC⟩
  · subst he; exact .refl
  exfalso
  -- `C` is in the cast's store
  rw [hf] at hCq
  obtain ⟨C₁, hC₁, hC₁e⟩ := hCq
  have hre := congrArg Goldilocks.Block.root hC₁e
  have hC₁C : C₁ = C := hinj (hsub hC₁.1) hC hre
  rw [hC₁C] at hC₁
  have hPCst : (fgBeforeCall r v j m).Anc P₀ C :=
    ProtocolBlocks.anc_of_anc_universe hr hcohH hsub (.single hPC) hC₁.1
  have hP₀ : P₀ ∈ (fgBeforeCall r v j m).tree := by
    by_cases he : P₀ = C
    · exact he ▸ hC₁.1
    · exact (Goldilocks.Anc.mem hPCst he).1
  have hLP' : (fgBeforeCall r v j m).Anc L P₀ :=
    ProtocolBlocks.anc_of_anc_universe hr hcohH hsub hLP hP₀
  have hP₀V : P₀ ∈ (fgBeforeCall r v j m).toFrame.viableHeads :=
    ⟨hP₀, hLV.2.1.trans hLP', isViable_of_anc hr hLV.2.2 hLP'⟩
  exact hpv ⟨eraseBlock P₀, by rw [hf]; exact ⟨P₀, hP₀V, rfl⟩, hPC.2.2⟩

/-- **The older FULL readiness at a window deadline cast** (item 10's older conjunct of
`heads_target_proposal_of_window`). At an honest cast `h` of a warm honest proposal `Q` of slot
`k + 1 ≤ N` in the frame window, with an earlier warm honest proposal `L` (`s₀ ≤ L.slot ≤ k`),
`HeadsTargetProposal r L` and `L` below `Q` among the honest blocks (`WarmLine`): every cast-frame
split `C` on `Q`'s line of slot below `k`, bound EMPTY towards `Q` and passing `OlderFullWins`, is
ready at `Q`'s proposal read. The honest slot-`k` seats are above `L`
(`gapBallotsAbove_of_frameWindow`, or `HeadsTargetProposal` when `L.slot = k`), hence above `C`
when `C`'s parent is not viable (`below_warm_of_not_parentViable`), and
`olderFull_proposalReady` applies. -/
theorem olderReady_of_warm {g z : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNz : slotStart r N + 2 * r.1.ΔAC ≤ z)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) {k : Nat}
    (hQs : Q.slot = k + 1) (hQN : Q.slot ≤ N)
    {iL : Nat} {L : Beacon (Fintype.card V)} (hL : HonestProposal r iL L)
    (hHT : HeadsTargetProposal r L) (hsL : s₀ ≤ L.slot) (hLk : L.slot ≤ k)
    (hLQ : Goldilocks.Anc (HonestBlocks r) L Q)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh' : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (hy : r.2.point.HonestAt y q.time) {A : State (Fintype.card V)}
    (hA : CastState r y j q h A) :
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
    ∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
      Extends q.frame ⟨D.root, .pending⟩ ⟨Q.root, .pending⟩ → C.slot < k →
      OlderFullWins q.frame q.heads C → ReadyPayload C P.holds P.sampled id := by
  intro P C D hC hD hCD hDQ hCk hG
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hsig := emitted_signer_key hv hq hh'
  subst hsig
  have ha : EmittedAt r h j := emittedAt_iff.mpr ⟨q, hq, hh', hy⟩
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  obtain ⟨-, hjt, hjlo, hjhi⟩ := head_cast_sends hv hq hh'
  have hyj : r.2.point.HonestAt (r.2.key h.signer) (evtTime r j) := hjt ▸ hy
  have hcut : r.2.cutTime (j + 1) = evtTime r j := by
    simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hjl]
  have hyc : r.2.point.HonestAt (r.2.key h.signer) (r.2.cutTime (j + 1)) := hcut ▸ hyj
  have hk1 : 1 ≤ k := by omega
  have hsN : slotStart r h.slot + r.1.ΔAC ≤ z := by
    have := hmono (show h.slot ≤ N by omega); linarith only [this, hNz, hΔ]
  have hjz : r.2.cutTime (j + 1) ≤ z := by
    rw [hcut]
    have : evtTime r j ≤ slotStart r h.slot + r.1.ΔAC := hjhi
    linarith only [this, hsN]
  have hgk : g ≤ 4 * r.1.ΔAC * (k - 1 : Nat) := by
    have h1 := hmono (show s₀ ≤ k by omega)
    have h2 : slotStart r k = slotStart r (k - 1) + 4 * r.1.ΔAC := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    change g ≤ slotStart r (k - 1)
    linarith only [hg, h1, h2, le_max_left g 0]
  let _ : Nonempty V := ⟨r.2.key h.signer⟩
  have hCH : CommitteeHonestHalf r (k - 1) := committeeHonestHalf_of_healthy_gst hv hh.2.2 hgk
  have hgh : g ≤ 4 * r.1.ΔAC * (h.slot - 1 : Nat) := hgk.trans (by
    have := hmono (show k - 1 ≤ h.slot - 1 by omega); exact this)
  -- relays of the previous slot to the caster
  have hRH : RelayedHeads r (h.slot - 1) (r.2.key h.signer) j := by
    refine relayedHeads_iff.mpr ?_
    intro c i' hc hcs
    obtain ⟨qc, hqc, hqcc, hqch⟩ := emittedAt_iff.mp hc
    exact heads_relayed_at_cast hv hnet hq hh' hy (by omega) hgh (hcut ▸ hjz) _ c i' qc
      hqc hqcc hqch hcs
  have hRR : RelayedResolved r (h.slot - 1) (r.2.key h.signer) j := by
    refine relayedResolved_iff.mpr ?_
    intro c i' hc hcs T hT hTr hAnc
    obtain ⟨qc, hqc, hqcc, hqch⟩ := emittedAt_iff.mp hc
    obtain ⟨B, hB, hBr⟩ := emitted_target_held hv hqc hqcc
    have hEq := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held hT)
      (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hB⟩) (hTr.trans hBr.symm)
    exact resolved_relayed hv hnet hq hh' hy (by omega) hgh hjz hqc hqcc hqch hcs
      hB hBr (hEq ▸ hAnc)
  -- the proposer's tick facts
  have hit : evtTime r i = slotStart r Q.slot := by
    simpa only [Event.time, slotStart] using Family.evtTime_of hQ.1.1
  have hyP : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; exact le_add_of_nonneg_right hΔ.le) hf)
  have hzP : evtTime r i ≤ z := by
    rw [hit]; rw [hs] at hsN; linarith only [hsN, hΔ]
  have hkQ : slotStart r Q.slot = 4 * r.1.ΔAC * k + 4 * r.1.ΔAC := by
    simp only [slotStart, hQs, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hgP : g ≤ 4 * r.1.ΔAC * k + r.1.ΔAC := by
    have := hmono (show k - 1 ≤ k by omega)
    change g ≤ slotStart r (k - 1) at hgk
    change slotStart r (k - 1) ≤ 4 * r.1.ΔAC * k at this
    linarith only [hgk, this, hΔ]
  have hrs : ∀ k' ≤ i, RestartAt r (r.2.key Q.proposer) k' →
      evtTime r k' ≤ 4 * r.1.ΔAC * k + r.1.ΔAC := fun k' _ hR => by
    obtain ⟨t, he⟩ := Family.restart_event hv hR
    rw [Family.evtTime_of he]
    refine (restart_event_le_gst_of_healthy hv hh.2.2 (List.mem_of_getElem? he)).trans ?_
    have := hmono (show s₀ ≤ k by omega)
    change max g 0 ≤ 4 * r.1.ΔAC * k + r.1.ΔAC
    have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * k := by positivity
    exact max_le hgP (by linarith only [h0, hΔ])
  have hAwake : r.2.point.AwakeOnClosed (r.2.key Q.proposer) (4 * r.1.ΔAC * k)
      (4 * r.1.ΔAC * k + r.1.ΔAC + r.1.ΔAC) := by
    intro t hlo hhi
    have hsQ : slotStart r Q.slot + r.1.ΔAC ≤ z := hs ▸ hsN
    refine hh.2.2.2.1.2 _ t ?_ ((show t ≤ z by linarith only [hhi, hsQ, hkQ, hΔ]).trans hzH)
      (fun hf => hQ.2
      (r.2.point.faultyAt_mono (by linarith only [hhi, hkQ, hΔ]) hf))
    have h1 := hmono (show s₀ ≤ k by omega)
    change max g 0 ≤ t
    have : max g 0 ≤ 4 * r.1.ΔAC * k := by
      change max g 0 ≤ slotStart r k
      linarith only [hg, h1, hΔ]
    linarith only [this, hlo]
  obtain ⟨avail, hadm⟩ := hh.2.1
  refine olderFull_proposalReady hv hnc hadm.2.2.1 hadm.2.2.2 hh.2.2 hzH hnet hCH hgk ha hjz
    (by omega) hq hh' hy hA hRH hRR hQ.1 hQs (hs.trans hQs) hyP hzP hgP hrs hAwake hC hCk hG ?_
  -- ancestry above `C` when its parent is not viable
  intro hpv
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  obtain ⟨-, hsubq⟩ := tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hjl q hq
  obtain ⟨C₀, hC₀st, rfl⟩ := hsubq hC
  have hC₀ := store_subset_honestBlocks hv (Nat.succ_le_of_lt hjl) hyc hC₀st
  have hpos : 0 < Q.slot := by omega
  have hQH := honestProposal_mem_honestBlocks hv hnc hQ hpos
  have e1 : RefinedEdge q.frame ⟨(eraseBlock C₀).root, .pending⟩
      ⟨(eraseBlock C₀).root, .empty⟩ := ⟨eraseBlock C₀, hC, rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩
  have e2 : RefinedEdge q.frame ⟨(eraseBlock C₀).root, .empty⟩ ⟨D.root, .pending⟩ :=
    ⟨eraseBlock C₀, hC, rfl, Or.inr ⟨rfl, D, hD, rfl, hCD⟩⟩
  have hpath : Extends q.frame ⟨(eraseBlock C₀).root, .pending⟩ ⟨Q.root, .pending⟩ :=
    Relation.ReflTransGen.head e1 (Relation.ReflTransGen.head e2 hDQ)
  obtain ⟨F₀, -, hrun⟩ := runExtends_iff.mp (runExtends_of_tally hv hjl hyc hq hpath)
  obtain ⟨T, hT, hTr, hCT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F₀, ∅⟩) hinj hC₀ hrun
  obtain rfl : T = Q := hinj hT hQH hTr
  have hCL := below_warm_of_not_parentViable hh hnet hW hg hNz hL hsL hq hh'
    (show L.slot < h.slot by omega) (show h.slot ≤ N by omega) hyj hC₀ hC hCT hLQ hpv
  have hLnext : NextBallotsAbove r L.root k := by
    refine nextBallotsAbove_iff.mpr fun c jc hc hcH hseat hcs => ?_
    rcases Nat.lt_or_ge L.slot k with hlt | hge
    · exact gapBallotsAbove_of_frameWindow hh hnet hzH hW hg hNz hL hsL hHT c jc hc hcH
        (hcs ▸ hseat) (by omega) (by omega)
    · rw [headsTargetProposal_iff.mp hHT c jc hc (by omega)]
      exact ⟨L, honestProposal_mem_honestBlocks hv hnc hL (by omega), .refl⟩
  exact NextBallotsAbove.of_anc hv hnc hC₀ hCL hLnext

/-- **Named input `WarmSeed`: an honest proposal `k` slots back for every warm one.** Every warm
honest proposal `B` of the window has an honest proposal `L` of the window at least `k` slots
earlier (`s₀ ≤ L.slot`, `L.slot + k ≤ B.slot`) whose own slot's honest HEADs all target it when it
is before the warm slots (from the warm slots on, the induction supplies that). Its open parts are
the first warm proposals' line (adversarial checks §29) and an honest proposal in every `k` slots.
-/
def WarmSeed (r : (epbsSystem ep V).Run) (s₀ N : Nat) : Prop :=
  ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
    ∃ iL L, HonestProposal r iL L ∧ s₀ ≤ L.slot ∧ L.slot + ep.k ≤ B.slot ∧
      (L.slot < s₀ + 2 * ep.k → HeadsTargetProposal r L)

theorem warmSeed_iff {s₀ N : Nat} : WarmSeed r s₀ N ↔
    ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∃ iL L, HonestProposal r iL L ∧ s₀ ≤ L.slot ∧ L.slot + ep.k ≤ B.slot ∧
        (L.slot < s₀ + 2 * ep.k → HeadsTargetProposal r L) := Iff.rfl

/-- **Named input `WarmLine`: a later honest proposal of the window builds on an earlier one whose
own slot's honest HEADs all target it.** Part (i), two or more slots later, is the window
fast-lock carry's (`warmLine_of_windowFastCarry`, given a live fast lock on `L`); part (ii), the
next slot, the proposer's next-slot step. -/
def WarmLine (r : (epbsSystem ep V).Run) (s₀ N : Nat) : Prop :=
  ∀ i Q iL L, HonestProposal r i Q → HonestProposal r iL L → s₀ ≤ L.slot →
    L.slot < Q.slot → Q.slot ≤ N → HeadsTargetProposal r L →
    Goldilocks.Anc (HonestBlocks r) L Q

theorem warmLine_iff {s₀ N : Nat} : WarmLine r s₀ N ↔
    ∀ i Q iL L, HonestProposal r i Q → HonestProposal r iL L → s₀ ≤ L.slot →
      L.slot < Q.slot → Q.slot ≤ N → HeadsTargetProposal r L →
      Goldilocks.Anc (HonestBlocks r) L Q := Iff.rfl

/-- **report_follow's heads supplier** (the `heads` input of `acHealing_report_follow`, for one run
and window): every warm honest proposal's honest HEADs target it. Strong induction on the
proposal's slot through `heads_target_proposal_of_window`, whose older FULL readiness is
`olderReady_of_warm` with an earlier honest proposal from `WarmSeed`, carrying
`HeadsTargetProposal` by the induction when warm, and `WarmLine`. The assembler's other per-cast
inputs are named premises (`hfloor`, `hReady`, `hrest`, the latter without the older readiness).
-/
theorem headsTargetProposal_of_window_supply {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    (hSeed : WarmSeed r s₀ N) (hLine : WarmLine r s₀ N)
    (hfloor : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
      q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      ∀ p < (eventLog r y j).length,
        Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y j p).F B)
    (hReady : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
      q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      let L := (Reads.atCut r y j).node.ac
      ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
        (∀ x ∈ L.observations, x ∈ A.observations) →
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
          ReadyPayload C A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hrest : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
      q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      let sp := Family.params (Reads.atCut r y j)
      ∀ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 →
        p ∈ Reads.talliesAt r (r.2.key B.proposer) i → p.kind = .proposer →
        (∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads) ∧
        (∀ R ∈ q.frame.tree, B.parent = some R.root → R ∈ q.frame.viableHeads) ∧
        ScoreViewAgree p.heads q.heads ∧
        B ∈ q.frame.viableHeads ∧
        let P := eraseState (proposalRead ep r i (r.2.key B.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
        ∀ A ap aq dp dq, WalkInput sp q false A →
          CastState r y j q h A →
          (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc →
          p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
          (∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry →
            (∃ C ∈ q.frame.tree, C.root = l.target.root) →
            Extends q.frame l.target ⟨B.root, .pending⟩) ∧
          (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
            Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
            chooseStatus q.frame aq (sp.slot q.time) C q.heads
              (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
          (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
            Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
            let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
            (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
              q.heads.participants.card < 2 * score D) ∧
            ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
          (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
            chooseStatus q.frame aq (sp.slot q.time) C q.heads
              (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame ap ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
            dq ⟨C.root, .full⟩ → C.slot = k →
            directMajority C (AC.splitCount sp A q.frame (k + 1) false C) → dp ⟨C.root, .full⟩) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .full →
            Extends p.frame ap ⟨C.root, .full⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
            dq ⟨C.root, .empty⟩ → dp ⟨C.root, .empty⟩) ∧
          (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
            t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) ∧
          (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v)) :
    ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      HeadsTargetProposal r B := by
  have hΔ := r.1.ΔAC_pos
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  suffices key : ∀ n i B, B.slot = n → HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot →
      B.slot + 1 ≤ N → HeadsTargetProposal r B from fun i B => key _ i B rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i B hn hB hwarm hBN
  obtain ⟨iL, L, hL, hsL, hLBk, hLHT⟩ := hSeed i B hB hwarm hBN
  have hLB : L.slot < B.slot := by have := ep.two_le_k; omega
  have hHT : HeadsTargetProposal r L := by
    rcases Nat.lt_or_ge L.slot (s₀ + 2 * ep.k) with h | h
    · exact hLHT h
    · exact ih L.slot (by omega) iL L rfl hL h (by omega)
  have hpos : 0 < B.slot := by omega
  have hsB := hmono (show s₀ ≤ B.slot by omega)
  have hBN' := hmono (show B.slot ≤ N by omega)
  refine heads_target_proposal_of_window hh hnet hW hB hpos (by linarith only [hg, hsB])
    hsB (by linarith only [hBN', hΔ]) (by linarith only [hBN', hNb, hΔ])
    (hfloor i B hB hwarm hBN) (hReady i B hB hwarm hBN) ?_
  intro y j q h hq hh' hs ht hy sp k p hk hp hpk
  obtain ⟨h5a, h5b, hView, hBV, hRest⟩ :=
    hrest i B hB hwarm hBN y j q h hq hh' hs ht hy k p hk hp hpk
  refine ⟨h5a, h5b, hView, hBV, fun A ap aq dp dq hWI hCS hptc hpd hqd => ?_⟩
  obtain ⟨l1, l2, l3, l4, l5, l7, l8, l9⟩ := hRest A ap aq dp dq hWI hCS hptc hpd hqd
  refine ⟨l1, l2, l3, l4, l5, fun C D hC hD hCD _ hDQ _ hCk hG => ?_, l7, l8, l9⟩
  exact olderReady_of_warm hh hnet hb hW hg hNb hB hk (by omega) hL hHT hsL (by omega)
    (hLine i B iL L hB hL hsL hLB (by omega) hHT) hq hh' hs hy hCS C D hC hD hCD hDQ hCk hG

/-- **The common window seed**: from `WarmSeed` and the supplier's conclusion, every warm honest
proposal `Q` has an honest proposal `B` of the window, at least `k` slots earlier, whose own slot's
honest HEADs all target it. -/
theorem headsTargetSeed_of_warmSeed {s₀ N : Nat} (hSeed : WarmSeed r s₀ N)
    (hHT : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      HeadsTargetProposal r B)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hwarm : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N) :
    ∃ iB B, HonestProposal r iB B ∧ HeadsTargetProposal r B ∧ s₀ ≤ B.slot ∧
      B.slot + ep.k ≤ Q.slot := by
  obtain ⟨iL, L, hL, hsL, hLQ, hLHT⟩ := hSeed i Q hQ hwarm hQN
  refine ⟨iL, L, hL, ?_, hsL, hLQ⟩
  rcases Nat.lt_or_ge L.slot (s₀ + 2 * ep.k) with h | h
  · exact hLHT h
  · exact hHT iL L hL h (by omega)

end Consensus.EpbsGoldilocks

end
