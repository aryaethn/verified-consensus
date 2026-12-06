module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastRoot
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotStore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt

/-! # The single-cast step of the Sleepy next-slot carry

The cast frame's root extends the caster's finalized block at the start of the event
(`castFrame_root_above_cut`): the cast reads the frame of the FG store replayed to its log index
(`acCall_frame_eq_replay`), whose finalized block only moves up within the event
(`finalized_anc_fgBeforeCall`). The recorded cast anchor is comparable with a node `b` of the cast
frame when every event before the cast's event and every confirmation of a tally appended in the
event before the cast tally is compatible with `b` (`nextSlot_cast_anchor`): the walk input's locks
are event-start locks moved down, anchored at the event's start (`locksAnchored`), or below such a
confirmation (`walkInput_of_head_cast_lock_order`). These compose into the single-cast step
(`nextSlot_cast_step`): an honest slot-`(s + 1)` HEAD of a run where every causally earlier
confirmation is compatible with a held slot-`s` proposal targets a node above the proposal. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The cast frame's root extends the event-start finalized block.** -/
theorem castFrame_root_above_cut (clean : CleanRun r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) :
    RunExtends r ⟨(Reads.atCut r v j).node.fg.F.root, .pending⟩ ⟨q.frame.F.root, .pending⟩ := by
  have hv := clean.1
  obtain ⟨qs, hqs, hall⟩ := Family.tallies_event_frame hv v j
  have hq' : q ∈ qs := by
    simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
      List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
    exact List.mem_reverse.mp hq
  obtain ⟨e, he, ℓ, hc, -, hfr⟩ := hall q hq' a ha
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  have hfe := acCall_frame_eq_replay hp hc
  have hplen : p ≤ (eventLog r v j).length := (List.getElem?_eq_some_iff.mp hp).1.le
  have hcut : HonestCut r v (j + 1) := ⟨hjl, hvh⟩
  have hsub : ∀ k ≤ p, (fgBeforeCall r v j k).tree ⊆ HonestBlocks r := fun k _ _ hX =>
    honestBlocks_of_cut hv hcut ((fgBeforeCall_sub_atCut (Nat.lt_succ_self j)).1 hX)
  have hanc := finalized_anc_fgBeforeCall hplen hsub
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1
  have hFj : (Reads.atCut r v j).node.fg.F ∈ HonestBlocks r :=
    hsub 0 (Nat.zero_le _) (by
      simp only [fgBeforeCall, List.take_zero, List.foldl_nil]
      exact (Goldilocks.Store.cache_invariants _ _ _ _ hR).1)
  have h := runExtends_pending_of_anc
    (honestChildBinds_iff.mpr (honestChildBinds_of_run hv clean.2)) hFj hanc .pending
  rw [hfr, hfe]
  exact h

/-- **The recorded cast anchor is comparable with `b`** under the causal compatibility premises:
events before the cast's event (`hPa`) and confirmations of tallies appended in the event before
the cast tally (`hPb`). -/
theorem nextSlot_cast_anchor (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon)
    (hfr : AnchoredFrames r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {aq : Node} {dq : Node → Prop} (hqd : q.walkDomain = some (aq, dq)) {b : Node}
    (hbΦ : ∃ X ∈ q.frame.tree, X.root = b.root)
    (hFb : Extends q.frame ⟨q.frame.F.root, .pending⟩ b)
    (hgb : RunExtends r ⟨ep.genesisRoot, .pending⟩ b)
    (hPa : ∀ x, EventWithin r j x → CompatibleNodes r x b)
    (hPb : ∀ (i i' : Nat) (q' : Tally (Fintype.card V)) (x : Node),
      (Reads.talliesAt r v j)[i]? = some q → (Reads.talliesAt r v j)[i']? = some q' → i' < i →
      Compat.Confirms (Family.params (Reads.atCut r v j)) q' x → CompatibleNodes r x b) :
    Extends q.frame aq b ∨ Extends q.frame b aq := by
  have hv := hrun.1.1
  have hnc := hrun.1.2
  obtain ⟨A, i, hi, hWI, -, hlocks⟩ := walkInput_of_head_cast_lock_order r hv hq ha
  obtain ⟨-, -, -, -, -, hinj, -⟩ := walkInput_of_head_cast r hv hq ha
  have hcut1 : HonestCut r v (j + 1) := ⟨hjl, hvh⟩
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hcut : HonestCut r v j := ⟨hjl.le, fun hf => hvh (r.2.point.faultyAt_mono
    (hlaws.cutTime_mono j (j + 1) (Nat.le_succ j) hjl) hf)⟩
  have hsub : (Reads.atCut r v (j + 1)).node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => honestBlocks_of_cut hv hcut1 h
  have hR1 := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1
  have hFh : (Reads.atCut r v (j + 1)).node.fg.F ∈ HonestBlocks r :=
    hsub (Goldilocks.Store.cache_invariants _ _ _ _ hR1).1
  -- below something compatible with `b`
  have below : ∀ {y z : Node}, RunExtends r y z → CompatibleNodes r z b →
      NodesComparable r y b := by
    intro y z hyz hz
    rcases hz with hzb | hbz
    · exact nodesComparable_iff.mpr (Or.inl (runExtends_trans hyz hzb))
    · exact nodesComparable_of_common hv hnc hyz hbz
  refine walk_anchor_comparable hWI hqd hinj hFb (fun l hl _ hroot => ?_)
  have hrun_cmp : NodesComparable r l.target b := by
    rcases hlocks l hl with ⟨l₀, hl₀, -, -, -, hext⟩ | ⟨i', q', hq', hi', -, -, ⟨x, hconf, hext⟩, -⟩
    · have hl0 := runExtends_of_local hsub hFh hext
      rcases locksAnchored r hrun hsvc hfr v j hcut l₀ hl₀ with hg | ⟨x, hx, hlx⟩
      · rw [hg] at hl0
        exact nodesComparable_iff.mpr (Or.inl (runExtends_trans hl0 hgb))
      · exact below (runExtends_trans hl0 hlx) (hPa x hx)
    · exact below (runExtends_of_local hsub hFh hext) (hPb i i' q' x hi hq' hi' hconf)
  rcases nodesComparable_iff.mp hrun_cmp with h | h
  · exact Or.inr (castFrame_extends_of_run hrun.1 hjl hvh hq ha hroot hbΦ h)
  · exact Or.inl (castFrame_extends_of_run hrun.1 hjl hvh hq ha hbΦ hroot h)

/-- Run ancestry between PENDING nodes of honest blocks is honest beacon ancestry. -/
private theorem honest_anc_of_runExtends' (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Y Z : Beacon (Fintype.card V)}
    (hY : Y ∈ HonestBlocks r) (hZ : Z ∈ HonestBlocks r)
    (h : RunExtends r ⟨Y.root, .pending⟩ ⟨Z.root, .pending⟩) :
    Goldilocks.Anc (HonestBlocks r) Y Z := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨G, -, hext⟩ := runExtends_iff.mp h
  obtain ⟨C, hC, hCr, hYC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hinj hY hext
  obtain rfl : C = Z := hinj hC hZ hCr
  exact hYC

/-- **The single-cast step of the Sleepy next-slot carry.** Let `B` be an honest proposal of slot
`s`, its proposer honest one delay after its slot start, and an honest slot-`(s + 1)` HEAD `a`
be cast with tally `q` at event `j`. Given C-inv's majority interface for `⟨B, PENDING⟩` in the
cast's view, and the causal compatibility premises: every event before `j` (`hPa`) and every
confirmation of a tally appended in event `j` before the cast tally (`hPb`) is compatible with
`⟨B, PENDING⟩`, the HEAD targets a node above `⟨B, PENDING⟩`. -/
theorem nextSlot_cast_step (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon)
    (hfr : AnchoredFrames r) {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    (hgb : RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨B.root, .pending⟩)
    {v : V} {j : Nat} (hjl : j < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) (has : a.slot = B.slot + 1)
    (hMaj : ∃ H K : Finset (Fin (Fintype.card V)), H ⊆ K ∧ q.heads.participants ⊆ K ∧
      K.card < 2 * H.card ∧
      ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
        Extends q.frame ⟨B.root, .pending⟩ c.target ∧ ∀ c' ∈ q.heads.held, c'.signer = k → c' = c)
    (hPa : ∀ x, EventWithin r j x → CompatibleNodes r x ⟨B.root, .pending⟩)
    (hPb : ∀ (i i' : Nat) (q' : Tally (Fintype.card V)) (x : Node),
      (Reads.talliesAt r v j)[i]? = some q → (Reads.talliesAt r v j)[i']? = some q' → i' < i →
      Compat.Confirms (Family.params (Reads.atCut r v j)) q' x →
      CompatibleNodes r x ⟨B.root, .pending⟩) :
    RunExtends r ⟨B.root, .pending⟩ a.target := by
  have hv := hrun.1.1
  have hnc := hrun.1.2
  have hΔ := r.1.ΔAC_pos
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  -- the proposal is an honest block, held by its proposer at its slot start
  have hHP : HonestProposal r i B := by
    refine ⟨hB, ?_⟩
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
    rw [← hB.evtTime_eq]
    exact hhold
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hB.1).1
  have hPcut : HonestCut r (r.2.key B.proposer) (i + 1) :=
    ⟨hil, fun hf => hhold (r.2.faultyAt_mono
      (show evtTime r i ≤ evtTime r i + r.1.ΔAC by linarith) hf)⟩
  have hBi := proposal_held_after hv hnc hHP hB.slot_pos
  have hBh := honestBlocks_of_cut hv hPcut hBi
  -- the actual cast and its frame
  obtain ⟨A, -, -, -, -, -, hinj, hWI, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq ha
  obtain ⟨aq, dq, hqd⟩ := recorded_domain_exists hWI
  obtain ⟨st, hr, hbt, hf, -, -, -, -, -⟩ := Family.castStore_in_cut hq ha
  have hFm : q.frame.F ∈ q.frame.tree := hf ▸ AC.erase_F_mem hr
  have hanch : ∀ y : Node, (∃ X ∈ q.frame.tree, X.root = y.root) →
      Extends q.frame ⟨q.frame.F.root, .pending⟩ y := by
    rw [hf]; exact AC.erase_anchored hbt
  rcases nodesComparable_iff.mp (castRoot_comparable hrun hjl hvh hq ha hBh hPa hgb) with
    hFB | hBF
  · -- the proposal is above the cast frame's root
    obtain ⟨H, K, hHK, hPK, hMK, hVotes⟩ := hMaj
    have hFj := runExtends_trans (castFrame_root_above_cut hrun.1 hjl hvh hq ha) hFB
    have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1
    have hcut : HonestCut r v j := ⟨hjl.le, fun hf' => hvh (r.2.point.faultyAt_mono
      (hlaws.cutTime_mono j (j + 1) (Nat.le_succ j) hjl) hf')⟩
    have hFjh : (Reads.atCut r v j).node.fg.F ∈ HonestBlocks r :=
      honestBlocks_of_cut hv hcut (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
    have hFb := honest_anc_of_runExtends' hv hnc hFjh hBh hFj
    have hct : r.2.cutTime (i + 1) = 4 * r.1.ΔAC * B.slot := hB.evtTime_eq
    obtain ⟨k, hkj, hBk, hkf⟩ := cast_line_stored_svc hv hsvc hvh hq ha (b₀ := r.2.horizon)
      (by
        have hjt := (head_cast_sends hv hq ha).2.2.1
        have hjh : evtTime r j ≤ r.2.horizon := hlaws.cutTime_le_horizon (j + 1) hjl
        have hs : ((a.slot - 1 : Nat) : Time) + 1 = a.slot := by
          have : a.slot - 1 + 1 = a.slot := by omega
          exact_mod_cast this
        nlinarith)
      (l := B.slot) (by omega) ⟨_, i + 1, hil, hPcut.2, hBi, by rw [hct]; linarith⟩ hFb
    obtain ⟨hBx, W, hW, hWv, hBW⟩ := cast_proposal_viable hrun hjl hvh hq ha hPa hgb hkj hBk hFB
    have hcmp := nextSlot_cast_anchor hrun hsvc hfr hjl hvh hq ha hqd (b := ⟨B.root, .pending⟩)
      ⟨eraseBlock B, hBx, rfl⟩ (hanch _ ⟨eraseBlock B, hBx, rfl⟩) hgb hPa hPb
    have hext := nextSlot_cast_above hv hq ha hqd hkj hBk hkf hBx rfl (by rw [has]; rfl)
      (by omega) hcmp H K hHK hPK hMK hVotes hW hWv hBW
    exact nextSlot_cast_above_run hv hjl hvh hq ha ⟨eraseBlock B, hBx, rfl⟩ hext
  · -- the proposal is below the cast frame's root, which every emitted target extends
    obtain ⟨T, hT, hTr⟩ := tryHead_target_root A q.frame q.time self hFm e he a hem
    have hFt := nextSlot_cast_above_run hv hjl hvh hq ha ⟨q.frame.F, hFm, rfl⟩
      (hanch a.target ⟨T, hT, hTr⟩)
    exact runExtends_trans hBF hFt

end Consensus.EpbsGoldilocks

end
