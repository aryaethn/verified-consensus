module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReselectCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.PrefixSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Pre-freeze stamps at a restored cast

`restored_cast_origin_line_before_freeze`: at a restored cast of slot `s + 1` (caster `y`,
event `i`, entry `p`), every block of the call store below the block of the pre-stop origin
`P` has a pending stamp in the walk input before `freeze (s + 1) = ts s + 3Δ`. The origin has an
honest supporting HEAD cast by the stop (`outage_origin_supporter`) whose target block `D` is
above `P`'s block; its caster accepted `D` by then, and post-stop service relays it to `y` by
`max (sent, b₁) + Δ ≤ ts s + 2Δ` (`restored_cast_prev_deadline`). So `D`'s whole line is in `y`'s
store at a cut before the freeze, and the walk input keeps its receipts
(`cast_pending_stamp_of_early_cut`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **The pre-stop origin's line is stamped before the restored cast's freeze.** -/
theorem restored_cast_origin_line_before_freeze {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀)
    (post : PostStopService r b₁) {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) {σ : Nat} {P : Node} (origin : OriginBy r b₀ σ P)
    (floor : RunExtends r ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let y := r.2.key v.signer
    let st := fgBeforeCall r y i p
    let sp := Family.params (Reads.atCut r y i)
    ∀ Bx ∈ st.tree, Bx.root = P.root → ∀ B ∈ st.tree, st.Anc B Bx →
      A.targetStamp ⟨B.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) := by
  intro y st sp Bx hBx hBxr B hB hBBx
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨len, hy, e₀, he₀, -⟩ := honestHeadAt_iff.mp cast
  have hb₀₁ : b₀ ≤ b₁ := hout.1.2.2.1
  -- the freeze is `ts s + 3Δ`
  have hf : Goldilocks.AC.freeze sp (sp.slot q.time) = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    rw [(cast_times hv hq hqv (by omega)).2.1, slot, Nat.add_sub_cancel]
  -- the origin's honest supporting cast and its target block `D`
  obtain ⟨w, i', k', a, ha, hti', -, hPa⟩ := outage_origin_supporter hv hout pre origin
  obtain ⟨hi'l, hw, -⟩ := honestHeadAt_iff.mp ha
  obtain ⟨q₁, hq₁, ha₁, -⟩ := tally_of_honestHeadAt hv ha
  obtain ⟨A₁, -, -, -, -, -, -, -, -, -, -, ⟨self, e₁, he₁, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq₁ ha₁
  obtain ⟨B₀, hB₀, hB₀r⟩ := tryHead_target_root A₁ q₁.frame q₁.time self
    (cast_frame_F_mem r hv hq₁ ha₁) e₁ he₁ a hm
  obtain ⟨D, hD, rfl⟩ := (tally_frame_retained r.2 hv w i' hi'l q₁ hq₁).2 hB₀
  have hDr : D.root = a.target.root := hB₀r
  have hDh : D ∈ HonestBlocks r := honestBlocks_of_cut hv ⟨hi'l, hw⟩ hD
  -- the call store is honest
  have hst : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv len hy
  have hinj := honestBlocks_root_inj clean
  -- `D` is above every block of `P`'s line
  have above {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r) {st' : Status}
      (h : RunExtends r ⟨X.root, st'⟩ a.target) : Goldilocks.Anc (HonestBlocks r) X D := by
    obtain ⟨B1, -, hext⟩ := h
    obtain ⟨C, hC, hCr, hXC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B1, ∅⟩) hinj hX hext
    obtain rfl : C = D := hinj hC hDh (hCr.trans hDr.symm)
    exact hXC
  have hPx : P = ⟨Bx.root, P.status⟩ := by rw [hBxr]
  have hBxD : Goldilocks.Anc (HonestBlocks r) Bx D :=
    above (hst hBx) (st' := P.status) (hPx ▸ hPa)
  have hFst : st.F ∈ st.tree :=
    (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y i p)).1
  have hFD : Goldilocks.Anc (HonestBlocks r) st.F D := above (hst hFst) (runExtends_trans floor hPa)
  -- `D` is in `y`'s store at a cut before the freeze
  have early : ∃ k ≤ i, D ∈ (Reads.atCut r y k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    rcases Family.tree_first w hD with h0 | ⟨i₁, hi₁, hn, hP1⟩
    · refine ⟨0, Nat.zero_le _, h0, ?_⟩
      change (0 : Time) < _
      have : (0 : Time) ≤ 4 * r.1.ΔAC * s := by positivity
      linarith
    obtain ⟨hacc, -⟩ := Family.new_block hv w hn hP1
    have hi₁i' : i₁ ≤ i' := by omega
    have hwi₁ : r.2.point.HonestAt w (evtTime r i₁) := fun hf =>
      hw (r.2.faultyAt_mono (Family.evtTime_le_evtTime hv hi₁i' hi'l) hf)
    have timeout : evtTime r i₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC :=
      ((Family.evtTime_le_evtTime hv hi₁i' hi'l).trans hti').trans (hb₀₁.trans restore)
    have hd := restored_cast_prev_deadline hv cast slot awake restore timeout
    obtain ⟨k, l, f, hki, hfk, hc, htime⟩ := post.relay _ _ _ hwi₁ hacc y i p hy
      (List.getElem?_eq_some_iff.mp he₀).1 hd hFD
    obtain ⟨q₂, hq₂, hvq₂, _⟩ := tally_of_honestHeadAt hv cast
    have hr := head_cast_restarts hv hq₂ hvq₂
    rw [slot, Nat.add_sub_cancel] at hr
    have hk : k ≤ i := hki.elim Nat.le_of_lt (fun h => h.1.le)
    have hD' := Family.deadline_le (τ := max (evtTime r i₁) b₁) (δ := r.1.ΔAC)
      (fun l hl hR => hr l (hl.trans hk) hR)
    have hm : max (max (evtTime r i₁) b₁) (4 * r.1.ΔAC * s) ≤
        4 * r.1.ΔAC * s + r.1.ΔAC :=
      max_le (max_le timeout restore) (le_add_of_nonneg_right r.1.ΔAC_pos.le)
    have hearly : evtTime r k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC :=
      htime.trans_le (hD'.trans (by linarith))
    have lo : 4 * r.1.ΔAC * v.slot ≤ evtTime r i :=
      (emittedAt_time hv (emittedAt_of_honestHeadAt hv cast)).1
    rw [slot] at lo
    push_cast at lo
    have hlt : k < i := lt_of_le_of_ne hk (fun heq => by subst k; linarith)
    have hacc' : AcceptAt r y k D := ⟨hlt.trans len, f, List.mem_of_getElem? hfk, hc⟩
    exact ⟨k + 1, hlt, Family.accept_tree hv hacc', hearly⟩
  obtain ⟨k, hki, hDk, hkf⟩ := early
  -- `B` is below `D` in that store
  have hBD : Goldilocks.Anc (HonestBlocks r) B D :=
    (Goldilocks.Anc.mono hst hBBx).trans hBxD
  have hcoh := heldBlocks_coherent hv clean.2
  have hstk := store_anc_of_held_anc hcoh (Goldilocks.Anc.mono honestBlocks_subset_held hBD) hDk
  have hBk : B ∈ (Reads.atCut r y k).node.fg.tree := by
    by_cases h : B = D
    · exact h ▸ hDk
    · exact (hstk.mem h).1
  rw [hf]
  exact cast_pending_stamp_of_early_cut hv len hki hBk hkf hKeep

end Consensus.EpbsGoldilocks.Correct

end
