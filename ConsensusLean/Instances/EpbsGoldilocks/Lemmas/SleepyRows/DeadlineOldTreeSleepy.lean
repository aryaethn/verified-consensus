module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Settlement
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Model Family

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- Sleepy service relays an acceptance into the actual receiving call's store. -/
private theorem heldAtCall_of_relay (hv : (epbsSystem ep V).Valid r)
    (svc : ACServiceBefore r r.2.horizon) {x y : V} {i j q : Nat}
    {B : Beacon (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (ha : AcceptAt r x i B) (hy : r.2.point.HonestAt y (evtTime r j))
    (hq : q < (eventLog r y j).length) (hj : evtTime r j ≤ r.2.horizon)
    (hd : deadline r y j (evtTime r i) r.1.ΔAC ≤ evtTime r j)
    (hF : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y j q).F B) :
    B ∈ (fgBeforeCall r y j q).tree := by
  obtain ⟨k, p, e, hearlier, he, hcut, htime⟩ :=
    svc.relay x i B hx ha (evtTime_nonneg hv i) y j q hy hq (hd.trans hj) hd hF
  rcases hearlier with hk | ⟨rfl, hp⟩
  · have hjl := (isCall_of_log_index hq).1
    have hak : AcceptAt r y k B := ⟨hk.trans hjl, e, List.mem_of_getElem? he, hcut⟩
    exact (fgBeforeCall_tree_bounds y j q).1 (held_atCut_mono y hk (accepted_mem_post hak))
  · exact (not_lt_of_ge hd htime).elim

/-- Sleepy service transports the proposer's old block if it is above the cast floor. -/
private theorem proposerBlock_mem_sleepy (clean : CleanRun r) (svc : ACServiceBefore r r.2.horizon)
    {i k : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hs : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    {X : Beacon (Fintype.card V)} (hX : X ∈ p.frame.tree)
    (hXF : Goldilocks.Anc (HonestBlocks r) q.frame.F X) : X ∈ q.frame.tree := by
  have hv := clean.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hB.1.1).1
  have hti := Proposed.evtTime_eq_slotStart hB.1
  have hvi (t : Time) (htle : t ≤ evtTime r i) : r.2.point.HonestAt (r.2.key B.proposer) t :=
    honestAt_of_le (htle.trans (hti.trans_le
      (le_add_of_nonneg_right r.1.ΔAC_pos.le))) hB.2
  obtain ⟨-, hfr, -, -, -, -⟩ := proposed_read_walk r hk hB.1 hp hpk
  have hpf : p.frame = eraseFrame (Reads.atCut r (r.2.key B.proposer) i).node.fg.toFrame := by
    rw [hfr]
    change eraseFrame (proposalRead ep r i (r.2.key B.proposer)
      (slotStart r (k + 1))).node.fg.toFrame = _
    rw [proposalRead_fg_eq_atCut r (r.2.key B.proposer) i k]
  rw [hpf] at hX
  obtain ⟨X0, hX0, rfl⟩ := hX
  have hE := (store_honest_erased hv ⟨hil.le, hvi _ (cutTime_le hv (Nat.le_succ i) hil)⟩ hX0.1).2
  erw [hE] at hXF ⊢
  obtain ⟨u, e, ℓ, hue, -, -, hf⟩ := cast_call_store hv hq hh
  have hu := (List.getElem?_eq_some_iff.mp hue).1
  obtain ⟨ev, hevj, het⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
  have hjt : evtTime r j = q.time := (Family.evtTime_of hevj).trans het
  have hjy : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  let st := fgBeforeCall r y j u
  have hsub := fgBeforeCall_honestBlocks hv (p := u) hjl hjy
  have hreach := reachable_fgBeforeCall (r := r) y j u
  have hstF : st.F ∈ st.tree := (Goldilocks.Store.cache_invariants _ _ _ st hreach).1
  have hEF : eraseBlock st.F = st.F :=
    (store_honest_erased hv ⟨hjl, (tally_frame_retained r.2 hv y j hjl q hq).1 ▸ hy⟩
      ((fgBeforeCall_tree_bounds (r := r) y j u).2 hstF)).2
  have hqF : q.frame.F = st.F := by rw [hf]; exact hEF
  rw [hqF] at hXF
  rw [hf]
  rcases held_atCut_source (r := r) (r.2.key B.proposer) i hX0.1 with hgen | ⟨k0, hk0, ha⟩
  · rcases hXF.cases_tail with heq | ⟨Z, -, hZX⟩
    · rw [heq]
      exact ⟨st.F, ⟨hstF, .refl⟩, hEF⟩
    · exact absurd hZX.2.2 (by rw [hgen]; simp [Goldilocks.Params.genesisBlock])
  · have hk0t := evtTime_mono hv hk0.le hil
    have hrs := head_cast_restarts hv hq hh
    rw [hs, hk, Nat.add_sub_cancel] at hrs
    have hdl : deadline r y j (evtTime r k0) r.1.ΔAC ≤ evtTime r j := by
      refine (Family.deadline_le hrs).trans ?_
      rw [hjt, ht]
      refine add_le_add (max_le (hk0t.trans_eq hti) ?_) le_rfl
      rw [hk]
      change 4 * r.1.ΔAC * (k : Int) ≤ 4 * r.1.ΔAC * ((k + 1 : Nat) : Int)
      push_cast
      linarith [r.1.ΔAC_pos]
    have hjH : evtTime r j ≤ r.2.horizon := by
      rw [Family.evtTime_of hevj]
      exact (hv.in_horizon _ (List.mem_of_getElem? hevj)).2
    have hheld := heldAtCall_of_relay hv svc (hvi _ hk0t) ha hjy hu hjH hdl hXF
    exact ⟨X0, ⟨hheld, ProtocolBlocks.anc_of_anc_universe hreach
      (honestBlocks_coherent clean) hsub hXF hheld⟩, hE⟩

/-- Sleepy service gives the guarded inclusion and rules out any pre-freeze
stamp for extra old blocks. The proposal's parent rules out a current-slot descendant. -/
theorem deadlineOldTree_sleepy (mem : SleepyDeadlineFamily ep V DeadlineCastMem) :
    SleepyDeadlineFamily ep V DeadlineOldTree := by
  apply sleepyDeadlineFamily_iff.mpr
  intro r hrun svc hframes i B hB ready hold
  have clean := hrun.1
  have hv := clean.1
  have hti := Proposed.evtTime_eq_slotStart hB
  have hBP : HonestProposal r i B := ⟨hB, by rw [hti] at hold; exact hold⟩
  have hmem := deadlineCastMem_iff.mp
    (sleepyDeadlineFamily_iff.mp mem r hrun svc hframes hB ready hold)
  apply deadlineOldTree_iff.mpr
  intro y j q h hq hh hs ht hy hc sp k p hk hp hpk
  have hBq := hmem y j q h hq hh hs ht hy hc
  have hPH := deadline_proposer_frame_honest hv hBP hk hp hpk
  have hFP := deadline_proposer_frame_ok hk hBP hp hpk
  have hFQ := deadline_cast_frame_ok hv hq hh
  refine ⟨?_, ?_, fun _ => deadline_frames_root_inj clean hBP hk hp hpk hq hh hy⟩
  · intro X hX _ hg
    apply proposerBlock_mem_sleepy clean svc hBP hk hp hpk hq hh hs ht hy hX
    by_cases hF : q.frame.F ∈ p.frame.tree
    · exact Goldilocks.Anc.mono hPH (hg hF)
    · exact (deadline_cast_lag_floor clean hBP hk hp hpk hq hh hs hy hBq hF).trans
        (Goldilocks.Anc.mono hPH (hFP.rooted.2 X hX))
  · intro X hX hXs hXp hFX
    have hinj := (honestBlocks_coherent clean).1
    obtain ⟨ev, hej, het⟩ := cast_event r hv hq hh
    have hjl := (List.getElem?_eq_some_iff.mp hej).1
    have hjt := (Family.evtTime_of hej).trans het
    obtain ⟨hqtime, hqret⟩ := tally_frame_retained r.2 hv y j hjl q hq
    have hQH : q.frame.tree ⊆ HonestBlocks r := by
      intro Z hZ
      obtain ⟨Z0, hZ0, rfl⟩ := hqret hZ
      exact (store_honest_erased hv ⟨hjl, hqtime ▸ hy⟩ hZ0).1
    have hpX : Goldilocks.Anc (HonestBlocks r) p.frame.F X := by
      by_cases hF : q.frame.F ∈ p.frame.tree
      · exact (Goldilocks.Anc.mono hPH (hFP.rooted.2 _ hF)).trans
          (Goldilocks.Anc.mono hQH (hFQ.rooted.2 X hX))
      · exact Goldilocks.Anc.mono hQH (hFX hF)
    obtain ⟨-, hfr, _, _, hpar, -⟩ := proposed_read_walk r hk hB hp hpk
    have hpf : p.frame = eraseFrame (Reads.atCut r (r.2.key B.proposer) i).node.fg.toFrame := by
      rw [hfr]
      change eraseFrame (proposalRead ep r i (r.2.key B.proposer)
        (slotStart r (k + 1))).node.fg.toFrame = _
      rw [proposalRead_fg_eq_atCut r (r.2.key B.proposer) i k]
    let v := r.2.key B.proposer
    let fg := (Reads.atCut r v i).node.fg
    have hil := (List.getElem?_eq_some_iff.mp hB.1).1
    have hvi : r.2.point.HonestAt v (evtTime r i) := honestAt_of_le
      (hti.trans_le (le_add_of_nonneg_right r.1.ΔAC_pos.le)) hBP.2
    have hci : HonestCut r v i := ⟨hil.le, honestAt_of_le (cutTime_le hv (Nat.le_succ i) hil) hvi⟩
    have hstore : fg.tree ⊆ HonestBlocks r := by
      intro Z hZ
      obtain ⟨hH, he⟩ := store_honest_erased hv hci hZ
      rwa [he] at hH
    have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
    have hFt : fg.F ∈ fg.tree := (Goldilocks.Store.cache_invariants _ _ _ fg hr).1
    have hpF : p.frame.F = fg.F := by rw [hpf]; exact (store_honest_erased hv hci hFt).2
    have hxnot (hXt : X ∈ fg.tree) : False := by
      apply hXp
      have hA := ProtocolBlocks.anc_of_anc_universe hr (honestBlocks_coherent clean) hstore
        (hpF ▸ hpX) hXt
      rw [hpf]
      exact ⟨X, ⟨hXt, hA⟩, (store_honest_erased hv hci hXt).2⟩
    refine ⟨?_, ?_⟩
    · intro A _ hA
      unfold State.targetStamp
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => by cases h))]
      apply le_of_not_gt
      intro hstamp
      obtain ⟨e, he, hroot, hlt⟩ := stamp_lt_iff_entry.mp hstamp
      apply (not_lt_of_ge ?_) hlt
      apply WithBot.coe_le_coe.mpr
      apply WithTop.coe_le_coe.mpr
      suffices late : ∀ e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks, e.1.root = X.root →
          Goldilocks.AC.freeze sp (k + 1) ≤ e.2 by
        rcases hA e he with he' | he'
        · exact late e he' hroot
        · exact late (eraseBlock e.1, e.2) he' hroot
      intro f hf hroot'
      by_contra! hlate
      rcases block_entry_inserted r hv y (j + 1) f hf with h0 | ⟨a, ha, htime, D, hD, hacc⟩
      · change f ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
          (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at h0
        obtain rfl := List.mem_singleton.mp h0
        let G := (Family.params (Reads.atCut r y 0)).toParams.genesisBlock
          (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload
        have hG0 : (Reads.atCut r v 0).node.fg.blocks G.root = some G := by
          change (if G.root = _ then some _ else none) = some G
          exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
        have hGt : G ∈ fg.tree := Family.fg_blocks_mono hv v (Nat.zero_le i) hG0
        exact hxnot (hinj (hQH hX) (hstore hGt) hroot'.symm ▸ hGt)
      · have hai : evtTime r a ≤ evtTime r j := evtTime_mono hv (by omega) hjl
        have hay : r.2.point.HonestAt y (evtTime r a) := honestAt_of_le hai (hjt ▸ hy)
        have hDt := store_tree_mono_le (show a + 1 ≤ j + 1 by omega) (by omega)
          (Family.accept_tree hv hacc)
        have hDH₀ := store_honest_erased hv ⟨hjl, hqtime ▸ hy⟩ hDt
        have hDH : D ∈ HonestBlocks r := hDH₀.2 ▸ hDH₀.1
        have hDX : D = X := hinj hDH (hQH hX) (by rw [← hroot', ← hD]; rfl)
        subst D
        obtain ⟨u, e', hue, -, -, hfg⟩ := proposal_call_logged hB (by omega)
        have hu := (List.getElem?_eq_some_iff.mp hue).1
        rw [hk] at hfg
        have hfg' : fgBeforeCall r v i u = fg := hfg.trans (proposalRead_fg_eq_atCut r v i k)
        have hfreeze : Goldilocks.AC.freeze sp (k + 1) = evtTime r i - r.1.ΔAC := by
          have hd : sp.Δ = r.1.ΔAC := rfl
          rw [hti, hk]
          change Goldilocks.AC.freeze sp (k + 1) = 4 * r.1.ΔAC * ((k + 1 : Nat) : Int) - r.1.ΔAC
          simp only [Goldilocks.AC.freeze, Goldilocks.AC.ACParams.ts, hd]
          ring
        have hdl : deadline r v i (evtTime r a) r.1.ΔAC ≤ evtTime r i := by
          refine (Family.deadline_le (fun w hw hR => ready_restart_le hv ready hR
            (evtTime_mono hv hw hil))).trans ?_
          have hta : evtTime r a < evtTime r i - r.1.ΔAC := htime ▸ hfreeze ▸ hlate
          refine (add_le_add (max_le hta.le (max_le ?_ ?_)) le_rfl).trans ?_
          · linarith only [evtTime_nonneg hv a, hta]
          · linarith only [r.1.ΔAC_pos]
          · linarith only
        have hiH : evtTime r i ≤ r.2.horizon := by
          rw [Family.evtTime_of hB.1]
          exact (hv.in_horizon _ (List.mem_of_getElem? hB.1)).2
        exact hxnot (hfg' ▸ heldAtCall_of_relay hv svc hay hacc hvi hu hiH hdl
          (hfg'.symm ▸ hpF ▸ hpX))
    · intro C hC hCs hXC
      have hCB := slot_succ_tree_unique r hv hk hB hq hh (ht ▸ hBP.2) C hC hCs
      have hCE : eraseBlock C = C := by
        obtain ⟨C0, hC0, rfl⟩ := hqret hC
        exact eraseBlock_idem C0
      rw [hCE] at hCB
      subst C
      rcases (Goldilocks.Anc.mono hQH hXC).cases_tail with hXB | ⟨Y, hXY, hYB⟩
      · rw [← hXB, hk] at hXs; omega
      let P := proposalRead ep r i v (slotStart r (k + 1))
      let walk := AC.walk (Family.params P) (eraseState P.node.ac) p.frame
        (slotStart r (k + 1)) true
      have hPar : B.parent = some walk.2.2.head.root := by
        dsimp only [walk, P]
        rw [hfr]
        exact hpar
      have hW : walk.2.2.head ∈ p.frame.tree := by
        have hHead : walk.2.2.head = AC.beacon (Family.params P) p.frame walk.2.1 :=
          AC.walk_head_beacon (sp := Family.params P) (eraseState P.node.ac) p.frame _ true
        exact hHead.symm ▸ AC.beacon_mem_of_F (sp := Family.params P) hFP.rooted.1 walk.2.1
      have hYW : Y = walk.2.2.head :=
        hinj hYB.1 (hPH hW) (Option.some.inj (hYB.2.2.symm.trans hPar))
      subst Y
      rw [hpf] at hW
      obtain ⟨W0, hW0, hW0e⟩ := hW
      have hWe : W0 = walk.2.2.head := (store_honest_erased hv hci hW0.1).2.symm.trans hW0e
      have hA := ProtocolBlocks.anc_of_anc_universe hr (honestBlocks_coherent clean) hstore
        (hWe.symm ▸ hXY) hW0.1
      rcases Relation.ReflTransGen.cases_head hA with heq | ⟨Z, hXZ, _⟩
      · exact hxnot (heq ▸ hW0.1)
      · exact hxnot hXZ.1

end Consensus.EpbsGoldilocks

end
