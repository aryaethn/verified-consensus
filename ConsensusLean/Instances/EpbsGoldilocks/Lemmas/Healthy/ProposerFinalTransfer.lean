module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.CutBase
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.State
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The proposer's finalized block reaches every honest reader one delay later

An honest proposer's finalized block `F_Q` is, by the cache invariant, the finalized root of the
chain state of some block `B` held at its proposal. A reader honest at an event at least one AC
delay after the proposal's slot start, inside the network service window, is above `F_Q`: if its
finalized block is below `B`, the service relays `B` to it before the event, and accepting `B`
raises its cache to at least `F_Q` (`final_window_reader_cache`); otherwise replay safety already
places `F_Q` below its finalized block. The growing FG run of the projected trace is a premise
(`fgLocalRun` in `Proofs/FGProjection` supplies it), so this module imports no proof layer. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Goldilocks Model FGProjection.RunCuts in
private theorem projected_time_before' {hn : 0 < (pubOf r.1).n} {e k : Nat}
    (hk : k < offs r.2 hn e) (he : e ≤ r.2.events.length) {t : Time}
    (ht : ∀ l < e, evtTime r l ≤ t) : (runTrace r.2 hn).projFG.time k ≤ t := by
  have hcut : k < (cuts r.2 hn).length := by
    rw [cuts_length]
    exact hk.trans_le (offs_mono r.2 hn he)
  let c := (cuts r.2 hn)[k]
  have hc : (cuts r.2 hn)[k]? = some c := List.getElem?_eq_getElem hcut
  obtain ⟨_, _, hp, _⟩ := cuts_inv r.2 hn hc
  have hce : c.1 < e := by
    by_contra! hle
    have := offs_mono r.2 hn hle
    omega
  change (runTrace r.2 hn).time k ≤ t
  rw [time_of hc, evTime_of (List.getElem?_eq_getElem (hce.trans_le he))]
  simpa only [evtTime, Run.cutTime, List.getElem?_eq_getElem (hce.trans_le he)] using ht c.1 hce

open Goldilocks Model FGProjection.RunCuts in
private theorem projected_store' {hn : 0 < (pubOf r.1).n} {e : Nat}
    (he : e ≤ r.2.events.length) (y : V) :
    (runTrace r.2 hn).projFG.store (r.2.ownKey y) (offs r.2 hn e) =
      (Reads.atCut r y e).node.fg := by
  have h := congrArg Prod.fst (state_offs r.2 hn he (r.2.ownKey y))
  change _ = (r.2.stateBefore e (r.2.key (r.2.key.symm y))).st.node.fg at h
  rwa [Equiv.apply_symm_apply] at h

open Goldilocks Model FGProjection.RunCuts in
/-- **An honest reader one AC delay after an honest proposal is above the proposer's finalized
block.** For an honest proposal `Q` at event `i` in a run healthy from `g` with
`max g 0 ≤ ts(Q.slot)`, and a reader `y` honest at a call event `j` with
`ts(Q.slot) + Δ ≤ evtTime j ≤ z` (network service through `z`): the proposer's finalized block
`F_Q` (at the proposal's cut) is below the reader's finalized block at the cut of `j`, in the
reader's store. -/
theorem proposer_finalized_below_reader {g z : Time} (hh : HealthyRun r g)
    (hn : 0 < (Model.pubOf r.1).n)
    (run : Goldilocks.Growing.FGLocalRun
      (epbsAC (FGProjection.RunCuts.sp ep r.1 hn)).genesisPayload
      (FGProjection.RunCuts.honestAt r.2)
      ((FGProjection.RunCuts.runTrace r.2 hn).HonestBlocksAt (FGProjection.RunCuts.honestAt r.2))
      (FGProjection.RunCuts.runTrace r.2 hn).projFG)
    (net : NetService r g z) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hgQ : max g 0 ≤ slotStart r Q.slot)
    {y : V} {j : Nat} (call : IsCall r y j) (hy : r.2.point.HonestAt y (evtTime r j))
    (hjt : slotStart r Q.slot + r.1.ΔAC ≤ evtTime r j) (hz : evtTime r j ≤ z) :
    (Reads.atCut r y j).node.fg.Anc (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F
      (Reads.atCut r y j).node.fg.F := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  set x := r.2.key Q.proposer with hxdef
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hQ.1.1).1
  have hjl : j < r.2.events.length := call.1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hij : evtTime r i ≤ evtTime r j := by linarith only [hit, hjt, hΔ]
  have hjH : evtTime r j ≤ r.2.horizon := by
    have h := (hv.in_horizon _ (List.getElem_mem hjl)).2
    simpa only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hjl] using h
  have hx : r.2.point.HonestAt x (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  have hxc : r.2.point.HonestAt x (r.2.cutTime i) := fun hf =>
    hx (r.2.point.faultyAt_mono (laws.cutTime_mono i (i + 1) (Nat.le_succ i) hil) hf)
  have hs : 0 ≤ evtTime r i := evtTime_nonneg hv i
  have ht : 0 ≤ evtTime r j := evtTime_nonneg hv j
  have before {k m : Nat} (hkm : k < m) (hm : m ≤ r.2.events.length) :
      evtTime r k ≤ r.2.cutTime m := laws.cutTime_mono (k + 1) m hkm hm
  have ownHonest (v : V) {t : Time} (h : r.2.point.HonestAt v t) :
      r.2.ownKey v ∈ honestAt r.2 t := by
    apply (mem_honestAt r.2).mpr
    change r.2.key (r.2.key.symm v) ∉ r.2.faultyAt t
    rwa [Equiv.apply_symm_apply]
  -- the proposer's store and the block whose chain state finalizes `F_Q`
  set stx := (Reads.atCut r x i).node.fg with hstx
  have hrx : stx.Reachable _ := reachable_atCut x i
  obtain ⟨hFQ, -, -, -, -, -, B, hB, hBF⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hrx
  set sty := (Reads.atCut r y j).node.fg with hsty
  have hry : sty.Reachable _ := reachable_atCut y j
  have hFy := (Goldilocks.Store.cache_invariants _ _ _ _ hry).1
  have hsubx : stx.tree ⊆ HonestBlocks r := store_subset_honestBlocks hv hil.le hxc
  have hyc : r.2.point.HonestAt y (r.2.cutTime j) := fun hf =>
    hy (r.2.point.faultyAt_mono (laws.cutTime_mono j (j + 1) (Nat.le_succ j) hjl) hf)
  have hsuby : sty.tree ⊆ HonestBlocks r := store_subset_honestBlocks hv hjl.le hyc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  rcases Family.tree_first x hB with h0 | ⟨i₀, hi₀, hnew, hheld⟩
  · -- an initial block: `F_Q` is genesis, below every finalized block
    obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r x 0)).1 B h0
    change (eraseBlock B, u) ∈ [((Family.params (Reads.atCut r x 0)).toParams.genesisBlock
      (epbsAC (Family.params (Reads.atCut r x 0))).genesisPayload, (0 : Time))] at hu
    have hBr : B.root = ep.genesisRoot :=
      congrArg Block.root (Prod.mk.inj (List.mem_singleton.mp hu)).1
    have hσ := hrx.σ_genesis
    have hFr : stx.F.root = ep.genesisRoot := by
      rw [← hBF, hBr]
      exact congrArg FG.ChainState.F hσ
    have hgy := ProtocolBlocks.genesis_mem hry
    have he : stx.F = _ := hinj (hsubx hFQ) (hsuby hgy) (hFr.trans rfl)
    rw [he]
    exact (Goldilocks.Store.accepted_tree _ _ _ _ hry).2.2.2 _ hFy
  -- the proposer accepted `B` at `i₀ < i`
  obtain ⟨hacc, -⟩ := Family.new_block hv x hnew hheld
  have hxi₀ : r.2.point.HonestAt x (evtTime r i₀) := fun hf =>
    hx (r.2.point.faultyAt_mono (evtTime_mono hv hi₀.le hil) hf)
  have hdl : deadline r y j (max (evtTime r i₀) g) r.1.ΔAC ≤ evtTime r j := by
    have h := Family.deadline_le (r := r) (y := y) (k := j) (τ := max (evtTime r i₀) g)
      (δ := r.1.ΔAC) (S := max g 0) (fun j' _ hj' => by
        obtain ⟨t, ht'⟩ := Family.restart_event hv hj'
        rw [Family.evtTime_of ht']
        exact restart_event_le_gst_of_healthy hv hh.2.2 (List.mem_of_getElem? ht'))
    have h1 : evtTime r i₀ ≤ slotStart r Q.slot := hit ▸ evtTime_mono hv hi₀.le hil
    have h2 : max (max (evtTime r i₀) g) (max g 0) ≤ slotStart r Q.slot :=
      max_le (max_le h1 ((le_max_left g 0).trans hgQ)) hgQ
    linarith only [h, h2, hjt]
  -- transfer through the projected FG run
  have hsrc := projected_store' (hn := hn) hil.le x
  have hread := projected_store' (hn := hn) hjl.le y
  have srcObs k (hk : k < offs r.2 hn i) : (runTrace r.2 hn).projFG.time k ≤ evtTime r i :=
    projected_time_before' hk hil.le (fun l hl => (evtTime_mono hv hl.le hil))
  have readObs k (hk : k < offs r.2 hn j) : (runTrace r.2 hn).projFG.time k ≤ evtTime r j :=
    projected_time_before' hk hjl.le (fun l hl => (evtTime_mono hv hl.le hjl))
  have faults : ((honestAt r.2 (max (evtTime r i) (evtTime r j)))ᶜ :
      Set (Fin (Fintype.card V))).ncard < 2 * (sp ep r.1 hn).toParams.fg.q - Fintype.card V := by
    rw [max_eq_right hij]
    have hbound : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V :=
      hh.2.2.2.1.1
    have hnat : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
      exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
        linarith only [hbound])
    have heq : (honestAt r.2 (evtTime r j))ᶜ =
        r.2.key ⁻¹' (↑(r.2.point.faultyAt (evtTime r j)) : Set V) := by
      ext k
      simp [mem_honestAt]
      rfl
    rw [heq, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · have hmon := Finset.card_le_card (r.2.faultyAt_mono hjH)
      change (r.2.point.faultyAt (evtTime r j)).card ≤ r.2.point.faultCount r.2.horizon at hmon
      change (r.2.point.faultyAt (evtTime r j)).card <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
      omega
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have replay : stx.blocks (stx.σ B.root).F = some stx.F := by
    rw [hBF]; exact hFQ
  rw [hsty, ← hread]
  apply final_window_reader_cache run hs ht (ownHonest x hx) (ownHonest y hy)
    srcObs readObs faults (by rw [hsrc]; exact hB) (by rw [hsrc]; exact replay)
    (by rw [hsrc]; exact .refl)
  intro floor
  have hrw (m : Nat) (hm : offs r.2 hn m ≤ offs r.2 hn j) :
      FGTrace.store ((runTrace r.2 hn).projFG.upTo (evtTime r j)) (r.2.ownKey y)
        (offs r.2 hn m) = (runTrace r.2 hn).projFG.store (r.2.ownKey y) (offs r.2 hn m) :=
    congrArg Prod.fst (Trace.upTo_state _ _ (fun l hl => readObs l (hl.trans_le hm)))
  have sourceStore : FGTrace.store ((runTrace r.2 hn).projFG.upTo (evtTime r i))
      (r.2.ownKey x) (offs r.2 hn i) = stx :=
    (congrArg Prod.fst (Trace.upTo_state _ _ srcObs)).trans hsrc
  have anc := Goldilocks.Store.anc_of_U (run.upTo hs) (ownHonest x hx) floor (sourceStore ▸ hB)
  have floorNative : Anc (HonestBlocks r) sty.F B := by
    have h := (sourceStore ▸ anc).mono hsubx
    rw [hread] at h
    exact h
  obtain ⟨k, hk, ha, htk⟩ := net.block x i₀ B hxi₀ (Or.inl hacc) y j hy call hz hdl floorNative
  have hkj : k < j := by
    rcases Nat.lt_or_eq_of_le hk with h | rfl
    · exact h
    · exact absurd (htk.trans_le hdl) (lt_irrefl _)
  have hke := offs_mono r.2 hn (show k + 1 ≤ j from hkj)
  have post := (hrw (k + 1) hke).trans (projected_store' (hn := hn) ha.1 y)
  rcases Goldilocks.Store.tree_accepted (run.upTo ht) (ownHonest y hy)
    (post ▸ accepted_mem_post ha) with hgen | ⟨l, hl, hal⟩
  · exfalso
    have hg0 := ProtocolBlocks.genesis_mem (reachable_atCut (r := r) x i₀)
    have hxc₀ : r.2.point.HonestAt x (r.2.cutTime i₀) := fun hf =>
      hxi₀ (r.2.point.faultyAt_mono (laws.cutTime_mono i₀ (i₀ + 1) (Nat.le_succ i₀)
        hacc.1) hf)
    have hsub₀ := store_subset_honestBlocks hv hacc.1.le hxc₀
    have hBr := congrArg Block.root hgen
    exact hnew (hinj (hsubx hB) (hsub₀ hg0) (hBr.trans rfl) ▸ hg0)
  · exact ⟨l, hl.trans_le hke, ((Trace.upTo_callAt _).mp hal).2⟩

/-- **The proposer's finalized block is below the finalized block of every later honest call
store**: `proposer_finalized_below_reader` at the reader's event, and the call stores of that
event only raise the finalized block (`fgBeforeCall_mono`). -/
theorem proposer_finalized_below_call {g z : Time} (hh : HealthyRun r g)
    (hn : 0 < (Model.pubOf r.1).n)
    (run : Goldilocks.Growing.FGLocalRun
      (epbsAC (FGProjection.RunCuts.sp ep r.1 hn)).genesisPayload
      (FGProjection.RunCuts.honestAt r.2)
      ((FGProjection.RunCuts.runTrace r.2 hn).HonestBlocksAt (FGProjection.RunCuts.honestAt r.2))
      (FGProjection.RunCuts.runTrace r.2 hn).projFG)
    (net : NetService r g z) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hgQ : max g 0 ≤ slotStart r Q.slot)
    {y : V} {j p : Nat} (hp : p < (eventLog r y j).length)
    (hy : r.2.point.HonestAt y (evtTime r j))
    (hjt : slotStart r Q.slot + r.1.ΔAC ≤ evtTime r j) (hz : evtTime r j ≤ z) :
    Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F
      (fgBeforeCall r y j p).F := by
  have hjl := (isCall_of_log_index hp).1
  have call : IsCall r y j := ⟨hjl, List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hp)⟩
  have hyc : r.2.point.HonestAt y (r.2.cutTime j) := fun hf =>
    hy (r.2.point.faultyAt_mono (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r
      hh.1.1).cutTime_mono j (j + 1) (Nat.le_succ j) hjl) hf)
  have h0 := (proposer_finalized_below_reader hh hn run net hQ hgQ call hy hjt hz).mono
    (store_subset_honestBlocks hh.1.1 hjl.le hyc)
  have h1 := (fgBeforeCall_mono (r := r) y j (Nat.zero_le p)).2.mono
    (fgBeforeCall_honestBlocks hh.1.1 (p := p) hjl hy)
  exact h0.trans h1

end Consensus.EpbsGoldilocks

end
