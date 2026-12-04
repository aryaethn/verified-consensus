module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FinalWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.CutBase
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchorRoute
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.State
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

/-- A ready final-window duty with a full delay left in the horizon supplies an actual
honest proposal at its slot, not just a selected proposer. -/
theorem final_anchor_proposal (hv : (epbsSystem ep V).Valid r) {s : Nat} (hs : 0 < s)
    (hh : slotStart r s + r.1.ΔAC ≤ r.2.horizon)
    (hd : Blocks.HonestReadyIn r.2.point r.2.key (fun u => r.2.sel (.proposer u))
      s ((epbsSystem ep V).cDur (epbsContract ep) r) (slotStart r s) r.1.ΔAC) :
    ∃ i B, HonestProposal r i B ∧ B.slot = s ∧ B.root ≠ ep.genesisRoot ∧
      ReadyRead ep r (r.2.key B.proposer) (slotStart r s) := by
  obtain ⟨⟨k, hk⟩, h⟩ := hd
  obtain ⟨hr, hhon⟩ := h k hk
  have h0 : 0 ≤ slotStart r s := by
    change (0 : Int) ≤ 4 * (r.1.ΔAC : Int) * (s : Int)
    exact Int.mul_nonneg (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le) (Int.natCast_nonneg _)
  have hready : ReadyRead ep r (r.2.key k) (slotStart r s) :=
    ⟨h0, (le_add_of_nonneg_right r.1.ΔAC_pos.le).trans hh, hr⟩
  obtain ⟨i, B, hp, hkB, hsB⟩ := exists_proposed_of_ready hs hk hv hready
  have hroot : B.root ≠ ep.genesisRoot := by
    obtain ⟨_, o, _, item, _, _, hB⟩ := hp
    rw [hB]
    change Wire.taggedRoot ep.genesisRoot (r.2.hash item) ≠ ep.genesisRoot
    unfold Wire.taggedRoot
    split_ifs <;> omega
  change r.2.point.HonestAt (r.2.key k) (min (slotStart r s + r.1.ΔAC) r.2.horizon) at hhon
  rw [min_eq_left hh] at hhon
  exact ⟨i, B, ⟨hp, by simpa only [hkB, hsB] using hhon⟩, hsB, hroot, hkB.symm ▸ hready⟩

/-- An ancestor in the reader's full FG store is on the finalized output path.
The pruned AC frame would omit precisely the ancestors this read needs. -/
theorem finalized_onChain_of_store_anc {y : V} {t : Time} {B : Beacon (Fintype.card V)}
    (h : let fg := (localAt ep r y t).node.fg; fg.Anc B fg.F) :
    ∃ status, OnChain ep r .finalized y t (eraseBlock B) status := by
  let j := ((epbsSystem ep V).trace r).endCut t
  let L := Reads.atCut r y j
  let Φ : Frame (Fintype.card V) := ⟨L.node.fg.tree, L.node.fg.F, ∅⟩
  have hAnc : Φ.Anc B Φ.F := h
  obtain ⟨hr, hBound, _, _⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)
  have hF : Φ.F ∈ Φ.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have mem_of_anc {C} (ha : Φ.Anc B C) (hC : C ∈ Φ.tree) : B ∈ Φ.tree := by
    induction ha with
    | refl => exact hC
    | tail _ hp ih => exact ih hp.1
  have hB := mem_of_anc hAnc hF
  have he := extends_pending_of_anc (Φ := eraseFrame Φ)
    (fun hp => by
      obtain ⟨s, hs⟩ := boundTree_iff.mp (boundTree_erase hBound) _ hp.2.1 _ hp.1 hp.2.2
      refine ⟨hs.2.1, ?_⟩
      cases s with
      | pending => exact hs.2.2.elim
      | full => exact Or.inr hs.2.2
      | empty => exact Or.inl hs.2.2) (anc_erase hAnc)
  obtain ⟨status, _, hm⟩ := mem_refinedPath_of_extends (Φ := eraseFrame Φ)
    (fun _ ⟨C, hC, hEq⟩ => hEq ▸ eraseBlock_mem_retained r y j hC)
    (Family.retained_headers r y j).2 ⟨B, hB, rfl⟩ he
  exact ⟨status, hm⟩

open Goldilocks in
private theorem projected_finalized_growth {P : Goldilocks.Params} {ACP : Type} {genesis : ACP}
    {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}
    (run : FGLocalRun genesis H U tr) {y : Fin P.n} (hy : y ∈ H) {a b : Nat} (hab : a ≤ b) :
    Anc U (tr.store y a).F (tr.store y b).F := by
  induction hab with
  | refl => exact .refl
  | @step k _ ih =>
    apply ih.trans
    apply Anc.mono (run.tree_subset y hy (k + 1))
    change (tr.state y (k + 1)).1.Anc (tr.state y k).1.F (tr.state y (k + 1)).1.F
    rw [Trace.state.eq_2]
    split_ifs with hcall
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hcall.2
      have hstep := run.exec k ℓ hℓ (hcall.1 ▸ hy)
      rw [hcall.1] at hstep
      cases ℓ with
      | block C acc =>
        rcases hstep with ⟨-, hac, -⟩ | ⟨-, -, he⟩
        · exact ((Store.finalized_monotone _ _ _).1 _ _ hac)
        · rw [he]
          exact .refl
      | attestation a =>
        rw [hstep, (Store.finalized_monotone _ _ _).2 a]
        exact .refl
      | attest src signed =>
        rw [hstep.1]
        exact .refl
    · exact .refl

open Goldilocks in
/-- The first-to-fourth FG height advance is independent of deadline service. If replay
already puts the reader above the covering entry, no acceptance by that reader is needed.
Otherwise use strict relay and replay the actual accepting call. -/
private theorem final_window_covered {P : Goldilocks.Params} {ACP : Type} {genesis : ACP}
    {H : Time → Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}
    (run : Growing.FGLocalRun genesis H U tr) {x y : Fin P.n} {i j : Nat} {s t : Time}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : x ∈ H s) (hy : y ∈ H t)
    (hi : ∀ k < i, tr.time k ≤ s) (hj : ∀ k < j, tr.time k ≤ t)
    (faults : (H (max s t))ᶜ.ncard < 2 * P.fg.q - P.n)
    {A B : NodeBlock P ACP} (held : B ∈ (tr.store x i).tree)
    (ancestry : (tr.store x i).Anc A B)
    (heightAdvance : ((tr.store x i).σ A.root).h + 3 ≤ ((tr.store x i).σ B.root).h)
    (span : B.slot ≤ A.slot + P.fg.δt)
    (relay : Anc U (tr.store y j).F B → ∃ k < j, tr.AcceptAt y k B) :
    (tr.store y j).Anc A (tr.store y j).F := by
  let rt := run.upTo ht
  have readStore {k : Nat} (hk : k ≤ j) : FGTrace.store (tr.upTo t) y k = tr.store y k :=
    congrArg Prod.fst (Trace.upTo_state tr y (fun l hl => hj l (hl.trans_le hk)))
  have grow (a b : Nat) (hab : a ≤ b) (hb : b ≤ j) :
      Anc U (tr.store y a).F (tr.store y b).F := by
    rw [← readStore (hab.trans hb), ← readStore hb]
    exact projected_finalized_growth rt hy hab
  have sourceReach : (tr.store x i).Reachable genesis := by
    have h := Store.store_reachable (run.upTo hs) hx i
    simpa only [FGTrace.store, Trace.upTo_state tr x hi] using h
  obtain ⟨F, hF, hAF⟩ :=
    ProtocolBlocks.coverage_of_anchor_window sourceReach held ancestry heightAdvance span
  have hFr := sourceReach.blocks_root hF
  have hFt : F ∈ (tr.store x i).tree := by
    change (tr.store x i).blocks F.root = some F
    rwa [hFr]
  have hsub := run.tree_subset x i s hs hi hx
  have hFB : (tr.store x i).Anc F B := by
    obtain ⟨_, ⟨F', hF', hF'r, hF'B⟩, _⟩ := Store.entry_state_of_source _ _ _ _ sourceReach _ held
    exact (run.coherent.1 (hsub hF') (hsub hFt) (hF'r.trans hFr.symm)) ▸ hF'B
  have hAF' := hAF.mono hsub
  have hreadMem : (FGTrace.store (tr.upTo t) y j).F ∈ (FGTrace.store (tr.upTo t) y j).tree :=
    (Store.cache_invariants _ _ _ _ (Store.store_reachable rt hy j)).1
  have restrictAnc (h : Anc U A (tr.store y j).F) : (tr.store y j).Anc A (tr.store y j).F := by
    rw [← readStore le_rfl] at h ⊢
    exact Store.anc_of_U rt hy h hreadMem
  rcases run.replay_finalized_safety_upTo_at hs hi hx ht hj hy faults held hFt hFr with h | h
  · exact restrictAnc (hAF'.trans h)
  obtain ⟨k, hk, ha⟩ := relay (h.trans (hFB.mono hsub))
  have hk' : k + 1 ≤ j := hk
  have hac : FGTrace.AcceptAt (tr.upTo t) y k B := (Trace.upTo_callAt tr).mpr ⟨hj k hk, ha⟩
  have hpostB : B ∈ (FGTrace.store (tr.upTo t) y (k + 1)).tree := by
    rw [(Store.tree_grows _ _ _ _ (Store.store_reachable rt hy k)).1 _ _
      (Store.accept_onBlock rt hy hac)]
    exact Set.mem_insert _ _
  have hpostB' := readStore hk' ▸ hpostB
  have hpostTime l (hl : l < k + 1) := hj l (hl.trans_le hk')
  have hAnc := Store.Growing.anc_transfer run hs ht hx hy hi hpostTime hFB hpostB'
  have hσ := Store.Growing.σ_eq_of_held run hs ht hx hy hi hpostTime held hpostB'
  have hpostF : F ∈ (tr.store y (k + 1)).tree := by
    by_cases hEq : F = B
    · exact hEq ▸ hpostB'
    · exact (Anc.mem hAnc hEq).1
  have hf : (H t)ᶜ.ncard < 2 * P.fg.q - P.n :=
    lt_of_le_of_lt
      (Set.ncard_le_ncard (Set.compl_subset_compl.mpr (run.antitone (le_max_right s t)))) faults
  have hcache := ProtocolBlocks.accepted_replay_finalized_cached rt hf hy hac
    ((readStore hk').symm ▸ hpostF)
    (by rw [readStore hk', ← hσ]; exact hFr)
    (by rw [readStore hk.le]; exact (grow k j hk.le le_rfl).trans h)
  rw [readStore hk'] at hcache
  exact restrictAnc (hAF'.trans (hcache.trans (grow _ _ hk' le_rfl)))

open Goldilocks Model FGProjection.RunCuts in
private theorem projected_time_before {hn : 0 < (pubOf r.1).n} {e k : Nat}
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
  have hcl := hce.trans_le he
  have htime := time_of hc
  change (runTrace r.2 hn).time k ≤ t
  rw [htime]
  have hEv := List.getElem?_eq_getElem hcl
  rw [evTime_of hEv]
  simpa only [evtTime, Run.cutTime, hEv] using ht c.1 hce

open Goldilocks Model FGProjection.RunCuts in
private theorem projected_store {hn : 0 < (pubOf r.1).n} {e : Nat}
    (he : e ≤ r.2.events.length) (y : V) :
    (runTrace r.2 hn).projFG.store (r.2.ownKey y) (offs r.2 hn e) =
      (Reads.atCut r y e).node.fg := by
  have h := congrArg Prod.fst (state_offs r.2 hn he (r.2.ownKey y))
  change _ = (r.2.stateBefore e (r.2.key (r.2.key.symm y))).st.node.fg at h
  rwa [Equiv.apply_symm_apply] at h

open Goldilocks Model FGProjection.RunCuts in
/-- Transfer coverage from the fourth anchor's source to a finalized read. The native relay
is used only if replay puts the reader's pre-event floor below the covering entry. The height
advance is an independent source-store hypothesis, not a consequence of relay. -/
theorem finalized_window_onChain (hn : 0 < (pubOf r.1).n) (clean : CleanRun r)
    {g z T : Time} {x y : V} {i j : Nat} {A B : Beacon (Fintype.card V)}
    (net : NetService r g z) (source : AcceptAt r x i B)
    (hx : r.2.point.HonestAt x (evtTime r i)) (hg : g ≤ evtTime r i)
    (call : IsCall r y j) (hz : evtTime r j ≤ z) (hT : evtTime r j ≤ T)
    (ht : evtTime r j = evtTime r i + r.1.ΔAC)
    (normalized : ∀ k ≤ j, deadline r y k (max (evtTime r i) g) r.1.ΔAC = evtTime r j)
    (ready : ReadyRead ep r y T)
    (faults : ((honestAt r.2 (max (evtTime r i) T))ᶜ : Set (Fin (Fintype.card V))).ncard <
      2 * (sp ep r.1 hn).toParams.fg.q - Fintype.card V)
    (nonGenesis : B.root ≠ ep.genesisRoot)
    (ancestry : (Reads.atCut r x (i + 1)).node.fg.Anc A B)
    (heightAdvance : ((Reads.atCut r x (i + 1)).node.fg.σ A.root).h + 3 ≤
      ((Reads.atCut r x (i + 1)).node.fg.σ B.root).h)
    (span : B.slot ≤ A.slot + (sp ep r.1 hn).toParams.fg.δt) :
    ∃ status, OnChain ep r .finalized y T (eraseBlock A) status := by
  let e := ((epbsSystem ep V).trace r).endCut T
  have he : e ≤ r.2.events.length := Nat.findGreatest_le _
  have hj : j < e := event_lt_endCut call.1 hT
  have hi : i + 1 ≤ r.2.events.length := source.1
  have held := accepted_mem_post source
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
  have obs (k m : Nat) (hkm : k < m) (hm : m ≤ r.2.events.length) :
      evtTime r k ≤ r.2.cutTime m := laws.cutTime_mono (k + 1) m hkm hm
  have ey : r.2.cutTime e = T := (ready.readyCut_endCut clean.1).1
  have hs : 0 ≤ evtTime r i := laws.cutTime_mono 0 (i + 1) (Nat.zero_le _) hi
  have ownHonest (v : V) {t : Time} (h : r.2.point.HonestAt v t) :
      r.2.ownKey v ∈ honestAt r.2 t := by
    apply (mem_honestAt r.2).mpr
    change r.2.key (r.2.key.symm v) ∉ r.2.faultyAt t
    rwa [Equiv.apply_symm_apply]
  have readHonest : ∀ {t}, t ≤ T → r.2.point.HonestAt y t :=
    fun ht' hbad => ready.2.2.1 (r.2.faultyAt_mono ht' hbad)
  have hsStore := projected_store (hn := hn) hi x
  have heStore := projected_store (hn := hn) he y
  have hjStore := projected_store (hn := hn) (hj.le.trans he) y
  let run := fgLocalRun r hn clean.1 clean.2
  have hsobs : ∀ k < offs r.2 hn (i + 1), (runTrace r.2 hn).projFG.time k ≤ evtTime r i :=
    fun _ hk => projected_time_before hk hi (fun l hl => obs l (i + 1) hl hi)
  have heobs : ∀ k < offs r.2 hn e, (runTrace r.2 hn).projFG.time k ≤ T :=
    fun _ hk => projected_time_before hk he (fun l hl => ey ▸ obs l e hl he)
  have hcover := final_window_covered run hs ready.1
    (ownHonest x hx) (ownHonest y ready.2.2.1) hsobs heobs
    faults (hsStore ▸ held) (hsStore ▸ ancestry) (hsStore ▸ heightAdvance) span
  apply finalized_onChain_of_store_anc
  change (Reads.atCut r y e).node.fg.Anc A (Reads.atCut r y e).node.fg.F
  rw [← heStore]
  apply hcover
  intro hfloor
  -- Restrict the ancestry to the source store holding the fourth anchor, whose
  -- blocks are in the native honest-block set at the source's post-event cut.
  have hje := offs_mono r.2 hn hj.le
  have hfloorGrow := projected_finalized_growth (run.upTo ready.1) (ownHonest y ready.2.2.1) hje
  have hrw (m : Nat) (hm : offs r.2 hn m ≤ offs r.2 hn e) :
      FGTrace.store ((runTrace r.2 hn).projFG.upTo T) (r.2.ownKey y) (offs r.2 hn m) =
      (runTrace r.2 hn).projFG.store (r.2.ownKey y) (offs r.2 hn m) :=
    congrArg Prod.fst (Trace.upTo_state _ _ (fun l hl => heobs l (hl.trans_le hm)))
  have hfloorGrow' := hrw e le_rfl ▸ hrw j hje ▸ hfloorGrow
  have hsrw : FGTrace.store ((runTrace r.2 hn).projFG.upTo (evtTime r i))
      (r.2.ownKey x) (offs r.2 hn (i + 1)) = (Reads.atCut r x (i + 1)).node.fg :=
    (congrArg Prod.fst (Trace.upTo_state _ _ hsobs)).trans hsStore
  have hheld : B ∈ (FGTrace.store ((runTrace r.2 hn).projFG.upTo (evtTime r i))
      (r.2.ownKey x) (offs r.2 hn (i + 1))).tree := hsrw ▸ held
  have hAnc := Store.anc_of_U (run.upTo hs) (ownHonest x hx) (hfloorGrow'.trans hfloor) hheld
  have hAnc' := hsrw ▸ hAnc
  have srcSub : (Reads.atCut r x (i + 1)).node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => ⟨x, i + 1, evtTime r i, hi, hs, fun l hl => obs l (i + 1) hl hi, hx, h⟩
  have floorNative : Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B := by
    exact hjStore ▸ hAnc'.mono srcSub
  obtain ⟨k, hk, ha, _⟩ := finalRelay_at_deadline net hx source hg (readHonest hT) call hz ht
    normalized floorNative
  have hk' : k + 1 ≤ j := hk
  have hke := offs_mono r.2 hn (hk'.trans hj.le)
  have hpost := (hrw (k + 1) hke).trans (projected_store (ha.1) y)
  have hB := hpost ▸ accepted_mem_post ha
  rcases Store.tree_accepted (run.upTo ready.1) (ownHonest y ready.2.2.1) hB with hg | ⟨l, hl, hal⟩
  · exact (nonGenesis (congrArg (fun C : Beacon (Fintype.card V) => C.root) hg)).elim
  · exact ⟨l, hl.trans_le hke, (Trace.upTo_callAt _).mp hal |>.2⟩

end Consensus.EpbsGoldilocks

end
