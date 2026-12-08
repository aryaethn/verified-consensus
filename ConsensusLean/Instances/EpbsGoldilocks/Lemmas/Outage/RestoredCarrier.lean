module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Prefix
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DomainLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.OutageCallDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Family

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- The predecessor's FULL sources reach the consuming event's starting cut in time to sample,
with a strict stamp even when the consuming HEAD is a timeout. -/
theorem restored_full_ready_at_cut (clean : CleanRun r) {avail : PayloadId → Time → Prop}
    (adm : Relayed r avail) {b₁ : Time} (post : PostStopService r b₁) {y : V}
    {i p j : Nat} {u v : HeadVote (Fintype.card V)} (cast : HonestHeadAt r y i p v)
    (prior : EmittedAt r u j) (slot : v.slot = u.slot + 1)
    (restore : b₁ ≤ 4 * r.1.ΔAC * u.slot + r.1.ΔAC)
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * u.slot) (evtTime r i))
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    (path : RunExtends r ⟨B.root, .full⟩ u.target) :
    ReadyPayload B (Reads.atCut r y i).node.ac.holds (fun P => ∃ τ < evtTime r i,
      (⟨P.slot, P.root, P.payload⟩, τ) ∈ (Reads.atCut r y i).node.ac.observations) id := by
  have hv := clean.1
  obtain ⟨hi, hy, e, he, -⟩ := honestHeadAt_iff.mp cast
  obtain ⟨q, hq, hu, hhon⟩ := emittedAt_iff.mp prior
  obtain ⟨_, ht, _, htime⟩ := head_cast_sends hv hq hu
  have htrace := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hj := emittedAt_lt_length hv prior
  obtain ⟨P, k, hb, hav, hx, hs, _, hkj⟩ := full_source_of_head_tally_run hv clean.2 adm hq hu
    (ht.symm ▸ hhon) (T := evtTime r j) le_rfl
    (htrace.cutTime_le_horizon (j + 1) (Nat.succ_le_of_lt hj)) hB path
  have hd := restored_cast_prev_deadline hv cast slot awake restore (hkj.trans htime)
  obtain ⟨_, _, l, n, f, hl, hf, hcase, hlt, _⟩ :=
    post.message _ k (.envelope P) hx hs y i p hy (List.getElem?_eq_some_iff.mp he).1 hd
  have hli : l < i := by
    rcases hl with h | ⟨rfl, _⟩
    · exact h
    · exact (not_lt_of_ge hd hlt).elim
  have hm := List.mem_of_getElem? hf
  have hpost : f.acPost.holds P := by
    rcases hcase with ⟨-, ℓ, hc, hcall⟩ | hhold | ⟨hm, -⟩
    · obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hm hc
      rw [hcall] at hstep
      have h := congrArg Prod.fst hstep
      change (AC.tryHead _ (AC.optimistic _ (AC.receive _ (eraseState f.acPre) _ (.envelope P))
        (eraseFrame ℓ.frame) _) (eraseFrame ℓ.frame) _ self).1 = f.acPost at h
      let S := AC.receive (params (Reads.atCut r y l)) (eraseState f.acPre) (evtTime r l)
        (.envelope P)
      have hh : S.holds P := by
        simp only [S, AC.receive]
        split
        · rename_i h; exact h.resolve_right (envelope_root_ne_of_sendOrAdmit hv hs)
        · exact ⟨evtTime r l, List.mem_cons_self⟩
      obtain ⟨d, hd⟩ := hh
      refine ⟨d, ?_⟩
      rw [← h, tryHead_envelopes, optimistic_envelopes]
      exact hd
    · exact hhold
    · exact hm.elim
  obtain ⟨d, hP⟩ := hpost
  have hnext := entry_envelopes_cut hv y hm _ hP
  have hstamp : d ≤ evtTime r l := by
    obtain ⟨n, hn, hn'⟩ := envelope_receipt_cut r.2 hv y (j := l + 1) (by omega) hnext
    have ht' : r.2.cutTime n = d := hn'.1
    rw [← ht']
    exact htrace.cutTime_mono n (l + 1) hn (Nat.succ_le_of_lt (hli.trans hi))
  let w := 4 * r.1.ΔAC * (u.slot : Time)
  let a := w + r.1.ΔAC
  have hΔ := r.1.ΔAC_pos
  have h0 : 0 ≤ w := by dsimp [w]; positivity
  have hwa : w ≤ a := by dsimp [a]; linarith
  have hda : deadline r y i (max (evtTime r k) b₁) r.1.ΔAC ≤ a + r.1.ΔAC := by
    -- Bound the restart separately; the cast may be later than the service window.
    apply (deadline_le (r := r) (y := y) (k := i) (S := w) ?_).trans
    · exact add_le_add_left (max_le (max_le (hkj.trans htime) restore) hwa) _
    · intro n hni hR
      obtain ⟨z, hz⟩ := restart_event hv hR
      have heq : evtTime r n = z := evtTime_of hz
      have hzi := heq ▸ evtTime_le_evtTime hv hni hi
      rw [heq]
      by_contra! hzw
      have hzpred : w ≤ z - 1 := by unfold Time at *; omega
      have hnot := (hv.restart_at_wake y z (List.mem_of_getElem? hz)).2.2
      change r.2.point.env.awake y (z - 1) = false at hnot
      rw [awake (z - 1) hzpred (by unfold Time at *; omega)] at hnot
      cases hnot
  have hda' := (deadline_mono hv hli.le _ _).trans hda
  have hea : d < a + r.1.ΔAC := hstamp.trans_lt (hlt.trans_le hda')
  have htcast := (emittedAt_time hv (emittedAt_of_honestHeadAt hv cast)).1
  change 4 * r.1.ΔAC * (v.slot : Time) ≤ evtTime r i at htcast
  rw [slot] at htcast
  push_cast at htcast
  have hcall : a + r.1.ΔAC ≤ evtTime r i := by dsimp [a, w]; linarith
  have hfinal := envelope_mono r.2 hv y (i := l + 1) (j := r.2.events.length)
    (by omega) le_rfl hnext
  have ha' : max a w = a := max_eq_left (by dsimp [a]; linarith)
  have hH := hcall.trans (htrace.cutTime_le_horizon (i + 1) (Nat.succ_le_of_lt hi))
  have hav' := adm.1.1 _ _ a hav htime ((by linarith : a ≤ a + r.1.ΔAC).trans hH)
  obtain ⟨c, hc, hct, Q, ⟨z, hz⟩, hbind, τ, hτ⟩ := full_ready_cut_of_early_envelope
    adm.1 hb hav' h0 hfinal (ha'.symm ▸ hea)
    (ha'.symm ▸ hH)
    (ha'.symm ▸ fun hf => hy (r.2.point.faultyAt_mono hcall hf))
    (ha'.symm ▸ fun t hwt ht => awake t hwt (ht.trans hcall))
  rw [ha'] at hct
  have hci : c ≤ i := by
    by_contra! h
    exact (not_lt_of_ge (htrace.cutTime_mono (i + 1) c h hc)) (hct.trans_le hcall)
  refine ⟨Q, ⟨z, envelope_mono r.2 hv y hci hi.le hz⟩, hbind, τ, ?_, samples_mono r.2 y hci hτ⟩
  exact (sample_time_le_cut r.2 hv y hc hτ).trans_lt (hct.trans_le hcall)

/-- The predecessor's FULL sources reach the consuming call in time to sample
(`restored_full_ready_at_cut`, kept up to the call's pre-state). -/
theorem restored_full_ready_at_call (clean : CleanRun r) {avail : PayloadId → Time → Prop}
    (adm : Relayed r avail) {b₁ : Time} (post : PostStopService r b₁) {y : V}
    {i p j : Nat} {u v : HeadVote (Fintype.card V)} (cast : HonestHeadAt r y i p v)
    (prior : EmittedAt r u j) (slot : v.slot = u.slot + 1)
    (restore : b₁ ≤ 4 * r.1.ΔAC * u.slot + r.1.ΔAC)
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * u.slot) (evtTime r i))
    {e : LogEntry (params (Reads.atCut r y i))} (he : (eventLog r y i)[p]? = some e)
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    (path : RunExtends r ⟨B.root, .full⟩ u.target) :
    ReadyPayload B e.acPre.holds (fun P => ∃ τ < evtTime r i,
      (⟨P.slot, P.root, P.payload⟩, τ) ∈ e.acPre.observations) id := by
  obtain ⟨Q, ⟨z, hz⟩, hbind, τ, hτt, hτ⟩ :=
    restored_full_ready_at_cut clean adm post cast prior slot restore awake hB path
  have hp := payload_before_entry clean.1 y i p e he
  exact ⟨Q, ⟨z, hp.1 _ hz⟩, hbind, τ, hτt, hp.2 _ hτ⟩

/-- If the protected beacon is not itself viable, an honest row at the highest
transition or at the tied justification supplies a strict descendant of its
refined status, not merely a descendant of its root. -/
private theorem restored_terminal_support (clean : CleanRun r) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) {y : V} {i p : Nat} (hi : HonestCut r y (i + 1))
    {a : Node} (locks : OutageLiveFastCompatible r a i) {B : Beacon (Fintype.card V)} :
    let st := fgBeforeCall r y i p
    B ∈ st.tree → st.Anc st.F B → B.root = a.root → a.status ≠ .pending →
    B ∈ st.toFrame.viableHeads ∨ ∃ C ∈ st.tree, ChildBinds B C a.status ∧
      C ∈ st.toFrame.viableTree st.toFrame.tree := by
  intro st hB hFB hBr hs
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hcoh := honestBlocks_coherent clean
  have sub : st.tree ⊆ HonestBlocks r :=
    fun _ h => honestBlocks_of_cut clean.1 hi ((fgBeforeCall_tree_bounds y i p).2 h)
  have hpath {E : Beacon (Fintype.card V)} (hE : E ∈ st.tree)
      (notBelow : ¬st.Anc E B) (comp : CompatibleNodes r a ⟨E.root, .pending⟩)
      (hs : a.status ≠ .pending) :
      ∃ C ∈ st.tree, ChildBinds B C a.status ∧ st.Anc C E := by
    have hAnc {X Y : Beacon (Fintype.card V)} (hX : X ∈ st.tree) (hY : Y ∈ st.tree)
        {s t : Status} (path : RunExtends r ⟨X.root, s⟩ ⟨Y.root, t⟩) : st.Anc X Y := by
      obtain ⟨F, -, h⟩ := runExtends_iff.mp path
      obtain ⟨D, hD, hDr, ha⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩)
        hcoh.1 (sub hX) h
      have he := hcoh.1 hD (sub hY) hDr
      exact ProtocolBlocks.anc_of_anc_universe hr hcoh sub (he ▸ ha) hY
    have hnode : a = ⟨B.root, a.status⟩ := by cases a; cases hBr; rfl
    rw [hnode] at comp
    obtain ⟨F, _, h⟩ := runExtends_iff.mp (comp.resolve_right (fun h => notBelow (hAnc hE hB h)))
    have hne : E.root ≠ B.root := fun h => notBelow (hcoh.1 (sub hE) (sub hB) h ▸ .refl)
    obtain ⟨s, C, hC, hbind, hs', hCE⟩ := extends_child
      (Φ := ⟨HonestBlocks r, F, ∅⟩) hcoh.1 (sub hB) h hne
    obtain ⟨D, hD, hDr, hCE'⟩ := anc_of_extends
      (Φ := ⟨HonestBlocks r, F, ∅⟩) hcoh.1 hC hCE
    have he := hcoh.1 hD (sub hE) hDr
    have hloc := ProtocolBlocks.anc_of_anc_universe hr hcoh sub (he ▸ hCE') hE
    have hheld : C ∈ st.tree := by
      by_cases h : C = E
      · exact h ▸ hE
      · exact (hloc.mem h).1
    exact ⟨C, hheld, hs'.resolve_left hs ▸ hbind, hloc⟩
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
  let t := r.2.cutTime (i + 1)
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) t}
  have hq : Hᶜ.ncard < (params (Reads.atCut r y i)).toParams.fg.q := by
    have he : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt t) : Set V) := by
      ext k
      simp [H, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · exact outage_fg_faults_lt hout (hl.cutTime_mono 0 (i + 1) (Nat.zero_le _) hi.1)
        (hl.cutTime_le_horizon (i + 1) hi.1)
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hrows : ∀ Y ∈ st.tree, ∀ row ∈ Y.fgPayload, row.val ∈ H → 0 < row.h →
      ∀ E ∈ st.tree, E.root = row.T → st.Anc E B ∨
        ∃ C ∈ st.tree, ChildBinds B C a.status ∧ st.Anc C E := by
    intro Y hY row hrow hH _ E hE hEr
    by_cases h : st.Anc E B
    · exact Or.inl h
    have hcomp := outage_replayed_row_pending_compatible clean hi.1 locks hY hrow hH
    rw [← hEr] at hcomp
    exact Or.inr (hpath hE h hcomp hs)
  rcases viable_or_child hr hq 0 hrows hB (Store.entry_input hr B.root).1 with
      hv | ⟨C, hC, hbind, E, hE, hCE, _, hEv, _⟩
  · exact Or.inl ⟨hB, hFB, hv⟩
  · have hFC := hFB.tail ⟨hB, hC, hbind.1⟩
    have hFE := hFC.trans hCE
    exact Or.inr ⟨C, hC, hbind, ⟨hC, hFC⟩, Anc.restrict .refl hFC,
      E, ⟨hE, hFE⟩, ⟨hE, hFE, hEv⟩, Anc.restrict hFC hCE⟩

/-- A protected node above the replayed floor is in the actual restored call's
domain. Replay determines viability; the preceding emitted HEAD supplies the
FULL payloads before the call. -/
theorem restored_domain_at_call (clean : CleanRun r) {avail : PayloadId → Time → Prop}
    (adm : Relayed r avail) {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁)
    (post : PostStopService r b₁) {y : V} {i p j : Nat} {a : Node}
    {u v : HeadVote (Fintype.card V)} (cast : HonestHeadAt r y i p v)
    (prior : EmittedAt r u j) (slot : v.slot = u.slot + 1)
    (restore : b₁ ≤ 4 * r.1.ΔAC * u.slot + r.1.ΔAC)
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * u.slot) (evtTime r i))
    (path : RunExtends r a u.target) (locks : OutageLiveFastCompatible r a i)
    {e : LogEntry (params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ) :
    let Φ := eraseFrame ℓ.frame
    Extends Φ ⟨Φ.F.root, .pending⟩ a →
      AC.domain (params (Reads.atCut r y i)) (eraseState e.acPre) Φ Φ.tree a := by
  dsimp only
  rw [acCall_frame_eq_replay he hc]
  intro ha
  let st := fgBeforeCall r y i p
  let Φ := eraseFrame st.toFrame
  have hr : st.Reachable _ := reachable_fgBeforeCall (r := r) y i p
  obtain ⟨hi, hy, _⟩ := honestHeadAt_iff.mp cast
  have hi' : HonestCut r y (i + 1) := ⟨Nat.succ_le_of_lt hi, hy⟩
  have sub : st.tree ⊆ HonestBlocks r :=
    fun _ h => honestBlocks_of_cut clean.1 hi' ((fgBeforeCall_tree_bounds y i p).2 h)
  have hF : st.F ∈ st.tree := (Store.cache_invariants _ _ _ _ hr).1
  obtain ⟨_, ⟨B, ⟨hB, hFB⟩, rfl⟩, hBr⟩ := root_of_extends
    (Φ := Φ) ⟨eraseBlock st.F, ⟨st.F, ⟨hF, .refl⟩, rfl⟩, rfl⟩ ha
  have hvt : eraseBlock B ∈ Φ.viableTree Φ.tree := by
    have hv := outage_fg_viable_at_call clean hout he hc hi' hB hBr hB hFB .refl
      (fun Y hY row hrow hH => outage_replayed_row_pending_compatible clean hi'.1 locks hY hrow hH)
    rw [acCall_frame_eq_replay he hc] at hv
    exact hv
  have hRooted : ∀ X ∈ Φ.tree, Φ.Anc Φ.F X := by
    rintro _ ⟨X, ⟨_, hFX⟩, rfl⟩
    exact anc_erase (Φ := st.toFrame) (Anc.restrict .refl hFX)
  refine AC.domain_on_line_tree (AC.erase_injOn hr) hRooted hvt hBr.symm ?_ ?_ a .refl
  · rintro _ ⟨X, ⟨hX, _⟩, rfl⟩ hx
    have hrun : RunExtends r ⟨X.root, .full⟩ a :=
      ⟨st.F, sub hF, extends_of_erase (Ψ := st.toFrame) (fun _ hZ => sub hZ.1) hx⟩
    obtain ⟨Q, hQ, hbind, τ, _, hτ⟩ := restored_full_ready_at_call clean adm post cast prior
      slot restore awake he (sub hX) (runExtends_trans hrun path)
    exact ⟨Q, hQ, hbind, τ, hτ⟩
  · intro hs
    rcases restored_terminal_support clean hout hi' locks hB hFB hBr hs with h | ⟨C, _, hb, h⟩
    · exact Or.inl ⟨B, h, rfl⟩
    · obtain ⟨hC, hFC, E, hE, hEv, hCE⟩ := h
      exact Or.inr ⟨eraseBlock C, ⟨⟨C, hC, rfl⟩, anc_erase hFC, eraseBlock E,
        ⟨E, hE, rfl⟩, ⟨E, hEv, rfl⟩, anc_erase hCE⟩, hb⟩

end Consensus.EpbsGoldilocks

end
