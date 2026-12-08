module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadReach
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc

/-! # A ready holder's cast is resolved at a post-recovery read

The post-stop counterpart of `next_head_resolved`: a reader ready at
`u ∈ [t_m + 6Δ, t_m + 10Δ)`, with the stop `b₁` by `t_{m+1} − 3Δ`, holds every honest slot-`(m+1)`
HEAD above its finalized root, resolved in its slot-`(m+1)` ⊤ view at the read cut. The relay
deadlines are those of `PostStopService b₁`; every send involved is by `t_{m+1} + Δ`, so the
deadline from `max τ b₁` is the reader's update tick `t_m + 6Δ`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

private theorem max_stop_le {Δ b₁ τ : Time} {m : Nat} (hΔ : 0 < Δ)
    (hb : b₁ ≤ 4 * Δ * m + Δ) (hτ : τ ≤ 4 * Δ * m + 5 * Δ) : max τ b₁ ≤ 4 * Δ * m + 5 * Δ :=
  max_le hτ (hb.trans (by linarith))

/-- `next_target_relayed` under post-stop service. -/
private theorem post_target_relayed (hclean : CleanRun r) {b₁ : Time} (post : PostStopService r b₁)
    {y : V} {k m : Nat} {u : Time} (hb : b₁ ≤ 4 * r.1.ΔAC * m + r.1.ΔAC)
    (hk : r.2.events[k]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u ≤ updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m))
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (ham : a.slot = m + 1)
    (hFt : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ a.target) :
    ∃ T ∈ HonestBlocks r, T.root = a.target.root ∧ T ∈ (Reads.atCut r y k).node.fg.tree ∧
      ∃ t < updateTime r m,
        (eraseBlock T, t) ∈ (Reads.atCut r y k).node.ac.blocks := by
  classical
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have htk : evtTime r k = updateTime r m := by simp only [evtTime, Model.Run.cutTime, hk]; rfl
  have hupd : updateTime r m ≤ evtTime r k := htk.symm.le
  have hyk : r.2.point.HonestAt y (evtTime r k) := by
    rw [htk]; exact fun hf => hy.2.2.1 (r.2.faultyAt_mono hdu hf)
  have hcut : HonestCut r y k := by
    refine ⟨hkl.le, fun hf => hyk (r.2.faultyAt_mono ?_ hf)⟩
    exact hl.cutTime_mono k (k + 1) (Nat.le_succ k) hkl
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  obtain ⟨-, hjt, -, hhi⟩ := head_cast_sends hv hq hqa
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  let x := r.2.key a.signer
  have hxj : r.2.point.HonestAt x (evtTime r j) := hjt ▸ hhon
  have hxcut : HonestCut r x (j + 1) := ⟨hjl, hxj⟩
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
  have hTH : T ∈ HonestBlocks r := honestBlocks_of_cut hv hxcut hT
  have hFmem : (Reads.atCut r y k).node.fg.F ∈ (Reads.atCut r y k).node.fg.tree := by
    obtain ⟨hr, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)
    exact (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hFH := honestBlocks_of_cut hv hcut hFmem
  have hAnc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F T := by
    obtain ⟨C, -, hext⟩ := hFt
    obtain ⟨T', hT', hT'r, hanc⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, C, ∅⟩)
      (honestBlocks_root_inj hclean) hFH hext
    obtain rfl : T' = T := honestBlocks_root_inj hclean hT' hTH (hT'r.trans hTr.symm)
    exact hanc
  rcases Family.tree_first x hT with h0 | ⟨i, hi, hn, h1⟩
  · have h0' : T ∈ (Reads.atCut r y 0).node.fg.tree := h0
    obtain ⟨t, ht⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).1 T h0'
    have ht0 : t = 0 := by
      change (eraseBlock T, t) ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
        (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at ht
      exact (Prod.mk.inj (List.mem_singleton.mp ht)).2
    subst ht0
    exact ⟨T, hTH, hTr, store_tree_mono_le (Nat.zero_le k) hkl.le h0', 0,
      by unfold updateTime; positivity, Family.blocks_persist hv y (Nat.zero_le k) ht⟩
  obtain ⟨hacc, -⟩ := Family.new_block hv x hn h1
  have hij : evtTime r i ≤ evtTime r j := Family.evtTime_le_evtTime hv (by omega) hjl
  have hxi : r.2.point.HonestAt x (evtTime r i) := fun hf => hxj (r.2.faultyAt_mono hij hf)
  have hτ : max (evtTime r i) b₁ ≤ 4 * r.1.ΔAC * m + 5 * r.1.ΔAC :=
    max_stop_le hΔ hb (hij.trans (by rw [ham] at hhi; push_cast at hhi; linarith))
  have hdk := next_deadline_le hv hk hy hdu hud le_rfl hτ
  obtain ⟨e, he, -⟩ := tick_consumes r hv hk hjoin
  have hlen : 0 < (eventLog r y k).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨k'', p'', e'', hearl, he'', hcut'', hlt⟩ :=
    post.relay x i T hxi hacc y k 0 hyk hlen (hdk.trans hupd) hAnc
  have hk'' : k'' < k := by rcases hearl with h | ⟨-, h⟩ <;> omega
  have hAy : AcceptAt r y k'' T := ⟨by omega, e'', List.mem_of_getElem? he'', hcut''⟩
  have hTa := Family.accept_tree hv hAy
  obtain ⟨t, ht, htle⟩ := Family.stored_block_entry hv y (by omega) hk'' hTa
  exact ⟨T, hTH, hTr, store_tree_mono_le hk'' hkl.le hTa, t,
    lt_of_le_of_lt htle (hlt.trans_le (next_deadline_le hv hk hy hdu hud hk''.le hτ)), ht⟩

/-- `next_envelope_relayed` under post-stop service. -/
private theorem post_envelope_relayed (hclean : CleanRun r) {b₁ : Time}
    (post : PostStopService r b₁) {y : V} {k m : Nat} {u : Time}
    (hb : b₁ ≤ 4 * r.1.ΔAC * m + r.1.ΔAC)
    (hk : r.2.events[k]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u ≤ updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m))
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (ham : a.slot = m + 1)
    (hfull : a.target.status = .full) {T : Beacon (Fintype.card V)} (hTH : T ∈ HonestBlocks r)
    (hTr : T.root = a.target.root)
    (hTΦ : T ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree) :
    ∃ P p, (P, p) ∈ (Reads.atCut r y k).node.ac.envelopes ∧
      p < updateTime r m ∧ P.Binds T id := by
  classical
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have htk : evtTime r k = updateTime r m := by simp only [evtTime, Model.Run.cutTime, hk]; rfl
  have hupd : updateTime r m ≤ evtTime r k := htk.symm.le
  have hyk : r.2.point.HonestAt y (evtTime r k) := by
    rw [htk]; exact fun hf => hy.2.2.1 (r.2.faultyAt_mono hdu hf)
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  obtain ⟨-, hjt, -, hhi⟩ := head_cast_sends hv hq hqa
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  let x := r.2.key a.signer
  have hxj : r.2.point.HonestAt x (evtTime r j) := hjt ▸ hhon
  have hxcut : HonestCut r x (j + 1) := ⟨hjl, hxj⟩
  obtain ⟨-, -, hfr, -⟩ := Family.mem_talliesAt hv hq hqa
  obtain ⟨B', hB', hB'r, P, hP, hPb⟩ :=
    AC.fullReady_iff.mp hfr (cast_frame_F_mem r hv hq hqa) hfull
  obtain ⟨D, hD, rfl⟩ := (tally_frame_retained r.2 hv x j hjl q hq).2 hB'
  have hD' := store_honest_erased hv hxcut hD
  have hDT : eraseBlock D = T := honestBlocks_root_inj hclean hD'.1 hTH (hB'r.trans hTr.symm)
  rw [hDT] at hPb
  obtain ⟨i, hi, hs⟩ := Family.envelope_admitted hv x hP
  have hij : evtTime r i ≤ evtTime r j := Family.evtTime_le_evtTime hv (by omega) hjl
  have hxi : r.2.point.HonestAt x (evtTime r i) := fun hf => hxj (r.2.faultyAt_mono hij hf)
  have hτ : max (evtTime r i) b₁ ≤ 4 * r.1.ΔAC * m + 5 * r.1.ΔAC :=
    max_stop_le hΔ hb (hij.trans (by rw [ham] at hhi; push_cast at hhi; linarith))
  have hdk := next_deadline_le hv hk hy hdu hud le_rfl hτ
  obtain ⟨e, he, -, henv, -, hcons⟩ := tick_consumes r hv hk hjoin
  have hlen : 0 < (eventLog r y k).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨use, huse, k', p', e', hearl, -, -, -, hKeep⟩ :=
    post.message x i (.envelope P) hxi hs y k 0 hyk hlen (hdk.trans hupd)
  have hue : use = e := Option.some.inj (huse.symm.trans he)
  subst use
  have hk'k : k' ≤ k := by rcases hearl with h | ⟨h, -⟩ <;> omega
  obtain ⟨t, ht, hPt⟩ := hKeep (hcons P ⟨T, hTΦ, hPb⟩)
  rw [henv] at hPt
  exact ⟨P, t, hPt, ht.trans_le (next_deadline_le hv hk hy hdu hud hk'k hτ), hPb⟩

/-- `next_head_pooled` under post-stop service. -/
private theorem post_head_pooled (hclean : CleanRun r) {b₁ : Time} (post : PostStopService r b₁)
    {y : V} {g m : Nat} {u : Time} (hb : b₁ ≤ 4 * r.1.ΔAC * m + r.1.ΔAC)
    (hk : r.2.events[g]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u ≤ updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y g)) (eraseState (Reads.atCut r y g).node.ac)
      (updateTime r m))
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (ham : a.slot = m + 1)
    (hhd : r.2.point.HonestAt (r.2.key a.signer) (updateTime r m)) :
    ∃ t < updateTime r m, (a, t) ∈ (Reads.atCut r y g).node.ac.heads := by
  classical
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hgl : g < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have htg : evtTime r g = updateTime r m := by simp only [evtTime, Model.Run.cutTime, hk]; rfl
  have hcg : r.2.cutTime g ≤ updateTime r m := by
    rw [← htg]; exact hl.cutTime_mono g (g + 1) (Nat.le_succ g) hgl
  have hyg : r.2.point.HonestAt y (evtTime r g) := by
    rw [htg]; exact fun hf => hy.2.2.1 (r.2.faultyAt_mono hdu hf)
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  obtain ⟨hsend, hjt, hlo, hhi⟩ := head_cast_sends hv hq hqa
  have hm0 : (0 : Time) ≤ 4 * r.1.ΔAC * a.slot := by positivity
  obtain ⟨e, he0, -, -, hcons, -⟩ := tick_consumes r hv hk hjoin
  obtain ⟨ℓ, hℓ, -⟩ := hcons { a with slot := m } rfl
  have hrs : ∀ j' ≤ g, RestartAt r y j' → evtTime r j' ≤ 4 * r.1.ΔAC * a.slot := by
    intro j' hj' hR
    have hju : evtTime r j' ≤ u :=
      (Family.evtTime_le_evtTime hv hj' hgl).trans (htg ▸ hdu)
    have h1 := ready_restart_le hv hy hR hju
    have h2 : max 0 (u - 19 * r.1.ΔAC) ≤ 4 * r.1.ΔAC * a.slot := by
      rw [ham]; push_cast
      refine max_le (by positivity) ?_
      unfold updateTime at hud; nlinarith
    exact h1.trans h2
  have hcast := head_held_of_row hv (headRelayRow_of_postStop hv post r.2.horizon)
    (hjt ▸ hhon) hsend (hm0.trans hlo) (T := updateTime r m)
    (by
      have hmx : max (max (evtTime r j) b₁) (4 * r.1.ΔAC * a.slot) ≤
          4 * r.1.ΔAC * a.slot + r.1.ΔAC :=
        max_le (max_le hhi (by rw [ham]; push_cast; linarith)) (by linarith)
      rw [ham] at hmx ⊢; unfold updateTime; push_cast at hmx ⊢; linarith)
    (by rw [ham]; push_cast; unfold updateTime; linarith)
    hyg ⟨0, e, ℓ, he0, hℓ⟩ (hdu.trans hy.2.1) htg.symm.le hrs
  rcases hcast with h | ⟨a₁, a₂, hne, -, -, h1, h2, hs1, hs2, ⟨u₁, -, hm₁⟩, u₂, -, hm₂⟩
  · exact h
  · exfalso
    have hon : ∀ b t, (b, t) ∈ (Reads.atCut r y g).node.ac.heads → b.signer = a.signer →
        ∃ j', EmittedAt r b j' := by
      intro b t hb hs
      obtain ⟨j', -, hj'⟩ := pool_ballot_emitted hv hgl.le hb
        (fun hf => hhd (r.2.faultyAt_mono hcg (hs ▸ hf)))
      exact ⟨j', hj'⟩
    obtain ⟨j₁, hj₁⟩ := hon a₁ u₁ hm₁ h1
    obtain ⟨j₂, hj₂⟩ := hon a₂ u₂ hm₂ h2
    exact hne ((honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)) a₁ a₂ j₁ j₂ hj₁ hj₂
      (h1.trans h2.symm) (hs1.trans hs2.symm))

private theorem support_top' {n : Nat} {A : State n} {Φ : Frame n} {s : Nat} {c : Time}
    {a : HeadVote n} (h : a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of c)).support) :
    a ∈ (A.headView Φ s ⊤).support := by
  classical
  unfold State.headView Pool.read at h ⊢
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at h ⊢
  obtain ⟨⟨x, ⟨hx, hs, -⟩, rfl⟩, hres⟩ := h
  exact ⟨⟨x, ⟨hx, hs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩, rfl⟩,
    lt_of_lt_of_le hres le_top⟩

private theorem eraseBlock_root_eq {n : Nat} (B : Beacon n) : (eraseBlock B).root = B.root := by
  cases B; rfl

/-- **A ready holder's slot-`(m+1)` cast is resolved at a post-recovery read** (the post-stop
`next_head_resolved`, at the read's end cut). The reader is ready at `u` with its slot-`m` update
tick before `u` and `u < t_{m+1} + 6Δ`; the stop is by `t_m + Δ`. A seat of slot `m + 1` ready at
its HEAD duty and honest through the update casts a ballot; when every such cast is above a node
`a` that the read frame holds above its finalized root, the ballot is in the read's slot-`(m+1)`
⊤ support. -/
theorem holder_cast_resolved_at_read (hclean : CleanRun r) {b₁ : Time}
    (post : PostStopService r b₁) {y : V} {m : Nat} {u : Time}
    (hb : b₁ ≤ 4 * r.1.ΔAC * m + r.1.ΔAC) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u ≤ updateTime r m + 4 * r.1.ΔAC) {a : Node}
    (hFa : Extends (Goldilocks.Node.frame
        (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).node)
      ⟨(Goldilocks.Node.frame
        (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).node).F.root, .pending⟩ a)
    {k' : Fin (Fintype.card V)} (hseat : k' ∈ r.2.sel (.c1 (m + 1)))
    (hrd : r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) (r.2.key k')
      (4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + r.1.ΔAC))
    (hhd : r.2.point.HonestAt (r.2.key k') (updateTime r m))
    (carry : ∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i → v.signer = k' →
      v.slot = m + 1 → RunExtends r a v.target) :
    let L := Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)
    ∃ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i ∧ v.signer = k' ∧
      v.slot = m + 1 ∧
      v ∈ (L.node.ac.headView (Goldilocks.Node.frame L.node) (m + 1) ⊤).support := by
  intro L
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  set K := ((epbsSystem ep V).trace r).endCut u with hKdef
  have hKl : K ≤ r.2.events.length :=
    Nat.findGreatest_le (P := fun n => r.2.cutTime n ≤ u) r.2.events.length
  have hKu : r.2.cutTime K ≤ u := cutTime_endCut_le hv hy.1
  obtain ⟨g, hk, hjoin⟩ := update_tick hv hy hdu hud
  have hgl : g < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have hgK : g < K := by
    refine Nat.lt_of_succ_le (Nat.le_findGreatest (m := g + 1) hgl ?_)
    change r.2.cutTime (g + 1) ≤ u
    simp only [Model.Run.cutTime, hk]
    exact hdu
  have hcutK : HonestCut r y K := ⟨hKl, fun hf => hy.2.2.1 (r.2.faultyAt_mono hKu hf)⟩
  have hcutg : HonestCut r y g := by
    refine ⟨hgl.le, fun hf => hy.2.2.1 (r.2.faultyAt_mono ?_ hf)⟩
    have h1 := hl.cutTime_mono g (g + 1) (Nat.le_succ g) hgl
    have h2 : r.2.cutTime (g + 1) = updateTime r m := by
      simp only [Model.Run.cutTime, hk]; rfl
    exact h1.trans (h2.le.trans hdu)
  -- the cast
  have hth : 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + r.1.ΔAC ≤ r.2.horizon := by
    refine le_trans ?_ (hdu.trans hy.2.1); unfold updateTime; push_cast; linarith
  obtain ⟨v, i, hE, hsg, hvm⟩ := ready_seat_casts r hv hseat hrd hth
  have hva := carry v i hE hsg hvm
  have hFK : RunExtends r ⟨(Reads.atCut r y K).node.fg.F.root, .pending⟩ a :=
    runExtends_of_honestCut hv hcutK hFa
  have hFg : RunExtends r ⟨(Reads.atCut r y g).node.fg.F.root, .pending⟩ a :=
    (finalized_pending_runExtends hv hclean.2 hgK.le hcutK).trans hFK
  -- the ballot, its block and envelope reach the update tick and stay until `K`
  have hno : ∀ j, g ≤ j → j < K → ∀ w, r.2.events[j]? ≠ some (.restart y w) := by
    intro j hgj hjK w hj
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hj).1
    have htg : evtTime r g = updateTime r m := by
      simp only [evtTime, Model.Run.cutTime, hk]; rfl
    have hgj' : updateTime r m ≤ evtTime r j := htg ▸ Family.evtTime_le_evtTime hv hgj hjl
    have hju : evtTime r j ≤ u := by
      have h1 : evtTime r j = r.2.cutTime (j + 1) := by
        simp only [evtTime, Model.Run.cutTime, hj]
      rw [h1]
      exact (hl.cutTime_mono (j + 1) K hjK hKl).trans hKu
    have h := ready_restart_le hv hy (Family.atCut_succ_restart (r := r) y hj).2.1 hju
    have : max 0 (u - 19 * r.1.ΔAC) < updateTime r m :=
      max_lt (by unfold updateTime; positivity) (by unfold updateTime at hud ⊢; linarith)
    linarith
  obtain ⟨t, ht, hmem⟩ :=
    post_head_pooled hclean post hb hk hy hdu hud hjoin hE hvm (hsg ▸ hhd)
  have hmemK := Family.heads_persist hv y hgK.le hno _ hmem
  obtain ⟨T, hTH, hTr, hTg, tb, htb, hTb⟩ :=
    post_target_relayed hclean post hb hk hy hdu hud hjoin hE hvm (hFg.trans hva)
  have hTK := store_tree_mono_le hgK.le hKl hTg
  have hTΦK := target_frame hclean hcutK hTK hTr (hFK.trans hva)
  have hblkK := Family.blocks_persist hv y hgK.le hTb
  have hroot : (eraseBlock T).root = v.target.root := (eraseBlock_root_eq T).trans hTr
  refine ⟨v, i, hE, hsg, hvm, support_top' (honest_votes_in_early_view (c := updateTime r m) hvm
    ⟨t, ht, hmemK⟩ ⟨T, hTΦK, hTr, emitted_target_slot r hclean hE hTH hTr⟩
    ⟨eraseBlock T, tb, hblkK, hroot, htb⟩ fun hf => ?_)⟩
  have hTΦg := target_frame hclean hcutg hTg hTr (hFg.trans hva)
  obtain ⟨P, p, hP, hp, hPb⟩ :=
    post_envelope_relayed hclean post hb hk hy hdu hud hjoin hE hvm hf hTH hTr hTΦg
  refine ⟨P, p, eraseBlock T, tb, envelope_mono r.2 hv y hgK.le hKl hP, hp, hblkK, hroot, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hPb
  exact ⟨h1, h2, h3.trans (eraseBlock_root_eq T).symm, h4⟩

end Consensus.EpbsGoldilocks

end
