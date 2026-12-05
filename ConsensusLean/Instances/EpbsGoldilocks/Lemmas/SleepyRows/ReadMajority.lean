module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadReach
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The reader's slot-`(m+1)` view at a read after the slot-`m` update holds an honest majority

A reader ready at `u ∈ [t_m + 6Δ, t_m + 10Δ)` scores its output walk with its slot-`(m+1)` HEAD
view. The slot's committee members ready at its HEAD duty and honest through the read outnumber
the members compromised by then (`committee_bound_capped`, the committee clause of Sleepy with
`θ = ½`, its look-ahead capped by the horizon); every honest participant holds one ballot, its
own emission, resolved before the read. Stock counterpart: `proposal_majority_at_update_from`
(`Goldilocks/Lemmas/Growing/Sleepy/Service/Adopt.lean:101`), at the update rather than the
read. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Classical in
/-- **The committee clause of Sleepy at the HEAD duty of slot `m`, through the horizon.**
`committee_bound` with the update time capped by the horizon: the members ready at the duty
and honest through `min (t_m + 6Δ) horizon` outnumber those compromised by then. -/
theorem committee_bound_capped (hrun : SleepyRun r) (y : V) (m : Nat)
    (hth : 4 * r.1.ΔAC * m + r.1.ΔAC ≤ r.2.horizon) :
    let K := (r.2.sel (.c1 m)).map r.2.key.toEmbedding
    (K.filter fun v => v ∈ r.2.point.faultyAt (min (updateTime r m) r.2.horizon)).card <
      (K.filter fun v => r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) v
        (4 * r.1.ΔAC * m + r.1.ΔAC) ∧
          r.2.point.HonestAt v (min (updateTime r m) r.2.horizon)).card := by
  classical
  intro K
  have hΔ := r.1.ΔAC_pos
  let t : Time := 4 * r.1.ΔAC * m + r.1.ΔAC
  have ht0 : 0 ≤ t := by positivity
  have hmod : t % (4 * r.1.ΔAC) = r.1.ΔAC := by
    change (4 * r.1.ΔAC * m + r.1.ΔAC) % (4 * r.1.ΔAC) = r.1.ΔAC
    rw [Int.add_comm, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt hΔ.le (by linarith)
  have hslot : (t / (4 * r.1.ΔAC)).toNat = m := by
    change ((4 * r.1.ΔAC * m + r.1.ΔAC) / (4 * r.1.ΔAC)).toNat = m
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ (by positivity : (4 * r.1.ΔAC) ≠ 0),
      Int.ediv_eq_zero_of_lt hΔ.le (by linarith), zero_add]
    simp
  have hrole : (Model.protoOf (epbsFamily ep) r.1).participationRole t = some (.c1 m) := by
    change some (Role.c1 (t / (4 * r.1.ΔAC)).toNat) = _
    rw [hslot]
    rfl
  have hK : (epbsProgress ep V).selected ((epbsSystem ep V).pt r).env ((epbsProgress ep V).ext r) t
      = K := by
    dsimp only [epbsProgress, Model.sysExternal]
    rw [show (Model.protoOf (epbsFamily ep) ((epbsSystem ep V).pt r).env).participationRole t =
      some (.c1 m) from hrole]
  have hne : K.Nonempty := by
    have hcard := hrun.1.1.selValid (Role.c1 m)
    change (r.2.sel (.c1 m)).card = min ep.headSeats (Fintype.card V) at hcard
    rw [Finset.map_nonempty, ← Finset.card_pos, hcard]
    exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩)
  have hc := hrun.2.2.2.2 t ht0 hth (hK.symm ▸ hne)
  simp only [le_refl, ↓reduceIte] at hc
  rw [hK] at hc
  have hla : ((epbsSystem ep V).pt r).lookAhead ((epbsSystem ep V).committeeAheadDur
      (epbsContract ep) r) t = min (updateTime r m) r.2.horizon := by
    change min (t + ((5 : Nat) : Time) * r.1.ΔAC) r.2.horizon = _
    congr 1
    unfold updateTime; push_cast; linarith
  rw [hla] at hc
  have hR : (((epbsSystem ep V).pt r).retain (min (updateTime r m) r.2.horizon)).readyAt
      ((epbsSystem ep V).cDur (epbsContract ep) r) t ∩ K =
      K.filter fun v => r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) v t ∧
        r.2.point.HonestAt v (min (updateTime r m) r.2.horizon) := by
    ext v
    have hmem : ∀ (q : EnvPoint V) c t, v ∈ q.readyAt c t ↔ q.Ready c v t := by
      intro q c t
      unfold EnvPoint.readyAt
      simp
    rw [Finset.mem_inter, hmem, Finset.mem_filter]
    simp only [EnvPoint.Ready, EnvPoint.HonestAt, EnvPoint.retain]
    constructor
    · rintro ⟨⟨hh, haw⟩, hk⟩
      refine ⟨hk, ⟨fun hf => hh (r.2.faultyAt_mono ?_ hf), haw⟩, hh⟩
      exact le_min (by unfold updateTime; linarith) hth
    · rintro ⟨hk, ⟨-, haw⟩, hh⟩
      exact ⟨⟨hh, haw⟩, hk⟩
  have hF : (((epbsSystem ep V).pt r).retain (min (updateTime r m) r.2.horizon)).faultyAt t ∩ K =
      K.filter fun v => v ∈ r.2.point.faultyAt (min (updateTime r m) r.2.horizon) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, EnvPoint.retain]
    exact and_comm
  rw [hR, hF] at hc
  have hθ : (epbsContract ep).params.θ = 1 / 2 := rfl
  rw [hθ] at hc
  push_cast at hc
  have : ((K.filter fun v => v ∈ r.2.point.faultyAt (min (updateTime r m) r.2.horizon)).card : ℚ) <
      (K.filter fun v => r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) v t ∧
        r.2.point.HonestAt v (min (updateTime r m) r.2.horizon)).card := by linarith
  exact_mod_cast this

/-- **The reader's relay deadline at its update tick, for a send by `t_{m+1} + Δ`, is at most
the tick `t_m + 6Δ`**: its restarts are before its awake window, hence before `t_m`. -/
theorem next_deadline_le (hv : (epbsSystem ep V).Valid r) {y : V} {k m : Nat} {u : Time}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC) {i : Nat} (hi : i ≤ k)
    {τ : Time} (hτ : τ ≤ 4 * r.1.ΔAC * m + 5 * r.1.ΔAC) :
    deadline r y i τ r.1.ΔAC ≤ updateTime r m := by
  have hΔ := r.1.ΔAC_pos
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have htk : evtTime r k = updateTime r m := by simp only [evtTime, Model.Run.cutTime, hk]; rfl
  have hm0 : (0 : Time) ≤ 4 * r.1.ΔAC * m := by positivity
  have hrst : ∀ i' ≤ i, RestartAt r y i' → evtTime r i' ≤ 4 * r.1.ΔAC * m := by
    intro i' hi' hR
    have hiu : evtTime r i' ≤ u := by
      have := Family.evtTime_le_evtTime hv (hi'.trans hi) hkl
      linarith
    have := ready_restart_le hv hy hR hiu
    have h2 : max 0 (u - 19 * r.1.ΔAC) ≤ 4 * r.1.ΔAC * m :=
      max_le hm0 (by unfold updateTime at hud; linarith)
    linarith
  have hd := Family.deadline_le (τ := τ) (δ := r.1.ΔAC) hrst
  have : max τ (4 * r.1.ΔAC * m) ≤ 4 * r.1.ΔAC * m + 5 * r.1.ΔAC := max_le hτ (by linarith)
  unfold updateTime; linarith

/-- **The target block of an honest slot-`(m+1)` HEAD above the reader's finalized root reaches
the reader by its slot-`m` update tick** (`emitted_target_relayed` one slot later). The caster
holds the target block after its cast; it accepted it before (or it is genesis), and the relay
brings it to the reader's update tick, where it is
stored and stamped (stock `honest_vote_at_update_from`, `Service/Batch.lean:107`). -/
theorem next_target_relayed (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon)
    {y : V} {k m : Nat} {u : Time}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m))
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (ham : a.slot = m + 1)
    (hFt : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ a.target) :
    ∃ T ∈ HonestBlocks r, T.root = a.target.root ∧ T ∈ (Reads.atCut r y k).node.fg.tree ∧
      ∃ t < updateTime r m,
        (eraseBlock T, t) ∈ (Reads.atCut r y k).node.ac.blocks := by
  classical
  have hclean := hrun.1
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have htk : evtTime r k = updateTime r m := by simp only [evtTime, Model.Run.cutTime, hk]; rfl
  have hm0 : (0 : Time) ≤ 4 * r.1.ΔAC * m := by positivity
  have hupd : updateTime r m ≤ evtTime r k := htk.symm.le
  have hyk : r.2.point.HonestAt y (evtTime r k) := by
    rw [htk]; exact fun hf => hy.2.2.1 (r.2.faultyAt_mono hdu hf)
  have hcut : HonestCut r y k := by
    refine ⟨hkl.le, fun hf => hyk (r.2.faultyAt_mono ?_ hf)⟩
    exact hl.cutTime_mono k (k + 1) (Nat.le_succ k) hkl
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  obtain ⟨-, hjt, hlo, hhi⟩ := head_cast_sends hv hq hqa
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  let x := r.2.key a.signer
  have hxj : r.2.point.HonestAt x (evtTime r j) := hjt ▸ hhon
  have hxcut : HonestCut r x (j + 1) := ⟨hjl, hxj⟩
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
  have hTH : T ∈ HonestBlocks r := honestBlocks_of_cut hv hxcut hT
  -- the reader's finalized block is below the target block among the honest blocks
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
  · -- genesis: every node holds it from the start, stamped at time zero
    have h0' : T ∈ (Reads.atCut r y 0).node.fg.tree := h0
    obtain ⟨t, ht⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).1 T h0'
    have ht0 : t = 0 := by
      change (eraseBlock T, t) ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
        (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at ht
      exact (Prod.mk.inj (List.mem_singleton.mp ht)).2
    subst ht0
    refine ⟨T, hTH, hTr, store_tree_mono_le (Nat.zero_le k) hkl.le h0', 0, by linarith,
      Family.blocks_persist hv y (Nat.zero_le k) ht⟩
  obtain ⟨hacc, -⟩ := Family.new_block hv x hn h1
  have hij : evtTime r i ≤ evtTime r j := Family.evtTime_le_evtTime hv (by omega) hjl
  have hxi : r.2.point.HonestAt x (evtTime r i) := fun hf => hxj (r.2.faultyAt_mono hij hf)
  have hi0 : 0 ≤ evtTime r i := hl.cutTime_mono 0 (i + 1) (Nat.zero_le _)
    (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ hi) hjl))
  have hτ : evtTime r i ≤ 4 * r.1.ΔAC * m + 5 * r.1.ΔAC :=
    hij.trans (by rw [ham] at hhi; push_cast at hhi; linarith)
  have hdk := next_deadline_le hv hk hy hdu hud le_rfl hτ
  obtain ⟨e, he, -⟩ := tick_consumes r hv hk hjoin
  have hlen : 0 < (eventLog r y k).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨k'', p'', e'', hearl, he'', hcut'', hlt⟩ := hsvc.relay x i T hxi hacc hi0 y k 0 hyk hlen
    (hdk.trans (hupd.trans (htk ▸ hdu.trans hy.2.1))) (hdk.trans hupd) hAnc
  have hk'' : k'' < k := by rcases hearl with h | ⟨-, h⟩ <;> omega
  have hAy : AcceptAt r y k'' T := ⟨by omega, e'', List.mem_of_getElem? he'', hcut''⟩
  have hTa := Family.accept_tree hv hAy
  obtain ⟨t, ht, htle⟩ := Family.stored_block_entry hv y (by omega) hk'' hTa
  exact ⟨T, hTH, hTr, store_tree_mono_le hk'' hkl.le hTa, t,
    lt_of_le_of_lt htle (hlt.trans_le (next_deadline_le hv hk hy hdu hud hk''.le hτ)), ht⟩

/-- **The envelope of an honest FULL slot-`(m+1)` target reaches the reader by its slot-`m`
update tick** (`emitted_envelope_relayed` one slot later).
The caster held an envelope binding the target block when it cast (`AC.FullReady`); some node
admitted it, and the reader's update tick consumes envelopes binding a block of its frame. -/
theorem next_envelope_relayed (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon)
    {y : V} {k m : Nat} {u : Time}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m))
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (ham : a.slot = m + 1)
    (hfull : a.target.status = .full) {T : Beacon (Fintype.card V)} (hTH : T ∈ HonestBlocks r)
    (hTr : T.root = a.target.root)
    (hTΦ : T ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree) :
    ∃ P p, (P, p) ∈ (Reads.atCut r y k).node.ac.envelopes ∧
      p < updateTime r m ∧ P.Binds T id := by
  classical
  have hclean := hrun.1
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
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
  -- the caster's envelope binds the target block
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
  have hi0 : 0 ≤ evtTime r i := hl.cutTime_mono 0 (i + 1) (Nat.zero_le _)
    (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ hi) hjl))
  have hτ : evtTime r i ≤ 4 * r.1.ΔAC * m + 5 * r.1.ΔAC :=
    hij.trans (by rw [ham] at hhi; push_cast at hhi; linarith)
  have hdk := next_deadline_le hv hk hy hdu hud le_rfl hτ
  obtain ⟨e, he, -, henv, -, hcons⟩ := tick_consumes r hv hk hjoin
  obtain ⟨ℓ, hℓ, -⟩ := hcons P ⟨T, hTΦ, hPb⟩
  obtain ⟨use, huse, k', p', e', hearl, -, -, -, hKeep⟩ :=
    hsvc.message x i (.envelope P) hxi hs hi0 y k 0 e ℓ hyk he hℓ
      (hdk.trans (hupd.trans (htk ▸ hdu.trans hy.2.1))) (hdk.trans hupd)
  have hue : use = e := Option.some.inj (huse.symm.trans he)
  subst use
  have hk'k : k' ≤ k := by rcases hearl with h | ⟨h, -⟩ <;> omega
  obtain ⟨t, ht, hPt⟩ := hKeep (hcons P ⟨T, hTΦ, hPb⟩)
  rw [henv] at hPt
  exact ⟨P, t, hPt, ht.trans_le (next_deadline_le hv hk hy hdu hud hk'k hτ), hPb⟩

/-- **An honest slot-`(m+1)` HEAD is in the reader's pool at its slot-`m` update tick**,
stamped before it: the cast is by `t_{m+1} + Δ`, the relay deadline is the tick
`t_{m+1} + 2Δ = t_m + 6Δ` (`head_held_of_row`), and the pool holds no two ballots of an honest
signer for one slot. -/
theorem next_head_pooled (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon)
    {y : V} {g m : Nat} {u : Time}
    (hk : r.2.events[g]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y g)) (eraseState (Reads.atCut r y g).node.ac)
      (updateTime r m))
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (ham : a.slot = m + 1)
    (hhd : r.2.point.HonestAt (r.2.key a.signer) (updateTime r m)) :
    ∃ t < updateTime r m, (a, t) ∈ (Reads.atCut r y g).node.ac.heads := by
  classical
  have hv := hrun.1.1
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
  have hcast := head_held_of_row hv (headRelayRow_of_service hv hsvc) (hjt ▸ hhon) hsend
    (hm0.trans hlo) (T := updateTime r m)
    (by
      rw [max_eq_left (hm0.trans hlo)]
      have hmx : max (evtTime r j) (4 * r.1.ΔAC * a.slot) ≤
          4 * r.1.ΔAC * a.slot + r.1.ΔAC := max_le hhi (by linarith)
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

/-- A ballot resolved by a cut is resolved in the view with no cut. -/
private theorem support_top {n : Nat} {A : State n} {Φ : Frame n} {s : Nat} {c : Time}
    {a : HeadVote n} (h : a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of c)).support) :
    a ∈ (A.headView Φ s ⊤).support := by
  classical
  unfold State.headView Pool.read at h ⊢
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at h ⊢
  obtain ⟨⟨x, ⟨hx, hs, -⟩, rfl⟩, hres⟩ := h
  exact ⟨⟨x, ⟨hx, hs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩, rfl⟩,
    lt_of_lt_of_le hres le_top⟩

/-- The reader does not restart between its slot-`m` update tick and a read cut `K`
not after `u`. -/
private theorem no_restart_after_update (hv : (epbsSystem ep V).Valid r) {y : V} {g m K : Nat}
    {u : Time} (hk : r.2.events[g]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hud : u < updateTime r m + 4 * r.1.ΔAC) (hKl : K ≤ r.2.events.length)
    (hKu : r.2.cutTime K ≤ u) :
    ∀ j, g ≤ j → j < K → ∀ w, r.2.events[j]? ≠ some (.restart y w) := by
  intro j hgj hjK w hj
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hj).1
  have htg : evtTime r g = updateTime r m := by simp only [evtTime, Model.Run.cutTime, hk]; rfl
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

private theorem eraseBlock_root'' {n : Nat} (B : Beacon n) : (eraseBlock B).root = B.root := by
  cases B; rfl

/-- **An honest slot-`(m+1)` HEAD above `b` is resolved in the reader's view at a read cut `K`
after its slot-`m` update tick**, and its target block is in the reader's frame there. The
ballot, its target block and, for a FULL target, the envelope reach the reader by the tick
(`next_head_pooled`, `next_target_relayed`, `next_envelope_relayed`) and stay until `K`; the
target is above the finalized roots at both cuts because `b` is. -/
theorem next_head_resolved (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon)
    {y : V} {g m K : Nat} {u : Time}
    (hk : r.2.events[g]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y g)) (eraseState (Reads.atCut r y g).node.ac)
      (updateTime r m))
    (hgK : g < K) (hKl : K ≤ r.2.events.length) (hKu : r.2.cutTime K ≤ u) {b : Node}
    (hFg : RunExtends r ⟨(Reads.atCut r y g).node.fg.F.root, .pending⟩ b)
    (hFK : RunExtends r ⟨(Reads.atCut r y K).node.fg.F.root, .pending⟩ b)
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (ham : a.slot = m + 1)
    (hhd : r.2.point.HonestAt (r.2.key a.signer) (updateTime r m))
    (hba : RunExtends r b a.target) :
    a ∈ ((Reads.atCut r y K).node.ac.headView (Goldilocks.Node.frame (Reads.atCut r y K).node)
        (m + 1) ⊤).support ∧
      ∃ T ∈ (Goldilocks.Node.frame (Reads.atCut r y K).node).tree, T.root = a.target.root := by
  have hclean := hrun.1
  have hv := hclean.1
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hgl : g < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have hcutK : HonestCut r y K := ⟨hKl, fun hf => hy.2.2.1 (r.2.faultyAt_mono hKu hf)⟩
  have hcutg : HonestCut r y g := by
    refine ⟨hgl.le, fun hf => hy.2.2.1 (r.2.faultyAt_mono ?_ hf)⟩
    have h1 := hl.cutTime_mono g (g + 1) (Nat.le_succ g) hgl
    have h2 : r.2.cutTime (g + 1) = updateTime r m := by
      simp only [Model.Run.cutTime, hk]; rfl
    exact h1.trans (h2.le.trans hdu)
  obtain ⟨t, ht, hmem⟩ := next_head_pooled hrun hsvc hk hy hdu hud hjoin hE ham hhd
  have hmemK := Family.heads_persist hv y hgK.le
    (no_restart_after_update hv hk hy hud hKl hKu) _ hmem
  obtain ⟨T, hTH, hTr, hTg, tb, htb, hTb⟩ :=
    next_target_relayed hrun hsvc hk hy hdu hud hjoin hE ham (hFg.trans hba)
  have hTK := store_tree_mono_le hgK.le hKl hTg
  have hTΦK := target_frame hclean hcutK hTK hTr (hFK.trans hba)
  have hblkK := Family.blocks_persist hv y hgK.le hTb
  have hroot : (eraseBlock T).root = a.target.root := (eraseBlock_root'' T).trans hTr
  refine ⟨support_top (honest_votes_in_early_view (c := updateTime r m) ham ⟨t, ht, hmemK⟩
    ⟨T, hTΦK, hTr, emitted_target_slot r hclean hE hTH hTr⟩ ⟨eraseBlock T, tb, hblkK, hroot, htb⟩
    fun hf => ?_), T, hTΦK, hTr⟩
  have hTΦg := target_frame hclean hcutg hTg hTr (hFg.trans hba)
  obtain ⟨P, p, hP, hp, hPb⟩ :=
    next_envelope_relayed hrun hsvc hk hy hdu hud hjoin hE ham hf hTH hTr hTΦg
  refine ⟨P, p, eraseBlock T, tb, envelope_mono r.2 hv y hgK.le hKl hP, hp, hblkK, hroot, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hPb
  exact ⟨h1, h2, h3.trans (eraseBlock_root'' T).symm, h4⟩

private theorem mem_held_top {n : Nat} {A : State n} {Φ : Frame n} {s : Nat} {v : HeadVote n} :
    v ∈ (A.headView Φ s ⊤).held ↔ ∃ t, (v, t) ∈ A.heads ∧ v.slot = s := by
  classical
  unfold State.headView Pool.read
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v', t⟩, ⟨hm, hs, -⟩, rfl⟩
    exact ⟨t, hm, hs⟩
  · rintro ⟨t, hm, hs⟩
    exact ⟨(v, t), ⟨hm, hs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩, rfl⟩

open Classical in
/-- **The reader's slot-`(m+1)` view at a read cut `K` after its slot-`m` update tick has an
honest majority above `b`**: the participants honest through `d = min (t_{m+1} + 6Δ) horizon`
outnumber the others, and each holds one ballot, resolved and above `b` in the reader's frame.
The others are committee members compromised by `d`; every member ready at the slot's HEAD duty
and honest through `d` participates (`committee_bound_capped`). This is the majority premise of
`walkSteps_of_majority` at the read. -/
theorem read_majority (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon)
    {y : V} {g m K : Nat} {u : Time}
    (hk : r.2.events[g]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y g)) (eraseState (Reads.atCut r y g).node.ac)
      (updateTime r m))
    (hgK : g < K) (hKl : K ≤ r.2.events.length) (hKu : r.2.cutTime K ≤ u) {b : Node}
    (hFg : RunExtends r ⟨(Reads.atCut r y g).node.fg.F.root, .pending⟩ b)
    (hbΦ : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y K).node).tree, X.root = b.root)
    (hheads : ∀ (a : HeadVote (Fintype.card V)) (j : Nat), EmittedAt r a j → a.slot = m + 1 →
      RunExtends r b a.target) :
    let L := Reads.atCut r y K
    let Φ := Goldilocks.Node.frame L.node
    let W := L.node.ac.headView Φ (m + 1) ⊤
    ∃ Hs ⊆ W.participants, (W.participants \ Hs).card < Hs.card ∧
      ∀ i ∈ Hs, ∃ v ∈ W.held, v.signer = i ∧ (∀ v' ∈ W.held, v'.signer = i → v' = v) ∧
        v ∈ W.support ∧ Extends Φ b v.target := by
  intro L Φ W
  have hclean := hrun.1
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hcutK : HonestCut r y K := ⟨hKl, fun hf => hy.2.2.1 (r.2.faultyAt_mono hKu hf)⟩
  let d := min (updateTime r (m + 1)) r.2.horizon
  have hud' : u ≤ d := le_min (by unfold updateTime at hud ⊢; push_cast; linarith) hy.2.1
  have hmd : updateTime r m ≤ d := hdu.trans hud'
  -- `b` is above the finalized root at `K`
  obtain ⟨-, -, -, hanch⟩ := rawFrame_wellFormed r y K
  have hFK : RunExtends r ⟨(Reads.atCut r y K).node.fg.F.root, .pending⟩ b :=
    runExtends_of_honestCut hv hcutK (hanch b hbΦ)
  have erased {x : Node} (hx : ∃ X ∈ Φ.tree, X.root = x.root) :
      ∃ X ∈ (eraseFrame Φ).tree, X.root = x.root := by
    obtain ⟨X, hX, hXr⟩ := hx
    exact ⟨eraseBlock X, ⟨X, hX, rfl⟩, (eraseBlock_root'' X).trans hXr⟩
  -- pool ballots of signers honest through `d` are their emissions
  have emitted : ∀ v, v ∈ W.held → r.2.point.HonestAt (r.2.key v.signer) d →
      v.slot = m + 1 ∧ ∃ j, EmittedAt r v j := by
    intro v hvW hh
    obtain ⟨t, hm, hs⟩ := mem_held_top.mp hvW
    obtain ⟨j, -, hj⟩ := pool_ballot_emitted hv hKl hm
      (fun hf => hh (r.2.faultyAt_mono (hKu.trans hud') hf))
    exact ⟨hs, j, hj⟩
  let Hs := W.participants.filter fun i => r.2.point.HonestAt (r.2.key i) d
  refine ⟨Hs, Finset.filter_subset _ _, ?_, fun i hi => ?_⟩
  swap
  · obtain ⟨hiP, hih⟩ := Finset.mem_filter.mp hi
    obtain ⟨v, hvW, rfl⟩ := Finset.mem_image.mp hiP
    obtain ⟨hvs, j, hj⟩ := emitted v hvW hih
    obtain ⟨hsup, T, hTΦ, hTr⟩ := next_head_resolved hrun hsvc hk hy hdu hud hjoin hgK hKl hKu
      hFg hFK hj hvs (fun hf => hih (r.2.faultyAt_mono hmd hf)) (hheads v j hj hvs)
    refine ⟨v, hvW, rfl, fun v' hv' hs => ?_, hsup, ?_⟩
    · obtain ⟨hvs', j', hj'⟩ := emitted v' hv' (hs ▸ hih)
      exact (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)) v' v j' j hj' hj hs
        (hvs'.trans hvs.symm)
    · exact extends_raw_of_erase (extends_frame_of_run hclean hcutK (erased hbΦ)
        (erased ⟨T, hTΦ, hTr⟩) (hheads v j hj hvs))
  -- counting: the others are compromised seats; ready honest seats participate
  let Kc := (r.2.sel (.c1 (m + 1))).map r.2.key.toEmbedding
  have hth : 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + r.1.ΔAC ≤ r.2.horizon := by
    refine le_trans ?_ (hdu.trans hy.2.1); unfold updateTime; push_cast; linarith
  have hbound := committee_bound_capped hrun y (m + 1) hth
  have hO : (W.participants \ Hs).card ≤
      (Kc.filter fun v => v ∈ r.2.point.faultyAt d).card := by
    refine (Finset.card_map r.2.key.toEmbedding).symm.le.trans (Finset.card_le_card ?_)
    intro v hv'
    obtain ⟨k', hk', rfl⟩ := Finset.mem_map.mp hv'
    obtain ⟨hp, hnH⟩ := Finset.mem_sdiff.mp hk'
    obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨t, hm, hs⟩ := mem_held_top.mp hwW
    have hseat := (Compat.seated_iff.mp (Compat.seated_atCut hv y K)).2 (w, t) hm
    rw [hs] at hseat
    refine Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ hseat, ?_⟩
    by_contra hf
    exact hnH (Finset.mem_filter.mpr ⟨hp, hf⟩)
  have hI : (Kc.filter fun v => r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) v
      (4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + r.1.ΔAC) ∧ r.2.point.HonestAt v d).card ≤
      Hs.card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_map r.2.key.toEmbedding (s := Hs)).le
    intro v hv'
    obtain ⟨hvK, hrd, hhd⟩ := Finset.mem_filter.mp hv'
    obtain ⟨k', hk', rfl⟩ := Finset.mem_map.mp hvK
    obtain ⟨a, j, hE, hsg, ham⟩ := ready_seat_casts r hv hk' hrd hth
    obtain ⟨t, -, hmem⟩ := next_head_pooled hrun hsvc hk hy hdu hud hjoin hE ham
      (hsg ▸ fun hf => hhd (r.2.faultyAt_mono hmd hf))
    have hmemK := Family.heads_persist hv y hgK.le
      (no_restart_after_update hv hk hy hud hKl hKu) _ hmem
    refine Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨a, mem_held_top.mpr ⟨t, hmemK, ham⟩, hsg⟩, hhd⟩)
  exact lt_of_le_of_lt hO (lt_of_lt_of_le hbound hI)

/-- **The output walk's score view in `[t_{m+1} + 2Δ, t_{m+2} + 2Δ)` is the slot-`(m+1)` HEAD
view**: in slot `m+1` after its `2Δ` mark the walk reads the current slot's HEADs; in slot `m+2`
before its `2Δ` mark it reads the proposer view of the previous slot. The walk's slot is at least
`m + 1`. -/
theorem scoreView_eq {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n) {t : Time}
    {m : Nat} (ht0 : sp.ts ((m + 1 : Nat) : Int) + 2 * sp.Δ ≤ t)
    (ht1 : t < sp.ts ((m + 2 : Nat) : Int) + 2 * sp.Δ) :
    (if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
      else AC.views sp A Φ t true) = A.headView Φ (m + 1) ⊤ ∧ m + 1 ≤ sp.slot t := by
  have hd := ProtocolBlocks.four_delta_pos sp
  have hΔ : 0 < sp.Δ := by linarith
  have hts : ∀ a : Int, sp.ts a = 4 * sp.Δ * a := fun _ => rfl
  rw [hts] at ht0 ht1
  push_cast at ht0 ht1
  have ht0' : 0 ≤ t := le_trans (by positivity) ht0
  have hlo : ((m + 1 : Nat) : Int) ≤ sp.slot t :=
    (ProtocolBlocks.ts_le_iff_le_slot sp ht0' _).mp (by rw [hts]; push_cast; linarith)
  have hhi : ¬ ((m + 3 : Nat) : Int) ≤ sp.slot t := fun h => by
    have := (ProtocolBlocks.ts_le_iff_le_slot sp ht0' _).mpr h
    rw [hts] at this; push_cast at this; linarith
  refine ⟨?_, by omega⟩
  by_cases h1 : sp.slot t = m + 1
  · rw [h1, ite_eq_left (by rw [hts]; push_cast; linarith)]
  · have h2 : sp.slot t = m + 2 := by omega
    rw [h2, ite_eq_right (by rw [hts]; push_cast; intro h; linarith)]
    unfold AC.views
    simp only [h2, show m + 2 ≠ 0 by omega, show m + 2 - 1 = m + 1 by omega, dite_false,
      dite_true, ite_true]

/-- **The output walk's per-step conditions at a read after the slot-`m` update** (the `hStatus`
and `hWin` premises of `headCover_of_walk` at the read cut `K`): `read_majority` and
`scoreView_eq` give the majority in the walk's score view, and `walkSteps_of_majority` turns it
into the walk conditions, given the domain of `b`'s path at or above the anchor (`hdom`) and
`b`'s block of slot at most `m` (`hbm`). The node's clock `L.time` is in
`[t_m + 6Δ, t_m + 10Δ)`. -/
theorem walkSteps_at_read (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon)
    {y : V} {g m K : Nat} {u : Time}
    (hk : r.2.events[g]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y g)) (eraseState (Reads.atCut r y g).node.ac)
      (updateTime r m))
    (hgK : g < K) (hKl : K ≤ r.2.events.length) (hKu : r.2.cutTime K ≤ u) {b : Node}
    (hFg : RunExtends r ⟨(Reads.atCut r y g).node.fg.F.root, .pending⟩ b)
    (hbΦ : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y K).node).tree, X.root = b.root)
    (hheads : ∀ (a : HeadVote (Fintype.card V)) (j : Nat), EmittedAt r a j → a.slot = m + 1 →
      RunExtends r b a.target)
    (htime : updateTime r m ≤ (Reads.atCut r y K).time ∧
      (Reads.atCut r y K).time < updateTime r m + 4 * r.1.ΔAC)
    (hbm : ∀ X ∈ (Goldilocks.Node.frame (Reads.atCut r y K).node).tree, X.root = b.root →
      X.slot ≤ m)
    (hdom : let L := Reads.atCut r y K
      let sp := Family.params L
      let A := L.node.ac
      let Φ := Goldilocks.Node.frame L.node
      ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
        Extends Φ ⟨C.root, .pending⟩ b → Extends Φ (AC.anchor sp A Φ L.time) ⟨B.root, st⟩ →
        AC.domain sp A Φ Φ.tree ⟨B.root, st⟩ ∧ AC.domain sp A Φ Φ.tree ⟨C.root, .pending⟩) :
    let L := Reads.atCut r y K
    let sp := Family.params L
    let A := L.node.ac
    let Φ := Goldilocks.Node.frame L.node
    let t := L.time
    (∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ b → Extends Φ (AC.anchor sp A Φ t) ⟨B.root, .pending⟩ →
      chooseStatus Φ (AC.anchor sp A Φ t) (sp.slot t) B (AC.views sp A Φ t false)
        (AC.splitCount sp A Φ (sp.slot t) false B) (AC.domain sp A Φ Φ.tree) A.holds id
        (if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
          else AC.views sp A Φ t true) = st) ∧
    (let W := if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
        else AC.views sp A Φ t true
      ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ b → Extends Φ (AC.anchor sp A Φ t) ⟨B.root, st⟩ →
      AC.domain sp A Φ Φ.tree ⟨C.root, .pending⟩ ∧ (B ∉ Φ.viableHeads ∨ C.slot = sp.slot t ∨
        W.participants.card < 2 * W.score (Extends Φ ⟨C.root, .pending⟩) true) ∧
      ∀ D ∈ Φ.tree, D ≠ C → AC.domain sp A Φ Φ.tree ⟨D.root, .pending⟩ → ChildBinds B D st →
        (B ∉ Φ.viableHeads ∨ D.slot = sp.slot t ∨
          W.participants.card < 2 * W.score (Extends Φ ⟨D.root, .pending⟩) true) →
        W.score (Extends Φ ⟨D.root, .pending⟩) true <
          W.score (Extends Φ ⟨C.root, .pending⟩) true) := by
  intro L sp A Φ t
  obtain ⟨Hs, hHs, hmaj, hvote⟩ :=
    read_majority hrun hsvc hk hy hdu hud hjoin hgK hKl hKu hFg hbΦ hheads
  obtain ⟨-, hR, -, -⟩ := rawFrame_wellFormed r y K
  obtain ⟨hW, hs⟩ := scoreView_eq (sp := sp) A Φ (t := t) (m := m)
    (by
      have : sp.ts ((m + 1 : Nat) : Int) + 2 * sp.Δ = updateTime r m := by
        change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC = _
        unfold updateTime; push_cast; linarith
      rw [this]; exact htime.1)
    (by
      have : sp.ts ((m + 2 : Nat) : Int) + 2 * sp.Δ = updateTime r m + 4 * r.1.ΔAC := by
        change 4 * r.1.ΔAC * ((m + 2 : Nat) : Int) + 2 * r.1.ΔAC = _
        unfold updateTime; push_cast; linarith
      rw [this]; exact htime.2)
  have hslot : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ b → B.slot + 1 < sp.slot t := by
    intro B _ C hC st hbind hCb
    obtain ⟨X, hX, hXr, hle⟩ := slot_le_of_extends hR hCb hC rfl
    have := hbm X hX hXr
    have := hbind.2.1
    omega
  rw [hW]
  exact walkSteps_of_majority hR (AC.anchor sp A Φ t) (sp.slot t) (AC.views sp A Φ t false)
    (A.headView Φ (m + 1) ⊤) (AC.splitCount sp A Φ (sp.slot t) false)
    (AC.domain sp A Φ Φ.tree) A.holds hslot hdom Hs hHs hmaj hvote

end Consensus.EpbsGoldilocks

end
