module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Lemmas.Model.Laws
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

end Consensus.EpbsGoldilocks

end
