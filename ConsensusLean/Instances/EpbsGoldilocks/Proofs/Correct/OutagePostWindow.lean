module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastBeacon
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReselectCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.PrefixSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Settlement
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.EarlierFullReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageInteriorSlow
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutagePreTallyLocks
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderObligations
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderRegular
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderTiming
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredNamedEntryHeld
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredSlotScored
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkReady
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkStamps
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkTiming
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

section RestoredCast

variable {r : (epbsSystem ep V).Run}

open Classical in
theorem restored_cast_prev_retained (hv : (epbsSystem ep V).Valid r) {b₁ : Time}
    (post : PostStopService r b₁) {y x : V} {i p j : Nat} {v a : HeadVote (Fintype.card V)}
    (cast : HonestHeadAt r y i p v) (slot : v.slot = a.slot + 1)
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * a.slot) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * a.slot + r.1.ΔAC)
    (honest : r.2.point.HonestAt x (evtTime r j)) (sent : SendOrAdmitAt r x j (.head a))
    (timeout : evtTime r j ≤ 4 * r.1.ΔAC * a.slot + r.1.ΔAC)
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    (he : (eventLog r y i)[p]? = some e) (huse : Consumes e (evtTime r i) (.head a)) :
    RetainedBefore e.acPre (.head a) (4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC) := by
  obtain ⟨use, huse', k, _, _, hki, _, _, _, keep⟩ :=
    restored_cast_prev_served hv post cast slot awake restore honest sent timeout
  obtain rfl := Option.some.inj (huse'.symm.trans he)
  have hki' : k ≤ i := hki.elim Nat.le_of_lt (fun h => h.1.le)
  obtain ⟨q, hq, hvq, _⟩ := tally_of_honestHeadAt hv cast
  have hr := head_cast_restarts hv hq hvq
  rw [slot, Nat.add_sub_cancel] at hr
  have hd := Family.deadline_le (τ := max (evtTime r j) b₁) (δ := r.1.ΔAC)
    (fun l hl hR => hr l (hl.trans hki') hR)
  have hm : max (max (evtTime r j) b₁) (4 * r.1.ΔAC * a.slot) ≤
      4 * r.1.ΔAC * a.slot + r.1.ΔAC :=
    max_le (max_le timeout restore) (le_add_of_nonneg_right r.1.ΔAC_pos.le)
  have hf : deadline r y k (max (evtTime r j) b₁) r.1.ΔAC <
      4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := by linarith [r.1.ΔAC_pos]
  have hh := keep huse
  change Pool.counts (use.acPre.heads.filter fun z => decide
    (z.2 < deadline r y k (max (evtTime r j) b₁) r.1.ΔAC)) a at hh
  change Pool.counts (use.acPre.heads.filter fun z => decide
    (z.2 < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)) a
  exact AC.counts_mono hh fun z hz =>
    let hm := List.mem_filter.mp hz
    List.mem_filter.mpr ⟨hm.1, decide_eq_true ((of_decide_eq_true hm.2).trans hf)⟩

open Classical in
theorem restored_cast_prev_holder (hv : (epbsSystem ep V).Valid r)
    {v : HeadVote (Fintype.card V)} {i s : Nat} (cast : EmittedAt r v i)
    (slot : v.slot = s + 1) (hs : 1 ≤ s) {k : Fin (Fintype.card V)}
    (hk : k ∈ r.2.sel (.c1 s)) :
    let d := evtTime r i
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    r.2.key k ∈ (r.2.point.retain d).readyAt c d →
    ∃ j a, j < i ∧ a.signer = k ∧ a.slot = s ∧ EmittedAt r a j ∧
      evtTime r j ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := by
  intro d η c ready
  let Δ := r.1.ΔAC
  let u := 4 * Δ * s + Δ
  obtain ⟨lo, hi⟩ := emittedAt_time hv cast
  change 4 * Δ * v.slot ≤ d at lo
  change d ≤ 4 * Δ * v.slot + Δ at hi
  rw [slot] at lo hi
  push_cast at lo hi
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hud : u < d := by dsimp only [u]; linarith
  obtain ⟨q, hq, hvq, _⟩ := emittedAt_iff.mp cast
  have len := (head_cast_sends hv hq hvq).1.2.1
  let laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have horizon : d ≤ r.2.horizon := laws.cutTime_le_horizon (i + 1) len
  obtain ⟨hon, awake⟩ := (Finset.mem_filter.mp ready).2
  have huh : r.2.point.HonestAt (r.2.key k) u :=
    fun hf => hon (r.2.point.faultyAt_mono hud.le hf)
  have hs' : ((s - 1 : Nat) : Time) = (s : Time) - 1 := by
    exact_mod_cast (Int.natCast_sub hs : ((s - 1 : Nat) : Int) = (s : Int) - 1)
  have look : max 0 (d - c - 1) ≤ 4 * Δ * (s - 1 : Nat) := by
    have hc : η - 1 ≤ c := le_max_right _ _
    have hep : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    have hη : 10 * Δ ≤ η := by
      change 10 * Δ ≤ (12 * (ep.k : Time) + 7) * Δ
      nlinarith [mul_nonneg (sub_nonneg.mpr hep) hΔ.le]
    apply max_le (by positivity)
    rw [hs']
    linarith
  have haw : r.2.point.AwakeOnClosed (r.2.key k) (4 * Δ * (s - 1 : Nat)) u :=
    fun t ht htu => awake t (look.trans ht) (htu.trans hud.le)
  obtain ⟨m, _, _, hm, -⟩ := outage_holder_timeout_logged hv hs (hud.le.trans horizon) huh haw
  have hrestart := restart_le_of_awake_tick hv hm haw
  rw [hs'] at hrestart
  have hseat : r.2.ownKey (r.2.key k) ∈ r.2.sel (.c1 s) := by
    simpa [Model.Run.ownKey] using hk
  obtain ⟨a, j, _, hem, hak, has⟩ := seat_casts_by_deadline hv hm hseat hrestart huh
  have hjtime : evtTime r j ≤ u := by
    have ht := (emittedAt_time hv hem).2
    rw [has] at ht
    exact ht
  have hj : j < i := by
    by_contra! h
    obtain ⟨Q, hQ, hQa, _⟩ := emittedAt_iff.mp hem
    have hjlen := (head_cast_sends hv hQ hQa).1.2.1
    exact (not_lt_of_ge ((Family.evtTime_le_evtTime hv h hjlen).trans hjtime)) hud
  exact ⟨j, a, hj, by simpa [Model.Run.ownKey] using hak, has, hem, hjtime⟩

open Classical in
theorem restored_cast_voter_pool (hv : (epbsSystem ep V).Valid r)
    {v : HeadVote (Fintype.card V)} {i : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i) (hqv : q.emittedHead = some v)
    (honest : r.2.point.HonestAt (r.2.key v.signer) (evtTime r i)) :
    let y := r.2.key v.signer
    let sp := Family.params (Reads.atCut r y i)
    ∃ (p : Nat) (e : LogEntry sp) (ℓ : ACLabel (epbsAC sp)) (W : State sp.n),
      (eventLog r y i)[p]? = some e ∧ e.cut = .ac ℓ ∧ HonestHeadAt r y i p v ∧
      q.frame = eraseFrame ℓ.frame ∧ AC.joined sp e.acPre (evtTime r i) ∧
      q ∈ tallyDelta e ∧ q.slot = sp.slot q.time - 1 ∧
      q.heads = AC.views sp W q.frame q.time false ∧
      e.acPre.heads ⊆ W.heads ∧ W.heads ⊆ (Reads.atCut r y (i + 1)).node.ac.heads ∧
      (Reads.atCut r y i).node.ac.blocks ⊆ W.blocks ∧ e.acPre.envelopes ⊆ W.envelopes := by
  intro y sp
  obtain ⟨p, e, he, hdelta⟩ := (mem_talliesAt_iff hv).mp hq
  obtain ⟨ℓ, hc⟩ := tallyDelta_ac he hdelta
  have hem := List.mem_of_getElem? he
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv hem hc
  have hnr : ℓ.call ≠ .restart := by
    intro h
    rw [h] at hr
    have ht : e.acPost.tallies = e.acPre.tallies := (congrArg (fun z => z.1.tallies) hr).symm
    rw [tallyDelta_eq, ht, Nat.sub_self, List.take_zero] at hdelta
    cases hdelta
  obtain ⟨_, hk, _, _, _⟩ := walkInput_of_head_cast r hv hq hqv
  obtain ⟨qs, hqs, hV⟩ := AC.voter_step e.acPre ℓ.frame (evtTime r i) self ℓ.call hnr
  rw [congrArg Prod.fst hr] at hqs hV
  have hq' := hdelta
  rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hq'
  obtain ⟨hf, ht, W, hW, hrestart, hin, hout, henv, hblocks⟩ := hV q hq' hk
  have hj : AC.joined sp e.acPre (evtTime r i) := by
    have hj := (AC.voterTally_iff.mp hW).2.2
    unfold AC.joined at hj ⊢
    rwa [hrestart, ht] at hj
  obtain ⟨_, xs, hxs, hcast⟩ := AC.tallies_step e.acPre ℓ.frame (evtTime r i) self ℓ.call hnr
  rw [congrArg Prod.fst hr] at hxs
  have hq'' := hdelta
  rw [tallyDelta_eq, hxs, List.length_append, Nat.add_sub_cancel, List.take_left] at hq''
  have hEmit := (hcast q hq'' v hqv).1
  rw [hr] at hEmit
  have hi := (head_cast_sends hv hq hqv).1.2.1
  exact ⟨p, e, ℓ, W, he, hc, honestHeadAt_iff.mpr ⟨hi, honest, e, he, ℓ, hc, hEmit⟩,
    hf, hj, hdelta, (AC.voterTally_iff.mp hW).2.1, (AC.voterTally_iff.mp hW).1, hin,
    fun _ hx => entry_heads_cut hv y hem _ (hout _ hx),
    fun _ hx => hblocks _ (blocks_before_entry hv hem hx), fun _ hx => henv _ hx⟩

open Classical in
theorem restored_cast_cover_of_supported (hv : (epbsSystem ep V).Valid r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁)
    {v : HeadVote (Fintype.card V)} {i s : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i) (hqv : q.emittedHead = some v)
    (slot : v.slot = s + 1) (W : State (Fintype.card V))
    (hview : q.heads = AC.views (Family.params (Reads.atCut r (r.2.key v.signer) i))
      W q.frame q.time false)
    (hpool : W.heads ⊆ (Reads.atCut r (r.2.key v.signer) (i + 1)).node.ac.heads) {P : Node} :
    let d := evtTime r i
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let H := (r.2.sel (.c1 s)).filter (fun k => r.2.key k ∈ (r.2.point.retain d).readyAt c d)
    (∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
      Extends q.frame P a.target ∧ (∀ b ∈ q.heads.held, b.signer = k → b = a)) →
    H.Nonempty ∧ ∃ S : Finset (Fin (Fintype.card V)),
      (∀ k ∈ S, k ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun b => b.signer = k).card ∨
          ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧ Extends q.frame P a.target)) ∧
      (q.heads.participants.filter fun k => k ∉ S ∨
        1 < (q.heads.held.filter fun b => b.signer = k).card).card < S.card := by
  intro d η c H support
  obtain ⟨send, _, lo, hi⟩ := head_cast_sends hv hq hqv
  have hl := send.2.1
  have hor : d ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (i + 1) hl
  change 4 * r.1.ΔAC * v.slot ≤ d at lo
  change d ≤ 4 * r.1.ΔAC * v.slot + r.1.ΔAC at hi
  rw [slot] at lo hi
  push_cast at lo hi
  have hΔ := r.1.ΔAC_pos
  have lower : max 0 (d - η) ≤ 4 * r.1.ΔAC * s := by
    apply max_le (by positivity)
    have hη : 5 * r.1.ΔAC ≤ η := by
      dsimp only [η]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := Time) ep.k) hΔ.le]
    linarith
  let K := r.2.sel (.c1 s)
  let B := K.filter fun k => r.2.key k ∈ ((r.2.point.retain d).awakeIn (max 0 (d - η)) d \
    (r.2.point.retain d).readyAt c d) ∪ r.2.point.faultyAt d
  have hne : K.Nonempty := Finset.card_pos.mp (by
    change 0 < (r.2.sel (.c1 s)).card
    rw [show (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) from hv.selValid (.c1 s)]
    exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨r.2.key v.signer⟩))
  have count : B.card < H.card := (outage_vote_signer_counts hout s d hor hne
    ⟨lower.trans (by linarith), by linarith⟩).1
  have hs : (Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time = s + 1 :=
    (cast_times hv hq hqv (by omega)).1.trans slot
  have backed a (ha : a ∈ q.heads.held) :
      a.slot = s ∧ (Reads.atCut r (r.2.key v.signer) (i + 1)).node.ac.heads.counts a := by
    rw [hview] at ha
    obtain ⟨haS, haP⟩ := AC.views_held_counts ha
    rw [hs, Nat.add_sub_cancel] at haS
    exact ⟨haS, AC.counts_mono haP hpool⟩
  have parts : q.heads.participants ⊆ H ∪ B :=
    (outage_declaration_signers hv (Nat.succ_le_of_lt hl) backed lower le_rfl).1
  refine ⟨Finset.card_pos.mp ((Nat.zero_le _).trans_lt count), H,
    fun k hk => ?_, (Finset.card_le_card ?_).trans_lt count⟩
  · obtain ⟨a, ha, hak, hsup, hP, _⟩ := support k hk
    exact ⟨Finset.mem_image.mpr ⟨a, ha, hak⟩, Or.inr ⟨a, ha, hak, hsup, hP⟩⟩
  · intro k hk
    obtain ⟨hp, hb⟩ := Finset.mem_filter.mp hk
    rcases (Finset.mem_union.mp (parts hp)) with hH | hB
    · obtain ⟨a, _, _, _, _, unique⟩ := support k hH
      refine (hb.elim (fun h => h hH) ?_).elim
      intro hc
      obtain ⟨u, hu, w, hw, hne⟩ := Finset.one_lt_card.mp hc
      have hu' := Finset.mem_filter.mp hu
      have hw' := Finset.mem_filter.mp hw
      exact hne ((unique u hu'.1 hu'.2).trans (unique w hw'.1 hw'.2).symm)
    · exact hB

open Classical in
theorem restored_cast_prev_block_stamp (hv : (epbsSystem ep V).Valid r) {b₁ : Time}
    (post : PostStopService r b₁) {y x : V} {i p j s : Nat} {v : HeadVote (Fintype.card V)}
    (cast : HonestHeadAt r y i p v) (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    {B : Beacon (Fintype.card V)} (honest : r.2.point.HonestAt x (evtTime r j))
    (sent : AcceptAt r x j B) (timeout : evtTime r j ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (anc : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y i p).F B) :
    ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
      (eraseBlock B, t) ∈ (Reads.atCut r y i).node.ac.blocks ∧
      ∃ c ≤ i, B ∈ (Reads.atCut r y c).node.fg.tree ∧
        r.2.cutTime c < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
  obtain ⟨len, hy, e, he, -⟩ := honestHeadAt_iff.mp cast
  have hd := restored_cast_prev_deadline hv cast slot awake restore timeout
  obtain ⟨k, l, f, hki, hf, hc, htime⟩ := post.relay _ _ _ honest sent y i p hy
    (List.getElem?_eq_some_iff.mp he).1 hd anc
  obtain ⟨q, hq, hvq, _⟩ := tally_of_honestHeadAt hv cast
  have hr := head_cast_restarts hv hq hvq
  rw [slot, Nat.add_sub_cancel] at hr
  have hk : k ≤ i := hki.elim Nat.le_of_lt (fun h => h.1.le)
  have hD := Family.deadline_le (τ := max (evtTime r j) b₁) (δ := r.1.ΔAC)
    (fun l hl hR => hr l (hl.trans hk) hR)
  have hm : max (max (evtTime r j) b₁) (4 * r.1.ΔAC * s) ≤
      4 * r.1.ΔAC * s + r.1.ΔAC :=
    max_le (max_le timeout restore) (le_add_of_nonneg_right r.1.ΔAC_pos.le)
  have early : evtTime r k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC :=
    htime.trans_le (hD.trans (by linarith [r.1.ΔAC_pos]))
  have lo : 4 * r.1.ΔAC * v.slot ≤ evtTime r i :=
    (emittedAt_time hv (emittedAt_of_honestHeadAt hv cast)).1
  rw [slot] at lo
  push_cast at lo
  have hlt : k < i := lt_of_le_of_ne hk (fun heq => by subst k; linarith [r.1.ΔAC_pos])
  have ha : AcceptAt r y k B :=
    ⟨hlt.trans len, f, List.mem_of_getElem? hf, hc⟩
  have tree := Family.accept_tree hv ha
  obtain ⟨t, ht, hstamp⟩ := Family.stored_block_entry hv y (hlt.trans len) hlt tree
  have hcut : r.2.cutTime (k + 1) = evtTime r k := by
    simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem (hlt.trans len)]
  exact ⟨t, hstamp.trans_lt early, ht, k + 1, hlt, tree, hcut ▸ early⟩

open Classical in
theorem restored_cast_prev_envelope_stamp (hv : (epbsSystem ep V).Valid r) {b₁ : Time}
    (post : PostStopService r b₁) {y x : V} {i p j s : Nat} {v : HeadVote (Fintype.card V)}
    (cast : HonestHeadAt r y i p v) (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    {E : Envelope (Fintype.card V)} (honest : r.2.point.HonestAt x (evtTime r j))
    (sent : SendOrAdmitAt r x j (.envelope E))
    (timeout : evtTime r j ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    (he : (eventLog r y i)[p]? = some e) (huse : Consumes e (evtTime r i) (.envelope E)) :
    ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC, (E, t) ∈ e.acPre.envelopes := by
  obtain ⟨use, huse', k, _, _, hki, _, _, _, keep⟩ :=
    restored_cast_prev_served hv post cast slot awake restore honest sent timeout
  obtain rfl := Option.some.inj (huse'.symm.trans he)
  have hk : k ≤ i := hki.elim Nat.le_of_lt (fun h => h.1.le)
  obtain ⟨q, hq, hvq, _⟩ := tally_of_honestHeadAt hv cast
  have hr := head_cast_restarts hv hq hvq
  rw [slot, Nat.add_sub_cancel] at hr
  have hd := Family.deadline_le (τ := max (evtTime r j) b₁) (δ := r.1.ΔAC)
    (fun l hl hR => hr l (hl.trans hk) hR)
  have hm : max (max (evtTime r j) b₁) (4 * r.1.ΔAC * s) ≤
      4 * r.1.ΔAC * s + r.1.ΔAC :=
    max_le (max_le timeout restore) (le_add_of_nonneg_right r.1.ΔAC_pos.le)
  obtain ⟨t, ht, hE⟩ := keep huse
  exact ⟨t, ht.trans_le (hd.trans (by linarith [r.1.ΔAC_pos])), hE⟩

open Classical in
theorem restored_cast_prev_support (clean : CleanRun r) {avail : PayloadId → Time → Prop}
    (adm : Admissible ep r avail) {b₁ : Time} (post : PostStopService r b₁)
    {v a : HeadVote (Fintype.card V)} {i j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i) (hqv : q.emittedHead = some v)
    (honest : r.2.point.HonestAt (r.2.key a.signer) (evtTime r i))
    (slot : v.slot = a.slot + 1) (restore : b₁ ≤ 4 * r.1.ΔAC * a.slot + r.1.ΔAC)
    (prior : EmittedAt r a j) :
    let y := r.2.key v.signer
    let sp := Family.params (Reads.atCut r y i)
    ∀ (p : Nat) (e : LogEntry sp) (ℓ : ACLabel (epbsAC sp)) (W : State sp.n),
      (eventLog r y i)[p]? = some e → e.cut = .ac ℓ → HonestHeadAt r y i p v →
      q.frame = eraseFrame ℓ.frame → AC.joined sp e.acPre (evtTime r i) →
      q ∈ tallyDelta e → q.slot = sp.slot q.time - 1 →
      q.heads = AC.views sp W q.frame q.time false →
      e.acPre.heads ⊆ W.heads → W.heads ⊆ (Reads.atCut r y (i + 1)).node.ac.heads →
      (Reads.atCut r y i).node.ac.blocks ⊆ W.blocks → e.acPre.envelopes ⊆ W.envelopes →
      (∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y i p).F B) →
      (∀ B ∈ (Reads.atCut r (r.2.key a.signer) 0).node.fg.tree, ∃ t,
        (eraseBlock B, t) ∈ (Reads.atCut r y i).node.ac.blocks ∧ t ≤ 0) →
      a ∈ q.heads.held ∧ a ∈ q.heads.support ∧
        (∀ b ∈ q.heads.held, b.signer = a.signer → b = a) ∧
        ∃ B : Beacon (Fintype.card V), eraseBlock B ∈ q.frame.tree ∧
          B.root = a.target.root ∧ ∃ c ≤ i, B ∈ (Reads.atCut r y c).node.fg.tree ∧
            r.2.cutTime c < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ∧
            (a.target.status = .full → ∃ E t, (E, t) ∈ e.acPre.envelopes ∧
              t < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ∧ E.Binds (eraseBlock B) id) := by
  intro y sp p e ℓ W he hc cast hfr joined hqδ hs view pre pool blocks envelopes ancestry genesis
  have hv := clean.1
  obtain ⟨hi, hy, _⟩ := honestHeadAt_iff.mp cast
  have awake := cast_awakeOnClosed hv hq hqv hy
  rw [slot, Nat.add_sub_cancel] at awake
  obtain ⟨Q, hQ, hQa, hhon⟩ := emittedAt_iff.mp prior
  obtain ⟨send, time, _, hdeadline⟩ := head_cast_sends hv hQ hQa
  have hx := time ▸ hhon
  have hcastSlot := (cast_times hv hq hqv (by omega)).1
  have hfreeze := (cast_times hv hq hqv (by omega)).2.1
  rw [slot, Nat.add_sub_cancel] at hfreeze
  have hqslot : q.slot = a.slot := by
    change q.slot = (Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time - 1 at hs
    rwa [hcastSlot, slot, Nat.add_sub_cancel] at hs
  have consume : Consumes e (evtTime r i) (.head a) :=
    ⟨ℓ, hc, joined, Or.inl ⟨q, (tallyDelta_eq e) ▸ hqδ, hqslot⟩⟩
  have retained := restored_cast_prev_retained hv post cast slot awake restore hx send hdeadline
    he consume
  obtain ⟨B, _, hB, hsrcFrame, hBr, source⟩ := head_tally_target_source hv hQ hQa hx
  have anc := ancestry B hB hBr
  have stamp : ∃ t < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC,
      (eraseBlock B, t) ∈ (Reads.atCut r y i).node.ac.blocks ∧
      ∃ c ≤ i, B ∈ (Reads.atCut r y c).node.fg.tree ∧
        r.2.cutTime c < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := by
    rcases source with hg | ⟨k, _, hk, haccept, _, hkj⟩
    · obtain ⟨t, ht, hnon⟩ := genesis B hg
      have hB0 : B ∈ (Reads.atCut r y 0).node.fg.tree := hg
      have hΔ := r.1.ΔAC_pos
      exact ⟨t, hnon.trans_lt (by positivity), ht, 0, Nat.zero_le i, hB0, by
        change (0 : Time) < _
        positivity⟩
    · exact restored_cast_prev_block_stamp hv post cast slot awake restore hk haccept
        (hkj.trans hdeadline) anc
  obtain ⟨t, ht, htB, c, hci, hcB, hctime⟩ := stamp
  have htree := (fgBeforeCall_tree_bounds y i p).1 (atCut_tree_mono y hci hcB)
  have hlocal := ProtocolBlocks.anc_of_anc_universe (reachable_fgBeforeCall (r := r) y i p)
    (honestBlocks_coherent clean) (fun _ hm => honestBlocks_of_cut hv ⟨Nat.succ_le_of_lt hi, hy⟩
      ((fgBeforeCall_tree_bounds y i p).2 hm)) anc htree
  have frameB : B ∈ ℓ.frame.tree := (acCall_frame_eq_replay he hc).symm ▸ ⟨htree, hlocal⟩
  obtain ⟨hbs, pend⟩ := emitted_target_shape hv clean.2 prior hB hBr
  have fullReceipt : a.target.status = .full → ∃ E u, (E, u) ∈ e.acPre.envelopes ∧
      u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ∧ E.Binds (eraseBlock B) id := by
    intro full
    have eq : a.target = ⟨B.root, .full⟩ := by
      rw [hBr, ← full]
    have hor := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
      (j + 1) (Nat.succ_le_of_lt (emittedAt_lt_length hv prior))
    obtain ⟨E, k, bind, _, hHon, hSend, _, htime⟩ := full_source_of_head_tally hv clean.2 adm
      hQ hQa hx le_rfl hor hB (eq ▸ .refl)
    have consumes : Consumes e (evtTime r i) (.envelope E) :=
      ⟨ℓ, hc, joined, Or.inl (List.ne_nil_of_mem ((tallyDelta_eq e) ▸ hqδ)), B, frameB, bind⟩
    obtain ⟨u, hu, hE⟩ := restored_cast_prev_envelope_stamp hv post cast slot awake restore
      hHon hSend (htime.trans hdeadline) he consumes
    exact ⟨E, u, hE, hu, bind⟩
  have hFrame : eraseBlock B ∈ q.frame.tree := hfr ▸ ⟨B, frameB, rfl⟩
  have votes := nextSlot_supported_unique hv hi W view pool ⟨j, prior⟩ honest
    (slot.symm.trans hcastSlot.symm) (by
      rw [hfreeze]
      exact AC.counts_mono retained fun x hx =>
        let hm := List.mem_filter.mp hx
        List.mem_filter.mpr ⟨pre hm.1, hm.2⟩)
    ⟨eraseBlock B, hFrame, hBr, hbs, pend⟩ ⟨eraseBlock B, t, blocks htB, hBr, hfreeze.symm ▸ ht⟩
    (fun full => by
      obtain ⟨E, u, hE, hu, bind⟩ := fullReceipt full
      exact ⟨E, u, eraseBlock B, t, envelopes hE, hfreeze.symm ▸ hu, blocks htB, hBr, bind⟩)
  exact ⟨votes.1, votes.2.1, votes.2.2, B, hFrame, hBr, c, hci, hcB, hctime, fullReceipt⟩

/-- Composing the strict-cut path with the replayed floor gives ordinary honest-block ancestry. -/
private theorem restored_cast_floor_ancestry (clean : CleanRun r) {y : V} {i p : Nat}
    (honest : HonestCut r y (i + 1)) {P a : Node}
    (floor : RunExtends r ⟨(fgBeforeCall r y i p).F.root, .pending⟩ P)
    (path : RunExtends r P a) :
    ∀ B ∈ HonestBlocks r, B.root = a.root →
      Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y i p).F B := by
  intro B hB hBr
  obtain ⟨K, _, hpath⟩ := runExtends_iff.mp (runExtends_trans floor path)
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hF := (Store.cache_invariants _ _ _ _ hr).1
  have hFH := honestBlocks_of_cut clean.1 honest ((fgBeforeCall_tree_bounds y i p).2 hF)
  change Extends _ _ ⟨a.root, a.status⟩ at hpath
  rw [← hBr] at hpath
  obtain ⟨A, hA, hAr, hAB⟩ := anc_of_extends_to (Φ := ⟨HonestBlocks r, K, ∅⟩)
    (honestBlocks_coherent clean).1 hB hpath
  rwa [(honestBlocks_coherent clean).1 hA hFH hAr] at hAB

/-- A retained predecessor's parent chain recovers the origin in the exact emitting frame. -/
private theorem restored_cast_path_in_frame (clean : CleanRun r) {y : V} {i p : Nat}
    (honest : HonestCut r y (i + 1)) {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ) {P a : Node}
    (floor : RunExtends r ⟨ℓ.frame.F.root, .pending⟩ P) (path : RunExtends r P a)
    (target : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = a.root) :
    Extends (eraseFrame ℓ.frame) ⟨ℓ.frame.F.root, .pending⟩ P ∧
      Extends (eraseFrame ℓ.frame) P a := by
  rw [acCall_frame_eq_replay he hc] at floor target ⊢
  let st := fgBeforeCall r y i p
  have hr := reachable_fgBeforeCall (r := r) y i p
  have sub : st.tree ⊆ HonestBlocks r := fun _ h =>
    honestBlocks_of_cut clean.1 honest ((fgBeforeCall_tree_bounds y i p).2 h)
  have hF := (Store.cache_invariants _ _ _ _ hr).1
  obtain ⟨_, ⟨B, ⟨hB, hFB⟩, rfl⟩, hBr⟩ := target
  obtain ⟨K, _, hpath⟩ := runExtends_iff.mp path
  change B.root = a.root at hBr
  change Extends _ _ ⟨a.root, a.status⟩ at hpath
  rw [← hBr] at hpath
  obtain ⟨C, hC, hCr, hCB⟩ := anc_of_extends_to (Φ := ⟨HonestBlocks r, K, ∅⟩)
    (honestBlocks_coherent clean).1 (sub hB) hpath
  have hCst := anc_mem_left (anc_of_anc_universe hr (honestBlocks_coherent clean) sub hCB hB) hB
  have hFC := restored_cast_floor_ancestry clean honest floor
    (show RunExtends r P P from ⟨C, hC, .refl⟩) C hC hCr
  have hCframe : C ∈ st.toFrame.tree := ⟨hCst,
    anc_of_anc_universe hr (honestBlocks_coherent clean) sub hFC hCst⟩
  exact ⟨runExtends_to_frame clean.1 clean.2 hr sub ⟨st.F, ⟨hF, .refl⟩, rfl⟩
    ⟨C, hCframe, hCr⟩ floor,
    runExtends_to_frame clean.1 clean.2 hr sub ⟨C, hCframe, hCr⟩ ⟨B, ⟨hB, hFB⟩, hBr⟩ path⟩

private theorem restored_cast_initial_block_stamp (hv : (epbsSystem ep V).Valid r)
    {x y : V} {j : Nat} {B : Beacon (Fintype.card V)}
    (hg : B ∈ (Reads.atCut r x 0).node.fg.tree) :
    (eraseBlock B, 0) ∈ (Reads.atCut r y j).node.ac.blocks := by
  have hy : B ∈ (Reads.atCut r y 0).node.fg.tree := hg
  obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).1 B hy
  change (eraseBlock B, u) ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
    (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at hu
  obtain rfl : u = 0 := (Prod.mk.inj (List.mem_singleton.mp hu)).2
  exact Family.blocks_persist hv y (Nat.zero_le j) hu

private theorem restored_cast_prev_slot {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) {s : Nat}
    (hs : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ≤ s) :
    1 ≤ s ∧ b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := by
  let sp := clock ep (Model.pubOf r.1) hn
  obtain ⟨_, hlt, _, hb⟩ := outage_restored_window hout hn
  change outageRestoredLabel sp b₁ ≤ s at hs
  change coverLabel sp b₀ < outageRestoredLabel sp b₁ at hlt
  have hts := (ts_le_iff sp).2 (show (outageRestoredLabel sp b₁ : Int) ≤ s by exact_mod_cast hs)
  exact ⟨by omega, hb.trans (add_le_add_left hts _)⟩

open Classical in
/-- The restored predecessor supplies domain and FULL readiness in the emitting walk,
not just in the indexed call's pre-state. The walk must be tied to the same entry. -/
theorem restored_cast_walk_domain_ready (clean : CleanRun r) {avail : PayloadId → Time → Prop}
    (adm : Admissible ep r avail) {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁)
    (post : PostStopService r b₁) {v u : HeadVote (Fintype.card V)} {i p j : Nat}
    {q : Tally (Fintype.card V)} {P : Node}
    (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i) (hqv : q.emittedHead = some v)
    (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (prior : EmittedAt r u j) (_earlier : j < i) (slot : v.slot = u.slot + 1)
    (restore : b₁ ≤ 4 * r.1.ΔAC * u.slot + r.1.ΔAC)
    (path : RunExtends r P u.target) (fast : OutageLiveFastCompatible r P i)
    (above : Extends q.frame ⟨q.frame.F.root, .pending⟩ P)
    (pre : ACServiceBefore r b₀) {σ : Nat} (origin : OriginBy r b₀ σ P)
    (rowsAll : ∀ x n p', n ≤ i → HonestCut r x (n + 1) →
      ∀ Y ∈ (fgBeforeCall r x n p').tree, ∀ row ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (n + 1)) →
        CompatibleNodes r P ⟨row.T, .pending⟩)
    (rowsRun : ∀ (row : Goldilocks.FG.Att (Fintype.card V)) (j : Nat) (t : Time)
      (o : Wire.Object (Fintype.card V)), j < i → r.2.SendsAt (r.2.key row.val) j t →
      o ∈ r.2.releasesAt j → o.msg = .data (.fg row) →
      r.2.point.HonestAt (r.2.key row.val) (evtTime r j) → CompatibleNodes r P ⟨row.T, .pending⟩)
    (carry : ∀ (w c : HeadVote (Fintype.card V)) (k m : Nat), EmittedAt r w k →
      w.slot = u.slot + 1 → EmittedAt r c m → c.slot = u.slot →
      let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
      let cc := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
      r.2.key c.signer ∈ (r.2.point.retain (evtTime r k)).readyAt cc (evtTime r k) →
      RunExtends r P c.target) :
    let sp := Family.params (Reads.atCut r (r.2.key v.signer) i)
    ∀ A : State sp.n, WalkInput sp q false A →
      (∀ x ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
        x ∈ A.blocks ∨ (eraseBlock x.1, x.2) ∈ A.blocks) →
      (∀ x ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.observations, x ∈ A.observations) →
      (u.target.status = .full → A.targetStamp u.target <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time))) →
      (∃ (e : LogEntry sp) (ℓ : ACLabel (epbsAC sp)),
        (eventLog r (r.2.key v.signer) i)[p]? = some e ∧ e.cut = .ac ℓ ∧ q ∈ tallyDelta e ∧
        q.frame = eraseFrame ℓ.frame) →
      (∀ a d, q.walkDomain = some (a, d) → ∀ z, Extends q.frame z P → d z) ∧
      (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ P →
        ReadyPayload C A.holds (fun E => ∃ t < sp.ts (sp.slot q.time) + sp.Δ,
          (⟨E.slot, E.root, E.payload⟩, t) ∈ A.observations) id) := by
  intro sp A hWI hKeep hEnv hObs fullStamp ⟨e, ℓ, he, hc, _, hqf⟩
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hi, hy, _⟩ := honestHeadAt_iff.mp cast
  have hiH : HonestCut r (r.2.key v.signer) (i + 1) := ⟨Nat.succ_le_of_lt hi, hy⟩
  have awake := cast_awakeOnClosed hv hq hqv hy
  rw [slot, Nat.add_sub_cancel] at awake
  have hfr := acCall_frame_eq_replay he hc
  -- the call store's finalized block is below `P`
  have floor : RunExtends r
      ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P := by
    have h := runExtends_of_tally hv hi hy hq above
    rw [hqf, hfr] at h
    exact h
  have floorℓ : RunExtends r ⟨ℓ.frame.F.root, .pending⟩ P := by rw [hfr]; exact floor
  -- the four inputs of the frozen line
  have early := restored_cast_origin_line_before_freeze clean hout pre post hq hqv cast slot awake
    restore origin floor hKeep
  have scored := restored_slot_scored clean adm hout pre post restore carry
  have timing := restored_cast_named_line_before_freeze clean hout post hq hqv cast slot awake
    restore fast floor hKeep (fun hearly _ hBx hBxr hBxv =>
      restored_early_timing clean adm hout pre post hq hqv cast slot awake restore
        (by rw [← slot]; exact hearly) rowsAll (fun w k qw _ => scored w k qw) floor hKeep
        hBx hBxr hBxv rowsRun)
  -- the predecessor's target block, held before the freeze
  obtain ⟨Q, hQ, hQa, hhon⟩ := emittedAt_iff.mp prior
  obtain ⟨send, time, _, hdeadline⟩ := head_cast_sends hv hQ hQa
  have hx := time ▸ hhon
  obtain ⟨B, _, hB, -, hBr, source⟩ := head_tally_target_source hv hQ hQa hx
  have anc := restored_cast_floor_ancestry clean hiH floor path B hB hBr
  have stamp : ∃ t < 4 * r.1.ΔAC * u.slot + 3 * r.1.ΔAC,
      (eraseBlock B, t) ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks ∧
      ∃ c ≤ i, B ∈ (Reads.atCut r (r.2.key v.signer) c).node.fg.tree ∧
        r.2.cutTime c < 4 * r.1.ΔAC * u.slot + 3 * r.1.ΔAC := by
    rcases source with hg | ⟨k, _, hk, haccept, _, hkj⟩
    · have hB0 : B ∈ (Reads.atCut r (r.2.key v.signer) 0).node.fg.tree := hg
      exact ⟨0, by positivity, restored_cast_initial_block_stamp hv hg, 0, Nat.zero_le i, hB0,
        by change (0 : Time) < _; positivity⟩
    · exact restored_cast_prev_block_stamp hv post cast slot awake restore hk haccept
        (hkj.trans hdeadline) anc
  obtain ⟨t, ht, htB, c, hci, hcB, hctime⟩ := stamp
  have hfreeze := (cast_times hv hq hqv (by omega)).2.1
  rw [slot, Nat.add_sub_cancel] at hfreeze
  have hkf : r.2.cutTime c < Goldilocks.AC.freeze sp (sp.slot q.time) := hfreeze ▸ hctime
  -- `P` is below the predecessor's target in the cast frame
  have htree := (fgBeforeCall_tree_bounds (r.2.key v.signer) i p).1
    (atCut_tree_mono (r.2.key v.signer) hci hcB)
  have hlocal := ProtocolBlocks.anc_of_anc_universe
    (reachable_fgBeforeCall (r := r) (r.2.key v.signer) i p) (honestBlocks_coherent clean)
    (fun _ hm => honestBlocks_of_cut hv hiH
      ((fgBeforeCall_tree_bounds (r.2.key v.signer) i p).2 hm)) anc htree
  have frameB : B ∈ ℓ.frame.tree := hfr.symm ▸ ⟨htree, hlocal⟩
  have pathF : Extends q.frame P u.target := hqf ▸
    (restored_cast_path_in_frame clean hiH he hc floorℓ path ⟨eraseBlock B, ⟨B, frameB, rfl⟩,
      hBr⟩).2
  exact restored_cast_walk_domain_ready_of clean adm post hq hqv cast prior slot restore path above
    he hc hqf hWI hKeep hEnv hObs hci hcB hBr hkf pathF early timing fullStamp

-- The proof (`restored_pre_tally_writer_compatible`) needs only some of these premises.
set_option linter.unusedVariables false in
open Classical in
/-- An indexed writer before the same event's emitting HEAD is compatible using only
strictly earlier cast and lock lines. The current HEAD is not an induction input. -/
theorem restored_cast_pre_tally_lock_compatible (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Admissible ep r avail)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁)
    (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    (hn : 0 < (Model.pubOf r.1).n) (kernel : PrefixKernel r b₀) {σ : Nat} {P : Node}
    (origin : OriginBy r b₀ σ P) (source : 4 * r.1.ΔAC * σ ≤ T)
    (nonGenesis : P.root ≠ ep.genesisRoot)
    {i k k' : Nat} {v : HeadVote (Fintype.card V)} {q q' : Tally (Fintype.card V)}
    (honest : r.2.point.HonestAt (r.2.key v.signer) (evtTime r i))
    (cast : (Reads.talliesAt r (r.2.key v.signer) i)[k]? = some q)
    (emits : q.emittedHead = some v)
    (writer : (Reads.talliesAt r (r.2.key v.signer) i)[k']? = some q') (before : k' < k)
    (late : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot)
    (earlier : ∀ j < i, ∀ u, EmittedAt r u j →
      (outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < u.slot ∨
        u.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ∧
          r.2.point.AwakeOnClosed (r.2.key u.signer)
            (outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon) (evtTime r j)) →
      RunExtends r P u.target)
    (holder : OutageHolderLine (r := r) hn T b₀ b₁ P i)
    (fast : OutageLiveFastCompatible r P i)
    (atCut : ∀ y, HonestCut r y i → ∀ l ∈ (Reads.atCut r y i).node.ac.locks,
      CompatibleNodes r P l.target)
    (stored : ∀ y j, j < i → HonestCut r y (j + 1) →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
        (eventLog r y j)[p]? = some e → ∀ l ∈ e.acPre.locks, CompatibleNodes r P l.target)
    (pool : ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧
      ((∃ t, (c, t) ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.heads) ∨
        (∃ o x, r.2.events[i]? = some (.deliver (r.2.key v.signer) o (evtTime r i)) ∧
          x ∈ o.parts ∧ x.msg = .data (.ac (.head c)) ∧ Wire.authentic x (.head c)) ∨
        c.slot < v.slot))
    {l : Lock} {x : Node} (lockSlot : q'.slot = l.slot)
    (lockKind : q'.kind = .optimistic → l.fast = true)
    (confirms : Compat.Confirms (Family.params (Reads.atCut r (r.2.key v.signer) i)) q' x)
    (path : LocalExtends (Reads.atCut r (r.2.key v.signer) (i + 1)) l.target x) :
    CompatibleNodes r P l.target := by
  exact restored_pre_tally_writer_compatible clean hout hn honest (List.mem_of_getElem? cast)
    emits (List.mem_of_getElem? writer) late
    (fun j hj u hu hs => earlier j hj u hu (Or.inl hs)) pool confirms path

open Classical in
theorem restored_cast_prev_good (hv : (epbsSystem ep V).Valid r) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    {i j : Nat} {v a : HeadVote (Fintype.card V)} (he : EmittedAt r v i)
    (earlier : j < i) (slot : v.slot = a.slot + 1) :
    let sp := clock ep (Model.pubOf r.1) hn
    let j₁ := outageRestoredLabel sp b₁
    let d := evtTime r i
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    j₁ < v.slot → r.2.key a.signer ∈ (r.2.point.retain d).readyAt c d →
    j₁ < a.slot ∨ a.slot = j₁ ∧ r.2.point.AwakeOnClosed (r.2.key a.signer)
      (outageWinStart sp b₀ r.2.horizon) (evtTime r j) := by
  intro sp j₁ d η c late ready
  by_cases later : j₁ < a.slot
  · exact Or.inl later
  have first : a.slot = j₁ := by omega
  have hi := emittedAt_lt_length hv he
  have hor : d ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (i + 1) hi
  have ht := (emittedAt_time hv he).2
  change d ≤ 4 * r.1.ΔAC * v.slot + r.1.ΔAC at ht
  rw [slot, first] at ht
  push_cast at ht
  have hgate : d ≤ 4 * r.1.ΔAC * j₁ + 6 * r.1.ΔAC := by linarith [r.1.ΔAC_pos]
  have hlook := first_restored_cast_arming_lookback hout hn hv.horizon_nonneg hgate hor
  have haw := (outage_holder_awake_at_endpoint (b₀ := b₀) hn hlook ready).1
  exact Or.inr ⟨first, fun t hw ht => haw t hw (ht.trans (evtTime_mono hv earlier.le hi))⟩

open Classical in
/-- The strict cast line protects a predecessor ballot from a holder ready at any
recipient cast in the successor slot, including the first restored predecessor. -/
theorem restored_slot_holder_carry (hv : (epbsSystem ep V).Valid r) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    {s n : Nat} {v : HeadVote (Fintype.card V)} (he : EmittedAt r v n)
    (succession : v.slot = s + 1)
    (late : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot) {P : Node}
    (prev : ∀ i < n, ∀ b, EmittedAt r b i →
      (outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < b.slot ∨
        b.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ∧
          r.2.point.AwakeOnClosed (r.2.key b.signer)
            (outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon) (evtTime r i)) →
      RunExtends r P b.target) :
    ∀ (w c : HeadVote (Fintype.card V)) (k m : Nat), EmittedAt r w k → w.slot = s + 1 →
      EmittedAt r c m → c.slot = s →
      let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
      let cc := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
      r.2.key c.signer ∈ (r.2.point.retain (evtTime r k)).readyAt cc (evtTime r k) →
      RunExtends r P c.target := by
  intro w c k m hw hws hc hcs η cc ready
  have hmn := lt_of_evtTime_lt hv (emittedAt_lt_length hv hc)
    (emittedAt_time_lt hv hc he (by omega))
  have hmk := lt_of_evtTime_lt hv (emittedAt_lt_length hv hc)
    (emittedAt_time_lt hv hc hw (by omega))
  have late' : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < w.slot := by
    rwa [hws, ← succession]
  exact prev m hmn c hc
    (restored_cast_prev_good hv hout hn hw hmk (by omega) late' ready)

open Classical in
theorem restored_cast_supported_paths (clean : CleanRun r) {avail : PayloadId → Time → Prop}
    {T b₀ b₁ : Time}
    (adm : Admissible ep r avail) (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    (hn : 0 < (Model.pubOf r.1).n) {i : Nat} {v : HeadVote (Fintype.card V)}
    (he : EmittedAt r v i) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i) (hqv : q.emittedHead = some v)
    (honest : HonestCut r (r.2.key v.signer) (i + 1)) {P : Node} {s : Nat} (slot : v.slot = s + 1)
    (late : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot)
    (prev : ∀ j < i, ∀ a, EmittedAt r a j →
      (outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < a.slot ∨
        a.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ∧
          r.2.point.AwakeOnClosed (r.2.key a.signer)
            (outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon) (evtTime r j)) →
      RunExtends r P a.target) :
    let y := r.2.key v.signer
    let sp := Family.params (Reads.atCut r y i)
    let d := evtTime r i
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let H := (r.2.sel (.c1 s)).filter (fun k => r.2.key k ∈ (r.2.point.retain d).readyAt c d)
    ∀ (p : Nat) (e : LogEntry sp) (ℓ : ACLabel (epbsAC sp)) (W : State sp.n),
      (eventLog r y i)[p]? = some e → e.cut = .ac ℓ → HonestHeadAt r y i p v →
      q.frame = eraseFrame ℓ.frame → AC.joined sp e.acPre d →
      q ∈ tallyDelta e → q.slot = sp.slot q.time - 1 →
      q.heads = AC.views sp W q.frame q.time false →
      e.acPre.heads ⊆ W.heads → W.heads ⊆ (Reads.atCut r y (i + 1)).node.ac.heads →
      (Reads.atCut r y i).node.ac.blocks ⊆ W.blocks → e.acPre.envelopes ⊆ W.envelopes →
      RunExtends r ⟨ℓ.frame.F.root, .pending⟩ P →
      ∀ k ∈ H, ∃ j a, j < i ∧ a.signer = k ∧ a.slot = s ∧ EmittedAt r a j ∧
        RunExtends r P a.target ∧ Extends q.frame ⟨q.frame.F.root, .pending⟩ P ∧
        a ∈ q.heads.held ∧ a ∈ q.heads.support ∧ Extends q.frame P a.target ∧
        (∀ b ∈ q.heads.held, b.signer = k → b = a) ∧
        ∃ (B : Beacon (Fintype.card V)) (c : Nat), c ≤ i ∧
          B ∈ (Reads.atCut r y c).node.fg.tree ∧ B.root = a.target.root ∧
          r.2.cutTime c < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧
          (a.target.status = .full → ∃ E t, (E, t) ∈ e.acPre.envelopes ∧
            t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧ E.Binds (eraseBlock B) id) := by
  intro y sp d η c H p e ℓ W log cut cast hf joined delta qs views pre pool blocks env floor k hk
  obtain ⟨hpos, hrestore⟩ := restored_cast_prev_slot hout hn (s := s) (by omega)
  obtain ⟨hseat, hready⟩ := Finset.mem_filter.mp hk
  obtain ⟨j, a, ji, signer, label, emitted, _⟩ :=
    restored_cast_prev_holder clean.1 he slot hpos hseat hready
  have succession := slot.trans (congrArg (· + 1) label).symm
  have ready : r.2.key a.signer ∈ (r.2.point.retain d).readyAt c d := signer.symm ▸ hready
  have path := prev j ji a emitted
    (restored_cast_prev_good clean.1 hout hn he ji succession late ready)
  have ha : r.2.point.HonestAt (r.2.key a.signer) d := (Finset.mem_filter.mp ready).2.1
  have floor' := (acCall_frame_eq_replay log cut) ▸ floor
  obtain ⟨held, sup, unique, B, frameB, root, t, ti, tree, time, fullReceipt⟩ :=
    restored_cast_prev_support clean adm post hq hqv ha succession
      (label.symm ▸ hrestore) emitted p e ℓ W log cut cast hf joined delta qs views pre pool blocks
      env (restored_cast_floor_ancestry clean honest floor' path)
      (fun B hB => ⟨0, restored_cast_initial_block_stamp clean.1 hB, le_rfl⟩)
  obtain ⟨hF, hPa⟩ := restored_cast_path_in_frame clean honest log cut floor path
    (hf ▸ ⟨eraseBlock B, frameB, root⟩)
  exact ⟨j, a, ji, signer, label, emitted, path, hf.symm ▸ hF, held, sup, hf.symm ▸ hPa,
    fun b hb hbk => unique b hb (hbk.trans signer.symm), B, t, ti, tree, root, label ▸ time,
    label ▸ fullReceipt⟩

end RestoredCast

open Classical in
/-- The restored cast line and the three strict-cut lines are proved together at a
non-genesis origin, and then restricted to the source read below that origin. -/
theorem outage_post_window_carry_and_lines {r : (epbsSystem ep V).Run} {avail T b₀ b₁ x}
    (clean : CleanRun r) (adm : Admissible ep r avail) (hout : OutagePolicy r T b₀ b₁)
    (pre : ACServiceBefore r b₀) (post : PostStopService r b₁) (hx : ReadyRead ep r x T)
    (kernel : PrefixKernel r b₀) {σ : Nat} {P : Node}
    (origin : OriginBy r b₀ σ P) (sourceStart : 4 * r.1.ΔAC * σ ≤ T)
    (below : RunExtends r (confirmedRead r x T) P) (nonGenesis : P.root ≠ ep.genesisRoot) :
    let hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
    let sp := clock ep (Model.pubOf r.1) hn
    let j₁ := outageRestoredLabel sp b₁
    let a := confirmedRead r x T
    (∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
      (j₁ < v.slot ∨ v.slot = j₁ ∧ r.2.point.AwakeOnClosed (r.2.key v.signer)
        (outageWinStart sp b₀ r.2.horizon) (evtTime r i)) → RunExtends r a v.target) ∧
    (∀ n ≤ r.2.events.length,
      OutageHolderLine (r := r) hn T b₀ b₁ a n ∧ OutageLiveFastCompatible r a n ∧
      (∀ y, HonestCut r y n →
        let L := Reads.atCut r y n
        let Φ := Goldilocks.Node.frame L.node
        ∀ l ∈ L.node.ac.locks, (Family.params L).slot L.time ≤ l.expiry →
          (∃ B ∈ Φ.tree, B.root = l.target.root) → CompatibleNodes r a l.target)) := by
  intro hn sp j₁ a
  let w := outageWinStart sp b₀ r.2.horizon
  let z := outageWinEnd sp b₁ r.2.horizon
  let good (v : HeadVote (Fintype.card V)) (i : Nat) := j₁ < v.slot ∨ v.slot = j₁ ∧
    r.2.point.AwakeOnClosed (r.2.key v.signer) w (evtTime r i)
  have hv := clean.1
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨_, _, _, _, hp, _, _, hPv⟩ := outage_origin_supporter hv hout pre origin
  have genesis := genesis_le_of_emitted_target hv (emittedAt_of_honestHeadAt hv hp) hPv
  have self : RunExtends r P P := by
    obtain ⟨B, hB, _⟩ := genesis
    exact ⟨B, hB, .refl⟩
  obtain ⟨hT, hlag, _, _⟩ := hout.1
  have hb₀ : 0 ≤ b₀ := hT.trans ((le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) r.1.ΔAC_pos.le)).trans hlag)
  obtain ⟨hσ, cover, expires, _⟩ := outage_restored_window hout hn
  change (∀ s : Nat, sp.ts s ≤ T → s + ep.k < coverLabel sp b₀) at hσ
  change coverLabel sp b₀ < j₁ at cover
  have gate := outage_restored_gate_le_winEnd hout hn
  change 4 * r.1.ΔAC * j₁ + 6 * r.1.ΔAC ≤ b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC at gate
  obtain ⟨_, lag, stopOrder, budget⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at lag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at budget
  have hk := ep.two_le_k
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by omega)] at lag budget
  have prefixCast {v : HeadVote (Fintype.card V)} {i : Nat} (hem : EmittedAt r v i)
      (stop : evtTime r i ≤ b₀) (hs : σ < v.slot) : RunExtends r P v.target := by
    obtain ⟨q, hq, hvq, hh⟩ := emittedAt_iff.mp hem
    obtain ⟨p, hp⟩ := honestHeadAt_of_recorded hv hq hvq hh
    exact kernel.voteLine σ P origin _ i p v hp stop hs
  have arm {v : HeadVote (Fintype.card V)} {i : Nat} (hem : EmittedAt r v i)
      (hs : v.slot ≤ j₁) (stop : b₀ < evtTime r i) (hz : evtTime r i ≤ z)
      (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) w (evtTime r i))
      (honest : ∀ u ≤ evtTime r i, r.2.point.HonestAt (r.2.key v.signer) u)
      (line : OutageHolderLine (r := r) hn T b₀ b₁ P i)
      (fast : OutageLiveFastCompatible r P i) : RunExtends r P v.target :=
    outage_holder_cast_of_writer clean hout hn kernel origin self sourceStart genesis line
      (fun _ hk => fast.mono hk) hem hz
      (outage_holder_writer_of_window clean adm hout hn pre kernel origin self sourceStart genesis
        nonGenesis line (fun _ hk => fast.mono hk) hem stop (hs.trans expires) hz awake honest)
  have stepLate (n : Nat)
      (prev : ∀ i < n, ∀ v, EmittedAt r v i → good v i → RunExtends r P v.target)
      (line : OutageHolderLine (r := r) hn T b₀ b₁ P n) (fast : OutageLiveFastCompatible r P n)
      (atCut : ∀ y, HonestCut r y n → ∀ l ∈ (Reads.atCut r y n).node.ac.locks,
        CompatibleNodes r P l.target)
      (stored : ∀ y i, i < n → HonestCut r y (i + 1) →
        ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i))),
          (eventLog r y i)[p]? = some e → ∀ l ∈ e.acPre.locks,
          CompatibleNodes r P l.target)
      (v : HeadVote (Fintype.card V)) (he : EmittedAt r v n) (slot : j₁ < v.slot) :
      RunExtends r P v.target := by
    obtain ⟨q, hq, hqv, honestTime⟩ := emittedAt_iff.mp he
    obtain ⟨_, htime, _, _⟩ := head_cast_sends hv hq hqv
    have honest : HonestCut r (r.2.key v.signer) (n + 1) :=
      ⟨Nat.succ_le_of_lt (emittedAt_lt_length hv he), by
        change r.2.point.HonestAt (r.2.key v.signer) (evtTime r n)
        rw [htime]; exact honestTime⟩
    obtain ⟨p, e, ℓ, W, log, cut, cast, frame, joined, delta, qs, views, preH, pool, blocks, env⟩ :=
      restored_cast_voter_pool hv hq hqv honest.2
    rcases outage_finalized_compatible clean hout log cut honest genesis fast with h | floor
    · exact cast_extends_below_root hv (emittedAt_lt_length hv he) honest.2 hq hqv (frame.symm ▸ h)
    let s := v.slot - 1
    have succession : v.slot = s + 1 := by dsimp [s]; omega
    have support := restored_cast_supported_paths clean adm hout post hn he hq hqv honest succession
      slot prev p e ℓ W log cut cast frame joined delta qs views preH pool blocks env floor
    obtain ⟨readySeat, cover⟩ := restored_cast_cover_of_supported hv hout hq hqv succession W views
      pool (P := P) (fun k hk => by
        obtain ⟨_, u, _, huk, _, _, _, _, held, sup, path, unique, _⟩ := support k hk
        exact ⟨u, held, huk, sup, path, unique⟩)
    obtain ⟨k, hk⟩ := readySeat
    obtain ⟨j, u, hj, _, uslot, prior, path, above, _, _, pathF, _, B, c, hcn, tree, root, early,
      fullReceipt⟩ := support k hk
    have usucc := succession.trans (congrArg (· + 1) uslot).symm
    have restored : j₁ ≤ s := by omega
    have restore := uslot.symm ▸ (restored_cast_prev_slot hout hn restored).2
    have rowsAll : ∀ x k p', k ≤ n → HonestCut r x (k + 1) →
        ∀ Y ∈ (fgBeforeCall r x k p').tree, ∀ row ∈ Y.fgPayload,
          r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (k + 1)) →
          CompatibleNodes r P ⟨row.T, .pending⟩ :=
      fun _ _ _ hk hx _ hY _ hrow hhon =>
        outage_replayed_row_pending_compatible clean hx.1 (fast.mono hk) hY hrow hhon
    have rowsRun : ∀ (row : Goldilocks.FG.Att (Fintype.card V)) (k : Nat) (t : Time)
        (o : Wire.Object (Fintype.card V)), k < n → r.2.SendsAt (r.2.key row.val) k t →
        o ∈ r.2.releasesAt k → o.msg = .data (.fg row) →
        r.2.point.HonestAt (r.2.key row.val) (evtTime r k) →
        CompatibleNodes r P ⟨row.T, .pending⟩ :=
      fun _ _ _ _ hk hs ho hm hhon =>
        outage_released_row_pending_compatible clean fast hk hs ho hm hhon
    have carry := restored_slot_holder_carry hv hout hn he succession slot prev
    let y := r.2.key v.signer
    let params := Family.params (Reads.atCut r y n)
    obtain ⟨A, idx, hidx, walk, emits, lockWriters, _, _, _, guard, provenance, keep, hEnv, hObs⟩ :=
      walkInput_of_head_cast_emit_order_retained r hv hq hqv
    have hsub := store_subset_honestBlocks hv honest.1 honest.2
    have hf := hsub (Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (n + 1))).1).1
    have castSlot := (cast_times hv hq hqv (by omega)).1
    have freeze := (cast_times hv hq hqv (by omega)).2.1
    rw [succession, Nat.add_sub_cancel] at freeze
    have heldEarly : r.2.cutTime c < Goldilocks.AC.freeze params (params.slot q.time) :=
      freeze.symm ▸ early
    have pendingStamp (D : Beacon (Fintype.card V))
        (held : D ∈ (Reads.atCut r y c).node.fg.tree) :
        A.targetStamp ⟨D.root, .pending⟩ <
          Goldilocks.AC.ETime.of (Goldilocks.AC.freeze params (params.slot q.time)) := by
      obtain ⟨t, htc, hD⟩ := block_entry_of_early_cut hv (emittedAt_lt_length hv he) hcn held
      have hD' : (eraseBlock D, t) ∈ A.blocks := by
        rcases keep _ hD with h | h
        · exact h
        · change (eraseBlock (eraseBlock D), t) ∈ A.blocks at h
          rwa [eraseBlock_idem] at h
      unfold State.targetStamp
      simp only [reduceCtorEq, ↓reduceIte]
      apply stamp_lt_iff_entry.mpr
      exact ⟨_, hD', rfl, by
        simpa only [Goldilocks.AC.ETime.of, WithBot.coe_lt_coe, WithTop.coe_lt_coe] using
          htc.trans_lt heldEarly⟩
    have earlyAncestors : ∀ Bx ∈ (fgBeforeCall r y n p).tree, Bx.root = P.root →
        ∀ D ∈ (fgBeforeCall r y n p).tree, (fgBeforeCall r y n p).Anc D Bx →
          A.targetStamp ⟨D.root, .pending⟩ <
            Goldilocks.AC.ETime.of (Goldilocks.AC.freeze params (params.slot q.time)) := by
      intro Bx hBx hx D _ hDBx
      have subCall : (fgBeforeCall r y n p).tree ⊆ HonestBlocks r :=
        fun _ h => hsub ((fgBeforeCall_tree_bounds y n p).2 h)
      have subEarly : (Reads.atCut r y c).node.fg.tree ⊆ HonestBlocks r :=
        fun _ h => honestBlocks_of_cut hv (honestCut_of_le hv (hcn.trans (Nat.le_succ n)) honest) h
      have coherent := honestBlocks_coherent clean
      obtain ⟨K, _, hpath⟩ := runExtends_iff.mp path
      change Extends _ _ ⟨u.target.root, u.target.status⟩ at hpath
      rw [← root] at hpath
      obtain ⟨X, hX, hrX, hXB⟩ := anc_of_extends_to (Φ := ⟨HonestBlocks r, K, ∅⟩)
        coherent.1 (subEarly tree) hpath
      have eq := coherent.1 hX (subCall hBx) (hrX.trans hx.symm)
      have isAnc := (Goldilocks.Anc.mono subCall hDBx).trans (eq ▸ hXB)
      have localAnc := ProtocolBlocks.anc_of_anc_universe
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y c)).1 coherent subEarly isAnc tree
      exact pendingStamp D (anc_mem_left localAnc tree)
    have fullStamp (full : u.target.status = .full) :
        A.targetStamp u.target < Goldilocks.AC.ETime.of
          (Goldilocks.AC.freeze params (params.slot q.time)) := by
      obtain ⟨t, htc, hB⟩ := block_entry_of_early_cut hv (emittedAt_lt_length hv he) hcn tree
      have hB' : (eraseBlock B, t) ∈ A.blocks := by
        rcases keep _ hB with h | h
        · exact h
        · change (eraseBlock (eraseBlock B), t) ∈ A.blocks at h
          rwa [eraseBlock_idem] at h
      obtain ⟨E, w, hwE, hw, binds⟩ := fullReceipt full
      have hwCast : w < evtTime r n := by
        have hStart : 4 * r.1.ΔAC * (v.slot : Time) ≤ evtTime r n := (emittedAt_time hv he).1
        rw [succession] at hStart
        push_cast at hStart
        linarith only [hStart, hw, r.1.ΔAC_pos]
      have hm := List.mem_of_getElem? log
      have hpost := entry_envelopes_cut hv y hm _ ((entry_payload_step hv y hm).1 _ hwE)
      have hEA : (E, w) ∈ A.envelopes := by
        rcases (envelope_step r.2 hv y n (emittedAt_lt_length hv he)).2 _ hpost with h | h
        · exact hEnv _ h
        · exact (hwCast.ne h).elim
      unfold State.targetStamp
      simp only [full, ↓reduceIte, max_lt_iff]
      exact ⟨stamp_lt_iff_entry.mpr ⟨_, hB', root, by
          simpa only [Goldilocks.AC.ETime.of, WithBot.coe_lt_coe, WithTop.coe_lt_coe] using
            htc.trans_lt heldEarly⟩,
        stamp_lt_iff_entry.mpr ⟨_, hEA, ⟨_, t, hB', root, binds⟩,
          by simpa only [Goldilocks.AC.ETime.of, WithBot.coe_lt_coe, WithTop.coe_lt_coe] using
            (show w < Goldilocks.AC.freeze params (params.slot q.time) from freeze.symm ▸ hw)⟩⟩
    have locks : ∀ l ∈ A.locks, CompatibleNodes r P l.target := by
      intro l hl
      rcases lockWriters l hl with ⟨k, hk, _, _, _, path⟩ |
        ⟨idx', q', hq', before, lockSlot, lockKind, ⟨u, confirms, path⟩, _, ballotPool⟩
      · exact CompatibleNodes.below clean (atCut y (honestCut_of_le hv (by omega) honest) k hk)
          (runExtends_of_local hsub hf path)
      · refine restored_cast_pre_tally_lock_compatible clean adm hout pre post hn kernel origin
          sourceStart nonGenesis honest.2 hidx hqv hq' before slot prev line fast atCut stored
          (fun b hb => ?_) lockSlot lockKind confirms path
        obtain ⟨hbs, t, ht⟩ := ballotPool b hb
        refine ⟨hbs, ?_⟩
        rcases provenance (b, t) ht with h | h | h
        · exact Or.inl ⟨t, h⟩
        · exact Or.inr (Or.inl (htime.symm ▸ h))
        · change (b.slot : Int) ≤ A.voted at h
          change A.voted < (params.slot q.time : Int) at guard
          rw [castSlot] at guard
          exact Or.inr (Or.inr (by omega))
    suffices h : (∀ a d, q.walkDomain = some (a, d) → ∀ z, Extends q.frame z P → d z) ∧
        (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ P →
          ReadyPayload C A.holds (fun E => ∃ t < params.ts (params.slot q.time) + params.Δ,
            (⟨E.slot, E.root, E.payload⟩, t) ∈ A.observations) id) by
      exact cast_above_origin_of_domain clean hq hqv honest.2 cover walk emits locks h.1 h.2
    -- The proof must transport the indexed call's receipts to this emitting state.
    sorry
  let writers (n : Nat) : Prop :=
    ∀ {y i l q u}, b₀ < evtTime r i → WrittenBy r l n y i q u → FastWriter r l y i q →
      (q.kind = .optimistic → l.fast = true) → True →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i)))
        (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))),
        (eventLog r y i)[p]? = some e → e.cut = .ac ℓ → q ∈ tallyDelta e →
        q.frame = eraseFrame ℓ.frame → l ∈ e.acPost.locks →
        (∀ k ∈ e.acPre.locks, True → CompatibleNodes r P k.target) → CompatibleNodes r P l.target
  have slowStep (n : Nat)
      (cast : ∀ i < n + 1, ∀ v, EmittedAt r v i → good v i → RunExtends r P v.target)
      {y : V} {l : Lock} {q : Tally (Fintype.card V)} {u : Node}
      (written : WrittenBy r l (n + 1) y n q u) (regular : q.kind = .regular)
      (restored : b₁ ≤ 4 * r.1.ΔAC * q.slot + r.1.ΔAC) : CompatibleNodes r P l.target := by
    obtain ⟨_, hn', hy, hq, _, _, hcf, path⟩ := writtenBy_iff.mp written
    have hfirst : j₁ ≤ q.slot :=
      (outageRestoredLabel_spec (sp := sp) hT lag stopOrder budget).2 _ restored
    have hs : 1 ≤ q.slot := by omega
    have cmp := restored_regular_writer_of_casts (a := P) clean hout post hs hy hq regular
      hcf restored
    obtain ⟨_, _, _, _, _, hReg, _⟩ := Family.regular_event hv y hq regular
    have hstamp := (tally_frame_retained r.2 hv y n hn' q hq).1
    change q.time = evtTime r n at hstamp
    have hphase := (AC.regTally_iff.mp hReg).1
    have hd : evtTime r n = 4 * r.1.ΔAC * q.slot + 6 * r.1.ΔAC := by
      rw [← hstamp, hphase]
      change 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC = _
      push_cast; ring
    have hPx : CompatibleNodes r P u := cmp (by
      intro b i hem hslot htime hR
      obtain ⟨Q, hQ, hQb, _⟩ := emittedAt_iff.mp hem
      have hend := (head_cast_sends hv hQ hQb).2.2.2
      rw [hslot] at hend
      have hi : i < n :=
        lt_of_evtTime_lt hv (emittedAt_lt_length hv hem) (by linarith [r.1.ΔAC_pos])
      rcases hfirst.lt_or_eq with late | first
      · exact cast i (hi.trans (Nat.lt_succ_self n)) b hem (Or.inl (hslot ▸ late))
      · rw [← first] at hd
        have haw := outage_holder_awake_at_endpoint (b₀ := b₀) hn
          (d := evtTime r n) (y := r.2.key b.signer)
        have hlook : max 0 (evtTime r n - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ w := by
          rw [show w = outageWinStart sp b₀ r.2.horizon from rfl, outageWinStart_eq]
          apply le_min
          · apply max_le_max le_rfl
            change evtTime r n - (12 * (ep.k : Time) + 7) * r.1.ΔAC ≤
              b₀ - (4 * (ep.k : Time) + 6) * r.1.ΔAC
            have hk' : (2 : Time) ≤ ep.k := by exact_mod_cast hk
            have hΔ := r.1.ΔAC_pos
            nlinarith only [hd, gate, budget, mul_nonneg (sub_nonneg.mpr hk') hΔ.le, hΔ]
          · have hor := laws.cutTime_le_horizon (n + 1) (Nat.succ_le_of_lt hn')
            change evtTime r n ≤ r.2.horizon at hor
            exact max_le hv.horizon_nonneg ((sub_le_self _ (mul_nonneg (by positivity)
              r.1.ΔAC_pos.le)).trans hor)
        exact cast i (hi.trans (Nat.lt_succ_self n)) b hem (Or.inr ⟨hslot.trans first.symm,
          fun t hwt hti => (haw hlook hR).1 t hwt (hti.trans htime)⟩))
    exact hPx.elim (fun h => run_extends_total clean h path) (fun h => Or.inr (path.trans h))
  have all (n : Nat) :
      (∀ i < n, ∀ v, EmittedAt r v i → good v i → RunExtends r P v.target) ∧
      OutageHolderLine (r := r) hn T b₀ b₁ P n ∧ writers n := by
    induction n with
    | zero =>
      refine ⟨fun i hi => (Nat.not_lt_zero i hi).elim,
        outageHolderLine_iff.mpr (fun i hi => (Nat.not_lt_zero i hi).elim), ?_⟩
      intro y i l q u _ hw
      exact (Nat.not_lt_zero i (writtenBy_iff.mp hw).1).elim
    | succ n ih =>
      obtain ⟨prev, holder, prevWriters⟩ := ih
      obtain ⟨atCut, stored⟩ := outage_stored_of_writers clean kernel origin self genesis hb₀
        (fun _ => True) prevWriters
      have fast := outage_live_fast_of_entry_locks (a := P) (cut := n) clean
        (fun y i hi hy p e he l hl _ => stored y i hi hy p e he l hl trivial)
      have cast (v : HeadVote (Fintype.card V)) (hem : EmittedAt r v n) (hg : good v n) :
          RunExtends r P v.target := by
        rcases hg with h | ⟨hslot, awake⟩
        · exact stepLate n prev holder fast (fun y hy l hl => atCut y n le_rfl hy l hl trivial)
            (fun y i hi hy p e he l hl => stored y i hi hy p e he l hl trivial) v hem h
        have hσv : σ < v.slot := by
          have h := hσ σ sourceStart
          omega
        rcases le_or_gt (evtTime r n) b₀ with stop | stop
        · exact prefixCast hem stop hσv
        obtain ⟨q, hq, hvq, hh⟩ := emittedAt_iff.mp hem
        obtain ⟨_, ht, _, hend⟩ := head_cast_sends hv hq hvq
        have hΔ := r.1.ΔAC_pos
        have hz : evtTime r n ≤ z := by
          rw [show z = outageWinEnd sp b₁ r.2.horizon from rfl, outageWinEnd_eq]
          refine le_min ?_ (laws.cutTime_le_horizon (n + 1)
            (Nat.succ_le_of_lt (emittedAt_lt_length hv hem)))
          rw [hslot] at hend
          change evtTime r n ≤ b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC
          linarith
        exact arm hem hslot.le stop hz awake
          (fun u hu hf => (ht ▸ hh) (r.2.point.faultyAt_mono hu hf)) holder fast
      have casts : ∀ i < n + 1, ∀ v, EmittedAt r v i → good v i → RunExtends r P v.target := by
        intro i hi v hem hg
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
        · exact prev i h v hem hg
        · exact cast v hem hg
      have holders : OutageHolderLine (r := r) hn T b₀ b₁ P (n + 1) := by
        apply outageHolderLine_iff.mpr
        intro i hi v hem hR later hw hz
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
        · exact holder.cast_extends h hem hR later hw hz
        by_cases hvslot : j₁ < v.slot
        · exact cast v hem (Or.inl hvslot)
        rcases le_or_gt (evtTime r i) b₀ with stop | stop
        · have hs : σ < v.slot := by
            by_contra! h
            exact later.not_ge (((ts_le_iff sp).2 (by exact_mod_cast h)).trans sourceStart)
          exact prefixCast hem stop hs
        obtain ⟨awake, honest⟩ := outage_holder_window hout hn hv.horizon_nonneg hR
        exact arm hem (Nat.le_of_not_gt hvslot) stop hz
          (fun u hu hi => awake u hu (hi.trans hz)) (fun u hu => honest u (hu.trans hz)) holder fast
      refine ⟨casts, holders, ?_⟩
      intro y i l q u stop written wf opt _ p e ℓ he hc hq hfr hl ihCall
      by_cases hf : l.fast = true
      swap
      · obtain ⟨hi, hil, hy, qmem, qslot, hp, hconf, hpath⟩ := writtenBy_iff.mp written
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
        · exact prevWriters stop (writtenBy_iff.mpr ⟨hi', hil, hy, qmem, qslot, hp, hconf, hpath⟩)
            wf opt trivial p e ℓ he hc hq hfr hl ihCall
        have reg : q.kind = .regular := ((Compat.confirms_iff.mp hconf).resolve_right
          (fun h => hf (opt h.1))).1
        rcases le_or_gt b₁ (4 * r.1.ΔAC * q.slot + r.1.ΔAC) with restored | interior
        · exact slowStep i casts written reg restored
        obtain ⟨selfKey, replay⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
        have hnr : ℓ.call ≠ .restart := by
          intro h
          rw [h] at replay
          have eq := (congrArg (fun z => z.1.tallies) replay).symm
          change e.acPost.tallies = e.acPre.tallies at eq
          rw [tallyDelta_eq, eq, Nat.sub_self, List.take_zero] at hq
          cases hq
        obtain ⟨qs, hqs, hreg⟩ := AC.regular_step e.acPre ℓ.frame (evtTime r i) selfKey ℓ.call hnr
        rw [replay] at hqs
        have hq' := hq
        rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hq'
        obtain ⟨htick, htime, hReg⟩ := hreg q hq' reg
        obtain ⟨rfl, _⟩ := eventLog_tick_index he hc htick
        obtain ⟨phase, joined, _⟩ := AC.regTally_iff.mp hReg
        rw [htime] at phase joined
        let cp := Family.params (Reads.atCut r y i)
        have hs : cp.slot (evtTime r i) = q.slot + 1 := by
          apply ProtocolBlocks.slot_of_mem
          · rw [phase]
            have hd : 0 < cp.Δ := r.1.ΔAC_pos
            linarith
          · rw [phase]
            change 4 * r.1.ΔAC * ↑(q.slot + 1) + 2 * r.1.ΔAC <
              4 * r.1.ΔAC * ↑(q.slot + 1 + 1)
            push_cast
            linarith [r.1.ΔAC_pos]
        have hl' : l ∈ (AC.regular cp (eraseState e.acPre) (eraseFrame ℓ.frame)
            (evtTime r i) q.slot).locks := by
          have heq := (AC.tick_keeps_regular (A := eraseState e.acPre) (Φ := eraseFrame ℓ.frame)
            selfKey joined hs phase).1
          rw [htick] at replay
          have hlk := congrArg (fun z => z.1.locks) replay
          change (AC.tick cp (eraseState e.acPre) (eraseFrame ℓ.frame)
            (evtTime r i) selfKey).1.locks = e.acPost.locks at hlk
          exact (heq.symm.trans hlk).symm ▸ hl
        rcases AC.slow_regular_saved hl' (Bool.eq_false_iff.mpr hf) with h | h | h
        · exact ihCall l h trivial
        · obtain ⟨k, hk, _, _, _, _, _, _, path⟩ := AC.mem_live h
          rcases ihCall k hk trivial with cmp | cmp
          · exact run_extends_total clean cmp (runExtends_of_tally hv hil hy qmem (hfr ▸ path))
          · exact Or.inr ((runExtends_of_tally hv hil hy qmem (hfr ▸ path)).trans cmp)
        have floor := outage_finalized_compatible clean hout he hc ⟨hil, hy⟩ genesis fast
        obtain ⟨_, _, _, hNative⟩ := tick_entry_native (List.mem_of_getElem? he) hc htick
        rw [hNative] at floor
        refine outage_interior_slow_writer_compatible clean adm hout hn pre kernel origin self
          sourceStart written reg stop interior floor he hc hq hfr ?_
        intro m hlo hhi
        obtain ⟨v, hsave, hvPath⟩ := h.2.2.2 m hlo (by exact_mod_cast hhi)
        exact ⟨v, hsave, hfr ▸ hvPath⟩
      obtain ⟨hi, hil, _, _, _, _, _, _⟩ := writtenBy_iff.mp written
      rcases le_or_gt (evtTime r i) z with inWindow | late
      · refine outage_window_fast_writer_compatible clean hout stop written wf hf inWindow ?_
        intro later hw k hki b hbs hR hem
        exact holders.cast_extends (hki.trans_lt hi) hem hR (hbs ▸ later) (hbs ▸ hw)
          ((evtTime_mono hv hki hil).trans inWindow)
      · exact outage_late_fast_writer_compatible clean hout hn written wf hf stop gate late
          (fun k hk b hem hslot => casts k (hk.trans_lt hi) b hem (Or.inl hslot))
  refine ⟨fun v i hem hg => below.trans ((all (i + 1)).1 i (Nat.lt_succ_self i) v hem hg), ?_⟩
  intro n _
  obtain ⟨_, holder, writerLine⟩ := all n
  obtain ⟨atCut, stored⟩ := outage_stored_of_writers clean kernel origin self genesis hb₀
    (fun _ => True) writerLine
  have weaken {u : Node} (h : CompatibleNodes r P u) : CompatibleNodes r a u :=
    h.elim (fun h => Or.inl (below.trans h)) (fun h => run_extends_total clean below h)
  refine ⟨outageHolderLine_iff.mpr (fun i hi v he hR later hw hz =>
    below.trans (holder.cast_extends hi he hR later hw hz)), ?_, ?_⟩
  · exact outage_live_fast_of_entry_locks clean
      (fun y i hi hy p e he l hl _ => weaken (stored y i hi hy p e he l hl trivial))
  · intro y hy L Φ l hl _ _
    exact weaken (atCut y n le_rfl hy l hl trivial)

end Consensus.EpbsGoldilocks.Correct

end
