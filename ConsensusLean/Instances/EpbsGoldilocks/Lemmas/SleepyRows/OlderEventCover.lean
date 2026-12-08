module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Settlement
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Earlier confirmations in the Sleepy proposer's view -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

private theorem mem_held_unbounded {n : Nat} {A : State n} {Φ : Frame n} {s : Nat}
    {v : HeadVote n} : v ∈ (A.headView Φ s ⊤).held ↔ ∃ t, (v, t) ∈ A.heads ∧ v.slot = s := by
  classical
  unfold State.headView Pool.read
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v', t⟩, ⟨hm, hs, -⟩, rfl⟩
    exact ⟨t, hm, hs⟩
  · rintro ⟨t, hm, hs⟩
    exact ⟨(v, t), ⟨hm, hs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩, rfl⟩

open Family in
set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- For an origin strictly older than the proposer's voting slot, the ready honest seats supply
a strict cover. The view may hold unresolved ballots: here it is their authenticated targets
in the run, rather than their resolution at the proposal, that matters. -/
private theorem olderLabel_proposal_cover (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon)
    (hfr : AnchoredFrames r) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    {w : V} {j p t : Nat} {x : Node} (hw : r.2.point.HonestAt w (evtTime r j))
    (hx : SlottedConfirmation r w j p t x) (hts : t < s) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
    let sp := Family.params L
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    let W := AC.views sp (eraseState L.node.ac) Φ (4 * r.1.ΔAC * C.slot) true
    ∃ S : Finset (Fin sp.n), (∀ k ∈ S, k ∈ W.participants ∧
        r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * C.slot) ∧
        ∀ a ∈ W.held, a.signer = k → RunExtends r x a.target) ∧
      (W.participants.filter fun k => k ∉ S ∨
        1 < (W.held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := by
  intro L sp Φ W
  have hv := hrun.1.1
  have hΔ := r.1.ΔAC_pos
  let y := r.2.key C.proposer
  let T : Time := 4 * r.1.ΔAC * C.slot
  have hit : evtTime r i = T := Proposed.evtTime_eq hC
  have hT : T = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    dsimp [T]; rw [hs]; push_cast; ring
  have hs0 : (0 : Time) ≤ 4 * r.1.ΔAC * s := by positivity
  have hT0 : 0 ≤ T := by rw [hT]; linarith
  have hTH : T ≤ r.2.horizon := hit ▸ hready.2.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hC.1).1
  have hiHon : r.2.point.HonestAt y (evtTime r i) := hready.2.2.1
  have hrs : ∀ k ≤ i, RestartAt r y k → evtTime r k ≤ 4 * r.1.ΔAC * s := by
    intro k hk hR
    refine (ready_restart_le hv hready hR (Family.evtTime_le_evtTime hv hk hil)).trans ?_
    exact max_le hs0 (by rw [hit, hT]; linarith)
  obtain ⟨q, e, he, hac, -, -⟩ := proposal_call_logged hC (by omega)
  have hcall : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y i)))
      (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))),
      (eventLog r y i)[q]? = some e ∧ e.cut = .ac ℓ := ⟨q, e, _, he, hac⟩
  have hslot : sp.slot T = s + 1 := by
    change sp.slot (4 * r.1.ΔAC * C.slot) = s + 1
    rw [hs]; exact Family.slot_slotStart L s
  have hW : W = (eraseState L.node.ac).headView Φ s ⊤ := by
    change AC.views sp (eraseState L.node.ac) Φ T true = _
    have hn : sp.slot T ≠ 0 := by omega
    unfold AC.views
    simp only [hn, ↓reduceDIte, ↓reduceIte]
    rw [hslot]; rfl
  have held : ∀ a ∈ W.held, ∃ u, (a, u) ∈ (Reads.atCut r y (i + 1)).node.ac.heads ∧
      a.slot = s := by
    intro a ha
    rw [hW] at ha
    obtain ⟨u, hu, hs⟩ := mem_held_unbounded.mp ha
    exact ⟨u, proposalRead_heads_after hv hC _ hu, hs⟩
  let d := min (updateTime r s) r.2.horizon
  have hTd : T ≤ d := le_min (by unfold updateTime; rw [hT]; linarith) hTH
  have hcutd : r.2.cutTime (i + 1) ≤ d := hit.trans_le hTd
  have emitted : ∀ a ∈ W.held, r.2.point.HonestAt (r.2.key a.signer) d →
      a.slot = s ∧ ∃ k, EmittedAt r a k := by
    intro a ha hh
    obtain ⟨u, hu, hs⟩ := held a ha
    obtain ⟨k, -, hk⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hil) hu
      (fun hf => hh (r.2.point.faultyAt_mono hcutd hf))
    exact ⟨hs, k, hk⟩
  let S := W.participants.filter fun k => r.2.point.HonestAt (r.2.key k) d
  have honest_unique : ∀ k ∈ S, (W.held.filter fun a => a.signer = k).card ≤ 1 := by
    intro k hk
    have hh := (Finset.mem_filter.mp hk).2
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨ha, hak⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hbk⟩ := Finset.mem_filter.mp hb
    obtain ⟨has, ja, hja⟩ := emitted a ha (hak ▸ hh)
    obtain ⟨hbs, jb, hjb⟩ := emitted b hb (hbk ▸ hh)
    exact (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)) a b ja jb hja hjb
      (hak.trans hbk.symm) (has.trans hbs.symm)
  refine ⟨S, ?_, ?_⟩
  · intro k hk
    obtain ⟨hp, hh⟩ := Finset.mem_filter.mp hk
    refine ⟨hp, fun hf => hh (r.2.point.faultyAt_mono hTd hf), ?_⟩
    intro a ha hak
    obtain ⟨has, k', hk'⟩ := emitted a ha (hak ▸ hh)
    obtain ⟨z, l, q, e, ℓ, hz, he, hℓ, hem⟩ :=
      honestLogHead_iff.mp (honestLogHead_of_emitted hv hk')
    exact headExtends r hrun hsvc hfr w j p t x hw hx z l q e ℓ a hz he hℓ hem (has ▸ hts)
  let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
  have hth : 4 * r.1.ΔAC * (s : Int) + r.1.ΔAC ≤ r.2.horizon := by rw [hT] at hTH; linarith
  have hbound := committee_bound_capped hrun y s hth
  have hout : (W.participants \ S).card ≤ (K.filter fun v => v ∈ r.2.point.faultyAt d).card := by
    refine (Finset.card_map r.2.key.toEmbedding).symm.le.trans (Finset.card_le_card ?_)
    intro v hv'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hv'
    obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨u, hu, has⟩ := held a ha
    have hseat := (Compat.seated_iff.mp (Compat.seated_atCut hv y (i + 1))).2 (a, u) hu
    rw [has] at hseat
    refine Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ hseat, ?_⟩
    by_contra hf
    exact hn (Finset.mem_filter.mpr ⟨hp, hf⟩)
  have hin : (K.filter fun v => r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) v
      (4 * r.1.ΔAC * (s : Int) + r.1.ΔAC) ∧ r.2.point.HonestAt v d).card ≤ S.card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_map r.2.key.toEmbedding (s := S)).le
    intro v hv'
    obtain ⟨hvK, hrd, hhd⟩ := Finset.mem_filter.mp hv'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hvK
    obtain ⟨a, l, ha, hak, has⟩ := ready_seat_casts r hv hk hrd hth
    obtain ⟨Q, hQ, hQa, hhon⟩ := emittedAt_iff.mp ha
    obtain ⟨hsend, hlt, hlo, hhi⟩ := head_cast_sends hv hQ hQa
    have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * a.slot := by rw [has]; exact hs0
    have hrelay := head_held_of_row hv (headRelayRow_of_service hv hsvc) (hlt ▸ hhon) hsend
      (h0.trans hlo) (T := T)
      (by
        rw [max_eq_left (h0.trans hlo)]
        have hm : max (evtTime r l) (4 * r.1.ΔAC * a.slot) ≤
            4 * r.1.ΔAC * a.slot + r.1.ΔAC := max_le hhi (by linarith)
        rw [has] at hm ⊢; rw [hT]; linarith)
      (by rw [has, hT]; linarith) hiHon hcall hTH hit.ge (by rw [has]; exact hrs)
    have inView {b : HeadVote sp.n} {u : Time}
        (hb : (b, u) ∈ (Reads.atCut r y i).node.ac.heads) (hbs : b.slot = s) : b ∈ W.held := by
      rw [hW]
      exact mem_held_unbounded.mpr ⟨u, proposalRead_heads (r := r) y i hT0 _ hb, hbs⟩
    obtain ⟨b, hb, hbk⟩ : ∃ b ∈ W.held, b.signer = k := by
      rcases hrelay with ⟨u, -, hu⟩ | ⟨b, _, _, _, _, hba, _, hbs, _, ⟨u, -, hu⟩, -⟩
      · exact ⟨a, inView hu has, hak⟩
      · exact ⟨b, inView hu (hbs.trans has), hba.trans hak⟩
    exact Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, hb, hbk⟩, hhd⟩)
  have hsub : (W.participants.filter fun k => k ∉ S ∨
      1 < (W.held.filter fun a => a.signer = k).card) ⊆ W.participants \ S := by
    intro k hk
    obtain ⟨hp, hn | he⟩ := Finset.mem_filter.mp hk
    · exact Finset.mem_sdiff.mpr ⟨hp, hn⟩
    · exact Finset.mem_sdiff.mpr ⟨hp, fun hs => (not_lt_of_ge (honest_unique k hs)) he⟩
  exact lt_of_le_of_lt ((Finset.card_le_card hsub).trans hout) (lt_of_lt_of_le hbound hin)

open Family in
set_option backward.isDefEq.respectTransparency false in
private theorem proposal_store_of_early (hv : (epbsSystem ep V).Valid r)
    (hsvc : ACServiceBefore r r.2.horizon) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    {w : V} {j : Nat} (hw : r.2.point.HonestAt w (evtTime r j))
    (hj : j < r.2.events.length) (htime : evtTime r j ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r w (j + 1)).node.fg.tree)
    (hAnc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B) :
    B ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree := by
  let y := r.2.key C.proposer
  have hΔ := r.1.ΔAC_pos
  have hil := (List.getElem?_eq_some_iff.mp hC.1).1
  have hit := Proposed.evtTime_eq hC
  rw [hs, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hit
  have hrs : ∀ k ≤ i, RestartAt r y k → evtTime r k ≤ 4 * r.1.ΔAC * s := by
    intro k hk hR
    refine (ready_restart_le hv hready hR (evtTime_le_evtTime hv hk hil)).trans ?_
    exact max_le (by positivity) (by linarith)
  rcases Family.tree_first w hB with h0 | ⟨k, hk, hn, hm⟩
  · exact held_atCut_mono y (Nat.zero_le i) h0
  obtain ⟨haccept, -⟩ := Family.new_block hv w hn hm
  have hkj := evtTime_le_evtTime hv (show k ≤ j by omega) hj
  have hkH : r.2.point.HonestAt w (evtTime r k) :=
    fun hf => hw (r.2.point.faultyAt_mono hkj hf)
  have hdeadline (l : Nat) (hl : l ≤ i) :
      deadline r y l (evtTime r k) r.1.ΔAC ≤ 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    have h := deadline_le (r := r) (y := y) (k := l) (τ := evtTime r k)
      (δ := r.1.ΔAC) (S := 4 * r.1.ΔAC * s) (fun n hn hR => hrs n (hn.trans hl) hR)
    have hmax := max_le (hkj.trans htime) (show 4 * r.1.ΔAC * s ≤
      4 * r.1.ΔAC * s + 2 * r.1.ΔAC by linarith)
    linarith
  obtain ⟨q, e, he, -, -, hf⟩ := proposal_call_logged hC (by omega)
  have hfg : (proposalRead ep r i y (slotStart r C.slot)).node.fg =
      (Reads.atCut r y i).node.fg := by
    rw [hs]; exact proposalRead_fg_eq_atCut r y i s
  have hdi : deadline r y i (evtTime r k) r.1.ΔAC ≤ evtTime r i := by
    linarith [hdeadline i le_rfl]
  obtain ⟨l, p, log, hl, hlog, hentry, hlt⟩ := hsvc.relay w k B hkH haccept
    (evtTime_nonneg hv k) y i q hready.2.2.1 (List.getElem?_eq_some_iff.mp he).1
    (hdi.trans hready.2.1) hdi ((hf.trans hfg).symm ▸ hAnc)
  have hli : l < i := by
    rcases hl with h | ⟨rfl, _⟩
    · exact h
    · linarith [hdeadline l le_rfl]
  have ha : AcceptAt r y l B := ⟨hli.trans hil, log, List.mem_of_getElem? hlog, hentry⟩
  exact held_atCut_mono y (by omega) (Family.accept_tree hv ha)

open Family in
set_option backward.isDefEq.respectTransparency false in
private theorem olderEvent_frame_of_sleepy (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i s : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    {y : V} {j p t : Nat} {x : Node} (hy : r.2.point.HonestAt y (evtTime r j))
    (hx : SlottedConfirmation r y j p t x) (ht : t ≤ s)
    (hj : evtTime r j ≤ 4 * r.1.ΔAC * C.slot)
    (hxF : ¬ RunExtends r x ⟨(Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * C.slot)).node).F.root, .pending⟩) :
    (∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = x.root ∧ B.slot < C.slot ∧
      (x.status ≠ .pending → B.slot + 1 < C.slot)) ∧
    RunExtends r ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩ x := by
  have hv := hrun.1.1
  have hjl := hx.event_lt_length
  have hΔ := r.1.ΔAC_pos
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hjH := laws.cutTime_le_horizon (j + 1) hjl
  have htime : evtTime r j ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    have hmono {k l : Nat} (h : k ≤ l) : (4 * r.1.ΔAC * k : Time) ≤ 4 * r.1.ΔAC * l :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)
    rw [hs, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hj
    rcases (slottedConfirmation_time hv hx).2 with ho | hr
    · linarith [hmono ht]
    · have hts : t + 1 ≤ s := by
        by_contra! h
        have he : t = s := by omega
        rw [he, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hr
        linarith
      linarith [hmono hts]
  have candidate : ∃ q ∈ Reads.talliesAt r y j, Confirmation.Candidate q.frame t x := by
    obtain ⟨e, he, ℓ, hℓ, h | h⟩ := slottedConfirmation_iff.mp hx
    · obtain ⟨q, hq, -, hqs, hsel⟩ := h
      exact ⟨q, (mem_talliesAt_iff hv).mpr ⟨p, e, he, tallyDelta_eq e ▸ hq⟩,
        hqs ▸ (Confirmation.deepest_spec hsel).1.1⟩
    · obtain ⟨hts, U, hu, hsel⟩ := h
      obtain ⟨q, hq, -, -, -, -, hs', -, hc, -⟩ := optimistic_quorum_at_call hv he hℓ hu hsel
      exact ⟨q, hq, (hs'.trans hts.symm) ▸ hc⟩
  obtain ⟨q, hq, B, hB, -, hBr, hstatus⟩ := candidate
  obtain ⟨D, hD, rfl⟩ := (tally_frame_retained r.2 hv y j hjl q hq).2 hB
  have hDc := store_honest_erased hv (show HonestCut r y (j + 1) from ⟨hjl, hy⟩) hD
  have hDr : D.root = x.root := hBr
  have hinj := honestBlocks_root_inj hrun.1
  have hDs : D.slot ≤ t := by
    obtain ⟨_, k, _, a, _, he, _, has, hxa⟩ := hx.sleepy_supporter hrun hsvc hy hjH
    obtain ⟨A, hA, hAr, hAs⟩ := emitted_target_slot_le hv he
    obtain ⟨Q, hQ, hQa, hhon⟩ := emittedAt_iff.mp he
    have haH : r.2.point.HonestAt (r.2.key a.signer) (evtTime r k) :=
      (head_cast_sends hv hQ hQa).2.1 ▸ hhon
    have hAc : HonestCut r (r.2.key a.signer) (k + 1) := ⟨emittedAt_lt_length hv he, haH⟩
    obtain ⟨G, _, hext⟩ := runExtends_iff.mp hxa
    obtain ⟨E, hE, hEr, hle⟩ := slot_le_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩)
      hinj hext hDc.1 hBr
    obtain rfl := hinj hE (honestBlocks_of_cut hv hAc hA) (hEr.trans hAr.symm)
    exact hle.trans (has ▸ hAs)
  let w := r.2.key C.proposer
  let L := proposalRead ep r i w (4 * r.1.ΔAC * C.slot)
  let st := (Reads.atCut r w i).node.fg
  have hfg : L.node.fg = st := by
    change (proposalRead ep r i w (4 * r.1.ΔAC * C.slot)).node.fg = st
    rw [hs]; exact proposalRead_fg_eq_atCut r w i s
  have hil := (List.getElem?_eq_some_iff.mp hC.1).1
  have hic : HonestCut r w i := ⟨hil.le, fun hf => hready.2.2.1
    (r.2.point.faultyAt_mono (laws.cutTime_mono i (i + 1) (Nat.le_succ i) hil) hf)⟩
  have hFx : RunExtends r ⟨st.F.root, .pending⟩ x := by
    have hne : ¬ RunExtends r x ⟨st.F.root, .pending⟩ := by
      intro h
      apply hxF
      change RunExtends r x ⟨L.node.fg.F.root, .pending⟩
      rw [hfg]; exact h
    rcases (hfr w i hic).1 with hg | ⟨z, ⟨v, k, q, hk, hvk, hz⟩, hFz⟩
    · rw [hg]
      have h := genesis_le_store hv (show HonestCut r y (j + 1) from ⟨hjl, hy⟩) hD
      have hx' : (⟨D.root, x.status⟩ : Node) = x := by rw [hDr]
      have hpend : RunExtends r ⟨D.root, .pending⟩ x := by
        by_cases hp : x.status = .pending
        · rw [← hx', hp]; exact ⟨D, hDc.2 ▸ hDc.1, .refl⟩
        · rw [← hx']
          exact ⟨D, hDc.2 ▸ hDc.1, Relation.ReflTransGen.single
            ⟨D, hDc.2 ▸ hDc.1, rfl, Or.inl ⟨rfl, rfl, hp⟩⟩⟩
      exact runExtends_trans h hpend
    · let n := r.2.events.length
      have hxE : EventWithin r n x := ⟨y, j, p, hjl, hy,
        confirmedEvent_iff_exists_slot.mpr ⟨t, hx⟩⟩
      have hzE : EventWithin r n z := ⟨v, k, q, hk.trans_le hil.le, hvk, hz⟩
      rcases sleepy_eventSafety hrun hsvc hfr n x z le_rfl hxE hzE with hxz | hzx
      · exact (run_extends_total hrun.1 hxz hFz).resolve_left hne
      · exact runExtends_trans hFz hzx
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w i)).1
  have hFm := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hAnc : Goldilocks.Anc (HonestBlocks r) st.F D := by
    obtain ⟨G, -, hext⟩ := runExtends_iff.mp hFx
    obtain ⟨E, hE, hEr, hAnc⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩)
      hinj (honestBlocks_of_cut hv hic hFm) hext
    obtain rfl := hinj hE (hDc.2 ▸ hDc.1) (hEr.trans hDr.symm)
    exact hAnc
  have hDi := proposal_store_of_early hv hsvc hC hs hready hy hjl htime hD hAnc
  have hDf := target_frame hrun.1 hic hDi hDr hFx
  have hMem : eraseBlock D ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree := by
    change eraseBlock D ∈ (eraseFrame L.node.fg.toFrame).tree
    rw [hfg]
    exact ⟨D, hDf, rfl⟩
  refine ⟨⟨eraseBlock D, hMem, hBr, ?_, ?_⟩, hFx⟩
  · change D.slot < C.slot
    omega
  · intro hn
    change D.slot + 1 < C.slot
    rcases hstatus with h | h
    · exact (hn h).elim
    · change D.slot < t at h
      omega

open Family in
set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- **An earlier confirmation is in the proposer's frame and covered in its slot-`s` view**: a set
of the view's participants, each an equivocator, a supported local extender, or honest at the
proposal with every held ballot above `x`, outnumbers the participants outside it or equivocating.
A confirmation at or below the proposer's finalized block (`hxF` fails) is below the proposal
directly. -/
theorem olderEvent_cover_of_sleepy (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i s : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    (_hhold : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {j p t : Nat} {x : Node} (hy : r.2.point.HonestAt y (evtTime r j))
    (hx : SlottedConfirmation r y j p t x) (ht : t ≤ s)
    (hj : evtTime r j ≤ 4 * r.1.ΔAC * C.slot)
    (_hfirst : ∀ z, EventWithin r j z → CompatibleNodes r z ⟨C.root, .pending⟩)
    (hxF : ¬ RunExtends r x ⟨(Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * C.slot)).node).F.root, .pending⟩) :
    (∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = x.root ∧ B.slot < C.slot ∧
      (x.status ≠ .pending → B.slot + 1 < C.slot)) ∧
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
    let sp := Family.params L
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    let W := AC.views sp (eraseState L.node.ac) Φ (4 * r.1.ΔAC * C.slot) true
    ∃ S : Finset (Fin sp.n), (∀ k ∈ S, k ∈ W.participants ∧
        (1 < (W.held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
          (∃ a ∈ W.held, a.signer = k ∧ a ∈ W.support ∧ Extends Φ x a.target) ∨
          (r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * C.slot) ∧
            ∀ a ∈ W.held, a.signer = k → RunExtends r x a.target))) ∧
      (W.participants.filter fun k => k ∉ S ∨
        1 < (W.held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := by
  obtain ⟨hframe, hF⟩ := olderEvent_frame_of_sleepy hrun hsvc hfr hC hs hready hy hx ht hj hxF
  refine ⟨hframe, ?_⟩
  rcases Nat.lt_or_eq_of_le ht with hts | hts
  · obtain ⟨S, hS, hcount⟩ := olderLabel_proposal_cover hrun hsvc hfr hC hs hready hy hx hts
    exact ⟨S, fun k hk => ⟨(hS k hk).1, Or.inr (Or.inr (hS k hk).2)⟩, hcount⟩
  subst t
  intro L sp Φ W
  have hv := hrun.1.1
  have hΔ := r.1.ΔAC_pos
  have hjl := hx.event_lt_length
  let w := r.2.key C.proposer
  let T : Time := 4 * r.1.ΔAC * C.slot
  let A := eraseState L.node.ac
  have hit : evtTime r i = T := Proposed.evtTime_eq hC
  have hT : T = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    dsimp [T]; rw [hs]; push_cast; ring
  have hT0 : 0 ≤ T := hit ▸ hready.1
  have hTH : T ≤ r.2.horizon := hit ▸ hready.2.1
  have hil := (List.getElem?_eq_some_iff.mp hC.1).1
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hic : HonestCut r w i := ⟨hil.le, fun hf => hready.2.2.1 (r.2.point.faultyAt_mono
    (laws.cutTime_mono i (i + 1) (Nat.le_succ i) hil) hf)⟩
  have hrs : ∀ k ≤ i, RestartAt r w k → evtTime r k ≤ 4 * r.1.ΔAC * s := by
    intro k hk hR
    refine (ready_restart_le hv hready hR (evtTime_le_evtTime hv hk hil)).trans ?_
    exact max_le (by positivity) (by rw [hit, hT]; linarith)
  obtain ⟨idx, e, he, hac, -, -⟩ := proposal_call_logged hC (by omega)
  have hcall : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r w i)))
      (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w i)))),
      (eventLog r w i)[q]? = some e ∧ e.cut = .ac ℓ := ⟨idx, e, _, he, hac⟩
  have hslot : sp.slot T = s + 1 := by
    change sp.slot (4 * r.1.ΔAC * C.slot) = s + 1
    rw [hs]; exact Family.slot_slotStart L s
  have hW : W = A.headView Φ s ⊤ := by
    change AC.views sp A Φ T true = _
    have hn : sp.slot T ≠ 0 := by omega
    unfold AC.views
    simp only [hn, ↓reduceDIte, ↓reduceIte]
    rw [hslot]; rfl
  have hΦ : Φ = eraseFrame (Goldilocks.Node.frame (Reads.atCut r w i).node) := by
    change eraseFrame (proposalRead ep r i w (4 * r.1.ΔAC * C.slot)).node.fg.toFrame = _
    rw [hs, show 4 * r.1.ΔAC * (s + 1 : Nat) = slotStart r (s + 1) from rfl,
      proposalRead_fg_eq_atCut]
    rfl
  have hEarly : evtTime r j < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    rcases (slottedConfirmation_time hv hx).2 with h | h
    · exact h
    · change evtTime r j ≤ T at hj
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one] at h
      linarith
  have source : ∃ q ∈ Reads.talliesAt r y j, q.kind = .optimistic ∧ q.slot = s ∧
      3 * min (Fintype.card V) ep.headSeats ≤ 4 *
        (Confirmation.actual q.frame {q.heads with held := q.heads.support} x).card := by
    obtain ⟨e, he, ℓ, hℓ, h | h⟩ := slottedConfirmation_iff.mp hx
    · obtain ⟨q, hq, hk, hs', _⟩ := h
      have hq' := (mem_talliesAt_iff hv).mpr ⟨p, e, he, tallyDelta_eq e ▸ hq⟩
      obtain ⟨_, _, _, htime, _, hreg, _⟩ := regular_event hv y hq' hk
      have h := (AC.regTally_iff.mp hreg).1.symm.trans_le htime
      change 4 * r.1.ΔAC * (q.slot + 1 : Nat) + 2 * r.1.ΔAC ≤ evtTime r j at h
      rw [hs', Nat.cast_add, Nat.cast_one, mul_add, mul_one] at h
      linarith
    · obtain ⟨hs', U, hu, hsel⟩ := h
      obtain ⟨q, hq, -, hk, -, -, hqs, -, -, hcount⟩ := optimistic_quorum_at_call hv he hℓ hu hsel
      exact ⟨q, hq, hk, hqs.trans hs'.symm, hcount⟩
  obtain ⟨Q, hQ, hk, hQs, hcount⟩ := source
  let S := Confirmation.actual Q.frame {Q.heads with held := Q.heads.support} x
  have hpool : ∀ a ∈ W.held, a.slot = s ∧
      ∃ u, (a, u) ∈ (Reads.atCut r w (i + 1)).node.ac.heads := by
    intro a ha
    rw [hW] at ha
    obtain ⟨u, hu, hs'⟩ := mem_held_unbounded.mp ha
    exact ⟨hs', u, proposalRead_heads_after hv hC _ hu⟩
  have hseats : W.participants ⊆ r.2.sel (.c1 s) := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨has, u, hu⟩ := hpool a ha
    exact has ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv w (i + 1))).2 (a, u) hu
  let D := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
  let Bad := W.participants.filter fun k => 1 < (W.held.filter fun a => a.signer = k).card
  have hTD : T ≤ D := le_min (by rw [hT]; linarith) hTH
  have hbad : Bad ⊆ (r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) D := by
    intro k hk
    obtain ⟨hp, htwo⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hseats hp, fun hh => ?_⟩
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp htwo
    obtain ⟨ha, hak⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hbk⟩ := Finset.mem_filter.mp hb
    have hhon : r.2.point.HonestAt (r.2.key k) (r.2.cutTime (i + 1)) :=
      fun hf => hh (r.2.point.faultyAt_mono (hit.trans_le hTD) hf)
    obtain ⟨has, u, hu⟩ := hpool a ha
    obtain ⟨hbs, v, hvb⟩ := hpool b hb
    obtain ⟨ja, -, hja⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hil) hu (hak ▸ hhon)
    obtain ⟨jb, -, hjb⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hil) hvb (hbk ▸ hhon)
    exact hne ((honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)) a b ja jb hja hjb
      (hak.trans hbk.symm) (has.trans hbs.symm))
  have hsize := (show r.2.ExecutionValid from hv).selValid (.c1 s)
  change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at hsize
  rw [min_comm] at hsize
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp
    (hsize ▸ lt_min (Fintype.card_pos_iff.mpr ⟨w⟩) ep.headSeats_pos)
  have hbudget := sleepy_committee_faults hrun s (by rw [hT] at hTH; linarith) hne
  have hequiv := (Nat.mul_le_mul_left 2 (Finset.card_le_card hbad)).trans_lt hbudget
  have hpart := (Finset.card_le_card hseats).trans_eq hsize
  have cover : ∀ k ∈ S, k ∈ W.participants ∧
      (1 < (W.held.filter fun a => a.signer = k).card ∨
        ∃ a ∈ W.held, a.signer = k ∧ a ∈ W.support ∧ Extends Φ x a.target) := by
    intro k hk'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk'
    obtain ⟨ha, hxa, -⟩ := Finset.mem_filter.mp ha
    obtain ⟨u, hu, has⟩ := (AC.optTally_iff.mp (optimistic_event hv y hQ hk)).2.2 a ha
    have has' := has.trans hQs
    obtain ⟨l, hl, hsend, -⟩ := pool_head_admitted hv hu
    have hlj := evtTime_le_evtTime hv (show l ≤ j by omega) hjl
    have hon : r.2.point.HonestAt y (evtTime r l) := fun hf => hy (r.2.point.faultyAt_mono hlj hf)
    have h0 := evtTime_nonneg hv l
    have hrelay := head_held_of_row hv (headRelayRow_of_service hv hsvc) hon hsend h0 (T := T)
      (by rw [max_eq_left h0, has', hT]; have := max_le (hlj.trans hEarly.le)
            (show 4 * r.1.ΔAC * s ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC by linarith)
          linarith)
      (by rw [has', hT]; linarith) hready.2.2.1 hcall hTH hit.ge (by rw [has']; exact hrs)
    have inView {b : HeadVote sp.n} {u : Time}
        (hb : (b, u) ∈ (Reads.atCut r w i).node.ac.heads) (hbs : b.slot = s) : b ∈ W.held := by
      rw [hW]
      exact mem_held_unbounded.mpr ⟨u, proposalRead_heads (r := r) w i hT0 _ hb, hbs⟩
    rcases hrelay with ⟨u, -, hm⟩ | ⟨b, c, hbc, -, -, hba, hca, hbs, hcs, ⟨u, -, hb⟩, v, -, hc⟩
    · have hheld := inView hm has'
      have hjc : HonestCut r y (j + 1) := ⟨hjl, hy⟩
      have hinj := honestBlocks_root_inj hrun.1
      have hret := (tally_frame_retained r.2 hv y j hjl Q hQ).2
      have hsub : Q.frame.tree ⊆ HonestBlocks r := by
        intro B hB
        obtain ⟨D, hD, rfl⟩ := hret hB
        exact (store_honest_erased hv hjc hD).1
      have hrunxa : RunExtends r x a.target := by
        obtain ⟨B, hB, -, -⟩ := hframe
        change B ∈ Φ.tree at hB
        rw [hΦ] at hB
        exact ⟨B, frame_honest hv hic B hB, extends_mono hsub hxa⟩
      have hFa := runExtends_trans hF hrunxa
      obtain ⟨⟨B, hB, hBr, hBs, hBp⟩, -, hFull⟩ :=
        (optReceipts_iff _ _ _).mp (optimistic_tally_receipts r hv hQ) hk a ha
      obtain ⟨X, hX, rfl⟩ := hret hB
      have hXH := honestBlocks_of_cut hv hjc hX
      have hXr : X.root = a.target.root := hBr
      have hAnc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r w i).node.fg.F X := by
        have hFm := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r w i)).2.2.2
        obtain ⟨G, -, h⟩ := runExtends_iff.mp hFa
        obtain ⟨Y, hY, hYr, hFY⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩)
          hinj (honestBlocks_of_cut hv hic hFm) h
        exact hinj hY hXH (hYr.trans hXr.symm) ▸ hFY
      have hXi := proposal_store_of_early hv hsvc hC hs hready hy hjl hEarly.le hX hAnc
      have hXΦ : eraseBlock X ∈ Φ.tree := by
        rw [hΦ]
        exact ⟨X, target_frame hrun.1 hic hXi hXr hFa, rfl⟩
      obtain ⟨v, hV⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r w i)).1 X hXi
      have hrec := proposalRead_receipts hv w i hT0
      have hV' : (eraseBlock X, v) ∈ A.blocks := by
        change (eraseBlock X, v) ∈ L.node.ac.blocks.map (Prod.map eraseBlock id)
        exact List.mem_map.mpr ⟨(eraseBlock X, v), hrec.1 _ hV, by simp [eraseBlock_idem]⟩
      have hstamp : A.headStamp Φ a < ⊤ := by
        refine headStamp_lt_iff_parts.mpr ⟨⟨_, hXΦ, hBr, hBs, hBp⟩,
          ⟨_, v, hV', hBr, ?_⟩, ?_⟩
        · exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
        · intro hf
          obtain ⟨E, τ, hE, Y, vY, hY, hYr, hBind⟩ := hFull hf
          obtain ⟨l', hl', hsend', -⟩ := envelope_admitted_stamped hv y hE
          have hlj' := evtTime_le_evtTime hv (show l' ≤ j by omega) hjl
          have hon' : r.2.point.HonestAt y (evtTime r l') :=
            fun hf => hy (r.2.point.faultyAt_mono hlj' hf)
          have hdi : deadline r w i (evtTime r l') r.1.ΔAC ≤ evtTime r i := by
            have hd := deadline_le (r := r) (y := w) (k := i) (τ := evtTime r l')
              (δ := r.1.ΔAC) hrs
            have hm := max_le (hlj'.trans hEarly.le) (show 4 * r.1.ΔAC * s ≤
              4 * r.1.ΔAC * s + 2 * r.1.ΔAC by linarith)
            linarith
          obtain ⟨τ', hE'⟩ := envelope_held_of_service hv hsvc hon' hsend'
            (evtTime_nonneg hv l') hready.2.2.1 hcall (hdi.trans hready.2.1) hdi
          have hcorr := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y (j + 1))).2.1
          obtain ⟨Z, hZ, hZe⟩ : ∃ Z ∈ (Reads.atCut r y (j + 1)).node.fg.tree,
              eraseBlock Z = eraseBlock Y := by
            rcases hY with hY | hY
            · obtain ⟨Z, hZ, heq⟩ := hcorr _ _ hY
              exact ⟨Z, hZ, heq.trans (blocks_erased hv y (j + 1) _ hY).symm⟩
            · exact hcorr _ _ hY
          have hZX : Z = X := hinj (honestBlocks_of_cut hv hjc hZ) hXH
            ((congrArg Goldilocks.Block.root hZe).trans (hYr.trans hXr.symm))
          subst Z
          have hBinds : E.Binds (eraseBlock Y) id := hBind
          exact ⟨E, τ', hrec.2 _ hE', WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _),
            _, v, hV', hBr, hZe.symm ▸ hBinds⟩
      have hsup : a ∈ W.support := by
        rw [hW] at hheld ⊢
        exact Finset.mem_filter.mpr ⟨hheld, hstamp⟩
      refine ⟨Finset.mem_image.mpr ⟨a, hheld, rfl⟩, Or.inr ⟨a, hheld, rfl, hsup, ?_⟩⟩
      obtain ⟨B, hB, hBr', -⟩ := hframe
      change B ∈ Φ.tree at hB
      rw [hΦ] at hB hXΦ ⊢
      exact extends_frame_of_run hrun.1 hic ⟨B, hB, hBr'⟩ ⟨_, hXΦ, hBr⟩ hrunxa
    · have hb' := inView hb (hbs.trans has')
      have hc' := inView hc (hcs.trans has')
      exact ⟨Finset.mem_image.mpr ⟨b, hb', hba⟩, Or.inl (Finset.one_lt_card.mpr
        ⟨b, Finset.mem_filter.mpr ⟨hb', hba⟩, c, Finset.mem_filter.mpr ⟨hc', hca⟩, hbc⟩)⟩
  have hsub : S ⊆ W.participants := fun k hk => (cover k hk).1
  refine ⟨S, fun k hk => ⟨(cover k hk).1, (cover k hk).2.imp id Or.inl⟩, ?_⟩
  have hrest : (W.participants.filter fun k => k ∉ S ∨
      1 < (W.held.filter fun a => a.signer = k).card) ⊆ (W.participants \ S) ∪ Bad := by
    intro k hk
    obtain ⟨hp, hn | he⟩ := Finset.mem_filter.mp hk
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hn⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, he⟩)
  have hle := (Finset.card_le_card hrest).trans (Finset.card_union_le ..)
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  change 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card at hcount
  change (W.participants.filter fun k => k ∉ S ∨
    1 < (W.held.filter fun a => a.signer = k).card).card < S.card
  omega

end Consensus.EpbsGoldilocks

end
