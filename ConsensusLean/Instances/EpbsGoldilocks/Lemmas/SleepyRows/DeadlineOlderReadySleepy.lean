module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineSplitsSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.OlderHead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.OlderHeadRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The deadline replay's older-split readiness on the Sleepy path (R6)

The sixth conjunct of `DeadlineReplayCompare` for a Sleepy run served through its horizon: an
older split `C` (slot below `k`) of the cast frame passing `OlderFullWins` has its payload ready
at the proposal's read. This is the healthy `olderReady_of_warm` with the caster's honest view
majority (`deadlineView_certificate_emitted`, `nextSlot_view_certificate` keeping the emissions,
with `nextSlot_participant_margin`'s look-ahead fault charge) in place of `CommitteeHonestHalf`,
which charges faults at the horizon. The gate's FULL majority meets the honest majority, so a
participant holding a single emitted ballot counts for `⟨C, FULL⟩`; that ballot's payload was
sampled by its cast (`payloadSample_of_emittedFull_honestCut`) and relayed to the proposer
(`proposalRead_ready_sharp_of_service`). The certificate's stamps need the caster's frame floor
below every honest predecessor HEAD (`DeadlineFloorBelowHeads`, a named input). -/

public section

namespace Consensus.EpbsGoldilocks

open Family Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Classical in
/-- **`nextSlot_view_certificate` keeping the emissions.** The recorded successor voter view has
a strict majority `H` of its participants, each holding exactly one ballot, supported, and
emitted by its signer in the predecessor slot (no line hypothesis). -/
theorem deadlineView_certificate_emitted (hv : (epbsSystem ep V).Valid r)
    {b : Time} (svc : ACServiceBefore r b)
    {c : HeadVote (Fintype.card V)} {j s : Nat} (hs : c.slot = s + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqc : q.emittedHead = some c) (hc : r.2.point.HonestAt (r.2.key c.signer) q.time)
    (hjb : evtTime r j ≤ b)
    (margin : let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
      q.heads.participants ⊆ r.2.sel (.c1 s) →
      (∀ a i, EmittedAt r a i → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) d →
        a ∈ q.heads.held) →
      (∀ k ∈ q.heads.participants, r.2.point.HonestAt (r.2.key k) d →
        ∃ a i, EmittedAt r a i ∧ a.signer = k ∧ a.slot = s) →
      q.heads.participants.card < 2 * (q.heads.participants.filter fun k =>
        r.2.point.HonestAt (r.2.key k) d).card)
    (hstamps : let sp := Family.params (Reads.atCut r (r.2.key c.signer) j)
      let f := Goldilocks.AC.freeze sp (sp.slot q.time)
      ∀ (W : State sp.n), (Reads.atCut r (r.2.key c.signer) j).node.ac.blocks ⊆ W.blocks →
        ∀ (p : Nat) (e : LogEntry sp) ℓ,
        (eventLog r (r.2.key c.signer) j)[p]? = some e → e.cut = .ac ℓ →
        q.frame = eraseFrame ℓ.frame → AC.joined sp e.acPre (evtTime r j) →
        q ∈ tallyDelta e → e.acPre.envelopes ⊆ W.envelopes →
        ∀ a i, EmittedAt r a i → a.slot = s →
          r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) →
          (∃ B ∈ q.frame.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
            (B.slot = a.slot → a.target.status = .pending)) ∧
          (∃ B u, (B, u) ∈ W.blocks ∧ B.root = a.target.root ∧ u < f) ∧
          (a.target.status = .full → ∃ P p B u, (P, p) ∈ W.envelopes ∧ p < f ∧
            (B, u) ∈ W.blocks ∧ B.root = a.target.root ∧ P.Binds B id)) :
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      ∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
        (∃ i, EmittedAt r a i ∧ a.slot = s) ∧ ∀ b ∈ q.heads.held, b.signer = k → b = a := by
  obtain ⟨hSend, _, _, hhi⟩ := head_cast_sends hv hq hqc
  have hj := hSend.2.1
  have hhor := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    (j + 1) hj
  change evtTime r j ≤ r.2.horizon at hhor
  rw [hs] at hhi
  push_cast at hhi
  have hΔ := r.1.ΔAC_pos
  let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
  have hjd : evtTime r j ≤ d := le_min (by linarith) hhor
  obtain ⟨hcslot, hfreeze, _⟩ := cast_times hv hq hqc (by omega)
  have hslot : (Family.params (Reads.atCut r (r.2.key c.signer) j)).slot q.time = s + 1 :=
    hcslot.trans hs
  rw [hs, Nat.add_sub_cancel] at hfreeze
  obtain ⟨W, hview, hW, hret, hbW, p, e, ℓ, he, hℓ, hf, hjoin, hrow, henv⟩ :=
    nextSlot_voter_pool hv svc hq hqc hc
  have hseats : q.heads.participants ⊆ r.2.sel (.c1 s) := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    rw [hview] at ha
    obtain ⟨haS, haP⟩ := AC.views_held_counts ha
    rw [hslot, Nat.add_sub_cancel] at haS
    have seat {b : HeadVote (Fintype.card V)} (hb : b ∈ W.heads.map Prod.fst) :
        b.signer ∈ r.2.sel (.c1 b.slot) := by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
      exact (Compat.seated_iff.mp (Compat.seated_atCut hv _ (j + 1))).2 z (hW hz)
    rcases haP with hm | ⟨b, hb, _, _, _, hbs, _, hbk, _⟩
    · exact haS ▸ seat hm
    · exact hbk ▸ (hbs.trans haS) ▸ seat hb
  have cert (a : HeadVote (Fintype.card V)) (i : Nat) (ha : EmittedAt r a i) (has : a.slot = s)
      (hah : r.2.point.HonestAt (r.2.key a.signer) d) :
      a ∈ q.heads.held ∧ a ∈ q.heads.support ∧
        ∀ b ∈ q.heads.held, b.signer = a.signer → b = a := by
    have hah' : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) :=
      fun hf => hah (r.2.point.faultyAt_mono hjd hf)
    obtain ⟨hroot, hblock, hfull⟩ := hstamps W hbW p e ℓ he hℓ hf hjoin hrow henv a i ha has hah'
    refine nextSlot_supported_unique hv hj W hview hW ⟨i, ha⟩ hah'
      (has ▸ hslot.symm) ?_ hroot hblock hfull
    rw [hfreeze, ← has]
    obtain ⟨Q, hQ, hQa, hhonA⟩ := emittedAt_iff.mp ha
    obtain ⟨hSend, hi, hia, hib⟩ := head_cast_sends hv hQ hQa
    exact hret hjb a _ i hSend (hi ▸ hhonA)
      ((mul_nonneg (by linarith) (Int.natCast_nonneg a.slot)).trans hia)
      (hib.trans_lt (by linarith)) (hs.trans (congrArg (· + 1) has).symm)
  let H := q.heads.participants.filter fun k => r.2.point.HonestAt (r.2.key k) d
  have emit k (hp : k ∈ q.heads.participants) (hh : r.2.point.HonestAt (r.2.key k) d) :
      ∃ a ∈ q.heads.held, ∃ i, EmittedAt r a i ∧ a.signer = k ∧ a.slot = s := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    have haV := ha
    rw [hview] at haV
    obtain ⟨has, hcount⟩ := AC.views_held_counts haV
    rw [hslot, Nat.add_sub_cancel] at has
    obtain ⟨_, _, i, _, hei⟩ := nextSlot_counted_head hv hj hW
      (fun hf => hh (r.2.point.faultyAt_mono hjd hf)) hcount
    exact ⟨a, ha, i, hei, rfl, has⟩
  refine ⟨H, Finset.filter_subset .., margin hseats (fun a i ha has hah => (cert a i ha has hah).1)
    (fun k hp hh => by obtain ⟨a, _, i, ha⟩ := emit k hp hh; exact ⟨a, i, ha⟩), ?_⟩
  intro k hk
  obtain ⟨hp, hh⟩ := Finset.mem_filter.mp hk
  obtain ⟨a, ha, i, hei, hak, has⟩ := emit k hp hh
  obtain ⟨_, hsup, hu⟩ := cert a i hei has (hak ▸ hh)
  exact ⟨a, ha, hak, hsup, ⟨i, hei, has⟩, fun b hb hk => hu b hb (hk.trans hak.symm)⟩


/-- **Named input: the caster's frame floor is below the honest predecessor HEADs.** At an honest
deadline cast `q` of `B`'s slot `k + 1`, every slot-`k` HEAD emitted by a node honest at the cast
extends the cast frame's finalized block. -/
def DeadlineFloorBelowHeads (r : (epbsSystem ep V).Run) (_i : Nat)
    (B : Beacon (Fintype.card V)) : Prop :=
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩) →
    ∀ (k : Nat), B.slot = k + 1 → ∀ c jc, EmittedAt r c jc → c.slot = k →
      r.2.point.HonestAt (r.2.key c.signer) (evtTime r j) →
      RunExtends r ⟨q.frame.F.root, .pending⟩ c.target

theorem deadlineFloorBelowHeads_iff {i : Nat} {B : Beacon (Fintype.card V)} :
    DeadlineFloorBelowHeads r i B ↔
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
      a.target = ⟨B.root, .pending⟩) →
    ∀ (k : Nat), B.slot = k + 1 → ∀ c jc, EmittedAt r c jc → c.slot = k →
      r.2.point.HonestAt (r.2.key c.signer) (evtTime r j) →
      RunExtends r ⟨q.frame.F.root, .pending⟩ c.target := Iff.rfl

private theorem tally_block_honest' (hv : (epbsSystem ep V).Valid r)
    {y : V} {i : Nat} (hi : i < r.2.events.length)
    (hy : r.2.point.HonestAt y (r.2.cutTime (i + 1))) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y i) {X : Beacon (Fintype.card V)} (hX : X ∈ q.frame.tree) :
    ∃ X₀ ∈ (Reads.atCut r y (i + 1)).node.fg.tree, X₀ ∈ HonestBlocks r ∧ X = eraseBlock X₀ := by
  obtain ⟨-, hsub⟩ := tally_frame_retained r.2 (show r.2.ExecutionValid from hv) y i hi q hq
  obtain ⟨X₀, hX₀, rfl⟩ := hsub hX
  exact ⟨X₀, hX₀, store_subset_honestBlocks hv (Nat.succ_le_of_lt hi) hy hX₀, rfl⟩

private theorem readyPayload_erase' {n : Nat} {B : Beacon n} {s t : Envelope n → Prop} :
    ReadyPayload (eraseBlock B) s t id ↔ ReadyPayload B s t id := Iff.rfl

open Classical in
/-- **R6 of the Sleepy deadline replay.** For every ready, held proposal `B` of a Sleepy run served
through its horizon, and every honest deadline cast of its slot: an older split `C` of the cast
frame (slot below `k`) passing `OlderFullWins` has its payload ready at the proposal's read (the
sixth conjunct of `DeadlineReplayCompare`), given that the caster's frame floor is below the honest
predecessor HEADs (`DeadlineFloorBelowHeads`). -/
theorem deadlineOlderReady_sleepy (floor : SleepyDeadlineFamily ep V DeadlineFloorBelowHeads) :
    ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
      AnchoredFrames r → ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
      ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
      r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
      ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
      q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
        a.target = ⟨B.root, .pending⟩) →
      let sp := Family.params (Reads.atCut r y j)
      ∀ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 →
        p ∈ Reads.talliesAt r (r.2.key B.proposer) i → p.kind = .proposer →
        let P := eraseState (proposalRead ep r i (r.2.key B.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
        ∀ A ap aq dp dq, WalkInput sp q false A →
          CastState r y j q h A →
          (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc → CastLocks r y j h A →
          (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
            (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
          p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame ap ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
            dq ⟨C.root, .full⟩ → C.slot < k → OlderFullWins q.frame q.heads C →
            ReadyPayload C P.holds P.sampled id) := by
  intro r hrun hsvc hfr i Q hQP hready hhold y j q h hq hh hs ht hy hcasts sp k p hk hp _ P
    _ _ _ _ _ _ _ _ _ _ _ _ C _ hC _ _ _ _ _ _ hG
  have hv := hrun.1.1
  have hnc := hrun.1.2
  obtain ⟨avail, hAdm⟩ := hrun.2.1
  have hΔ := r.1.ΔAC_pos
  have hk0 : (0 : Time) ≤ 4 * r.1.ΔAC * k :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
  have hcast : ((k + 1 : Nat) : Time) = (k : Time) + 1 := by push_cast; ring
  have hFloor := deadlineFloorBelowHeads_iff.mp
    (sleepyDeadlineFamily_iff.mp floor r hrun hsvc hfr hQP hready hhold)
    y j q h hq hh hs ht hy hcasts k hk
  have hsig := emitted_signer_key hv hq hh
  subst hsig
  have hhs : h.slot = k + 1 := hs.trans hk
  obtain ⟨hsend, hjt, hlo, hhi⟩ := head_cast_sends hv hq hh
  have hjl : j < r.2.events.length := hsend.2.1
  have hyj : r.2.point.HonestAt (r.2.key h.signer) (evtTime r j) := hjt ▸ hy
  have hjh : evtTime r j ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
      (j + 1) hjl
  have ha : EmittedAt r h j := emittedAt_iff.mpr ⟨q, hq, hh, hy⟩
  -- the caster's honest view majority, with emissions
  have hsel := (show r.2.ExecutionValid from hv).selValid (.c1 k)
  change (r.2.sel (.c1 k)).card = min ep.headSeats (Fintype.card V) at hsel
  have hne : (r.2.sel (.c1 k)).Nonempty := Finset.card_pos.mp (by
    rw [hsel]
    exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨r.2.key h.signer⟩))
  have hsH : 4 * r.1.ΔAC * k + r.1.ΔAC ≤ r.2.horizon := by
    rw [hhs] at hlo
    push_cast at hlo
    linarith
  have hFj := castFrame_root_above_cut hrun.1 hjl hyj hq hh
  have target {c i'} (hc : EmittedAt r c i') (hcs : c.slot = k)
      (hch : r.2.point.HonestAt (r.2.key c.signer) (evtTime r j)) :=
    cast_predecessor_target_stamp hrun.1 hsvc hq hh hyj hjh hc (by omega)
      (hFloor c i' hc hcs hch) hFj
  obtain ⟨H, hHP, hcard, hHk⟩ := deadlineView_certificate_emitted hv hsvc hhs hq hh hy hjh
    (fun hseats hheld _ => nextSlot_participant_margin hrun hsH hne hseats hheld)
    (by
      intro _ _ W hblocks p e ℓ he hℓ hfr' hjoin hrow henv c i' hc hcs hch
      obtain ⟨B', hB', hBr, hBs, hpending, u, hu, hb⟩ := target hc hcs hch
      have hbW := hblocks hb
      refine ⟨⟨B', hB', hBr, hBs, hpending⟩, ⟨B', u, hbW, hBr, hu⟩, fun hfull => ?_⟩
      obtain ⟨P', v, hP, hv', hbind⟩ := cast_predecessor_envelope_stamp hrun.1 hsvc hq hh ha hjh hc
        (by omega) hfull he hℓ hfr' hjoin (tallyDelta_eq e ▸ hrow) hB' hBr
      exact ⟨P', v, B', u, henv hP, hv', hbW, hBr, hbind⟩)
  -- the gate's FULL majority meets the honest majority
  have hMaj : (q.heads.participants.filter fun x => ¬ x ∈ H).card <
      (q.heads.participants.filter fun x => x ∈ H).card := by
    have h1 : q.heads.participants.filter (fun x => x ∈ H) = H :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hHP)
    have h2 := Finset.card_filter_add_card_filter_not (s := q.heads.participants) (· ∈ H)
    rw [h1] at h2 ⊢
    omega
  have hSingle : ∀ x ∈ q.heads.participants, x ∈ H →
      (q.heads.held.filter fun v => v.signer = x).card ≤ 1 := by
    intro x _ hx
    obtain ⟨a, -, -, -, -, hu⟩ := hHk x hx
    refine Finset.card_le_one.mpr fun b hb c hc' => ?_
    rw [Finset.mem_filter] at hb hc'
    exact (hu b hb.1 hb.2).trans (hu c hc'.1 hc'.2).symm
  obtain ⟨v, hvheld, -, hvH, hext⟩ := honestFull_of_olderFullWins (· ∈ H)
    (by convert hMaj) hSingle hG
  obtain ⟨a, ha', hak, -, ⟨ia, hea, has⟩, hu⟩ := hHk v.signer hvH
  obtain rfl : v = a := hu v hvheld rfl
  -- its payload was sampled by its cast and reaches the proposal's read
  have hcut : r.2.cutTime (j + 1) = evtTime r j := by
    simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hjl]
  have hcastH : r.2.point.HonestAt (r.2.key h.signer) (r.2.cutTime (j + 1)) := hcut ▸ hyj
  obtain ⟨B₀, -, hB₀, rfl⟩ := tally_block_honest' hv hjl hcastH hq hC
  obtain ⟨qa, hqa, hqaa, hqah⟩ := emittedAt_iff.mp hea
  obtain ⟨ea, hea', heat⟩ := cast_event r hv hqa hqaa
  have hial := (List.getElem?_eq_some_iff.mp hea').1
  have hcutA : r.2.cutTime (ia + 1) = qa.time := by
    simp only [Model.Run.cutTime, hea', heat]
  have hxc : r.2.point.HonestAt (r.2.key v.signer) (r.2.cutTime (ia + 1)) := hcutA ▸ hqah
  have hcT := (emittedAt_time hv hea).2
  have hsample := payloadSample_of_emittedFull_honestCut hv hnc hAdm.2.2.2 hea hxc hB₀
    (runExtends_of_tally hv hjl hcastH hq hext) (T₀ := 4 * r.1.ΔAC * k + r.1.ΔAC)
    (by rw [← has]; exact hcT)
  -- the proposer's tick
  have hil := (List.getElem?_eq_some_iff.mp hQP.1).1
  have hi : r.2.events[i]? = some (.tick (r.2.key Q.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))) := by
    rw [← hk]; exact hQP.1
  have hit : evtTime r i = 4 * r.1.ΔAC * (k + 1 : Nat) := Family.evtTime_of hi
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := hready.2.2.1
  obtain ⟨idx, en, hen, hpe⟩ := (mem_talliesAt_iff hv).mp hp
  obtain ⟨ℓ, hℓ⟩ := tallyDelta_ac hen hpe
  have hrs : ∀ l ≤ i, RestartAt r (r.2.key Q.proposer) l →
      evtTime r l ≤ 4 * r.1.ΔAC * k + r.1.ΔAC := by
    intro l hl hR
    have hli : evtTime r l ≤ evtTime r i := Family.evtTime_le_evtTime hv hl hil
    have := ready_restart_le hv hready hR hli
    rw [hit] at this
    refine this.trans (max_le (by linarith) ?_)
    rw [hcast]; linarith
  have hAwake : r.2.point.AwakeOnClosed (r.2.key Q.proposer) (4 * r.1.ΔAC * k)
      (4 * r.1.ΔAC * k + r.1.ΔAC + r.1.ΔAC) := by
    intro u hlo' hhi'
    have hc : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
    refine hready.2.2.2 u ?_ ?_
    · rw [hc, hit, hcast]
      exact max_le (by linarith) (by linarith)
    · rw [hit, hcast]; linarith
  exact readyPayload_erase'.mpr (proposalRead_ready_sharp_of_service hv hAdm.2.2.1 hsvc hQP hk
    hyi ⟨idx, en, ℓ, hen, hℓ⟩ hk0 (by linarith) (by rw [hcast]; linarith) hrs hAwake hsample)

end Consensus.EpbsGoldilocks

end
