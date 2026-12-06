module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastStatus
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc

/-! # The proposer's walk cover of a node, in a Sleepy run

The Sleepy analogue of `proposerStatusCover_of_casts`: at a ready proposal of slot `s + 1`, a
cover of the proposer's slot-`s` view (`hcov`: participants each an equivocator, a supported
extender of `x` in the frame, or honest at `ts(s + 1)` with every held ballot above `x` in the
run, outnumbering the participants outside it or equivocating) makes its walk cover `x`
(`ProposerStatusCover`, consumed by `runExtends_of_proposerStatusCover`). An honest member's
ballot is its own emission; its target block and, for a FULL target, its envelope reach the
proposer before the proposal by AC service before the horizon, so the ballot is supported and
above `x` in the frame. Without the half-committee bound the unlock need not drop older locks, so
the anchor's comparability with `x` takes every unexpired stored lock rooted in the frame
comparable with `x` (`AC.unlock_anchor_comparable_all`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

private theorem eraseBlock_root_eq {n : Nat} (B : Beacon n) : (eraseBlock B).root = B.root := by
  cases B; rfl

private theorem mem_held_top' {n : Nat} {A : State n} {Φ : Frame n} {s : Nat}
    {v : HeadVote n} :
    v ∈ (A.headView Φ s ⊤).held ↔ ∃ t, (v, t) ∈ A.heads ∧ v.slot = s := by
  classical
  unfold State.headView Pool.read
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v', t⟩, ⟨hm, hs, -⟩, rfl⟩
    exact ⟨t, hm, hs⟩
  · rintro ⟨t, hm, hs⟩
    exact ⟨(v, t), ⟨hm, hs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩, rfl⟩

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

open Classical in
open Family in
-- The hold one delay past the proposal is not needed: the read is at the ready proposal.
set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency false in
/-- **The proposer's walk covers a node its slot-`s` view covers**, in a Sleepy run. -/
theorem proposerStatusCover_of_sleepy (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i + r.1.ΔAC))
    {x : Node}
    (hx : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = x.root ∧ B.slot < C.slot ∧
      (x.status ≠ .pending → B.slot + 1 < C.slot))
    (hcov : let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
      let sp := Family.params L
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      let W := AC.views sp (eraseState L.node.ac) Φ (4 * r.1.ΔAC * C.slot) true
      ∃ S : Finset (Fin sp.n), (∀ k ∈ S, k ∈ W.participants ∧
          (1 < (W.held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
            (∃ a ∈ W.held, a.signer = k ∧ a ∈ W.support ∧ Extends Φ x a.target) ∨
            (r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * C.slot) ∧
              ∀ a ∈ W.held, a.signer = k → RunExtends r x a.target))) ∧
        (W.participants.filter fun k => k ∉ S ∨
          1 < (W.held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card)
    (hLocks : ∀ l ∈ (eraseState (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node.ac).locks, C.slot ≤ l.expiry →
      (∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = l.target.root) →
      Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)) x l.target ∨
      Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)) l.target x)
    (hDom : ∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
        (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) y x →
      AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node)).tree y) :
    ProposerStatusCover r i C x := by
  classical
  rw [proposerStatusCover_iff]
  have hclean := hrun.1
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  set y := r.2.key C.proposer with hydef
  set t : Time := 4 * r.1.ΔAC * C.slot with htdef
  set L := proposalRead ep r i y t with hLdef
  set sp := Family.params L with hspdef
  set A := eraseState L.node.ac with hAdef
  set Φ := eraseFrame (Goldilocks.Node.frame L.node) with hΦdef
  have ht : t = 4 * r.1.ΔAC * (s + 1 : Nat) := by rw [htdef, hs]
  have he : r.2.events[i]? = some (.tick y t) := hC.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hti : evtTime r i = t := by simp only [evtTime, Model.Run.cutTime, he]; rfl
  have htS : t = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by rw [ht]; push_cast; ring
  have hs0 : (0 : Time) ≤ 4 * r.1.ΔAC * s := by positivity
  have ht0 : (0 : Time) ≤ t := by rw [htS]; linarith
  have htH : t ≤ r.2.horizon := hti ▸ hready.2.1
  have hslot : sp.slot t = C.slot := by rw [ht, hs]; exact Family.slot_slotStart L s
  have hyi : r.2.point.HonestAt y (evtTime r i) := hready.2.2.1
  have hcutle : r.2.cutTime i ≤ evtTime r i := hl.cutTime_mono i (i + 1) (Nat.le_succ i) hil
  have hcuti : HonestCut r y i := ⟨hil.le, fun hf => hyi (r.2.point.faultyAt_mono hcutle hf)⟩
  have hrs : ∀ k ≤ i, RestartAt r y k → evtTime r k ≤ 4 * r.1.ΔAC * s := by
    intro k hk hR
    have h1 := ready_restart_le hv hready hR (Family.evtTime_le_evtTime hv hk hil)
    have h2 : max 0 (evtTime r i - 19 * r.1.ΔAC) ≤ 4 * r.1.ΔAC * s :=
      max_le hs0 (by rw [hti, htS]; linarith)
    exact h1.trans h2
  have hpos : 0 < C.slot := by omega
  obtain ⟨pp, e, hpe, hecut, -, -⟩ := proposal_call_logged hC hpos
  have hcall : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y i)))
      (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))),
      (eventLog r y i)[q]? = some e ∧ e.cut = .ac ℓ := ⟨pp, e, _, hpe, hecut⟩
  have hlen : 0 < (eventLog r y i).length := by
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp hpe).1
  -- the proposal read's frame is the frame of the cut before the event
  have hfg : L.node.fg = (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = t by rw [htdef, hs]; rfl] at h
    exact h
  have hΦi : Φ = eraseFrame (Goldilocks.Node.frame (Reads.atCut r y i).node) := by
    change eraseFrame L.node.fg.toFrame = _
    rw [hfg]; rfl
  obtain ⟨-, hchain⟩ := Family.lockSlot_proposalRead r hv ht he
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp hchain
  have hTree : Φ.tree.Finite := AC.erase_finite hr
  have hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree := AC.erase_injOn hr
  have hFm : Φ.F ∈ Φ.tree := AC.erase_F_mem hr
  obtain ⟨B, hB, hBr, hBs, hst⟩ := hx
  have hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x := AC.erase_anchored hb x ⟨B, hB, hBr⟩
  have hxi : ∃ X ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y i).node)).tree,
      X.root = x.root := ⟨B, hΦi ▸ hB, hBr⟩
  -- `x` is above the proposer's finalized block, so every honest HEAD of slot `s` is
  have hFxR : RunExtends r ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ x := by
    obtain ⟨X, ⟨X', hX', rfl⟩, hXr⟩ := hxi
    obtain ⟨-, -, -, hanch⟩ := rawFrame_wellFormed r y i
    exact runExtends_of_honestCut hv hcuti
      (hanch x ⟨X', hX', (eraseBlock_root_eq X').symm.trans hXr⟩)
  -- a slot-`s` honest HEAD is pooled at the cut before the proposal
  have pooled : ∀ (a : HeadVote (Fintype.card V)) j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime i) →
      ∃ u < t, (a, u) ∈ (Reads.atCut r y i).node.ac.heads := by
    intro a j hE has hah
    obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
    obtain ⟨hsend, hjt, hlo, hhi⟩ := head_cast_sends hv hq hqa
    have hm0 : (0 : Time) ≤ 4 * r.1.ΔAC * a.slot := by positivity
    have hcast := head_held_of_row hv (headRelayRow_of_service hv hsvc) (hjt ▸ hhon) hsend
      (hm0.trans hlo) (T := t)
      (by
        rw [max_eq_left (hm0.trans hlo)]
        have hmx : max (evtTime r j) (4 * r.1.ΔAC * a.slot) ≤
            4 * r.1.ΔAC * a.slot + r.1.ΔAC := max_le hhi (by linarith)
        rw [has] at hmx ⊢; rw [htS]; linarith)
      (by rw [has, htS]; linarith) hyi hcall htH hti.ge (by rw [has]; exact hrs)
    rcases hcast with h | ⟨a₁, a₂, hne, -, -, h1, h2, hs1, hs2, ⟨u₁, -, hm₁⟩, u₂, -, hm₂⟩
    · exact h
    · exfalso
      have hon : ∀ b u, (b, u) ∈ (Reads.atCut r y i).node.ac.heads → b.signer = a.signer →
          ∃ j', EmittedAt r b j' := by
        intro b u hb hsg
        obtain ⟨j', -, hj'⟩ := pool_ballot_emitted hv hil.le hb (hsg ▸ hah)
        exact ⟨j', hj'⟩
      obtain ⟨j₁, hj₁⟩ := hon a₁ u₁ hm₁ h1
      obtain ⟨j₂, hj₂⟩ := hon a₂ u₂ hm₂ h2
      exact hne ((honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)) a₁ a₂ j₁ j₂ hj₁ hj₂
        (h1.trans h2.symm) (hs1.trans hs2.symm))
  -- the relay deadline at the proposer for a send by `ts(s) + Δ`
  have hdl : ∀ k ≤ i, ∀ τ : Time, τ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC →
      deadline r y k τ r.1.ΔAC ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    intro k hk τ hτ
    have h1 := Family.deadline_le (r := r) (y := y) (k := k) (τ := τ) (δ := r.1.ΔAC)
      (fun j hj hR => hrs j (hj.trans hk) hR)
    have h2 : max τ (4 * r.1.ΔAC * s) ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := max_le hτ (by linarith)
    linarith
  -- a slot-`s` honest HEAD's target block reaches the proposer before the proposal
  have target : ∀ (a : HeadVote (Fintype.card V)) j, EmittedAt r a j → a.slot = s →
      RunExtends r x a.target →
      ∃ T ∈ HonestBlocks r, T.root = a.target.root ∧ T ∈ (Reads.atCut r y i).node.fg.tree ∧
        ∃ u < t, (eraseBlock T, u) ∈ (Reads.atCut r y i).node.ac.blocks := by
    intro a j hE has hxa
    obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
    obtain ⟨-, hjt, -, hhi⟩ := head_cast_sends hv hq hqa
    obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
    let z := r.2.key a.signer
    have hzj : r.2.point.HonestAt z (evtTime r j) := hjt ▸ hhon
    have hzcut : HonestCut r z (j + 1) := ⟨hjl, hzj⟩
    obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
    have hTH : T ∈ HonestBlocks r := honestBlocks_of_cut hv hzcut hT
    have hFmem : (Reads.atCut r y i).node.fg.F ∈ (Reads.atCut r y i).node.fg.tree := by
      obtain ⟨hr', -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)
      exact (Goldilocks.Store.cache_invariants _ _ _ _ hr').1
    have hFH := honestBlocks_of_cut hv hcuti hFmem
    have hAnc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y i).node.fg.F T := by
      obtain ⟨C', -, hext⟩ := hFxR.trans hxa
      obtain ⟨T', hT', hT'r, hanc⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, C', ∅⟩)
        (honestBlocks_root_inj hclean) hFH hext
      obtain rfl : T' = T := honestBlocks_root_inj hclean hT' hTH (hT'r.trans hTr.symm)
      exact hanc
    rcases Family.tree_first z hT with h0 | ⟨k, hk, hn, h1⟩
    · have h0' : T ∈ (Reads.atCut r y 0).node.fg.tree := h0
      obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).1 T h0'
      have hu0 : u = 0 := by
        change (eraseBlock T, u) ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
          (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at hu
        exact (Prod.mk.inj (List.mem_singleton.mp hu)).2
      subst hu0
      exact ⟨T, hTH, hTr, store_tree_mono_le (Nat.zero_le i) hil.le h0', 0, by rw [htS]; linarith,
        Family.blocks_persist hv y (Nat.zero_le i) hu⟩
    obtain ⟨hacc, -⟩ := Family.new_block hv z hn h1
    have hkj : evtTime r k ≤ evtTime r j := Family.evtTime_le_evtTime hv (by omega) hjl
    have hzk : r.2.point.HonestAt z (evtTime r k) := fun hf => hzj (r.2.faultyAt_mono hkj hf)
    have hk0 : 0 ≤ evtTime r k := hl.cutTime_mono 0 (k + 1) (Nat.zero_le _)
      (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ hk) hjl))
    have hτ : evtTime r k ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := hkj.trans (by rw [has] at hhi; exact hhi)
    have hdi := hdl i le_rfl _ hτ
    obtain ⟨k'', p'', e'', hearl, he'', hcut'', hlt⟩ := hsvc.relay z k T hzk hacc hk0 y i 0 hyi
      hlen (by linarith) (by rw [hti, htS]; linarith) hAnc
    have hk'' : k'' < i := by rcases hearl with h | ⟨-, h⟩ <;> omega
    have hAy : AcceptAt r y k'' T := ⟨by omega, e'', List.mem_of_getElem? he'', hcut''⟩
    have hTa := Family.accept_tree hv hAy
    obtain ⟨u, hu, hule⟩ := Family.stored_block_entry hv y (by omega) hk'' hTa
    have := hdl k'' hk''.le _ hτ
    exact ⟨T, hTH, hTr, store_tree_mono_le hk'' hil.le hTa, u, by rw [htS]; linarith, hu⟩
  -- the envelope of a FULL target reaches the proposer before the proposal
  have envel : ∀ (a : HeadVote (Fintype.card V)) j, EmittedAt r a j → a.slot = s →
      a.target.status = .full → ∀ T ∈ HonestBlocks r, T.root = a.target.root →
      ∃ P p, (P, p) ∈ (Reads.atCut r y i).node.ac.envelopes ∧ p ≤ t ∧ P.Binds T id := by
    intro a j hE has hfull T hTH hTr
    obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
    obtain ⟨-, hjt, -, hhi⟩ := head_cast_sends hv hq hqa
    obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
    let z := r.2.key a.signer
    have hzj : r.2.point.HonestAt z (evtTime r j) := hjt ▸ hhon
    have hzcut : HonestCut r z (j + 1) := ⟨hjl, hzj⟩
    obtain ⟨-, -, hfr, -⟩ := Family.mem_talliesAt hv hq hqa
    obtain ⟨B', hB', hB'r, P, hP, hPb⟩ :=
      AC.fullReady_iff.mp hfr (cast_frame_F_mem r hv hq hqa) hfull
    obtain ⟨D, hD, rfl⟩ := (tally_frame_retained r.2 hv z j hjl q hq).2 hB'
    have hD' := store_honest_erased hv hzcut hD
    have hDT : eraseBlock D = T := honestBlocks_root_inj hclean hD'.1 hTH (hB'r.trans hTr.symm)
    rw [hDT] at hPb
    obtain ⟨k, hk, hsk⟩ := Family.envelope_admitted hv z hP
    have hkj : evtTime r k ≤ evtTime r j := Family.evtTime_le_evtTime hv (by omega) hjl
    have hzk : r.2.point.HonestAt z (evtTime r k) := fun hf => hzj (r.2.faultyAt_mono hkj hf)
    have hk0 : 0 ≤ evtTime r k := hl.cutTime_mono 0 (k + 1) (Nat.zero_le _)
      (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ hk) hjl))
    have hτ : evtTime r k ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := hkj.trans (by rw [has] at hhi; exact hhi)
    have hdi := hdl i le_rfl _ hτ
    obtain ⟨u, hu⟩ := envelope_held_of_service hv hsvc hzk hsk hk0 hyi hcall (by linarith)
      (by rw [hti, htS]; linarith)
    obtain ⟨i₁, hi₁, hcu, -⟩ := envelope_receipt_cut r.2 hv y hil.le hu
    have hle : r.2.cutTime i₁ ≤ r.2.cutTime i := hl.cutTime_mono i₁ i hi₁ hil.le
    have hcu' : r.2.cutTime i₁ = u := hcu
    exact ⟨P, u, hu, by rw [← hti, ← hcu']; exact hle.trans hcutle, hPb⟩
  -- the proposer's views are the slot-`s` pool of the read state, unfrozen
  have hV : AC.views sp A Φ t true = A.headView Φ s ⊤ := by
    have hs0' : sp.slot t ≠ 0 := by omega
    unfold AC.views; simp only [hs0', ↓reduceDIte, ↓reduceIte]
    rw [hslot, hs]; rfl
  have hrec := Family.dutyStep_tick_receipts r.2 ht0 y
    ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i y).st t
      (Model.mempool r.2.inbox y t), (r.2.stateBefore i y).seen⟩ (Family.blocks_erased hv y i)
  have hrecB : ∀ e ∈ (Reads.atCut r y i).node.ac.blocks, e ∈ L.node.ac.blocks := hrec.1
  have hrecE : ∀ e ∈ (Reads.atCut r y i).node.ac.envelopes, e ∈ L.node.ac.envelopes := hrec.2
  have hrecH := proposalRead_heads (r := r) y i ht0
  -- an honest slot-`s` HEAD is held and supported in the views, its target in the frame
  have supp : ∀ (a : HeadVote (Fintype.card V)) j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime i) → RunExtends r x a.target →
      a ∈ (AC.views sp A Φ t true).held ∧ a ∈ (AC.views sp A Φ t true).support ∧
        ∃ X ∈ Φ.tree, X.root = a.target.root := by
    intro a j hE has hah hxa
    obtain ⟨u, hu, hm⟩ := pooled a j hE has hah
    obtain ⟨T, hTH, hTr, hTi, ub, hub, hbk⟩ := target a j hE has hxa
    have hTΦi := target_frame hclean hcuti hTi hTr (hFxR.trans hxa)
    have hTΦ : eraseBlock T ∈ Φ.tree := by rw [hΦi]; exact ⟨T, hTΦi, rfl⟩
    have hTr' : (eraseBlock T).root = a.target.root := (eraseBlock_root_eq T).trans hTr
    have hsh := emitted_target_slot r hclean hE hTH hTr
    have hsup := honest_votes_in_early_view (A := A) (Φ := Φ) (s := s) (c := t + 1) has
      ⟨u, by linarith, hrecH _ hm⟩ ⟨eraseBlock T, hTΦ, hTr', hsh.1, hsh.2⟩
      ⟨eraseBlock (eraseBlock T), ub, List.mem_map.mpr ⟨_, hrecB _ hbk, rfl⟩,
        (eraseBlock_root_eq _).trans hTr', by linarith⟩
      (fun hfull => by
        obtain ⟨P, p, hP, hp, hPb⟩ := envel a j hE has hfull T hTH hTr
        refine ⟨P, p, eraseBlock (eraseBlock T), ub, hrecE _ hP, by linarith,
          List.mem_map.mpr ⟨_, hrecB _ hbk, rfl⟩, (eraseBlock_root_eq _).trans hTr', ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hPb
        exact ⟨h1, h2, h3.trans ((eraseBlock_root_eq _).trans (eraseBlock_root_eq T)).symm, h4⟩)
    have htop := support_top' hsup
    rw [hV]
    refine ⟨?_, htop, eraseBlock T, hTΦ, hTr'⟩
    exact mem_held_top'.mpr ⟨u, hrecH _ hm, has⟩
  -- the cover: equivocators, supported extenders, and honest signers whose ballots extend `x`
  have hcut1 : r.2.cutTime (i + 1) = t := by
    have h : r.2.cutTime (i + 1) = evtTime r i := rfl
    rw [h, hti]
  obtain ⟨S, hS, hcount⟩ := hcov
  have hS' : ∀ k ∈ S, k ∈ (AC.views sp A Φ t true).participants ∧
      (1 < ((AC.views sp A Φ t true).held.filter fun (v : HeadVote sp.n) =>
        v.signer = k).card ∨
        ∃ a ∈ (AC.views sp A Φ t true).held, a.signer = k ∧
          a ∈ (AC.views sp A Φ t true).support ∧ Extends Φ x a.target) := by
    intro k hk
    obtain ⟨hkP, h1 | h2 | ⟨hkh, hkx⟩⟩ := hS k hk
    · exact ⟨hkP, Or.inl h1⟩
    · exact ⟨hkP, Or.inr h2⟩
    refine ⟨hkP, Or.inr ?_⟩
    obtain ⟨a, haW, rfl⟩ := Finset.mem_image.mp hkP
    have haW' := haW
    rw [hV] at haW'
    obtain ⟨u, hu, has⟩ := mem_held_top'.mp haW'
    obtain ⟨j, -, hj⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hil)
      (proposalRead_heads_after hv hC _ hu) (fun hf => hkh (hcut1 ▸ hf))
    have hxa := hkx a haW rfl
    obtain ⟨-, hsu, X, hX, hXr⟩ := supp a j hj has
      (fun hf => hkh (r.2.point.faultyAt_mono (hcutle.trans hti.le) hf)) hxa
    refine ⟨a, haW, rfl, hsu, ?_⟩
    rw [hΦi] at hX ⊢
    exact extends_frame_of_run hclean hcuti hxi ⟨X, hX, hXr⟩ hxa
  -- the anchor after the unlock: every unexpired stored lock rooted in the frame is on `x`'s line
  have hLocks' : ∀ l ∈ A.locks, sp.slot t ≤ l.expiry → (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ x l.target ∨ Extends Φ l.target x := by
    rw [hslot]; exact hLocks
  refine ⟨hTree, hRoot, hFm, B, hB, hBr, hslot ▸ hBs, hslot ▸ hst,
    ⟨S, hS', hcount⟩,
    AC.unlock_anchor_comparable_all hRoot hFx hLocks', hDom⟩

end Consensus.EpbsGoldilocks

end
