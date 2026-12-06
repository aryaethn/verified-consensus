module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlinePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineSameSlotCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowConfDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.PreFloorLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposerFloorVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ProposerWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposalReadLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The deadline walk follows the proposer's prefix, in a frame window

The status, child and end callbacks of an honest deadline cast of the honest proposal `Q`
(`Q.slot = k + 1`) in a frame window (`deadline_prefix_of_cover`), from a cover of the proposer's
recorded anchor `ap` in the cast's views and the eligibility of the splits below it
(`deadline_prefix_domain`). The anchor is the proposer's finalized root, or the domain-truncated
target of an unexpired proposer lock `L` of slot at most `k` (`anchor_cases`, `mem_live`,
`unlock_target`). For the finalized root and for `L.slot < k`, every horizon-honest slot-`k` HEAD
is above the anchor (`callFloor_below_votes_of_seed`; the combined carry `runExtends_writtenAnyIH`
over the written locks of floor `B.slot`, which `L` belongs to since an unexpired lock is at most
`k` slots old), so the previous committee covers it (`deadline_prefix_honest_cover_of_service`).
For `L.slot = k` the cover is the named input `hSame` (the optimistic writer's quorum relayed into
the cast's views). -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Goldilocks Classical in
/-- **The deadline walk follows the proposer's prefix, in a frame window**: the status, child and
end callbacks of an honest deadline cast of `Q`, given the eligibility inputs of the cast
(`hFrame`, `hBound`, `hQu`, `hQV`, `hapq`, `hLine`, `hReady`), the status carry step of the
written locks (`hSt`) and the cover from a slot-`k` proposer lock (`hSame`). -/
theorem deadline_prefix_of_window {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B)
    (hSt : StatusCarryStepIH r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC))
    {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQk : Q.slot = k + 1)
    (hQN : Q.slot ≤ N) (hBQ : B.slot + ep.k ≤ Q.slot)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqh : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (hy : r.2.point.HonestAt y q.time)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer)
    {A : State (Fintype.card V)} {ap aq : Node} {dp dq : Node → Prop}
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hCS : CastState r y j q h A)
    (hpd : p.walkDomain = some (ap, dp)) (hqd : q.walkDomain = some (aq, dq))
    (hFrame : Goldilocks.FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hQu : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q)
    (hQV : Q ∈ q.frame.viableHeads)
    (hapq : ∃ X ∈ q.frame.tree, X.root = ap.root)
    (hLine : Extends q.frame ap ⟨Q.root, .pending⟩)
    (hReady : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hSame : ∀ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks, L.slot = k →
      RunExtends r ap L.target →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card) :
    let sp := Family.params (Reads.atCut r y j)
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
      (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score D) ∧
      ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
    (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) := by
  intro sp
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  set z := slotStart r N + 2 * r.1.ΔAC with hzdef
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hsucc (u : Nat) : slotStart r (u + 1) = slotStart r u + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hmono' := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  -- the floor `σ = B.slot`
  have hσ1 : 1 ≤ B.slot := by
    by_contra h0
    have h1 := hmono hBs₀
    rw [show B.slot = 0 by omega] at h1
    simp only [slotStart, Nat.cast_zero, mul_zero] at h1
    have := le_max_right g 0
    have hg' : max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * s₀ := hg
    linarith
  have hgσ : g ≤ 4 * r.1.ΔAC * (B.slot - 1 : Nat) := by
    have h1 := hmono hBs₀
    have h2 := hsucc (B.slot - 1)
    rw [show B.slot - 1 + 1 = B.slot by omega] at h2
    have := le_max_left g 0
    change g ≤ slotStart r (B.slot - 1)
    linarith
  have hgσ' : g ≤ 4 * r.1.ΔAC * B.slot :=
    hgσ.trans (hmono (show B.slot - 1 ≤ B.slot by omega))
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  have hCH := committeeHonestHalf_of_healthy_gst hv hh.2.2 hgσ'
  have hzH : z ≤ r.2.horizon := hb
  have hmargin := horizon_faults_below_intersection hh.2.2.2.1.1
  -- the combined carry over the written locks of floor `B.slot`
  have hFG := fgAtCast_writtenAny hv hnc hW hh.1 hmargin hnet hzH hh.2.2 hCH hσ1 hgσ
    (hmono hBs₀) le_rfl
  have hDom := confWalkDomainPending_writtenAny hh hnet hzH hCH hW
    (show max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ from hg) le_rfl ⟨i', B, hB, hcasts, hBs₀, le_rfl⟩
  have hAnc := confAnchorPendingNode_writtenAny hh hnet hzH hCH hσ1 hgσ
    (preFloorCasterLocks_of_frameWindow hh hnet hzH le_rfl hW hg le_rfl hB hBs₀ hcasts)
  have hcarry := runExtends_writtenAnyIH hv hnc hnet hzH hh.2.2 hCH hσ1 hgσ hFG hDom hAnc hSt
  -- timing at slot `k`
  have hBk : B.slot + 1 ≤ k := by omega
  have hGST : g ≤ slotStart r (k - 1) :=
    (le_max_left g 0).trans (by
      have := hmono (show B.slot ≤ k - 1 by omega); have := hmono hBs₀; linarith only [hg, this,
        ‹slotStart r B.slot ≤ slotStart r (k - 1)›, hΔ])
  have hzk : slotStart r k + 3 * r.1.ΔAC ≤ z := by
    have := hmono (show k + 1 ≤ N by omega); rw [hsucc] at this; linarith only [this, hΔ]
  -- an honest cover of `ap` from the carry of every honest slot-`k` HEAD
  have coverOfCarry : (∀ a e, EmittedAt r a e → a.slot = k →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → RunExtends r ap a.target) →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card := by
    intro hC
    obtain ⟨S, hcount, hS⟩ := deadline_prefix_honest_cover_of_service hv hnc hh.2.2 hnet hzH
      hq hqh hy (hhs.trans hQk) hGST (by omega) hzk hCS hapq hC
    refine ⟨S, ∅, fun x hx => ?_, fun x hx hlt => ?_, by simpa using hcount⟩
    · obtain ⟨hpart, a, ha, hsig, hsup, hext, -⟩ := hS x hx
      exact ⟨hpart, Or.inr ⟨a, ha, hsig, hsup, hext⟩⟩
    · exfalso
      obtain ⟨-, a, ha, hsig, -, -, huniq⟩ := hS x hx
      have hle : (q.heads.held.filter fun a => a.signer = x).card ≤ 1 :=
        Finset.card_le_one.mpr fun b hb c hc =>
          (huniq b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).trans
            (huniq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).symm
      omega
  -- the proposer's walk and store
  set w := r.2.key Q.proposer with hwdef
  have hCpos : 0 < Q.slot := by omega
  obtain ⟨pp, e, he, -⟩ := proposal_call_logged hQ.1 hCpos
  have hpp := (List.getElem?_eq_some_iff.mp he).1
  have h0 : 0 < (eventLog r w i).length := lt_of_le_of_lt (Nat.zero_le _) hpp
  have hil : i < r.2.events.length := (isCall_of_log_index hpp).1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hwi : r.2.point.HonestAt w (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  have hwi1 : r.2.point.HonestAt w (r.2.cutTime (i + 1)) := hwi
  have hwc : r.2.point.HonestAt w (r.2.cutTime i) := fun hf => hwi (r.2.point.faultyAt_mono
    (hmono' i (i + 1) (Nat.le_succ i) hil) hf)
  have hilo : slotStart r s₀ ≤ evtTime r i := by rw [hit]; exact hmono (by omega)
  have hihi : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC := by
    rw [hit]; have := hmono hQN; linarith only [this, hΔ]
  have hev : r.2.events[i]? = some (.tick w (4 * r.1.ΔAC * (k + 1 : Nat))) := by
    have h := hQ.1.1
    rw [hQk] at h
    exact h
  have hP := proposed_read_walkInput r hQk hQ.1 hp hpk
  obtain ⟨-, hfrp, htp, -, -, -⟩ := proposed_read_walk r hQk hQ.1 hp hpk
  obtain ⟨-, hap, -, -⟩ := proposer_walk_head_eq hP hpd
  have hslotp : (Family.params (Reads.atCut r w i)).slot p.time = k + 1 := by
    rw [htp]; exact Family.slot_slotStart _ k
  have hfg : (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.fg =
      (Reads.atCut r w i).node.fg := proposalRead_fg_eq_atCut r w i k
  have hlocksP := locks_proposalRead (ep := ep) r hv rfl hev
  have hLSlot := (AC.lockSlot_iff.mp (Family.lockSlot_proposalRead (ep := ep) r hv rfl hev).1).2
  have callFloor := callFloor_below_votes_of_seed hh hnet hb hW hg le_rfl hB hBs₀ (by omega)
    hcasts h0 hwi hilo hihi
  -- the proposer's finalized root is below every honest HEAD after the seed
  have hFcarry : ∀ a e, EmittedAt r a e → a.slot = k →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      RunExtends r ⟨p.frame.F.root, .pending⟩ a.target := by
    intro a e ha has _
    obtain ⟨qa, hqa, hqae, hqah⟩ := emittedAt_iff.mp ha
    have hxa : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (e + 1)) := by
      change r.2.point.HonestAt _ (evtTime r e)
      rw [(head_cast_sends hv hqa hqae).2.1]; exact hqah
    have hsuba := store_subset_honestBlocks hv
      (show e + 1 ≤ r.2.events.length by have := emittedAt_lt_length hv ha; omega) hxa
    obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hqa hqae
    have hFT := callFloor a e ha (by omega) (by omega) T (hsuba hT) hTr
    have hFH : (Reads.atCut r w i).node.fg.F ∈ HonestBlocks r :=
      store_subset_honestBlocks hv hil.le hwc
        (Store.cache_invariants _ _ _ _ (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w i)).1).1
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hFH hFT a.target.status
    rw [hTr] at h
    have hFr : p.frame.F.root = (Reads.atCut r w i).node.fg.F.root := by
      rw [hfrp]
      change (eraseBlock (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.fg.F).root = _
      rw [hfg]; rfl
    rw [hFr]
    exact h
  -- the cover, by the anchor's source
  have hcover : ∃ S E : Finset (Fin (Fintype.card V)),
      (∀ x ∈ S, x ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
          ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
            Extends q.frame ap a.target)) ∧
      (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
      q.heads.participants.card + E.card < 2 * S.card := by
    rcases AC.anchor_cases (sp := Family.params (Reads.atCut r w i))
        (A := AC.unlock _ (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac)
          p.frame p.time (AC.views _ (eraseState (proposalRead ep r i w
            (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true)
          ((Family.params (Reads.atCut r w i)).slot p.time - 1))
        (Φ := p.frame) (t := p.time) with hF | ⟨l', hl', hl'e⟩
    · -- the finalized root: below every honest HEAD after the seed
      exact coverOfCarry fun a e ha has hah => by rw [hap, hF]; exact hFcarry a e ha has hah
    obtain ⟨l₀', h₀', -, -, -, -, -, -, hx₀⟩ := AC.mem_live hl'
    obtain ⟨l₁, h₁, hl₁⟩ := AC.unlock_target h₀'
    rcases hl₁ with hFp | h01
    · -- moved to the finalized root: below it
      rw [hFp] at hx₀
      exact coverOfCarry fun a e ha has hah => by
        rw [hap, ← hl'e]
        exact runExtends_trans (runExtends_of_tally hv hil hwi1 hp hx₀) (hFcarry a e ha has hah)
    obtain ⟨L, hL, hexp, -, -, -, -, -, h1L⟩ := AC.mem_live h₁
    have hapL : Extends p.frame l'.target L.target := hx₀.trans (h01.trans h1L)
    have hapLr : RunExtends r l'.target L.target := runExtends_of_tally hv hil hwi1 hp hapL
    have hL0 : L ∈ (Reads.atCut r w i).node.ac.locks := by
      have : L ∈ (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac.locks := hL
      rwa [hlocksP] at this
    have hLk : L.slot ≤ k := (hLSlot L hL).1
    rw [hslotp] at hexp
    rcases Nat.lt_or_ge L.slot k with hlt | hge
    · -- an older lock: a written lock of floor `B.slot`, carried by every later honest HEAD
      have hLe := lockExpiry_atCut r w i L hL0
      change L.expiry ≤ L.slot + ep.k at hLe
      obtain ⟨v₀, k₀, q₀, x₀, hW₀, hko₀, hfw₀⟩ := lock_writer_atCut_fast hv hil.le hwc hL0
      have hLW : WrittenAny r B.slot z L i := ⟨⟨v₀, k₀, q₀, x₀, hW₀, hko₀, hfw₀⟩, by omega,
        hil.le, (hmono' i (i + 1) (Nat.le_succ i) hil).trans (hihi.trans le_rfl)⟩
      refine coverOfCarry fun a e ha has _ => ?_
      rw [hap, ← hl'e]
      refine runExtends_trans hapLr ?_
      have hez : r.2.cutTime (e + 1) ≤ z := by
        have h1 := (emittedAt_time hv ha).2
        rw [has] at h1
        have hzk' : 4 * r.1.ΔAC * (k : Time) + 3 * r.1.ΔAC ≤ z := hzk
        linarith only [h1, hzk', hΔ]
      exact (hcarry L i hLW a e ha hez (by omega)).2
    · -- a lock of slot `k`: the named cover
      exact hSame L hL0 (by omega) (by rw [hap, ← hl'e]; exact hapLr)
  obtain ⟨S, E, hS, hE, hCount⟩ := hcover
  have hDomain := deadline_prefix_domain hA hqd hFrame hBound hQu hQV hLine fun C hC hCQ => by
    obtain ⟨E', hE', hb', τ, -, hτ⟩ := hReady C hC hCQ
    exact ⟨E', hE', hb', τ, hτ⟩
  exact deadline_prefix_of_cover hFrame.coherent.1 S E hS hE hCount hDomain

/-- The far end of a frame path from a node rooted in the frame is rooted in the frame. -/
private theorem root_of_extends_right'' {n : Nat} {Φ : Frame n} {a b : Node}
    (ha : ∃ A ∈ Φ.tree, A.root = a.root) (h : Extends Φ a b) :
    ∃ B ∈ Φ.tree, B.root = b.root := by
  induction h with
  | refl => exact ha
  | tail _ he _ =>
    obtain ⟨D, hD, -, ⟨-, hbr, -⟩ | ⟨-, C, hC, hCr, -⟩⟩ := he
    · exact ⟨D, hD, hbr.symm⟩
    · exact ⟨C, hC, hCr⟩

open Goldilocks Classical in
/-- **The deadline walk follows the proposer's prefix, in a frame window**
(`deadline_prefix_of_window` with the anchor's line to the proposal derived). When the proposer's
anchor `ap` is rooted in the cast frame, it is below the proposer's walk head (`headWalk_extends`),
whose beacon `Q` binds (`proposed_read_walk`), so below `⟨Q, PENDING⟩` in the run and then in the
cast frame (`runExtends_in_cast`); otherwise the three callbacks are vacuous. -/
theorem deadline_prefix_of_window' {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B)
    (hSt : StatusCarryStepIH r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC))
    {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQk : Q.slot = k + 1)
    (hQN : Q.slot ≤ N) (hBQ : B.slot + ep.k ≤ Q.slot)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqh : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (hy : r.2.point.HonestAt y q.time)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer)
    {A : State (Fintype.card V)} {ap aq : Node} {dp dq : Node → Prop}
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hCS : CastState r y j q h A)
    (hpd : p.walkDomain = some (ap, dp)) (hqd : q.walkDomain = some (aq, dq))
    (hFrame : Goldilocks.FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hQu : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q)
    (hQV : Q ∈ q.frame.viableHeads)
    (hReady : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hSame : ∀ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks, L.slot = k →
      RunExtends r ap L.target →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card) :
    let sp := Family.params (Reads.atCut r y j)
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
      (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score D) ∧
      ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
    (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) := by
  intro sp
  by_cases hapq : ∃ X ∈ q.frame.tree, X.root = ap.root
  swap
  · -- the anchor is not rooted in the cast frame: every callback is vacuous
    refine ⟨fun C D st _ hD _ _ hDa => (hapq (root_of_extends_right'' ⟨D, hD, rfl⟩ hDa)).elim,
      fun C D st _ hD _ _ hDa => (hapq (root_of_extends_right'' ⟨D, hD, rfl⟩ hDa)).elim,
      fun C hC hr _ => (hapq ⟨C, hC, hr.symm⟩).elim⟩
  have hv := hh.1.1
  have hnc := hh.1.2
  set w := r.2.key Q.proposer with hwdef
  have hΔ := r.1.ΔAC_pos
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hQ.1.1).1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hwi1 : r.2.point.HonestAt w (r.2.cutTime (i + 1)) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (show evtTime r i ≤ _ by rw [hit]; linarith only [hΔ]) hf)
  have hev : r.2.events[i]? = some (.tick w (4 * r.1.ΔAC * (k + 1 : Nat))) := by
    have h := hQ.1.1
    rw [hQk] at h
    exact h
  have hP := proposed_read_walkInput r hQk hQ.1 hp hpk
  obtain ⟨-, hfrp, htp, -, hpar, hpay⟩ := proposed_read_walk r hQk hQ.1 hp hpk
  obtain ⟨-, hap, -, hwalk⟩ := proposer_walk_head_eq hP hpd
  have hTreeP := (AC.lockSlot_iff.mp (Family.lockSlot_proposalRead (ep := ep) r hv rfl hev).1).1
  -- the anchor is rooted in the proposer frame
  have hFmemP : p.frame.F ∈ p.frame.tree := by
    rw [hfrp]
    exact ⟨_, ⟨(Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.lockSlot_proposalRead (ep := ep) r hv rfl hev).2).1).1, .refl⟩,
      rfl⟩
  have hapR : ∃ X ∈ p.frame.tree, X.root = ap.root := by
    rw [hap]
    rcases AC.anchor_cases (sp := Family.params (Reads.atCut r w i))
        (A := AC.unlock _ (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac)
          p.frame p.time (AC.views _ (eraseState (proposalRead ep r i w
            (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true)
          ((Family.params (Reads.atCut r w i)).slot p.time - 1))
        (Φ := p.frame) (t := p.time) with hF | ⟨l', hl', hl'e⟩
    · rw [hF]; exact ⟨p.frame.F, hFmemP, rfl⟩
    · rw [← hl'e]
      obtain ⟨-, -, -, -, -, -, -, ⟨X, hX, hXr, -⟩, -⟩ := AC.mem_live hl'
      exact ⟨X, hX.1, hXr⟩
  -- the anchor is below the proposer's walk head
  obtain ⟨H, hHdef⟩ : ∃ H, H = (AC.walk (Family.params (Reads.atCut r w i))
      (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time
      true).2.1 := ⟨_, rfl⟩
  obtain ⟨hbA, hbAr⟩ := AC.beacon_spec (sp := Family.params (Reads.atCut r w i)) hapR
  have hapH : Extends p.frame ap H := by
    rw [hHdef, hwalk]
    have h := headWalk_extends (Φ := p.frame) ap ((Family.params (Reads.atCut r w i)).slot p.time)
      p.heads p.heads (AC.splitCount (Family.params (Reads.atCut r w i))
        (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame
        ((Family.params (Reads.atCut r w i)).slot p.time) true) dp
      (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac).holds
      p.frame.tree.ncard _ ap.status hbA
    have he : (⟨(AC.beacon (Family.params (Reads.atCut r w i)) p.frame ap).root, ap.status⟩ :
        Node) = ap := by rw [hbAr]
    rw [he] at h
    exact h
  have hHR := root_of_extends_right'' hapR hapH
  obtain ⟨hbH, hbHr⟩ := AC.beacon_spec (sp := Family.params (Reads.atCut r w i)) hHR
  set Hb := AC.beacon (Family.params (Reads.atCut r w i)) p.frame H with hHbdef
  -- the proposal binds the walk head's beacon
  have hpar' : Q.parent = some Hb.root := by
    rw [hHbdef, hHdef, hfrp, htp]; exact hpar
  have hpay' : Q.acPayload.parentPayload =
      (if H.status = .full then some Hb.acPayload.bid.digest else none) := by
    rw [hHbdef, hHdef, hfrp, htp]; exact hpay
  -- the walk head's beacon, unerased: an honest block below the proposal
  obtain ⟨-, htr⟩ := tally_frame_retained r.2 (show r.2.ExecutionValid from hv) w i hil p hp
  obtain ⟨X₀, hX₀, hX₀e⟩ := htr hbH
  have hX₀H : X₀ ∈ HonestBlocks r := store_subset_honestBlocks hv hil hwi1 hX₀
  have hCpos : 0 < Q.slot := by omega
  have hQH : Q ∈ HonestBlocks r := honestProposal_mem_honestBlocks hv hnc hQ hCpos
  have hX₀r : X₀.root = Hb.root := by rw [← hX₀e]; rfl
  have hX₀s : X₀.slot ≤ k := by
    have h1 : Hb ∈ p.frame.tree := hbH
    rw [hfrp] at h1
    obtain ⟨Y, ⟨hY, -⟩, hYe⟩ := h1
    have h2 := hTreeP Y hY
    have : Y.slot = Hb.slot := by rw [← hYe]; rfl
    have : X₀.slot = Hb.slot := by rw [← hX₀e]; rfl
    omega
  have hbind : ∀ st : Status, st = (if H.status = .full then .full else .empty) →
      ChildBinds X₀ Q st := by
    intro st hst
    refine ⟨by rw [hpar', hX₀r], by omega, ?_⟩
    have hd : X₀.acPayload.bid.digest = Hb.acPayload.bid.digest := by rw [← hX₀e]; rfl
    by_cases hf : H.status = .full
    · simp only [hf, ↓reduceIte] at hst hpay'; subst hst; rw [hpay', hd]
    · simp only [hf, ↓reduceIte] at hst hpay'; subst hst; exact hpay'
  have hHQ : RunExtends r H ⟨Q.root, .pending⟩ := by
    have hHr : H.root = X₀.root := by rw [hX₀r, hHbdef]; exact hbHr.symm
    have hHe : H = ⟨X₀.root, H.status⟩ := by
      cases H; simp only [Node.mk.injEq, and_true]; exact hHr
    refine runExtends_iff.mpr ⟨Q, hQH, ?_⟩
    rw [hHe]
    by_cases hf : H.status = .full
    · rw [hf]
      exact .single ⟨X₀, hX₀H, rfl, Or.inr ⟨rfl, Q, hQH, rfl, hbind .full (by simp [hf])⟩⟩
    · have hE := hbind .empty (by simp [hf])
      have hstep : Extends ⟨HonestBlocks r, Q, ∅⟩ ⟨X₀.root, .empty⟩ ⟨Q.root, .pending⟩ :=
        .single ⟨X₀, hX₀H, rfl, Or.inr ⟨rfl, Q, hQH, rfl, hE⟩⟩
      by_cases he : H.status = .empty
      · rw [he]; exact hstep
      · have hp' : H.status = .pending := by
          cases hs : H.status with
          | pending => rfl
          | full => exact absurd hs hf
          | empty => exact absurd hs he
        rw [hp']
        exact (Relation.ReflTransGen.single ⟨X₀, hX₀H, rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩).trans
          hstep
  have hRun : RunExtends r ap ⟨Q.root, .pending⟩ :=
    runExtends_trans (runExtends_of_tally hv hil hwi1 hp hapH) hHQ
  obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hqh
  have hj1 : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp hevj).1
  have hcut : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, hevj] using hevt
  have hLine : Extends q.frame ap ⟨Q.root, .pending⟩ :=
    runExtends_in_cast hv hnc hq hqh hj1 (hcut ▸ hy) hRun hapq ⟨Q, hQu.1, rfl⟩
  exact deadline_prefix_of_window hh hnet hb hW hg hB hBs₀ hcasts hSt hQ hQk hQN hBQ hq hqh hhs hy
    hp hpk hA hCS hpd hqd hFrame hBound hQu hQV hapq hLine hReady hSame

open Goldilocks Classical in
/-- **The deadline walk follows the proposer's prefix, in a frame window**
(`deadline_prefix_of_window'` with the cover from a slot-`k` proposer lock,
`deadline_prefix_same_slot_cover`, and the status carry step `statusCarryStepIH_writtenAny`). The
named inputs left are the status walk domain `hSD` and readiness `hSR` of that step. -/
theorem deadline_prefix_of_frameWindow {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B)
    (hSD : StatusDomainInput r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC))
    (hSR : StatusReadyInput r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC))
    {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQk : Q.slot = k + 1)
    (hQN : Q.slot ≤ N) (hBQ : B.slot + ep.k ≤ Q.slot)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqh : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (hy : r.2.point.HonestAt y q.time)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer)
    {A : State (Fintype.card V)} {ap aq : Node} {dp dq : Node → Prop}
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hCS : CastState r y j q h A)
    (hpd : p.walkDomain = some (ap, dp)) (hqd : q.walkDomain = some (aq, dq))
    (hFrame : Goldilocks.FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hQu : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q)
    (hQV : Q ∈ q.frame.viableHeads)
    (hReady : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) :
    let sp := Family.params (Reads.atCut r y j)
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
      (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score D) ∧
      ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
    (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) := by
  intro sp
  by_cases hapq : ∃ X ∈ q.frame.tree, X.root = ap.root
  swap
  · refine ⟨fun C D st _ hD _ _ hDa => (hapq (root_of_extends_right'' ⟨D, hD, rfl⟩ hDa)).elim,
      fun C D st _ hD _ _ hDa => (hapq (root_of_extends_right'' ⟨D, hD, rfl⟩ hDa)).elim,
      fun C hC hr _ => (hapq ⟨C, hC, hr.symm⟩).elim⟩
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hgk : g ≤ slotStart r k := by
    have h1 := hmono hBs₀
    have h2 := hmono (show B.slot ≤ k by have := ep.two_le_k; omega)
    have := le_max_left g 0
    linarith only [h1, h2, hg, this, hΔ]
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  have hCHk := committeeHonestHalf_of_healthy_gst hv hh.2.2 (σ := k) hgk
  have hzq : q.time ≤ slotStart r N + 2 * r.1.ΔAC := by
    obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hqh
    have hcut : r.2.cutTime (j + 1) = q.time := by
      simpa only [Model.Run.cutTime, hevj] using hevt
    have hkey := emitted_signer_key hv hq hqh
    have hem : EmittedAt r h j := emittedAt_iff.mpr ⟨q, hkey ▸ hq, hqh, hkey ▸ hy⟩
    have h1 := (emittedAt_time hv hem).2
    rw [hcut, hhs] at h1
    have h2 := hmono hQN
    change q.time ≤ 4 * r.1.ΔAC * (Q.slot : Time) + r.1.ΔAC at h1
    change 4 * r.1.ΔAC * (Q.slot : Time) ≤ 4 * r.1.ΔAC * (N : Time) at h2
    change q.time ≤ 4 * r.1.ΔAC * (N : Time) + 2 * r.1.ΔAC
    linarith only [h1, h2, hΔ]
  have hev := hQ.1.1
  have hStart : slotStart r Q.slot = 4 * r.1.ΔAC * (k + 1 : Nat) := by rw [hQk]; rfl
  have hSt := statusCarryStepIH_writtenAny hh hnet hb hW hg hB hBs₀ hcasts hSD hSR
  refine deadline_prefix_of_window' hh hnet hb hW hg hB hBs₀ hcasts hSt hQ hQk hQN hBQ hq hqh hhs
    hy hp hpk hA hCS hpd hqd hFrame hBound hQu hQV hReady fun L hL hLk hRun => ?_
  have hLP : L ∈ (eraseState
      (proposalRead ep r i (r.2.key Q.proposer) (slotStart r Q.slot)).node.ac).locks := by
    change L ∈ (proposalRead ep r i (r.2.key Q.proposer) (slotStart r Q.slot)).node.ac.locks
    rwa [Family.locks_proposalRead r hv hStart hev]
  exact deadline_prefix_same_slot_cover hh hnet hb hCHk le_rfl hgk hQ hQk hLk hLP hRun hq hqh hhs
    hy hzq hCS hapq

end Consensus.EpbsGoldilocks

end
