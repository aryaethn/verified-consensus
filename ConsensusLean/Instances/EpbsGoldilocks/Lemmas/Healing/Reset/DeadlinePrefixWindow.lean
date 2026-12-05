module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlinePrefix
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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Model.Laws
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

end Consensus.EpbsGoldilocks

end
