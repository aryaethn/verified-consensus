module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Settlement
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally

public section

/-! # The committee clauses of a proposer cover from honest votes

At a logged AC `.proposal` call of an honest `w` at `ts(s + 1)`, the call reads the proposal
read's AC state and frame (`proposal_call_read`). Its views read the slot-`s` pool without a
freeze, so their participants are seats of slot `s`'s committee; with fewer than half of that
committee faulty, the horizon-honest seats are a strict majority of the seats. When each of them
emits a slot-`s` ballot above `P`, each holds exactly one ballot there, supported, above
`⟨P, PENDING⟩` (`proposer_view_supports_honest_cast_of_tick`, emit-once). These are the seats,
honesty and vote clauses of the window proposer cover; its lock and readiness clauses are not
treated here. Stock Goldilocks needs no cover: its proposer extends its own fork-choice head
(Goldilocks/Lemmas/Growing/Simulation/GoldilocksReadPoint.lean:230-237). -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Family Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **The committee clauses of a proposer cover from honest votes.** At a logged AC
`.proposal` call of `w` at event `k` (honest then, within the service horizon `z`, restarted
only by `ts(s)`), of slot `s + 1`, with the GST by `ts(s)` and fewer than half of slot `s`'s
committee faulty, let every horizon-honest seat of slot `s` emit a slot-`s` HEAD whose target is
above the caller's finalized block, of at most its slot (PENDING when equal) and at or above
`⟨P, PENDING⟩` in the run, with `P` named in the call's frame. Then, in the call's AC pre-state and
frame, the horizon-honest seats are a strict majority of the seats, they cover half the
committee, the views' participants are seats, and each honest seat holds one supported ballot,
above `⟨P, PENDING⟩`. -/
theorem proposerCover_committee_of_votes (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {w : V} {k q : Nat} {e' : LogEntry (Family.params (Reads.atCut r w k))}
    (he' : (eventLog r w k)[q]? = some e')
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w k)))}
    (hcut : e'.cut = .ac ℓ) (hcall : ℓ.call = .proposal)
    (hw : r.2.point.HonestAt w (evtTime r k)) (hz : evtTime r k ≤ z) {s : Nat}
    (hs : (Family.params (Reads.atCut r w k)).slot (evtTime r k) = s + 1)
    (hrs : ∀ j ≤ k, RestartAt r w j → evtTime r j ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hF : CommitteeHonestHalf r s)
    (hcast : ∀ m ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key m) r.2.horizon →
      ∃ a j, EmittedAt r a j ∧ a.signer = m ∧ a.slot = s)
    (hFB : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r w k).node.fg.F B)
    (hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending))
    {P : Beacon (Fintype.card V)}
    (hPΦ : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = P.root)
    (habove : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      RunExtends r ⟨P.root, .pending⟩ a.target) :
    let sp := Family.params (Reads.atCut r w k)
    let A := eraseState e'.acPre
    let Φ := eraseFrame ℓ.frame
    let t := evtTime r k
    let seats := r.2.sel (.c1 s)
    let honest := seats.filter fun m => r.2.point.HonestAt (r.2.key m) r.2.horizon
    honest ⊆ seats ∧ 2 * (seats \ honest).card < seats.card ∧
      sp.committeeSize ≤ 2 * honest.card ∧ (AC.views sp A Φ t true).participants ⊆ seats ∧
      ∀ m ∈ honest, ∃ a ∈ (AC.views sp A Φ t true).held,
        a.signer = m ∧ a ∈ (AC.views sp A Φ t true).support ∧
        Extends Φ ⟨P.root, .pending⟩ a.target ∧
        ∀ c ∈ (AC.views sp A Φ t true).held, c.signer = m → c = a := by
  intro sp A Φ t seats H
  classical
  obtain ⟨hev, ht0, htm, hpre, hfr⟩ := proposal_call_read he' hcut hcall
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hd : (0 : Int) < 4 * r.1.ΔAC := by positivity
  -- the call is the tick of `w` at `ts(s + 1)`
  have ht : evtTime r k = 4 * r.1.ΔAC * (s + 1 : Nat) := by
    have h := ProtocolBlocks.slot_eq (Family.params (Reads.atCut r w k)) ht0.le
    rw [hs] at h
    change ((s + 1 : Nat) : Int) = evtTime r k / (4 * r.1.ΔAC) at h
    rw [h]
    exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero htm)).symm
  set c := s + 1 with hcdef
  have hevc : r.2.events[k]? = some (.tick w (4 * r.1.ΔAC * c)) := ht ▸ hev
  set L := proposalRead ep r k w (4 * r.1.ΔAC * c) with hLdef
  have hA : A = eraseState L.node.ac := by
    change eraseState e'.acPre = _; rw [hpre, ht]
  have hΦ : Φ = eraseFrame (Goldilocks.Node.frame L.node) := by
    change eraseFrame ℓ.frame = _; rw [hfr, ht]
  have htc : t = 4 * r.1.ΔAC * c := ht
  have hk : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hcallk : IsCall r w k := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he').1)
  have hcutH : r.2.cutTime (k + 1) ≤ r.2.horizon := by
    change evtTime r k ≤ _
    rw [evtTime_of (List.getElem?_eq_getElem hk)]
    exact (hv.in_horizon _ (List.getElem_mem hk)).2
  have hslot : sp.slot t = c := hs
  -- the views read the slot-`s` pool, kept by the event
  have pooled : ∀ a ∈ (AC.views sp A Φ t true).held, a.slot = s ∧
      ∃ u, (a, u) ∈ (Reads.atCut r w (k + 1)).node.ac.heads := by
    intro a ha
    have hs0 : sp.slot t ≠ 0 := by rw [hslot]; omega
    have hV : AC.views sp A Φ t true = A.headView Φ (sp.slot t - 1) ⊤ := by
      unfold AC.views; simp only [hs0, ↓reduceDIte, ↓reduceIte]
    rw [hV] at ha
    obtain ⟨u, hu, has⟩ := AC.mem_headView_held ha
    rw [hA] at hu
    rw [hslot] at has
    exact ⟨by omega, u, proposalRead_heads_after_of_tick hv hevc _ hu⟩
  have hPart : (AC.views sp A Φ t true).participants ⊆ seats := by
    intro m hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨has, u, hu⟩ := pooled a ha
    have h := (Compat.seated_iff.mp (Compat.seated_atCut hv w (k + 1))).2 _ hu
    rw [has] at h
    exact h
  -- the honest majority among the seats
  have hcard : seats.card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hstart : 4 * r.1.ΔAC * s ≤ r.2.horizon := by
    have h1 : (4 * r.1.ΔAC * s : Time) ≤ evtTime r k := by
      rw [ht, hcdef]; exact Int.mul_le_mul_of_nonneg_left (by push_cast; omega) hd.le
    exact h1.trans hcutH
  have hbad := committeeHonestHalf_iff.mp hF s le_rfl hstart
  have hsplit : H.card + (seats.filter fun m => ¬ r.2.point.HonestAt (r.2.key m)
      r.2.horizon).card = seats.card := Finset.card_filter_add_card_filter_not _
  have hbad' : 2 * (seats.filter fun m => ¬ r.2.point.HonestAt (r.2.key m) r.2.horizon).card <
      seats.card := by
    rw [hcard]; convert hbad using 3
  have hdiff : seats \ H = seats.filter fun m => ¬ r.2.point.HonestAt (r.2.key m) r.2.horizon :=
    (Finset.filter_not _ _).symm
  have hHc : sp.committeeSize ≤ 2 * H.card := by
    change min (Fintype.card V) ep.headSeats ≤ _
    omega
  refine ⟨Finset.filter_subset _ _, hdiff ▸ hbad', hHc, hPart, ?_⟩
  -- each honest seat holds one supported ballot above `⟨P, PENDING⟩`
  intro m hm
  obtain ⟨hmS, hmh⟩ := Finset.mem_filter.mp hm
  obtain ⟨a, j, ha, ham, has⟩ := hcast m hmS hmh
  have haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := ham ▸ hmh
  obtain ⟨hh, hsu, hX⟩ := proposer_view_supports_honest_cast_of_tick hv hnc hnet hevc rfl hw
    hcallk hz hrs hg ha haH has (hFB a j ha has haH) (hShape a j ha has haH)
  have hfg : L.node.fg = (Reads.atCut r w k).node.fg := by
    have h := proposalRead_fg_eq_atCut r w k s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * c by rfl] at h
    exact h
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hwk : r.2.point.HonestAt w (r.2.cutTime k) := fun hf => hw (r.2.point.faultyAt_mono
    (hmono k (k + 1) (Nat.le_succ k) hk) hf)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hΦ' : Φ = eraseFrame (Reads.atCut r w k).node.fg.toFrame := by
    rw [hΦ]; change eraseFrame L.node.fg.toFrame = _; rw [hfg]
  have hXΦ : ∃ X ∈ Φ.tree, X.root = a.target.root := by
    rw [hΦ]; exact hX
  have hPa : Extends Φ ⟨P.root, .pending⟩ a.target := by
    rw [hΦ'] at hXΦ ⊢
    have hPΦ' : ∃ B ∈ (eraseFrame (Reads.atCut r w k).node.fg.toFrame).tree,
        B.root = (⟨P.root, .pending⟩ : Node).root := by
      rw [← hΦ']; exact hPΦ
    exact frame_extends_of_runExtends hinj
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w k)).1
      (store_subset_honestBlocks hv hk.le hwk) hPΦ' hXΦ (habove a j ha has haH)
  have hviews : AC.views sp A Φ t true =
      AC.views (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) (4 * r.1.ΔAC * c) true := by
    rw [hA, hΦ, htc]
  rw [hviews]
  refine ⟨a, hh, ham, hsu, hPa, fun c' hc' hcm => ?_⟩
  rw [← hviews] at hc'
  obtain ⟨hcs, u, hu⟩ := pooled c' hc'
  obtain ⟨jc, -, hec⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hk) hu (by
    rw [hcm]; exact fun hf => hmh (r.2.point.faultyAt_mono hcutH hf))
  exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c' a jc j hec ha (hcm.trans ham.symm)
    (hcs.trans has.symm)

open Family Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **The recent live locks of a proposer cover from honest votes.** At a logged AC
`.proposal` call of `w` at event `k` (honest then), of slot `s + 1`, with fewer than half of slot
`s`'s committee faulty, let every honest slot-`s` ballot emitted by the call be at or above
`⟨P, PENDING⟩` in the run, with `P` named in the call's frame. Then every live lock of the call's
pre-state of slot at least `s` is comparable with `⟨P, PENDING⟩` in the call's frame. A stored
lock of slot `s` at the start of slot `s + 1` has an optimistic writer whose quorum holds an
honest counted ballot above its target (`proposal_locks_counted_of_tick`); that ballot is also
above `⟨P, PENDING⟩`, and a live lock is a frame ancestor of its stored lock (`AC.mem_live`).
The stock form is the proposer's lock discharge in `proposerStatusCover_of_casts`. -/
theorem proposerCover_liveLocks_of_votes (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {w : V} {k q : Nat} {e' : LogEntry (Family.params (Reads.atCut r w k))}
    (he' : (eventLog r w k)[q]? = some e')
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w k)))}
    (hcut : e'.cut = .ac ℓ) (hcall : ℓ.call = .proposal)
    (hw : r.2.point.HonestAt w (evtTime r k)) {s : Nat}
    (hs : (Family.params (Reads.atCut r w k)).slot (evtTime r k) = s + 1)
    (hF : CommitteeHonestHalf r s) {P : Beacon (Fintype.card V)}
    (hPΦ : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = P.root)
    (habove : ∀ a j, EmittedAt r a j → a.slot = s → r.2.cutTime (j + 1) ≤ evtTime r k →
      RunExtends r ⟨P.root, .pending⟩ a.target) :
    let sp := Family.params (Reads.atCut r w k)
    let A := eraseState e'.acPre
    let Φ := eraseFrame ℓ.frame
    let t := evtTime r k
    ∀ l ∈ AC.live sp A Φ t, sp.slot t - 1 ≤ l.slot →
      Extends Φ ⟨P.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨P.root, .pending⟩ := by
  intro sp A Φ t l hl hsl
  obtain ⟨hev, ht0, htm, hpre, hfr⟩ := proposal_call_read he' hcut hcall
  have hd : (0 : Int) < 4 * r.1.ΔAC := by have := r.1.ΔAC_pos; positivity
  have ht : evtTime r k = 4 * r.1.ΔAC * (s + 1 : Nat) := by
    have h := ProtocolBlocks.slot_eq (Family.params (Reads.atCut r w k)) ht0.le
    rw [hs] at h
    change ((s + 1 : Nat) : Int) = evtTime r k / (4 * r.1.ΔAC) at h
    rw [h]
    exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero htm)).symm
  have hk : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  obtain ⟨l₀, hl₀, -, ⟨B₀, hB₀, hB₀r⟩, hsl₀, -, -, -, hll₀⟩ := AC.mem_live hl
  have hs₀ : s ≤ l₀.slot := by
    have : sp.slot t = s + 1 := hs
    omega
  have hl₀' : l₀ ∈ (eraseState (proposalRead ep r k w (evtTime r k)).node.ac).locks := by
    change l₀ ∈ (eraseState e'.acPre).locks at hl₀; rwa [hpre] at hl₀
  obtain ⟨a, j, ha, hjt, has, hla⟩ :=
    proposal_locks_counted_of_tick hv ht hev hF hw l₀ hl₀' hs₀
  have hPa := habove a j ha (has.trans (by
    have hsl' := ((AC.lockSlot_iff.mp (Family.lockSlot_proposalRead r hv ht hev).1).2 l₀
      (by exact hl₀')).1
    omega)) hjt
  -- the frame of the call is the store at the cut before the event
  have hfg : (proposalRead ep r k w (evtTime r k)).node.fg = (Reads.atCut r w k).node.fg := by
    have h := proposalRead_fg_eq_atCut r w k s
    rw [show slotStart r (s + 1) = evtTime r k from ht.symm] at h
    exact h
  have hΦ : Φ = eraseFrame (Reads.atCut r w k).node.fg.toFrame := by
    change eraseFrame ℓ.frame = _; rw [hfr]
    change eraseFrame (proposalRead ep r k w (evtTime r k)).node.fg.toFrame = _; rw [hfg]
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hwk : r.2.point.HonestAt w (r.2.cutTime k) := fun hf => hw (r.2.point.faultyAt_mono
    (hmono k (k + 1) (Nat.le_succ k) hk) hf)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w k)).1
  have hsub := store_subset_honestBlocks hv hk.le hwk
  have hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree := hΦ ▸ AC.erase_injOn hr
  have hcmp : Extends Φ ⟨P.root, .pending⟩ l₀.target ∨ Extends Φ l₀.target ⟨P.root, .pending⟩ := by
    have hPΦ' : ∃ B ∈ Φ.tree, B.root = (⟨P.root, .pending⟩ : Node).root := hPΦ
    have hl₀Φ : ∃ B ∈ Φ.tree, B.root = l₀.target.root := ⟨B₀, hB₀, hB₀r⟩
    rw [hΦ] at hPΦ' hl₀Φ ⊢
    rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hPa hla) with h | h
    · exact Or.inl (frame_extends_of_runExtends hinj hr hsub hPΦ' hl₀Φ h)
    · exact Or.inr (frame_extends_of_runExtends hinj hr hsub hl₀Φ hPΦ' h)
  exact comparable_of_extends hRoot hcmp hll₀

end Consensus.EpbsGoldilocks

end
