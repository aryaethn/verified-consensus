module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # The honest early ballot behind an optimistic write

Part (a) of the write's viable line: before the slot's HEAD deadline, an optimistic selection `x`
by an honest node has, among the three quarters of the slot committee supporting it, a seat
honest through the horizon (fewer than half of the committee faulty by then). That seat's ballot
of the slot was emitted no later than the selection, so before the deadline: an early cast, whose
target is the PENDING node of a block `C` of the slot (`EarlyCastSlot`, `CurrentSlotPending`).
`C` is in the selection's frame, since the supporters counted by `actual` have their target block
there, so in the store before the call, and `x` is run-below `⟨C, PENDING⟩`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

private theorem extends_tip_mem' {n : Nat} {Φ : Frame n} {x y : Node} (h : Extends Φ x y)
    (hx : ∃ X ∈ Φ.tree, X.root = x.root) : ∃ Y ∈ Φ.tree, Y.root = y.root := by
  induction h with
  | refl => exact hx
  | tail _ e _ =>
    obtain ⟨B, hB, -, h | ⟨-, C, hC, hCr, -⟩⟩ := e
    · exact ⟨B, hB, h.2.1.symm⟩
    · exact ⟨C, hC, hCr⟩

open Classical in
/-- The honest supporter of `optimistic_supporter_emitted`, kept in the supporter set. -/
private theorem supporter_mem (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hj : j < r.2.events.length)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j) (hk : q.kind = .optimistic)
    {d : Time} (hjd : r.2.cutTime (j + 1) ≤ d)
    (hFd : 2 * ((r.2.sel (.c1 q.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) d)).card < min (Fintype.card V) ep.headSeats)
    {S : Finset (HeadVote (Fintype.card V))}
    (hS3 : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * (S.image Ballot.signer).card)
    (hSm : ∀ b ∈ S, b ∈ q.heads.support) :
    ∃ b ∈ S, ∃ j', j' ≤ j ∧ EmittedAt r b j' ∧ b.slot = q.slot ∧
      r.2.point.HonestAt (r.2.key b.signer) d := by
  classical
  obtain ⟨-, -, hpool⟩ := AC.optTally_iff.mp (Family.optimistic_event hv _ hq hk)
  have hseat : S.image Ballot.signer ⊆ r.2.sel (.c1 q.slot) := by
    intro k hk'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
    obtain ⟨u, hu, hbs⟩ := hpool b (hSm b hb)
    have := (Compat.seated_iff.mp (Compat.seated_atCut hv _ (j + 1))).2 _ hu
    rwa [hbs] at this
  have hF' : 2 * (r.2.sel (.c1 q.slot) ∩ (r.2.sel (.c1 q.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) d)).card <
      min (Fintype.card V) ep.headSeats := by
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    exact hFd
  obtain ⟨k, hk', hkF⟩ := Compat.half_quorum_honest hseat (by omega) hF'
  have hkd : r.2.point.HonestAt (r.2.key k) d := by
    by_contra h
    exact hkF (Finset.mem_filter.mpr ⟨hseat hk', h⟩)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
  obtain ⟨u, hu, hbs⟩ := hpool b (hSm b hb)
  obtain ⟨j', hj', hbe⟩ := pool_ballot_emitted hv (by omega) hu
    (fun hf => hkd (r.2.point.faultyAt_mono hjd hf))
  exact ⟨b, hb, j', by omega, hbe, hbs, hkd⟩

open Classical in
/-- **Part (a): the honest early ballot behind an optimistic write.** An optimistic selection of
`x` at `v`'s AC entry `p` of event `a`, by a node honest then, strictly before the slot's HEAD
deadline, with fewer than half of the slot committee faulty by the horizon
(`CommitteeHonestHalf` from a slot `σ` at most the event's), has a ballot `b` of the slot, emitted
by a seat honest through the horizon no later than the event, targeting `⟨C, PENDING⟩` for an
honest block `C` of the slot held in the store before the call, with `x` run-below it. -/
theorem write_early_ballot (hclean : CleanRun r) (hearly : EarlyCastSlot r)
    (hpend : CurrentSlotPending r) {σ : Nat} (hF : CommitteeHonestHalf r σ)
    {v : V} {a p : Nat} {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {x : Node}
    {U : State (Fintype.card V)} (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hon : r.2.point.HonestAt v (evtTime r a))
    (hU : OptimisticInput en ℓ (evtTime r a) U)
    (hsel : Confirmation.optimisticSelect (Family.params (Reads.atCut r v a))
      (eraseFrame ℓ.frame) (evtTime r a) (AC.joined (Family.params (Reads.atCut r v a)) U
        (evtTime r a)) (AC.veto (Family.params (Reads.atCut r v a)) U (eraseFrame ℓ.frame)
        (evtTime r a)) (U.headView (eraseFrame ℓ.frame)
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ⊤) = some x)
    (hσ : σ ≤ (Family.params (Reads.atCut r v a)).slot (evtTime r a))
    (hdl : evtTime r a < (Family.params (Reads.atCut r v a)).ts
      ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
      (Family.params (Reads.atCut r v a)).Δ) :
    ∃ (C : Beacon (Fintype.card V)) (b : HeadVote (Fintype.card V)) (jb : Nat),
      EmittedAt r b jb ∧ jb ≤ a ∧ b.slot = C.slot ∧
      r.2.point.HonestAt (r.2.key b.signer) r.2.horizon ∧
      b.target = ⟨C.root, .pending⟩ ∧ C ∈ HonestBlocks r ∧
      C.slot = (Family.params (Reads.atCut r v a)).slot (evtTime r a) ∧
      RunExtends r x ⟨C.root, .pending⟩ ∧ C ∈ (fgBeforeCall r v a p).tree := by
  classical
  have hv := hclean.1
  have hal : a < r.2.events.length := by
    by_contra h
    have hn : r.2.events[a]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    simp [eventLog, hn] at he
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨q, hq, -, hk, hqf, hqt, hqs, -, hcand, hquorum⟩ :=
    optimistic_quorum_at_call hv he hc hU hsel
  let S := q.heads.support.filter fun b => Extends q.frame x b.target ∧
    ∃ B ∈ q.frame.tree, B.root = b.target.root
  change 3 * min (Fintype.card V) ep.headSeats ≤ 4 * (S.image Ballot.signer).card at hquorum
  -- the committee bound at the horizon
  have h0 : 0 ≤ evtTime r a := hl.cutTime_zero ▸ hl.cutTime_mono 0 (a + 1) (Nat.zero_le _) hal
  have hts : (Family.params (Reads.atCut r v a)).ts
      ((Family.params (Reads.atCut r v a)).slot (evtTime r a) : Int) ≤ evtTime r a :=
    (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r v a)) h0 _).mpr le_rfl
  have hhor : evtTime r a ≤ r.2.horizon := hl.cutTime_le_horizon (a + 1) hal
  have htsE (m : Int) : (Family.params (Reads.atCut r v a)).ts m = 4 * r.1.ΔAC * m := rfl
  have hΔE : (Family.params (Reads.atCut r v a)).Δ = r.1.ΔAC := rfl
  have hFd := committeeHonestHalf_iff.mp hF _ hσ (by rw [htsE] at hts; linarith)
  rw [← hqs] at hFd
  obtain ⟨b, hbS, jb, hjb, hE, hbs, hbH⟩ := supporter_mem hv hal hq hk hhor hFd hquorum
    (fun b hb => (Finset.mem_filter.mp hb).1)
  obtain ⟨-, hxb, D, hD, hDr⟩ := Finset.mem_filter.mp hbS
  -- the ballot is an early cast of slot `s`
  obtain ⟨qb, hqb, hqba, hqbh⟩ := emittedAt_iff.mp hE
  obtain ⟨-, -, hbsl, -⟩ := walkInput_of_head_cast r hv hqb hqba
  obtain ⟨e0, he0, het⟩ := cast_event r hv hqb hqba
  have hjbl : jb < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  have hqbt : qb.time = r.2.cutTime (jb + 1) := by
    simp only [Model.Run.cutTime, he0]; exact het.symm
  have hbtime : r.2.cutTime (jb + 1) ≤ evtTime r a :=
    cutTime_le hv (by omega) (by omega)
  have hspb : (Family.params (Reads.atCut r (r.2.key b.signer) jb)).ts
      ((Family.params (Reads.atCut r (r.2.key b.signer) jb)).slot qb.time) +
      (Family.params (Reads.atCut r (r.2.key b.signer) jb)).Δ =
      4 * r.1.ΔAC * (b.slot : Int) + r.1.ΔAC := by
    rw [← hbsl]; rfl
  have hbsq : b.slot = (Family.params (Reads.atCut r v a)).slot (evtTime r a) := hbs.trans hqs
  have hlt : qb.time < (Family.params (Reads.atCut r (r.2.key b.signer) jb)).ts
      ((Family.params (Reads.atCut r (r.2.key b.signer) jb)).slot qb.time) +
      (Family.params (Reads.atCut r (r.2.key b.signer) jb)).Δ := by
    rw [hspb, hbsq, hqbt]
    rw [htsE, hΔE] at hdl
    exact lt_of_le_of_lt hbtime hdl
  obtain ⟨T, hT, hTr, hTs⟩ := earlyCastSlot_iff.mp hearly _ jb qb b hqb hqba hlt
  obtain ⟨T', hT', hT'T⟩ := (tally_frame_retained r.2 hv _ jb hjbl qb hqb).2 hT
  have hT'r : T'.root = b.target.root := by
    have h := congrArg (fun X : Beacon (Fintype.card V) => X.root) hT'T
    exact h.trans hTr
  have hT's : T'.slot = b.slot := by
    have h := congrArg (fun X : Beacon (Fintype.card V) => X.slot) hT'T
    exact h.trans hTs
  have hxcut : HonestCut r (r.2.key b.signer) (jb + 1) := ⟨hjbl, hqbt ▸ hqbh⟩
  have hT'H : T' ∈ HonestBlocks r := honestBlocks_of_cut hv hxcut hT'
  have hst := currentSlotPending_iff.mp hpend b jb hE T' hT' hT'r hT's
  have htgt : b.target = ⟨T'.root, .pending⟩ := by
    have ht : b.target = ⟨b.target.root, b.target.status⟩ := rfl
    rw [ht, hst, hT'r]
  -- the target block is in the selection's frame, so in the store before the call
  have hf : ℓ.frame = (fgBeforeCall r v a p).toFrame := acCall_frame_eq_replay he hc
  rw [hqf, hf] at hD
  obtain ⟨X, hX, rfl⟩ := hD
  have hXt : X ∈ (fgBeforeCall r v a p).tree := hX.1
  have hXH : X ∈ HonestBlocks r := fgBeforeCall_honestBlocks hv hal hon hXt
  have hXr : X.root = T'.root := by
    have h : (eraseBlock X).root = X.root := rfl
    rw [← h, hDr, htgt]
  obtain rfl : X = T' := honestBlocks_root_inj hclean hXH hT'H hXr
  have hRun : RunExtends r x b.target := runExtends_of_tally hv hal hon hq hxb
  rw [htgt] at hRun
  exact ⟨X, b, jb, hE, hjb, hT's.symm, hbH, htgt, hXH, hT's.trans hbsq, hRun, hXt⟩

end Consensus.EpbsGoldilocks

end
