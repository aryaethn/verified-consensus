module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastLockOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Slow ballot carry reaches the honest proposal

The horizon-honest seats of the previous slot supply the proposer cover. Beacon carry suffices
for a PENDING source; FULL and EMPTY sources also use status carry. The shared proposer-seat
lemma transports the ballots into the proposal view.
-/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- An older slow lock in the cast input is below an indexed slow source before the cast slot
opens. The slot label survives lock movement, but the lock itself need not be unchanged. -/
theorem olderSlowCastLock_source (hv : (epbsSystem ep V).Valid r)
    {v : V} {j σ : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hy : r.2.point.HonestAt v (r.2.cutTime (j + 1))) {l : Lock}
    (hs : l.slot < a.slot) (hf : l.fast = false) (hσ : σ ≤ l.slot)
    (hOrigin :
      (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
        l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target) ∨
      ∃ p ∈ Reads.talliesAt r v j, p.slot = l.slot ∧
        ∃ x, Compat.Confirms (Family.params (Reads.atCut r v j)) p x) :
    ∃ k ≤ j, r.2.cutTime k < slotStart r a.slot ∧
      ∃ L, SourceLock r σ L k ∧ L.slot = l.slot ∧ L.fast = false ∧
        RunExtends r l.target L.target := by
  obtain ⟨e, he, -⟩ := cast_event r hv hq ha
  have hj := (List.getElem?_eq_some_iff.mp he).1
  have hj' := Nat.succ_le_of_lt hj
  obtain ⟨k, hk, hkt, L, hL, hLs, hLf, hPath, -⟩ :=
    older_cast_lock_at_early_cut hv hq ha hs hOrigin
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    k (j + 1) (hk.trans (Nat.le_succ j)) hj'
  have hyk : r.2.point.HonestAt v (r.2.cutTime k) :=
    fun h => hy (r.2.point.faultyAt_mono hmono h)
  have hSub := store_subset_honestBlocks hv hj' hy
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1).1
  refine ⟨k, hk, hkt, L, sourceLock_iff.mpr (Or.inr ⟨hk.trans hj.le, v, hyk, hL, ?_⟩),
    hLs, hLf.trans hf, runExtends_of_local hSub (hSub hF) hPath⟩
  exact hLs ▸ hσ

/-- A slow source carried by the honest previous-slot ballots is below the honest proposal,
once their refined paths are retained and the recent-lock and domain conditions hold. -/
theorem slowLock_runExtends_proposal_of_ballotCarry
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (hCH : C ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key C.proposer) i)
    {g aR z : Time} {u σ m : Nat} {l : Lock}
    (hd : DrainedAt ep r g aR u z) (hl : SourceLock r σ l m)
    (hm : r.2.cutTime m ≤ z) (hf : l.fast = false)
    (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ) (hgap : l.slot + 2 ≤ C.slot)
    (hSlowBallotCarry : DrainedAt ep r g aR u z → SourceLock r σ l m →
      r.2.cutTime m ≤ z → l.fast = false → (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ →
      ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → l.slot < b.slot →
        BallotAbove r l.target.root b)
    (hStatusCarry : l.target.status ≠ .pending → ∀ b j, EmittedAt r b j →
      r.2.cutTime (j + 1) ≤ z → l.slot < b.slot → BallotAbove r l.target.root b →
        RunExtends r l.target b.target)
    (hnet : NetService r g z) (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k →
      evtTime r k ≤ slotStart r (C.slot - 1))
    (hg : g ≤ slotStart r (C.slot - 1))
    (hFault : CommitteeHonestHalf r (C.slot - 1))
    (hCast : ∀ k ∈ r.2.sel (.c1 (C.slot - 1)), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ b j, EmittedAt r b j ∧ b.signer = k ∧ b.slot = C.slot - 1)
    (hFB : ∀ b j, EmittedAt r b j → b.slot = C.slot - 1 →
      r.2.point.HonestAt (r.2.key b.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = b.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B) :
    let t : Time := slotStart r C.slot
    let L := proposalRead ep r i (r.2.key C.proposer) t
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    (∃ B ∈ Φ.tree, B.root = l.target.root ∧ B.slot < C.slot ∧
      (l.target.status ≠ .pending → B.slot + 1 < C.slot)) →
    (∀ b j, EmittedAt r b j → b.slot = C.slot - 1 → RunExtends r l.target b.target →
      Extends Φ l.target b.target) →
    (∀ l' ∈ A.locks, C.slot - 1 ≤ l'.slot → C.slot ≤ l'.expiry →
      (∃ B ∈ Φ.tree, B.root = l'.target.root) →
      Extends Φ l.target l'.target ∨ Extends Φ l'.target l.target) →
    (∀ y, Extends Φ y l.target → AC.domain (Family.params L) A Φ Φ.tree y) →
    RunExtends r l.target ⟨C.root, .pending⟩ := by
  intro t L A Φ hTarget hFrame hLocks hDom
  have hPrev : C.slot = C.slot - 1 + 1 := by omega
  have hAboveFrame : ∀ b j, EmittedAt r b j → b.slot = C.slot - 1 →
      r.2.point.HonestAt (r.2.key b.signer) r.2.horizon → Extends Φ l.target b.target := by
    intro b j he hbslot _
    have hs : l.slot < b.slot := by omega
    have hbc := (emittedAt_time hv he).2
    have htime : evtTime r i = 4 * r.1.ΔAC * C.slot := by
      simp only [evtTime, Model.Run.cutTime, hC.1]
      rfl
    have hΔ := r.1.ΔAC_pos
    have hcs : C.slot = b.slot + 1 := by omega
    rw [htime, hcs] at hz
    push_cast at hz
    have hj : r.2.cutTime (j + 1) ≤ z := by linarith
    have hAbove := hSlowBallotCarry hd hl hm hf hσ b j he hj hs
    have hPath : RunExtends r l.target b.target := by
      by_cases hp : l.target.status = .pending
      · obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hAbove
        have hx : l.target = ⟨R.root, .pending⟩ := by rw [hRr, ← hp]
        have ht : b.target = ⟨T.root, b.target.status⟩ := by rw [hTr]
        rw [hx, ht]
        exact runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT b.target.status
      · exact hStatusCarry hp b j he hj hs hAbove
    exact hFrame b j he hbslot hPath
  have hSeat := proposerSeatSupport_of_casts hv hnc hnet hC hPrev hy hcall hz hrs hg hCast hFB
    (fun b j he _ _ => honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) b j he) hAboveFrame
  exact runExtends_of_proposerStatusCover hv hnc hC hpos hCH hcut
    (proposerStatusCover_of_seatSupport hv hC hpos hFault hTarget hLocks hDom hSeat)

end Consensus.EpbsGoldilocks

end
