module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposerWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastLockOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRun
import ConsensusLean.Lemmas.Model.Laws

/-! # Slow ballot carry reaches the honest proposal

The previous-slot quorum at the proposal supplies the proposer cover. Beacon carry suffices
for a PENDING source; a resolved source also uses status carry. The proposal read must hold
and support the non-equivocating quorum ballots and retain their refined paths.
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

open Classical in
/-- A slow source with a previous-slot quorum cover is below the honest proposal. The cover's
count uses the full previous-slot committee; only the non-equivocating quorum seats require
an emitted, supported ballot in the actual proposal view. -/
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
        RunExtends r l.target b.target) :
    let t : Time := 4 * r.1.ΔAC * C.slot
    let L := proposalRead ep r i (r.2.key C.proposer) t
    let sp := Family.params L
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    let D := AC.views sp A Φ t true
    let seats := r.2.sel (.c1 (C.slot - 1))
    ∀ (S F : Finset (Fin (Fintype.card V))),
      Φ.tree.Finite → Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree → Φ.F ∈ Φ.tree →
      (∃ B ∈ Φ.tree, B.root = l.target.root ∧ B.slot < sp.slot t ∧
        (l.target.status ≠ .pending → B.slot + 1 < sp.slot t)) →
      D.participants ⊆ seats → S ⊆ seats → 3 * seats.card ≤ 4 * S.card →
      2 * F.card < seats.card →
      (∀ k ∈ S, 1 < (D.held.filter fun b => b.signer = k).card → k ∈ F) →
      (∀ k ∈ S, k ∈ D.participants ∧
        (1 < (D.held.filter fun b => b.signer = k).card ∨
          ∃ b ∈ D.held, b.signer = k ∧ b ∈ D.support ∧ b.slot + 1 = C.slot ∧
            ∃ j, EmittedAt r b j ∧ r.2.cutTime (j + 1) ≤ z)) →
      (∀ b ∈ D.support, RunExtends r l.target b.target → Extends Φ l.target b.target) →
      Extends Φ ⟨Φ.F.root, .pending⟩ l.target →
      (∀ l' ∈ A.locks, sp.slot t - 1 ≤ l'.slot → sp.slot t ≤ l'.expiry →
        (∃ B ∈ Φ.tree, B.root = l'.target.root) →
        Extends Φ l.target l'.target ∨ Extends Φ l'.target l.target) →
      (∀ y, Extends Φ y l.target → AC.domain sp A Φ Φ.tree y) →
      RunExtends r l.target ⟨C.root, .pending⟩ := by
  intro t L sp A Φ D seats S F hTree hRoot hF hTarget hPart hS hCount hFault hEq hSeats
    hFrame hFinal hLocks hDom
  have hCoverSeats : ∀ k ∈ S, k ∈ D.participants ∧
      (1 < (D.held.filter fun b => b.signer = k).card ∨
        ∃ b ∈ D.held, b.signer = k ∧ b ∈ D.support ∧ Extends Φ l.target b.target) := by
    intro k hk
    obtain ⟨hk, hEq | ⟨b, hb, hbk, hbs, hbslot, j, he, hj⟩⟩ := hSeats k hk
    · exact ⟨hk, Or.inl hEq⟩
    have hs : l.slot < b.slot := by omega
    have hAbove := hSlowBallotCarry hd hl hm hf hσ b j he hj hs
    have hPath : RunExtends r l.target b.target := by
      by_cases hp : l.target.status = .pending
      · obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hAbove
        have hx : l.target = ⟨R.root, .pending⟩ := by rw [hRr, ← hp]
        have ht : b.target = ⟨T.root, b.target.status⟩ := by rw [hTr]
        rw [hx, ht]
        exact runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT b.target.status
      · exact hStatusCarry hp b j he hj hs hAbove
    exact ⟨hk, Or.inr ⟨b, hb, hbk, hbs, hFrame b hbs hPath⟩⟩
  obtain ⟨B, hB, hBr, hBs, hOld⟩ := hTarget
  refine proposed_runExtends_of_walk hv hnc hC hpos hCH hcut (x := l.target) ⟨B, hB, hBr⟩ ?_
  change Extends Φ l.target (AC.walk sp A Φ t true).2.1
  have hSize : seats.card = sp.committeeSize := sel_c1_card hv (C.slot - 1) L
  have hHalf : sp.committeeSize ≤ 2 * S.card := by omega
  have hAnchor := AC.unlock_anchor_comparable (sp := sp) (A := A) (t := t) (V := D)
    hRoot hFinal S hHalf (fun k hk => by
      obtain ⟨hp, he | ⟨b, -, hb, hs, hPath⟩⟩ := hCoverSeats k hk
      · exact ⟨hp, Or.inl he⟩
      · exact ⟨hp, Or.inr ⟨b, hs, hb, hPath⟩⟩) hLocks
  have hx : l.target = ⟨B.root, l.target.status⟩ := by rw [hBr]
  rw [hx] at hCoverSeats hAnchor hDom ⊢
  have hCoverCount := AC.cover_count (sp := sp) (V := D) seats S F hPart hS hCount hFault hEq
  exact AC.walk_proposer_cover (sp := sp) (A := A) (t := t) hTree hRoot hF hB hBs hOld S
    hCoverSeats hCoverCount hAnchor hDom

end Consensus.EpbsGoldilocks

end
