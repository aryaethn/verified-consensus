module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined

/-! # A cast walk passes a node above which a strict majority of single ballots lies

The edge inputs of `walk_through` for the tested-regular-lock origin of the proposer's anchor:
a signer set `H`, each with exactly one held ballot, supported and at or above `x`, and more than
half of a seat set `K` holding all participants. Each child on the way to `x` then passes the gate
and strictly leads its siblings (`skipped_child_best_of_majority`), and each split on the way,
being older (`B.slot + 2 ≤ slot`), elects the status toward `x` (`chooseStatus_of_carried_cover`).
The remaining inputs are the walk domain on the way, which needs FULL envelopes and samples. -/

public section

namespace Consensus.EpbsGoldilocks

variable {sp : Goldilocks.AC.ACParams}

/-- **The majority-supported node is below the raw cast walk head.** In the recorded cast walk
(`hA`, `hq`), let `x` (of beacon `b`) be above `aq`, and let every signer of `H ⊆ K` hold exactly
one ballot in `q.heads`, supported and at or above `x`, with the participants inside `K` and
`|K| < 2|H|`. If every edge `B → C` between `aq` and `x` has `C`'s PENDING node and `B`'s chosen
status in the walk domain `dq` and an older split (`B.slot + 2 ≤ slot`), and a refined `x` is in
`dq` with `b.slot + 2 ≤ slot`, then `x` is below the raw walk head. -/
theorem walk_through_of_majority {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hq : q.walkDomain = some (aq, dq)) (hTree : q.frame.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree)
    {x : Node} {b : Beacon sp.n} (hb : b ∈ q.frame.tree) (hxb : x.root = b.root)
    (hax : Extends q.frame aq x) (H K : Finset (Fin sp.n)) (hHK : H ⊆ K)
    (hPK : q.heads.participants ⊆ K) (hMaj : K.card < 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
      Extends q.frame x a.target ∧ ∀ a' ∈ q.heads.held, a'.signer = k → a' = a)
    (hDom : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ x →
      dq ⟨C.root, .pending⟩ ∧ dq ⟨B.root, st⟩ ∧ B.slot + 2 ≤ sp.slot q.time)
    (hHere : x.status ≠ .pending → dq x ∧ b.slot + 2 ≤ sp.slot q.time) :
    Extends q.frame x (AC.walk sp A q.frame q.time false).2.1 := by
  classical
  have hHP : H ⊆ q.heads.participants := by
    intro k hk
    obtain ⟨a, ha, rfl, -⟩ := hVotes k hk
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hPH : q.heads.participants.card < 2 * H.card :=
    lt_of_le_of_lt (Finset.card_le_card hPK) hMaj
  -- No signer of `H` equivocates.
  have hNoEq : (H.filter fun i =>
      1 < (q.heads.held.filter fun v => v.signer = i).card).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk hlt
    obtain ⟨a, -, -, -, -, hu⟩ := hVotes k hk
    exact (not_lt_of_ge (Finset.card_le_one.mpr fun c hc d hd =>
      (hu c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).trans
        (hu d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2).symm)) hlt
  -- The status toward a covered refined node of `B` is elected at an older split.
  have status : ∀ B : Beacon sp.n, B ∈ q.frame.tree → ∀ st : Status, st ≠ .pending →
      Extends q.frame ⟨B.root, st⟩ x → dq ⟨B.root, st⟩ → B.slot + 2 ≤ sp.slot q.time →
      chooseStatus q.frame aq (sp.slot q.time) B q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = st := by
    intro B hB st hst hBx hd hs
    have hst' : st = if decide (st = .full) then .full else .empty := by
      cases st <;> simp_all
    rw [hst'] at hBx hd ⊢
    refine chooseStatus_of_carried_cover hs (decide (st = .full)) H K hHK hPK
      (fun i hi => ?_) (fun y hF hE => ?_) hd (by rw [hNoEq]; omega)
    · obtain ⟨a, ha, hai, hs, hxa, -⟩ := hVotes i hi
      first
        | exact ⟨a, ha, hai, hs, hBx.trans hxa⟩
        | exact Or.inr ⟨a, ha, hai, hs, hBx.trans hxa⟩
    · exact absurd (split_exclusive hRoot hB (by simp) hF hE (by simp)) (by simp)
  refine walk_through hA hq hTree hRoot hb hxb hax ?_ ?_ ?_
  · intro B C st hB hC hBind haB hCx
    obtain ⟨-, hdB, hs⟩ := hDom B C st hB hC hBind haB hCx
    have hst : st ≠ .pending := fun h => by rw [h] at hBind; exact hBind.2.2
    have hBC : Extends q.frame ⟨B.root, st⟩ ⟨C.root, .pending⟩ :=
      .single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hBind⟩⟩
    exact status B hB st hst (hBC.trans hCx) hdB hs
  · intro B C st hB hC hBind haB hCx
    obtain ⟨hdC, -, -⟩ := hDom B C st hB hC hBind haB hCx
    obtain ⟨hgate, hlead⟩ := skipped_child_best_of_majority hRoot hB hC hBind H hHP hPH
      (fun k hk => by
        obtain ⟨a, ha, hak, hs, hxa, hu⟩ := hVotes k hk
        exact ⟨a, ha, hak, hs, hCx.trans hxa, hu⟩)
    exact ⟨⟨hdC, Or.inr (Or.inr hgate)⟩, hlead⟩
  · intro hx
    obtain ⟨hd, hs⟩ := hHere hx
    have hxe : (⟨b.root, x.status⟩ : Node) = x := by
      obtain ⟨xr, xs⟩ := x
      change xr = b.root at hxb
      rw [hxb]
    refine status b hb x.status hx (by rw [hxe]) (by rw [hxe]; exact hd) hs

end Consensus.EpbsGoldilocks

end
