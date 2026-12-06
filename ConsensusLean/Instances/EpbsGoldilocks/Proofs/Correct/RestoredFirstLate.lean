module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun

/-! # Pieces of the first-late-event induction

* `declaration_no_majority`: a declaration whose participants split into `H` (each with one held
  ballot, none positive) and fewer others gives no strict majority to the positive side, even
  with wildcard credit.
-/

public section

namespace Consensus.EpbsGoldilocks

open Classical in
/-- **No strict majority without the holders.** If every participant is in `H` or `O`, every
member of `H` participates with exactly one held ballot that is not positive, and `|O| < |H|`, the
positive score (with wildcard credit for equivocators) is not a strict majority of the
participants. -/
theorem declaration_no_majority {n : Nat} {α : Type} {d : Declaration n α} {pos : α → Prop}
    {H O : Finset (Fin n)} (hc : O.card < H.card) (hH : H ⊆ d.participants)
    (hPO : d.participants ⊆ H ∪ O)
    (hone : ∀ i ∈ H, ∀ u ∈ d.held, ∀ u' ∈ d.held, u.signer = i → u'.signer = i → u = u')
    (hneg : ∀ u ∈ d.held, u.signer ∈ H → ¬ pos u.target) :
    ¬ d.participants.card < 2 * d.score pos true := by
  have hsub : (d.participants.filter fun i =>
      let own := d.held.filter fun v => v.signer = i
      if 1 < own.card then true = true
      else ∃ v ∈ own, v ∈ d.support ∧ pos v.target) ⊆ d.participants \ H := by
    intro i hi
    obtain ⟨hip, hown⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_sdiff.mpr ⟨hip, fun hiH => ?_⟩
    have hle : (d.held.filter fun v => v.signer = i).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu u' hu' => ?_
      obtain ⟨hu, hus⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu', hus'⟩ := Finset.mem_filter.mp hu'
      exact hone i hiH u hu u' hu' hus hus'
    simp only [show ¬ 1 < (d.held.filter fun v => v.signer = i).card by omega,
      ↓reduceIte] at hown
    obtain ⟨v, hv, -, hpos⟩ := hown
    obtain ⟨hvh, hvs⟩ := Finset.mem_filter.mp hv
    exact hneg v hvh (hvs ▸ hiH) hpos
  have hs : d.score pos true ≤ (d.participants \ H).card := Finset.card_le_card hsub
  have hO : (d.participants \ H).card ≤ O.card := Finset.card_le_card fun i hi => by
    obtain ⟨hip, hiH⟩ := Finset.mem_sdiff.mp hi
    rcases Finset.mem_union.mp (hPO hip) with h | h
    · exact (hiH h).elim
    · exact h
  have hsplit := Finset.card_sdiff_add_card_inter d.participants H
  have hinter : (d.participants ∩ H).card = H.card := by
    rw [Finset.inter_eq_right.mpr hH]
  omega

section Walk

variable {n : Nat} {Φ : Frame n}

/-- The only edge into a split node leaves its PENDING node. -/
theorem extends_into_split {y x : Node} (h : Extends Φ y x) (hx : x.status ≠ .pending)
    (hne : y ≠ x) : Extends Φ y ⟨x.root, .pending⟩ := by
  rcases h.cases_tail with h | ⟨c, hyc, hcx⟩
  · exact (hne h.symm).elim
  · obtain ⟨B, -, hBr, hc⟩ := hcx
    rcases hc with ⟨hcp, hxr, -⟩ | ⟨hxp, -⟩
    · have hc : c = ⟨x.root, .pending⟩ := by
        cases c; cases x
        simp only [Node.mk.injEq] at hBr hxr hcp ⊢
        exact ⟨hBr.symm.trans hxr.symm, hcp⟩
      exact hc ▸ hyc
    · exact (hx hxp).elim

/-- The only edges into a beacon's PENDING node leave a split of its parent. -/
theorem extends_into_child (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {y : Node}
    {C : Beacon n} (hC : C ∈ Φ.tree) (h : Extends Φ y ⟨C.root, .pending⟩)
    (hne : y ≠ ⟨C.root, .pending⟩) :
    ∃ B ∈ Φ.tree, ∃ st, ChildBinds B C st ∧ Extends Φ y ⟨B.root, st⟩ := by
  rcases h.cases_tail with h | ⟨c, hyc, hcx⟩
  · exact (hne h.symm).elim
  · obtain ⟨B, hB, hBr, hc⟩ := hcx
    rcases hc with ⟨-, -, hne'⟩ | ⟨-, C', hC', hC'r, hbind⟩
    · exact (hne' rfl).elim
    · have hCC : C' = C := hRoot hC' hC hC'r
      subst hCC
      have hc : c = ⟨B.root, c.status⟩ := by
        cases c; simp only [Node.mk.injEq, and_true] at hBr ⊢; exact hBr.symm
      exact ⟨B, hB, c.status, hbind, hc ▸ hyc⟩

/-- A PENDING node below one node of a beacon is below every node of it. -/
theorem pending_below_root {B C : Beacon n} (hB : B ∈ Φ.tree) {x : Status} (i : Status)
    (h : Extends Φ ⟨C.root, .pending⟩ ⟨B.root, x⟩) :
    Extends Φ ⟨C.root, .pending⟩ ⟨B.root, i⟩ := by
  have hp : Extends Φ ⟨C.root, .pending⟩ ⟨B.root, .pending⟩ := by
    by_cases hx : x = .pending
    · subst hx; exact h
    · by_cases heq : (⟨C.root, .pending⟩ : Node) = ⟨B.root, x⟩
      · simp only [Node.mk.injEq] at heq; exact (hx heq.2.symm).elim
      · exact extends_into_split h hx heq
  exact hp.trans (split_extends hB .pending i (fun h => (h rfl).elim))

open Classical in
/-- **A walk ending above a beacon it did not start above crossed into it eligibly.** The walk
descends only to eligible children, so it stepped into `C` from a parent split `B` with `B` not a
viable head, `C` of the walk's slot, or a strict majority for `C`. -/
theorem headWalk_crosses (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a : Node}
    {s : Nat} {H V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {C : Beacon n} (hC : C ∈ Φ.tree) (fuel : Nat) (B : Beacon n)
    (i : Status) (hB : B ∈ Φ.tree)
    (hCw : Extends Φ ⟨C.root, .pending⟩ (headWalk Φ a s H P V dom held id fuel B i))
    (hCB : ¬ Extends Φ ⟨C.root, .pending⟩ ⟨B.root, i⟩) :
    ∃ B' ∈ Φ.tree, ∃ st, ChildBinds B' C st ∧ (B' ∉ Φ.viableHeads ∨ C.slot = s ∨
      V.participants.card < 2 * V.score (Extends Φ ⟨C.root, .pending⟩) true) := by
  induction fuel generalizing B i with
  | zero =>
    unfold headWalk at hCw
    exact (hCB (pending_below_root hB i hCw)).elim
  | succ k ih =>
    unfold headWalk at hCw
    dsimp only at hCw
    split at hCw <;> split at hCw
    all_goals first
      | exact (hCB (pending_below_root hB i hCw)).elim
      | rename_i hex
        obtain ⟨⟨hC', -, hbind, hgate⟩, -⟩ := hex.choose_spec
        by_cases hin : Extends Φ ⟨C.root, .pending⟩ ⟨hex.choose.root, .pending⟩
        · by_cases heq : (⟨C.root, .pending⟩ : Node) = ⟨hex.choose.root, .pending⟩
          · have hCe : hex.choose = C := by
              simp only [Node.mk.injEq] at heq
              exact hRoot hC' hC heq.1.symm
            rw [hCe] at hbind hgate
            exact ⟨B, hB, _, hbind, hgate⟩
          · obtain ⟨B'', hB'', st', hb'', hy⟩ := extends_into_child hRoot hC' hin heq
            have hBB : B'' = B := hRoot hB'' hB (Option.some.inj (hb''.1.symm.trans hbind.1))
            subst hBB
            exact (hCB (pending_below_root hB'' i hy)).elim
        · exact ih _ _ hC' hCw hin

end Walk

section TryHead

open AC

variable {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- A PENDING beacon node below a presented node is below the node itself. -/
theorem pending_below_present {C : Beacon sp.n} (hC : C ∈ Φ.tree) {x : Node} {keep : Bool}
    (h : Extends Φ ⟨C.root, .pending⟩ (present x keep)) : Extends Φ ⟨C.root, .pending⟩ x := by
  obtain ⟨Bt, hBt, hBtr⟩ := root_of_extends ⟨C, hC, rfl⟩ h
  unfold present at h hBtr
  dsimp only at hBtr
  rw [← hBtr] at h
  have h1 := pending_below_root hBt x.status h
  rw [hBtr] at h1
  exact h1

open Classical in
/-- **An emitted HEAD above a beacon its walk's anchor is not above crossed into it eligibly**
(state level). The emitted target is the presented walk head, a ready node below it, or the
finalized root's PENDING node, which is below the anchor. -/
theorem tryHead_crosses (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree)
    (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y)
    {C : Beacon sp.n} (hC : C ∈ Φ.tree)
    (hCa : ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      ¬ Extends Φ ⟨C.root, .pending⟩ a)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A Φ t self).2, ∀ w, e.msg = .head w →
      Extends Φ ⟨C.root, .pending⟩ w.target →
      ∃ B ∈ Φ.tree, ∃ st, ChildBinds B C st ∧ (B ∉ Φ.viableHeads ∨ C.slot = sp.slot t ∨
        (views sp A Φ t false).participants.card <
          2 * (views sp A Φ t false).score (Extends Φ ⟨C.root, .pending⟩) true) := by
  have hwalk : ¬ Extends Φ ⟨C.root, .pending⟩ ⟨Φ.F.root, .pending⟩ ∧
      (Extends Φ ⟨C.root, .pending⟩ (walk sp A Φ t false).2.1 →
      ∃ B ∈ Φ.tree, ∃ st, ChildBinds B C st ∧ (B ∉ Φ.viableHeads ∨ C.slot = sp.slot t ∨
        (views sp A Φ t false).participants.card <
          2 * (views sp A Φ t false).score (Extends Φ ⟨C.root, .pending⟩) true)) := by
    unfold walk at hCa ⊢
    dsimp only at hCa ⊢
    have hna := hCa _ _ rfl
    generalize unlock sp A Φ t _ _ = U at hna ⊢
    have hroot := anchor_root (sp := sp) (A := U) (t := t) hF
    refine ⟨fun h => hna (h.trans (hAnch _ hroot)), fun h => ?_⟩
    have hbr : (beacon sp Φ (anchor sp U Φ t)).root = (anchor sp U Φ t).root := by
      unfold beacon
      split
      · rename_i h; exact h.choose_spec.2
      · rename_i h; exact (h hroot).elim
    refine headWalk_crosses hRoot hC _ _ _ (beacon_mem_of_F hF _) h ?_
    rw [hbr]
    exact hna
  obtain ⟨hnF, hwalk⟩ := hwalk
  unfold tryHead
  dsimp only
  split
  · intro e he; exact (List.not_mem_nil he).elim
  generalize walk sp A Φ t false = w at hwalk ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hwalk ⊢
  split
  · intro e he; exact (List.not_mem_nil he).elim
  split
  · intro e he; exact (List.not_mem_nil he).elim
  intro e he a ha hT
  obtain rfl := List.mem_singleton.mp he
  cases ha
  dsimp only at hT
  have hT' := pending_below_present hC hT
  split at hT'
  · exact hwalk hT'
  · cases hd : Confirmation.deepest Φ _ with
    | none =>
      rw [hd] at hT'
      exact (hnF hT').elim
    | some m =>
      rw [hd] at hT'
      exact hwalk (hT'.trans (Confirmation.deepest_spec hd).1.2.1)

end TryHead

open Classical in
/-- **A cast above a block its anchor is not above crossed into it eligibly.** The head walk
descends from the anchor to eligible children only, and the cast's target is the presented head,
a ready node below it, or the finalized root; so the walk stepped into `C` from a parent `B`
with `B` not a viable head, `C` of the cast's slot, or a strict majority for `C` in the recorded
views. -/
theorem cast_crosses_into {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {w : HeadVote (Fintype.card V)} {v : V} {k : Nat} {qw : Tally (Fintype.card V)}
    (hq : qw ∈ Reads.talliesAt r v k) (hqw : qw.emittedHead = some w)
    {a : Node} {d : Node → Prop} (hwd : qw.walkDomain = some (a, d))
    {C : Beacon (Fintype.card V)} (hC : C ∈ qw.frame.tree)
    (hCa : ¬ Extends qw.frame ⟨C.root, .pending⟩ a)
    (hCw : Extends qw.frame ⟨C.root, .pending⟩ w.target) :
    ∃ B ∈ qw.frame.tree, ∃ st, ChildBinds B C st ∧ (B ∉ qw.frame.viableHeads ∨ C.slot = w.slot ∨
      qw.heads.participants.card <
        2 * qw.heads.score (Extends qw.frame ⟨C.root, .pending⟩) true) := by
  obtain ⟨st, hr, hbt, hf, -⟩ := Family.castStore_in_cut hq hqw
  obtain ⟨A, -, -, hslot, -, -, -, hWI, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq hqw
  have hV : AC.views (Family.params (Reads.atCut r v k)) A qw.frame qw.time false = qw.heads := by
    have := congrArg (fun l : List (Tally _) => l.head?.map Tally.heads) hWI
    simpa [AC.walk] using this
  have hwd' : (AC.walk (Family.params (Reads.atCut r v k)) A qw.frame qw.time
      false).1.tallies.head?.bind Tally.walkDomain = qw.walkDomain := by rw [hWI]; rfl
  have hR : Set.InjOn (fun B : Beacon _ => B.root) qw.frame.tree := by
    rw [hf]; exact AC.erase_injOn hr
  have hF : qw.frame.F ∈ qw.frame.tree := by rw [hf]; exact AC.erase_F_mem hr
  have hAnch : ∀ y : Node, (∃ B ∈ qw.frame.tree, B.root = y.root) →
      Extends qw.frame ⟨qw.frame.F.root, .pending⟩ y := by
    rw [hf]; exact AC.erase_anchored hbt
  have hCa' : ∀ a' d', (AC.walk (Family.params (Reads.atCut r v k)) A qw.frame qw.time
      false).1.tallies.head?.bind Tally.walkDomain = some (a', d') →
      ¬ Extends qw.frame ⟨C.root, .pending⟩ a' := by
    intro a' d' h
    rw [hwd', hwd] at h
    cases h
    exact hCa
  have := tryHead_crosses hR hF hAnch hC hCa' self e he w hem hCw
  rw [hV, ← hslot] at this
  exact this

end Consensus.EpbsGoldilocks

end
