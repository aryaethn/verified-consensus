module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchorRoute
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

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

namespace Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- `D` is held by an honest node at a cut by `ts s + 2Δ`. -/
def EarlyHeld (r : (epbsSystem ep V).Run) (s : Nat) (D : Beacon (Fintype.card V)) : Prop :=
  ∃ x k, k ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime k) ∧
    D ∈ (Reads.atCut r x k).node.fg.tree ∧ r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC

theorem earlyHeld_iff {r : (epbsSystem ep V).Run} {s : Nat} {D : Beacon (Fintype.card V)} :
    EarlyHeld r s D ↔ ∃ x k, k ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime k) ∧
      D ∈ (Reads.atCut r x k).node.fg.tree ∧
      r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := Iff.rfl

/-- A **late** block: an honest block strictly above `Bx`, of slot at most `s`, not held early. -/
def LateBlock (r : (epbsSystem ep V).Run) (s : Nat) (Bx L : Beacon (Fintype.card V)) : Prop :=
  Goldilocks.Anc (HonestBlocks r) Bx L ∧ L ≠ Bx ∧ L.slot ≤ s ∧ ¬ EarlyHeld r s L

theorem lateBlock_iff {r : (epbsSystem ep V).Run} {s : Nat} {Bx L : Beacon (Fintype.card V)} :
    LateBlock r s Bx L ↔
      Goldilocks.Anc (HonestBlocks r) Bx L ∧ L ≠ Bx ∧ L.slot ≤ s ∧ ¬ EarlyHeld r s L := Iff.rfl

/-- A **late cast** at event `m`: an honest slot-`(s + 1)` HEAD emitted at `m` whose target is at
or above a late block. -/
def LateCast (r : (epbsSystem ep V).Run) (s : Nat) (Bx : Beacon (Fintype.card V)) (m : Nat) :
    Prop :=
  ∃ w : HeadVote (Fintype.card V), EmittedAt r w m ∧ w.slot = s + 1 ∧
    ∃ L, LateBlock r s Bx L ∧ RunExtends r ⟨L.root, .pending⟩ w.target

theorem lateCast_iff {r : (epbsSystem ep V).Run} {s : Nat} {Bx : Beacon (Fintype.card V)}
    {m : Nat} : LateCast r s Bx m ↔ ∃ w : HeadVote (Fintype.card V), EmittedAt r w m ∧
      w.slot = s + 1 ∧ ∃ L, LateBlock r s Bx L ∧ RunExtends r ⟨L.root, .pending⟩ w.target :=
  Iff.rfl

open Classical in
/-- **Step 1: a late named entry seeds a late cast before `y`'s.** The honest row naming `E`
(old-slot, not held early, strictly above `Bx`) was released before `i`; its supporter is an
honest HEAD above `E` emitted no later. An older-slot supporter would hold `E` by `ts s + Δ`, and
a later-slot one cannot be emitted before `i`, so it is a slot-`(s + 1)` cast at an event `< i`. -/
theorem late_cast_seed
    {r : (epbsSystem ep V).Run} (clean : CleanRun r) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (early : evtTime r i < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC)
    {Bx : Beacon (Fintype.card V)}
    (hBxv : ¬ (fgBeforeCall r (r.2.key v.signer) i p).IsViable Bx)
    {E : Beacon (Fintype.card V)} (hE : E ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    (hBxE : (fgBeforeCall r (r.2.key v.signer) i p).Anc Bx E)
    (hEv : (fgBeforeCall r (r.2.key v.signer) i p).IsViable E)
    {Y : Beacon (Fintype.card V)} (hY : Y ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    {row : Goldilocks.FG.Att (Fintype.card V)} (hrow : row ∈ Y.fgPayload)
    (hon : r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1))) (hrT : row.T = E.root)
    (hEold : E.slot ≠ (Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time)
    (hElate : ¬ EarlyHeld r s E) :
    ∃ m < i, LateCast r s Bx m := by
  have hv := clean.1
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hΔ := r.1.ΔAC_pos
  obtain ⟨len, hy, -⟩ := honestHeadAt_iff.mp cast
  have hHon := fgBeforeCall_honestBlocks hv len hy (p := p)
  have hinj := honestBlocks_root_inj clean
  have hcoh := heldBlocks_coherent hv clean.2
  obtain ⟨-, -, -, hslot, -⟩ := walkInput_of_head_cast_lower r hv hq hqv
  rw [← hslot, slot] at hEold
  -- the row naming `E` was released before `i`; its supporter
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨r.2.key v.signer⟩
  obtain ⟨j, hj, t, o, hs, ho, hm⟩ := held_att_released_before_of_cut hv hn
    (Nat.succ_le_of_lt len) ((fgBeforeCall_tree_bounds _ i p).2 hY) hrow hon
  have hjh : r.2.point.HonestAt (r.2.key row.val) (evtTime r j) := fun hf =>
    hon (r.2.faultyAt_mono (hl.cutTime_mono (j + 1) (i + 1) (Nat.succ_le_succ hj.le)
      (Nat.succ_le_of_lt len)) hf)
  obtain ⟨b, k, hb, hkj, hext⟩ := released_row_supporter clean hout hs ho hm hjh
  rw [hrT] at hext
  -- the supporter's target block holds `E`
  obtain ⟨T, hT, hTr, hTs⟩ := emitted_target_slot_le hv hb
  obtain ⟨qb, hqb, hqbe, hqbh⟩ := emittedAt_iff.mp hb
  have hbt := head_cast_sends hv hqb hqbe
  have hbc : HonestCut r (r.2.key b.signer) (k + 1) := by
    refine ⟨emittedAt_lt_length hv hb, ?_⟩
    change r.2.point.HonestAt _ (evtTime r k)
    rw [hbt.2.1]
    exact hqbh
  have hTH := honestBlocks_of_cut hv hbc hT
  obtain ⟨B1, hB1, hext'⟩ := hext
  obtain ⟨C, hC, hCr, hEC⟩ :=
    anc_of_extends (Φ := ⟨HonestBlocks r, B1, ∅⟩) hinj (hHon hE) hext'
  have hCT : C = T := hinj hC hTH (hCr.trans hTr.symm)
  subst hCT
  have hEst := store_anc_of_held_anc hcoh (Goldilocks.Anc.mono honestBlocks_subset_held hEC) hT
  have hEk : E ∈ (Reads.atCut r (r.2.key b.signer) (k + 1)).node.fg.tree := by
    by_cases h : E = C
    · exact h ▸ hT
    · exact (hEst.mem h).1
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key b.signer) (k + 1))).1
  have hET := ProtocolBlocks.slot_le_of_anc hreach hEst
  have hki : k < i := lt_of_le_of_lt hkj hj
  have hkt : evtTime r k ≤ evtTime r i :=
    hl.cutTime_mono (k + 1) (i + 1) (Nat.succ_le_succ hki.le) (Nat.succ_le_of_lt len)
  have hlo := hbt.2.2.1
  have hhi := hbt.2.2.2
  rcases Nat.lt_or_ge b.slot (s + 1) with hbs | hbs
  · -- an older-slot supporter holds `E` by `ts s + Δ`
    exfalso
    refine hElate (earlyHeld_iff.mpr ⟨_, k + 1, hbc.1, hbc.2, hEk, ?_⟩)
    have h1 : (b.slot : Int) ≤ s := by exact_mod_cast Nat.lt_succ_iff.mp hbs
    have h2 : 4 * r.1.ΔAC * (b.slot : Int) ≤ 4 * r.1.ΔAC * s :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    change evtTime r k ≤ _
    linarith
  rcases Nat.lt_or_ge (s + 1) b.slot with hbs' | hbs'
  · -- a later-slot supporter is emitted after `y`'s cast
    exfalso
    have h1 : ((s + 2 : Nat) : Int) ≤ b.slot := by exact_mod_cast hbs'
    have h2 : 4 * r.1.ΔAC * ((s + 2 : Nat) : Int) ≤ 4 * r.1.ΔAC * b.slot :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    push_cast at h2 early
    linarith
  have hbs1 : b.slot = s + 1 := le_antisymm hbs' hbs
  refine ⟨k, hki, lateCast_iff.mpr ⟨b, hb, hbs1, E, lateBlock_iff.mpr
    ⟨Goldilocks.Anc.mono hHon hBxE, fun h => hBxv (h ▸ hEv), by omega, hElate⟩,
    ⟨B1, hB1, hext'⟩⟩⟩

open Classical in
/-- **Step 2: the first late cast's anchor is not above a late block.** The recorded walk anchor
is the finalized root's PENDING node or a live lock target after unlocking, each at or below an
honest HEAD emitted at an earlier event (`restored_lock_provenance`; the finalized root through
its honest naming row and `released_row_supporter`). An older-slot HEAD's target is held by
`ts s + Δ`, and an earlier slot-`(s + 1)` HEAD is above no late block by minimality. -/
theorem late_cast_anchor
    {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Admissible ep r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    {s : Nat} (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) {Bx : Beacon (Fintype.card V)}
    {w : HeadVote (Fintype.card V)} {m : Nat} {qw : Tally (Fintype.card V)}
    (hqw : qw ∈ Reads.talliesAt r (r.2.key w.signer) m) (hqww : qw.emittedHead = some w)
    (hwh : r.2.point.HonestAt (r.2.key w.signer) qw.time) (hws : w.slot = s + 1)
    (hmt : evtTime r m < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC)
    (hfirst : ∀ m' < m, ¬ LateCast r s Bx m')
    {a : Node} {d : Node → Prop} (hwd : qw.walkDomain = some (a, d))
    {L : Beacon (Fintype.card V)} (hL : LateBlock r s Bx L) :
    ¬ RunExtends r ⟨L.root, .pending⟩ a := by
  sorry

open Classical in
/-- **Step 4: the parent of the first late block is viable in the first late cast's store.**
`w`'s cast store `stw` has `hmax_w ≤ hmax − 1` (a block at `hmax` would need an honestly named
`hmax − 1` entry above `Bx`: held early or current-slot is excluded by `hnone`, late is excluded
by minimality); `h(B) ≥ hmax − 2`; and `stw.J` is below `B` when `stw.hj = hmax − 2`. Here
`hmax` is `y`'s call store's. -/
theorem late_parent_viable
    {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Admissible ep r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (early : evtTime r i < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC) {P : Node}
    (rowsAll : ∀ x n p', n ≤ i → HonestCut r x (n + 1) →
      ∀ Y ∈ (fgBeforeCall r x n p').tree, ∀ row ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (n + 1)) →
        CompatibleNodes r P ⟨row.T, .pending⟩)
    (scored : ∀ (w : HeadVote (Fintype.card V)) (k : Nat) (qw : Tally (Fintype.card V)),
      k ≤ i → qw ∈ Reads.talliesAt r (r.2.key w.signer) k → qw.emittedHead = some w →
      w.slot = s + 1 → r.2.point.HonestAt (r.2.key w.signer) (evtTime r k) →
      ∃ H O : Finset (Fin (Fintype.card V)), O.card < H.card ∧ H ⊆ qw.heads.participants ∧
        qw.heads.participants ⊆ H ∪ O ∧
        ∀ c ∈ qw.heads.held, c.signer ∈ H → ∃ m, EmittedAt r c m ∧
          RunExtends r P c.target ∧ evtTime r m ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (floor : RunExtends r ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P)
    {Bx : Beacon (Fintype.card V)}
    (hBx : Bx ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree) (hBxr : Bx.root = P.root)
    (hBxv : ¬ (fgBeforeCall r (r.2.key v.signer) i p).IsViable Bx)
    (rowsRun : ∀ (row : Goldilocks.FG.Att (Fintype.card V)) (j : Nat) (t : Time)
      (o : Wire.Object (Fintype.card V)), j < i → r.2.SendsAt (r.2.key row.val) j t →
      o ∈ r.2.releasesAt j → o.msg = .data (.fg row) →
      r.2.point.HonestAt (r.2.key row.val) (evtTime r j) → CompatibleNodes r P ⟨row.T, .pending⟩)
    (hjB : (fgBeforeCall r (r.2.key v.signer) i p).hj + 1 <
      (fgBeforeCall r (r.2.key v.signer) i p).hmax)
    (hmid : (fgBeforeCall r (r.2.key v.signer) i p).hmax <
      ((fgBeforeCall r (r.2.key v.signer) i p).σ Bx.root).h + 3)
    (hnone : ¬ ∃ Z ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree,
      (fgBeforeCall r (r.2.key v.signer) i p).Anc Bx Z ∧
      ((fgBeforeCall r (r.2.key v.signer) i p).σ Z.root).h + 1 =
        (fgBeforeCall r (r.2.key v.signer) i p).hmax ∧
      RunExtends r P ⟨Z.root, .pending⟩ ∧
      (Z.slot = (Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time ∨
        EarlyHeld r s Z))
    {w : HeadVote (Fintype.card V)} {m : Nat} {qw : Tally (Fintype.card V)}
    (hqw : qw ∈ Reads.talliesAt r (r.2.key w.signer) m) (hqww : qw.emittedHead = some w)
    (hwh : r.2.point.HonestAt (r.2.key w.signer) qw.time) (hws : w.slot = s + 1) (hmi : m < i)
    (hfirst : ∀ m' < m, ¬ LateCast r s Bx m')
    {stw : Goldilocks.Store (Family.params (Reads.atCut r (r.2.key w.signer) (m + 1))).toParams
      (Header (Fintype.card V))}
    (hrw : stw.Reachable
      (epbsAC (Family.params (Reads.atCut r (r.2.key w.signer) (m + 1)))).genesisPayload)
    (hfw : qw.frame = eraseFrame stw.toFrame)
    (hsubw : stw.tree ⊆ (Reads.atCut r (r.2.key w.signer) (m + 1)).node.fg.tree)
    {B C : Beacon (Fintype.card V)} (hB : B ∈ stw.tree) (hFB : stw.Anc stw.F B)
    (hC : C ∈ stw.tree) (hpar : C.parent = some B.root)
    (hBxB : Goldilocks.Anc (HonestBlocks r) Bx B) (hBlate : ¬ LateBlock r s Bx B)
    (hClate : LateBlock r s Bx C) :
    stw.IsViable B := by
  sorry

open Classical in
/-- **Step 3: there is no first late cast.** At the first late cast `w`, the lowest late block
`C` below its target is not below its anchor (step 2), so the walk crossed into `C` from its
parent `B` (`cast_crosses_into`): `B` is viable (step 4), `C` is old-slot, and `C` has no
majority, since the `H` ballots of `scored` are held early, hence not above `C`
(`declaration_no_majority`). -/
theorem late_cast_absurd
    {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Admissible ep r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (early : evtTime r i < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC) {P : Node}
    (rowsAll : ∀ x n p', n ≤ i → HonestCut r x (n + 1) →
      ∀ Y ∈ (fgBeforeCall r x n p').tree, ∀ row ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (n + 1)) →
        CompatibleNodes r P ⟨row.T, .pending⟩)
    (scored : ∀ (w : HeadVote (Fintype.card V)) (k : Nat) (qw : Tally (Fintype.card V)),
      k ≤ i → qw ∈ Reads.talliesAt r (r.2.key w.signer) k → qw.emittedHead = some w →
      w.slot = s + 1 → r.2.point.HonestAt (r.2.key w.signer) (evtTime r k) →
      ∃ H O : Finset (Fin (Fintype.card V)), O.card < H.card ∧ H ⊆ qw.heads.participants ∧
        qw.heads.participants ⊆ H ∪ O ∧
        ∀ c ∈ qw.heads.held, c.signer ∈ H → ∃ m, EmittedAt r c m ∧
          RunExtends r P c.target ∧ evtTime r m ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (floor : RunExtends r ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P)
    {Bx : Beacon (Fintype.card V)}
    (hBx : Bx ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree) (hBxr : Bx.root = P.root)
    (hBxv : ¬ (fgBeforeCall r (r.2.key v.signer) i p).IsViable Bx)
    (rowsRun : ∀ (row : Goldilocks.FG.Att (Fintype.card V)) (j : Nat) (t : Time)
      (o : Wire.Object (Fintype.card V)), j < i → r.2.SendsAt (r.2.key row.val) j t →
      o ∈ r.2.releasesAt j → o.msg = .data (.fg row) →
      r.2.point.HonestAt (r.2.key row.val) (evtTime r j) → CompatibleNodes r P ⟨row.T, .pending⟩)
    (hjB : (fgBeforeCall r (r.2.key v.signer) i p).hj + 1 <
      (fgBeforeCall r (r.2.key v.signer) i p).hmax)
    (hmid : (fgBeforeCall r (r.2.key v.signer) i p).hmax <
      ((fgBeforeCall r (r.2.key v.signer) i p).σ Bx.root).h + 3)
    (hnone : ¬ ∃ Z ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree,
      (fgBeforeCall r (r.2.key v.signer) i p).Anc Bx Z ∧
      ((fgBeforeCall r (r.2.key v.signer) i p).σ Z.root).h + 1 =
        (fgBeforeCall r (r.2.key v.signer) i p).hmax ∧
      RunExtends r P ⟨Z.root, .pending⟩ ∧
      (Z.slot = (Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time ∨
        EarlyHeld r s Z))
    {m : Nat} (hmi : m < i) (hlate : LateCast r s Bx m)
    (hfirst : ∀ m' < m, ¬ LateCast r s Bx m') : False := by
  sorry

end Correct

end Consensus.EpbsGoldilocks

end
