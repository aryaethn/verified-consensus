module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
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
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredRelayStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Prefix
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredCastAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticCastCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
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
  obtain ⟨B, hB, hBr⟩ := root_of_extends ⟨C, hC, rfl⟩ hT
  have hT' := pending_below_present hC
    (extends_of_relabel ⟨B, hB, hBr.trans relabel_root⟩ (fun h => h.1) hT)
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

/-- **An honest cast's target names a block of its tally frame, and its tally records a walk
domain.** -/
theorem cast_target_root {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {w : HeadVote (Fintype.card V)} {v : V} {k : Nat} {qw : Tally (Fintype.card V)}
    (hq : qw ∈ Reads.talliesAt r v k) (hqw : qw.emittedHead = some w) :
    (∃ B ∈ qw.frame.tree, B.root = w.target.root) ∧
      ∃ a d, qw.walkDomain = some (a, d) := by
  obtain ⟨st, hr, -, hf, -⟩ := Family.castStore_in_cut hq hqw
  obtain ⟨A, -, -, -, -, -, -, hWI, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq hqw
  have hwd' : (AC.walk (Family.params (Reads.atCut r v k)) A qw.frame qw.time
      false).1.tallies.head?.bind Tally.walkDomain = qw.walkDomain := by rw [hWI]; rfl
  have hF : qw.frame.F ∈ qw.frame.tree := by rw [hf]; exact AC.erase_F_mem hr
  refine ⟨tryHead_target_root A qw.frame qw.time self hF e he w hem, ?_⟩
  rcases hd : qw.walkDomain with _ | ⟨a, d⟩
  · rw [hd] at hwd'
    unfold AC.walk at hwd'
    simp at hwd'
  · exact ⟨a, d, rfl⟩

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

private theorem taggedRoot_ne' (g h : Nat) : Wire.taggedRoot g h ≠ g := by
  unfold Wire.taggedRoot
  split <;> omega

/-- An honest block with the genesis root has no parent. -/
private theorem genesis_parent_none {r : (epbsSystem ep V).Run} {X : Beacon (Fintype.card V)}
    (hX : X ∈ HonestBlocks r) (hg : X.root = ep.genesisRoot) : X.parent = none := by
  rcases honestBlock_cases hX with h | h
  · exfalso
    obtain ⟨-, -, -, -, -, -, it, -, -, hb⟩ := h
    have he : X.root = (it.beacon ep.genesisRoot (r.2.hash it) X.proposer).root := congrArg _ hb
    rw [he] at hg
    exact taggedRoot_ne' _ _ hg
  · exact h.1

/-- **A late block below an honest HEAD of an early-enough event makes it a late cast.** An
older-slot HEAD's target block, held by its caster by `ts s + Δ`, would hold the late block; a
HEAD of a slot after `s + 1` is emitted after `ts (s + 1) + Δ`. -/
theorem late_cast_of_supporter {r : (epbsSystem ep V).Run} (clean : CleanRun r) {s : Nat}
    {Bx L : Beacon (Fintype.card V)} (hL : LateBlock r s Bx L) {b : HeadVote (Fintype.card V)}
    {k : Nat} (hb : EmittedAt r b k) (hkt : evtTime r k < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC)
    (hLb : RunExtends r ⟨L.root, .pending⟩ b.target) : LateCast r s Bx k := by
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hinj := honestBlocks_root_inj clean
  have hcoh := heldBlocks_coherent hv clean.2
  obtain ⟨hBxL, hLBx, hLs, hLe⟩ := lateBlock_iff.mp hL
  have hLH : L ∈ HonestBlocks r := (hBxL.mem (Ne.symm hLBx)).2
  obtain ⟨T, hT, hTr, -⟩ := emitted_target_slot_le hv hb
  obtain ⟨qb, hqb, hqbe, hqbh⟩ := emittedAt_iff.mp hb
  have hbt := head_cast_sends hv hqb hqbe
  have hbc : HonestCut r (r.2.key b.signer) (k + 1) := by
    refine ⟨emittedAt_lt_length hv hb, ?_⟩
    change r.2.point.HonestAt _ (evtTime r k)
    rw [hbt.2.1]
    exact hqbh
  have hTH := honestBlocks_of_cut hv hbc hT
  obtain ⟨B1, hB1, hext⟩ := hLb
  obtain ⟨C, hC, hCr, hLC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B1, ∅⟩) hinj hLH hext
  have hCT : C = T := hinj hC hTH (hCr.trans hTr.symm)
  subst hCT
  have hLst := store_anc_of_held_anc hcoh (Goldilocks.Anc.mono honestBlocks_subset_held hLC) hT
  have hLk : L ∈ (Reads.atCut r (r.2.key b.signer) (k + 1)).node.fg.tree := by
    by_cases h : L = C
    · exact h ▸ hT
    · exact (hLst.mem h).1
  have hlo := hbt.2.2.1
  have hhi := hbt.2.2.2
  rcases Nat.lt_or_ge b.slot (s + 1) with hbs | hbs
  · exfalso
    refine hLe (earlyHeld_iff.mpr ⟨_, k + 1, hbc.1, hbc.2, hLk, ?_⟩)
    have h1 : (b.slot : Int) ≤ s := by exact_mod_cast Nat.lt_succ_iff.mp hbs
    have h2 : 4 * r.1.ΔAC * (b.slot : Int) ≤ 4 * r.1.ΔAC * s :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    change evtTime r k ≤ _
    linarith
  rcases Nat.lt_or_ge (s + 1) b.slot with hbs' | hbs'
  · exfalso
    have h1 : ((s + 2 : Nat) : Int) ≤ b.slot := by exact_mod_cast hbs'
    have h2 : 4 * r.1.ΔAC * ((s + 2 : Nat) : Int) ≤ 4 * r.1.ΔAC * b.slot :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    push_cast at h2 hkt
    linarith
  exact lateCast_iff.mpr ⟨b, hb, le_antisymm hbs' hbs, L, hL, ⟨B1, hB1, hext⟩⟩

/-- **Step 2: the first late cast's anchor is not above a late block.** The anchor is below the
genesis PENDING node or below an honest HEAD emitted at an earlier event
(`restored_cast_anchor_provenance`, supplied as `prov`). A late block is strictly above `Bx`, so
not below genesis; below an earlier HEAD it would make that event a late cast
(`late_cast_of_supporter`), against minimality. -/
theorem late_cast_anchor {r : (epbsSystem ep V).Run} (clean : CleanRun r) {s : Nat}
    {Bx : Beacon (Fintype.card V)} {m : Nat} (hml : m < r.2.events.length)
    (hmt : evtTime r m < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC)
    (hfirst : ∀ m' < m, ¬ LateCast r s Bx m') {a : Node}
    (prov : RunExtends r a ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ (b : HeadVote (Fintype.card V)) (m' : Nat), m' < m ∧ EmittedAt r b m' ∧
        RunExtends r a b.target)
    {L : Beacon (Fintype.card V)} (hL : LateBlock r s Bx L) :
    ¬ RunExtends r ⟨L.root, .pending⟩ a := by
  intro hLa
  rcases prov with hg | ⟨b, m', hm', hb, hab⟩
  · obtain ⟨hBxL, hLBx, -, -⟩ := lateBlock_iff.mp hL
    have hLH : L ∈ HonestBlocks r := (hBxL.mem (Ne.symm hLBx)).2
    obtain ⟨B1, -, hext⟩ := hLa.trans hg
    obtain ⟨C, hC, hCr, hLC⟩ :=
      anc_of_extends (Φ := ⟨HonestBlocks r, B1, ∅⟩) (honestBlocks_root_inj clean) hLH hext
    have hpn := genesis_parent_none hC hCr
    have bottom : ∀ {X}, Goldilocks.Anc (HonestBlocks r) X C → X = C := fun h => by
      rcases h.cases_tail with h | ⟨Z, -, hZ⟩
      · exact h.symm
      · have h3 := hZ.2.2
        rw [hpn] at h3
        cases h3
    have hLC' := bottom hLC
    subst hLC'
    exact hLBx (bottom hBxL).symm
  · have hkt : evtTime r m' < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC :=
      lt_of_le_of_lt (Family.evtTime_le_evtTime clean.1 hm'.le hml) hmt
    exact hfirst m' hm' (late_cast_of_supporter clean hL hb hkt (hLa.trans hab))

/-- A tree ancestor of a tree block is in the tree. -/
private theorem anc_mem_left {n : Nat} {T : Set (Beacon n)} {X Y : Beacon n}
    (h : Goldilocks.Anc T X Y) (hY : Y ∈ T) : X ∈ T := by
  rcases h.cases_head with rfl | ⟨Z, hXZ, -⟩
  · exact hY
  · exact hXZ.1

/-- Honest run ancestry into a block of a reachable honest store is ancestry in it. -/
private theorem run_anc_in_store {r : (epbsSystem ep V).Run} (clean : CleanRun r) {z : V}
    {k : Nat}
    {st : Goldilocks.Store (Family.params (Reads.atCut r z k)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r z k))).genesisPayload)
    (hsub : st.tree ⊆ HonestBlocks r) {X Y : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r)
    (hY : Y ∈ st.tree) {s₁ s₂ : Status} (h : RunExtends r ⟨X.root, s₁⟩ ⟨Y.root, s₂⟩) :
    st.Anc X Y := by
  have hinj := honestBlocks_root_inj clean
  obtain ⟨F0, -, h⟩ := runExtends_iff.mp h
  obtain ⟨Y', hY', hY'r, hXY'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F0, ∅⟩) hinj hX h
  obtain rfl : Y' = Y := hinj hY' (hsub hY) hY'r
  exact reachable_anc_of_honest_anc hinj hr hsub hXY' hY

/-- Honest run ancestry gives honest ancestry. -/
private theorem run_anc_honest {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {X Y : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r) (hY : Y ∈ HonestBlocks r)
    {s₁ s₂ : Status} (h : RunExtends r ⟨X.root, s₁⟩ ⟨Y.root, s₂⟩) :
    Goldilocks.Anc (HonestBlocks r) X Y := by
  have hinj := honestBlocks_root_inj clean
  obtain ⟨F0, -, h⟩ := runExtends_iff.mp h
  obtain ⟨Y', hY', hY'r, hXY'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F0, ∅⟩) hinj hX h
  obtain rfl : Y' = Y := hinj hY' hY hY'r
  exact hXY'

open Classical in
/-- **Step 4: the parent of the first late block is viable in the first late cast's store.**
`w`'s cast store `stw` has `hmax_w ≤ hmax − 1` (a block at `hmax` would need an honestly named
`hmax − 1` entry above `Bx`: held early or current-slot is excluded by `hnone`, late is excluded
by minimality); `h(B) ≥ hmax − 2`; and `stw.J` is below `B` when `stw.hj = hmax − 2`. Here
`hmax` is `y`'s call store's. -/
theorem late_parent_viable
    {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (_adm : Admissible ep r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (_pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (_awake : r.2.point.AwakeOnClosed (r.2.key v.signer) (4 * r.1.ΔAC * s) (evtTime r i))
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
    (_hfw : qw.frame = eraseFrame stw.toFrame)
    (hsubw : stw.tree ⊆ (Reads.atCut r (r.2.key w.signer) (m + 1)).node.fg.tree)
    {B C : Beacon (Fintype.card V)} (hB : B ∈ stw.tree) (_hFB : stw.Anc stw.F B)
    (_hC : C ∈ stw.tree) (_hpar : C.parent = some B.root)
    (hBxB : Goldilocks.Anc (HonestBlocks r) Bx B) (hBlate : ¬ LateBlock r s Bx B)
    (hClate : LateBlock r s Bx C) :
    stw.IsViable B := by
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨hil, hyi, -⟩ := honestHeadAt_iff.mp cast
  have hinjH := honestBlocks_root_inj clean
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨r.2.key v.signer⟩
  have hstH : (fgBeforeCall r (r.2.key v.signer) i p).tree ⊆ HonestBlocks r :=
    fgBeforeCall_honestBlocks hv hil hyi
  have hr := reachable_fgBeforeCall (r := r) (r.2.key v.signer) i p
  -- the cast event of `w`
  obtain ⟨ew, hew, hewt⟩ := cast_event r hv hqw hqww
  have hml : m < r.2.events.length := (List.getElem?_eq_some_iff.mp hew).1
  have hcm : r.2.cutTime (m + 1) = qw.time := by
    simp only [Model.Run.cutTime, hew]; exact hewt
  have hwc : r.2.point.HonestAt (r.2.key w.signer) (r.2.cutTime (m + 1)) := hcm ▸ hwh
  have hwH : stw.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks hv (Nat.succ_le_of_lt hml) hwc (hsubw h)
  have hcut (j : Nat) (hj : j < r.2.events.length) : r.2.cutTime (j + 1) = evtTime r j := by
    simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hj]
  have hmit : evtTime r m ≤ evtTime r i := Family.evtTime_le_evtTime hv hmi.le hil
  -- heights of `Bx`
  have hBxh : ((fgBeforeCall r (r.2.key v.signer) i p).σ Bx.root).h + 2 =
      (fgBeforeCall r (r.2.key v.signer) i p).hmax := by
    by_contra hne
    apply hBxv
    rcases Nat.lt_or_ge ((fgBeforeCall r (r.2.key v.signer) i p).σ Bx.root).h
      (fgBeforeCall r (r.2.key v.signer) i p).hmax with h1 | h1
    · exact Or.inr ⟨by omega, Or.inl hjB⟩
    · exact Or.inl h1
  have hBx1 := ProtocolBlocks.hj_lt_h hr hBx
  have hBxBw : stw.Anc Bx B := reachable_anc_of_honest_anc hinjH hrw hwH hBxB hB
  have hBxw : Bx ∈ stw.tree := anc_mem_left hBxBw hB
  have hσ : ∀ X, X ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree → X ∈ stw.tree →
      (fgBeforeCall r (r.2.key v.signer) i p).σ X.root = stw.σ X.root := fun X h₁ h₂ =>
    ProtocolBlocks.σ_eq_of_mem hr hrw hinjH hstH hwH h₁ h₂
  have hBxσ := congrArg FG.ChainState.h (hσ Bx hBx hBxw)
  have hbw : BoundTree stw.tree := by
    have hN := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key w.signer) (m + 1))).2.1
    exact boundTree_iff.mpr fun X hX Y hY => boundTree_iff.mp hN X (hsubw hX) Y (hsubw hY)
  -- fewer than `q` validators faulty at `w`'s cut
  let Hs : Set (Fin (Fintype.card V)) :=
    {k | r.2.point.HonestAt (r.2.key k) (r.2.cutTime (m + 1))}
  have hqw' : Hsᶜ.ncard <
      (Family.params (Reads.atCut r (r.2.key w.signer) (m + 1))).toParams.fg.q := by
    have hEq : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt (r.2.cutTime (m + 1))) : Set V) := by
      ext k
      simp [Hs, EnvPoint.HonestAt]
    rw [hEq, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · exact outage_fg_faults_lt hout (hl.cutTime_mono 0 (m + 1) (Nat.zero_le _)
        (Nat.succ_le_of_lt hml)) (hl.cutTime_le_horizon (m + 1) (Nat.succ_le_of_lt hml))
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  -- an honest row of `w`'s store was released before `m` and is comparable with `P`
  have rowsW : ∀ Y ∈ stw.tree, ∀ a ∈ Y.fgPayload, a.val ∈ Hs →
      CompatibleNodes r P ⟨a.T, .pending⟩ ∧ ∃ j < m, ∃ t o, r.2.SendsAt (r.2.key a.val) j t ∧
        o ∈ r.2.releasesAt j ∧ o.msg = .data (.fg a) ∧
        r.2.point.HonestAt (r.2.key a.val) (evtTime r j) := by
    intro Y hY a ha haH
    obtain ⟨j, hjm, t, o, hs, ho, hmsg⟩ :=
      held_att_released_before_of_cut hv hn (Nat.succ_le_of_lt hml) (hsubw hY) ha haH
    have hjE : r.2.point.HonestAt (r.2.key a.val) (evtTime r j) := fun hf => haH
      (r.2.point.faultyAt_mono ((hcut j (by omega)).symm ▸
        hl.cutTime_mono (j + 1) (m + 1) (by omega) (Nat.succ_le_of_lt hml)) hf)
    exact ⟨rowsRun a j t o (hjm.trans hmi) hs ho hmsg hjE, j, hjm, t, o, hs, ho, hmsg, hjE⟩
  obtain ⟨pr, ps⟩ := P
  change Bx.root = pr at hBxr
  subst hBxr
  -- `hmax_w ≤ hmax − 1`
  have hmaxw : stw.hmax + 1 ≤ (fgBeforeCall r (r.2.key v.signer) i p).hmax := by
    by_contra hcon
    obtain ⟨W₀, hW₀, hW₀h⟩ := (Goldilocks.Store.cache_invariants _ _ _ _ hrw).2.2.2.2.2.1
    obtain ⟨Z, -, hZW, hZh, Y, hY, a, ha, haH, -, haT⟩ := entry_att_of_lt hrw hqw' hW₀
      ((fgBeforeCall r (r.2.key v.signer) i p).hmax - 1) (by omega) (by omega)
    obtain ⟨E, hE, hEW, hEh, hET⟩ := Goldilocks.Store.entry_at_height _ _ hrw hW₀
      (h := (fgBeforeCall r (r.2.key v.signer) i p).hmax - 1) (by omega) (by omega)
    have hstcoh := (Goldilocks.Store.accepted_tree _ _ _ stw hrw).2.1
    have hZT : (stw.σ Z.root).Th = E.root := by
      rcases Anc.total hstcoh hZW hEW with h | h
      · exact (Healing.Th_eq_of_anc hrw h (by omega)).symm.trans hET
      · exact (Healing.Th_eq_of_anc hrw h (by omega)).trans hET
    obtain ⟨hcmp, j, hjm, t, o, hs, ho, hmsg, hjE⟩ := rowsW Y hY a ha haH
    rw [haT, hZT] at hcmp
    rcases hcmp with hPE | hEP
    swap
    · have := Healing.h_le_of_store_anc hrw (run_anc_in_store clean hrw hwH (hwH hE) hBxw hEP)
      omega
    have hBxE : stw.Anc Bx E := run_anc_in_store clean hrw hwH (hwH hBxw) hE hPE
    have hEs : E.slot ≤ w.slot := castCut_slot_le hv hqw hqww E (hsubw hE)
    rcases Nat.lt_or_ge s E.slot with hEcur | hEold
    · -- a current-slot entry is the top block itself
      rcases AC.slot_lt_of_store_anc hbw hEW with rfl | hlt
      · omega
      · have := castCut_slot_le hv hqw hqww W₀ (hsubw hW₀)
        omega
    by_cases hEe : EarlyHeld r s E
    · -- an early entry reaches `y`'s call store, against `hnone`
      have hFBx : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r (r.2.key v.signer) i p).F Bx :=
        run_anc_honest clean (hstH (Goldilocks.Store.cache_invariants _ _ _ _ hr).1) (hstH hBx)
          floor
      obtain ⟨x, k, hk, hx, hDk, hkt⟩ := earlyHeld_iff.mp hEe
      have hEst := relay_into_store clean post hq hqv cast slot restore hk hx hDk hkt
        (hFBx.trans (Goldilocks.Anc.mono hwH hBxE))
      refine hnone ⟨E, hEst, reachable_anc_of_honest_anc hinjH hr hstH
        (Goldilocks.Anc.mono hwH hBxE) hEst, ?_, hPE, Or.inr hEe⟩
      have := congrArg FG.ChainState.h (hσ E hEst hE)
      omega
    -- a late entry seeds an earlier late cast, against minimality
    have hlate : LateBlock r s Bx E := lateBlock_iff.mpr
      ⟨Goldilocks.Anc.mono hwH hBxE, fun h => by subst h; omega, hEold, hEe⟩
    obtain ⟨b, k, hb, hkj, hbT⟩ := released_row_supporter clean hout hs ho hmsg hjE
    rw [haT, hZT] at hbT
    have hbt := emittedAt_time hv hb
    have hkl : k < r.2.events.length := by omega
    have hkt : r.2.cutTime (k + 1) ≤ evtTime r i := (hcut k hkl).symm ▸
      Family.evtTime_le_evtTime hv (by omega) hil
    rcases lt_trichotomy b.slot (s + 1) with hbs | hbs | hbs
    · -- an older-slot supporter held `E` by `ts s + Δ`
      apply hEe
      obtain ⟨qb, hqb, hqbb, hbh⟩ := emittedAt_iff.mp hb
      obtain ⟨Tb, hTb, hTbr⟩ := emitted_target_held hv hqb hqbb
      obtain ⟨eb, heb, hebt⟩ := cast_event r hv hqb hqbb
      have hkc : r.2.cutTime (k + 1) = qb.time := by
        simp only [Model.Run.cutTime, heb]; exact hebt
      have hbc : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime (k + 1)) := hkc ▸ hbh
      have hsubb := store_subset_honestBlocks hv (Nat.succ_le_of_lt hkl) hbc
      have hrb := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key b.signer) (k + 1))).1
      have hbT' : RunExtends r ⟨E.root, .pending⟩ ⟨Tb.root, b.target.status⟩ := by
        rw [hTbr]; exact hbT
      have hETb := run_anc_in_store clean hrb hsubb (hwH hE) hTb hbT'
      refine earlyHeld_iff.mpr ⟨r.2.key b.signer, k + 1, Nat.succ_le_of_lt hkl, hbc,
        anc_mem_left hETb hTb, ?_⟩
      have h1 : (b.slot : Time) ≤ s := by exact_mod_cast (show b.slot ≤ s by omega)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : Time) ≤ 4 * r.1.ΔAC by linarith)
      linarith [hbt.2]
    · exact hfirst k (by omega) (lateCast_iff.mpr ⟨b, hb, hbs, E, hlate, hbT⟩)
    · have h1 : ((s + 2 : Nat) : Time) ≤ b.slot := by exact_mod_cast hbs
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : Time) ≤ 4 * r.1.ΔAC by linarith)
      push_cast at early h2
      nlinarith
  -- `h(B) ≥ hmax − 2`
  have hBh : (fgBeforeCall r (r.2.key v.signer) i p).hmax ≤ (stw.σ B.root).h + 2 := by
    have := Healing.h_le_of_store_anc hrw hBxBw
    omega
  by_cases hge : stw.hmax ≤ (stw.σ B.root).h
  · exact Or.inl hge
  have hhb := (Goldilocks.Store.cache_invariants _ _ _ _ hrw).2.2.2.2.1 B hB
  refine Or.inr ⟨by omega, ?_⟩
  have hjw := ProtocolBlocks.hj_lt_hmax_of_reachable hrw
  by_cases hjlt : stw.hj + 1 < stw.hmax
  · exact Or.inl hjlt
  right
  -- `stw.hj = hmax − 2`: the justification is honestly attested, so `J_w ⪯ Bx`
  rcases ProtocolBlocks.J_self_entry hrw with ⟨-, h0⟩ | ⟨hJh, hJT⟩
  · omega
  have hJw := (Goldilocks.Store.cache_invariants _ _ _ _ hrw).2.1
  obtain ⟨Yj, hYj, aj, haj, hajH, -, hajT⟩ := ProtocolBlocks.J_honest_att hrw hqw'
    (H := stw.hj - 1) (by omega)
  obtain ⟨hcmp, -⟩ := rowsW Yj hYj aj haj hajH
  rw [hajT] at hcmp
  rcases hcmp with hPJ | hJP
  · have hBxJ : stw.Anc Bx stw.J := run_anc_in_store clean hrw hwH (hwH hBxw) hJw hPJ
    have hTh := Healing.Th_eq_of_anc hrw hBxJ (by omega)
    obtain ⟨⟨E, hE, hEr, hEBx, -⟩, -⟩ :=
      Goldilocks.Store.entry_state_of_source _ _ _ stw hrw Bx hBxw
    obtain rfl : E = stw.J := (Goldilocks.Store.accepted_tree _ _ _ stw hrw).2.1.1 hE hJw
      (hEr.trans (hTh.symm.trans hJT))
    exact hEBx.trans hBxBw
  · exact (run_anc_in_store clean hrw hwH (hwH hJw) hBxw hJP).trans hBxBw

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
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hinj := honestBlocks_root_inj clean
  have hcoh := heldBlocks_coherent hv clean.2
  obtain ⟨len, -, -⟩ := honestHeadAt_iff.mp cast
  obtain ⟨w, hw, hws, L0, hL0, hL0w⟩ := lateCast_iff.mp hlate
  obtain ⟨qw, hqw, hqww, hwh⟩ := emittedAt_iff.mp hw
  have hml := emittedAt_lt_length hv hw
  obtain ⟨-, hwt, hwlo, -⟩ := head_cast_sends hv hqw hqww
  have hwm : r.2.point.HonestAt (r.2.key w.signer) (evtTime r m) := by rw [hwt]; exact hwh
  have hmt : evtTime r m < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC :=
    lt_of_le_of_lt (Family.evtTime_le_evtTime hv hmi.le len) early
  -- the lowest late block below the target
  have hex : ∃ n, ∃ X, LateBlock r s Bx X ∧ RunExtends r ⟨X.root, .pending⟩ w.target ∧
      X.slot = n := ⟨_, L0, hL0, hL0w, rfl⟩
  obtain ⟨C, hC, hCw, hCs⟩ := Nat.find_spec hex
  have hmin : ∀ X, LateBlock r s Bx X → RunExtends r ⟨X.root, .pending⟩ w.target →
      Nat.find hex ≤ X.slot := fun X h1 h2 => Nat.find_min' hex ⟨X, h1, h2, rfl⟩
  obtain ⟨hBxC, hCBx, hCsl, -⟩ := lateBlock_iff.mp hC
  have hCH : C ∈ HonestBlocks r := (hBxC.mem (Ne.symm hCBx)).2
  -- the cast store and its frame
  obtain ⟨stw, hrw, hbt, hfw, -, hhi, -, -, -⟩ := Family.castStore_in_cut hqw hqww
  have hwc : HonestCut r (r.2.key w.signer) (m + 1) := ⟨hml, hwm⟩
  have hstH : stw.tree ⊆ HonestBlocks r := fun _ hB => honestBlocks_of_cut hv hwc (hhi hB)
  have hFw : stw.F ∈ stw.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hrw).1
  have toRun {x y : Node} (h : Extends qw.frame x y) : RunExtends r x y := by
    rw [hfw] at h
    exact runExtends_of_erase (Φ := stw.toFrame) (fun _ hB => hstH hB.1) ⟨_, hstH hFw⟩ h
  obtain ⟨⟨T', hT', hT'r⟩, a, d, hwd⟩ := cast_target_root hv hqw hqww
  have prov := restored_cast_anchor_provenance clean adm hout pre post hqw hqww hwh hwd
  have hCa : ¬ RunExtends r ⟨C.root, .pending⟩ a := late_cast_anchor clean hml hmt hfirst prov hC
  -- the anchor is above the finalized root; the recorded views are the cast's
  obtain ⟨A, -, -, -, -, -, -, hWI, -⟩ := walkInput_of_head_cast_lower r hv hqw hqww
  have hV : AC.views (Family.params (Reads.atCut r (r.2.key w.signer) m)) A qw.frame qw.time
      false = qw.heads := by
    have := congrArg (fun l : List (Tally _) => l.head?.map Tally.heads) hWI
    simpa [AC.walk] using this
  have hFa : Extends qw.frame ⟨qw.frame.F.root, .pending⟩ a := by
    have hF : qw.frame.F ∈ qw.frame.tree := by rw [hfw]; exact AC.erase_F_mem hrw
    have hroot : ∃ B ∈ qw.frame.tree, B.root = a.root := by
      rw [walkInput_anchor hWI hwd]
      exact AC.anchor_root hF
    have hAnch : ∀ y : Node, (∃ B ∈ qw.frame.tree, B.root = y.root) →
        Extends qw.frame ⟨qw.frame.F.root, .pending⟩ y := by
      rw [hfw]; exact AC.erase_anchored hbt
    exact hAnch a hroot
  -- `C` is in the cast store, above its finalized block
  rw [hfw] at hT'
  obtain ⟨T0, ⟨hT0, hFT0⟩, rfl⟩ := hT'
  have hCw0 := hCw
  obtain ⟨B1, hB1, hext⟩ := hCw
  obtain ⟨T1, hT1, hT1r, hCT1⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B1, ∅⟩) hinj hCH hext
  have hT10 : T1 = T0 := hinj hT1 (hstH hT0) (hT1r.trans hT'r.symm)
  subst hT10
  have hsubH : ∀ B ∈ stw.tree, B ∈ FGProjection.RunCuts.HeldBlocks r :=
    fun B hB => honestBlocks_subset_held (hstH hB)
  have hCst : stw.Anc C T1 :=
    storeAnc_of_held_anc hcoh hrw hsubH (Goldilocks.Anc.mono honestBlocks_subset_held hCT1) hT0
  have hCmem : C ∈ stw.tree := by
    by_cases h : C = T1
    · exact h ▸ hT0
    · exact (hCst.mem h).1
  have hstcoh := (Goldilocks.Store.accepted_tree _ _ _ stw hrw).2.1
  have hFC : stw.Anc stw.F C := by
    rcases Goldilocks.Anc.total hstcoh hFT0 hCst with h | h
    · exact h
    · exfalso
      have hCF : RunExtends r ⟨C.root, .pending⟩ ⟨stw.F.root, .pending⟩ :=
        runExtends_pending_of_anc (honestChildBinds hv clean.2) hCH
          (Goldilocks.Anc.mono hstH h) .pending
      have hFr : qw.frame.F.root = stw.F.root := by rw [hfw]; rfl
      rw [hFr] at hFa
      exact hCa (hCF.trans (toRun hFa))
  have hC'mem : eraseBlock C ∈ qw.frame.tree := by rw [hfw]; exact ⟨C, ⟨hCmem, hFC⟩, rfl⟩
  have hT'mem : eraseBlock T1 ∈ qw.frame.tree := by rw [hfw]; exact ⟨T1, ⟨hT0, hFT0⟩, rfl⟩
  have hCw' : Extends qw.frame ⟨C.root, .pending⟩ w.target :=
    castFrame_extends_of_run clean hml hwm hqw hqww ⟨_, hC'mem, rfl⟩ ⟨_, hT'mem, hT'r⟩ hCw0
  -- the walk crossed into `C` from its parent
  obtain ⟨B', hB', st', hbind, hgate⟩ :=
    cast_crosses_into hv hqw hqww hwd hC'mem (fun h => hCa (toRun h)) hCw'
  have hB'mem := hB'
  rw [hfw] at hB'
  obtain ⟨B0, ⟨hB0, hFB0⟩, rfl⟩ := hB'
  have hpar : C.parent = some B0.root := hbind.1
  have hB0H := hstH hB0
  have hBxB0 : Goldilocks.Anc (HonestBlocks r) Bx B0 := by
    rcases hBxC.cases_tail with h | ⟨Z, hZ, hZC⟩
    · exact (hCBx h).elim
    · have hZB : Z = B0 := hinj hZC.1 hB0H (Option.some.inj (hZC.2.2.symm.trans hpar))
      exact hZB ▸ hZ
  have hB0C : RunExtends r ⟨B0.root, .pending⟩ ⟨C.root, .pending⟩ :=
    toRun ((split_extends hB'mem .pending st' (fun h => (h rfl).elim)).trans
      (.single ⟨_, hB'mem, rfl, Or.inr ⟨rfl, _, hC'mem, rfl, hbind⟩⟩))
  have hB0late : ¬ LateBlock r s Bx B0 := fun hl => by
    have h1 := hmin B0 hl (hB0C.trans hCw0)
    have h2 : B0.slot < C.slot := hbind.2.1
    omega
  rcases hgate with hnv | hcur | hmaj
  · apply hnv
    have hviab := late_parent_viable clean adm hout pre post hq hqv cast slot awake restore early
      rowsAll scored floor hBx hBxr hBxv rowsRun hjB hmid hnone hqw hqww hwh hws hmi hfirst hrw
      hfw hhi hB0 hFB0 hCmem hpar hBxB0 hB0late hC
    rw [hfw]
    exact ⟨B0, ⟨hB0, hFB0, hviab⟩, rfl⟩
  · have h1 : C.slot = w.slot := hcur
    omega
  · obtain ⟨H, O, hc, hHP, hPO, hHb⟩ := scored w m qw hmi.le hqw hqww hws hwm
    refine declaration_no_majority hc hHP hPO ?_ ?_ hmaj
    · intro x hx u hu u' hu' hus hus'
      obtain ⟨mu, hmu, -, -⟩ := hHb u hu (hus ▸ hx)
      obtain ⟨mu', hmu', -, -⟩ := hHb u' hu' (hus' ▸ hx)
      have hs1 := (views_held_slot (hV ▸ hu)).1
      have hs2 := (views_held_slot (hV ▸ hu')).1
      exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) u u' mu mu' hmu hmu'
        (hus.trans hus'.symm) (hs1.trans hs2.symm)
    · intro u hu hus hpos
      obtain ⟨mu, hmu, -, hmut⟩ := hHb u hu hus
      have hmul : evtTime r mu < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC := by
        push_cast; linarith
      have hlc := late_cast_of_supporter clean hC hmu hmul (toRun hpos)
      refine hfirst mu ?_ hlc
      by_contra hge
      have h3 := Family.evtTime_le_evtTime hv (Nat.le_of_not_lt hge) (emittedAt_lt_length hv hmu)
      rw [hws] at hwlo
      push_cast at hwlo
      linarith

end Correct

end Consensus.EpbsGoldilocks

end
