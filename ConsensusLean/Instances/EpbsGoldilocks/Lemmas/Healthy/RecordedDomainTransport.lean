module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadViable
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.VoterDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.PriorWalkWitnessRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTargetLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusVote
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadReceipts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowWarmCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.SameSlotWriterSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.WalkHeadWitness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability

/-! # The recorded walk start on a selected line

The start premise `hstart` of `walk_beacon_viable_or_gate`, conditionally: the walk's anchor lies
on the line below a destination witness `W` all of whose line is in the recorded domain (supplied
by `voter_domain_below_early_head` for a pre-freeze viable head, or by
`voter_domain_below_current_head` for a current-slot viable head), or is EMPTY at a viable head
`W`. Membership of the anchor itself is not claimed unconditionally; transporting a prior call's
whole-frame clip to such a `W` and path is a separate premise.

At a fresh FULL split, `freshFullReady` follows from the beacon's payload readiness at an earlier
cut before the cast's freeze (`freshFullReady_of_early_ready`), for instance from the FULL node in
a prior call's domain (`freshFullReady_of_prior_domain`): the cast state keeps the first receipt
stamps. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC

/-- **The walk start on a selected line.** If every node below `⟨W, PENDING⟩` is in the recorded
domain and the anchor `aq` (rooted in the frame) is below `⟨W, PENDING⟩`, or is `⟨W, EMPTY⟩` at a
viable head `W`, then the anchor's PENDING split and the anchor itself (when not PENDING) are in
the recorded domain. -/
theorem walkStart_of_selected_line {sp : ACParams} {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) (hΦ : FrameOK q.frame) {aq : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq)) (haq : ∃ B ∈ q.frame.tree, B.root = aq.root)
    {W : Beacon sp.n} (hline : ∀ x, Extends q.frame x ⟨W.root, .pending⟩ → dq x)
    (hpath : Extends q.frame aq ⟨W.root, .pending⟩ ∨
      (W ∈ q.frame.viableHeads ∧ aq = ⟨W.root, .empty⟩)) :
    dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq) := by
  obtain ⟨B, hB, hBr⟩ := haq
  have hsplit : Extends q.frame ⟨aq.root, .pending⟩ aq := by
    have h := split_extends (Φ := q.frame) hB .pending aq.status (fun h => (h rfl).elim)
    rw [hBr] at h
    exact h
  rcases hpath with hp | ⟨hW, rfl⟩
  · exact ⟨hline _ (hsplit.trans hp), Or.inr (hline _ hp)⟩
  · have hE := voter_domain_below_viable_empty hA hΦ hd hW hline
    exact ⟨hE _ hsplit, Or.inr (hE _ .refl)⟩

/-- **A PENDING node of the selected viable tree is in the recorded domain.** -/
theorem dq_pending_of_selected {sp : ACParams} {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq)) {B : Beacon sp.n}
    (hB : B ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time)) :
    dq ⟨B.root, .pending⟩ := by
  refine (walkDomain_voter_iff hA hd _).mpr
    ⟨⟨B, hB, rfl, Or.inl rfl⟩, Or.inr (Or.inl (by simp)), ?_⟩
  intro _ _ _ h
  cases congrArg Node.status h

open Classical in
/-- At an anchor immediately before the current slot, the walk either stays at that anchor
or moves to a selected current-slot child. The initial FULL status need not be in the domain:
if the walk stays, the viable current-slot child already witnesses the gate. -/
theorem walk_beacon_viable_or_gate_of_fresh_anchor {sp : ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) (hΦ : FrameOK q.frame)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq))
    (hslots : ∀ X ∈ q.frame.tree, X.slot ≤ sp.slot q.time)
    {B W : Beacon sp.n} (hB : B ∈ q.frame.tree) (hBr : B.root = aq.root)
    (hBslot : B.slot + 1 = sp.slot q.time) (hW : W ∈ q.frame.viableHeads)
    (hWp : W.parent = some B.root) (hWs : W.slot = sp.slot q.time) :
    let H := AC.beacon sp q.frame (AC.walk sp A q.frame q.time false).2.1
    H ∈ q.frame.viableHeads ∨ ∃ C ∈ q.frame.viableHeads,
      C.parent = some H.root ∧ C.slot = sp.slot q.time := by
  dsimp only
  rw [(walk_head_eq hA hd).2.2, beacon_of_root sp hΦ.coherent.1 hB hBr]
  have hterm {C : Beacon sp.n} (hCs : C.slot = sp.slot q.time) (fuel : Nat) :
      (headWalk q.frame aq (sp.slot q.time) q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false) q.heads dq A.holds id
        fuel C .pending).root = C.root := by
    cases fuel with
    | zero => rfl
    | succ k =>
      rw [headWalk]
      simp only [ite_true]
      split
      · rename_i h
        have hle := hslots _ h.choose_spec.1.1
        exact (h.choose_spec.1.2.2.1.2.1.not_ge (hle.trans_eq hCs.symm)).elim
      · rfl
  cases hn : q.frame.tree.ncard with
  | zero =>
    rw [headWalk, beacon_of_root sp hΦ.coherent.1 hB rfl]
    exact Or.inr ⟨W, hW, hWp, hWs⟩
  | succ k =>
    rw [headWalk]
    generalize (if aq.status = .pending then
      chooseStatus q.frame aq (sp.slot q.time) B q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id q.heads
      else aq.status) = st
    split
    · rename_i h
      have hC := h.choose_spec.1
      have hCs : h.choose.slot = sp.slot q.time := by
        have := hC.2.2.1.2.1
        have := hslots _ hC.1
        omega
      have hroot := hterm hCs k
      rw [beacon_of_root sp hΦ.coherent.1 hC.1 hroot.symm]
      obtain ⟨D, hD, hDr, -⟩ := ((walkDomain_voter_iff hA hd _).mp hC.2.1).1
      have hsub : voterDomainSet sp A q.frame q.time ⊆ q.frame.tree := by
        rw [voterDomainSet_eq]
        split
        · exact Set.Subset.rfl
        · exact fun _ h => (voterSet_iff.mp h).1
      have hDt := hsub hD.1
      have hDC := hΦ.coherent.1 hDt hC.1 hDr
      obtain ⟨E, hES, hEv, hDE⟩ := Goldilocks.Frame.viableTree_witness hD
      have hED : E = D := by
        by_contra hne
        have hlt := (Anc.slot_le hΦ.coherent hDE).2 (Ne.symm hne)
        have hDs := (congrArg Block.slot hDC).trans hCs
        exact hlt.not_ge ((hslots _ (hsub hES)).trans_eq hDs.symm)
      exact Or.inl (hDC ▸ hED ▸ hEv)
    · rw [beacon_of_root sp hΦ.coherent.1 hB rfl]
      exact Or.inr ⟨W, hW, hWp, hWs⟩

/-- **A PENDING start below a current-slot viable head is in the recorded domain**, without the
FULL readiness of the line (a fresh FULL split below need not be ready): the beacon and the head
are selected by the current-slot continuation. -/
theorem dq_pending_below_current_head {sp : ACParams} {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) (hΦ : FrameOK q.frame) {aq : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq)) {W : Beacon sp.n} (hW : W ∈ q.frame.viableHeads)
    (hWs : W.slot = sp.slot q.time) {B : Beacon sp.n} (hB : B ∈ q.frame.tree)
    (hBW : q.frame.Anc B W) : dq ⟨B.root, .pending⟩ := by
  classical
  have hWt := hΦ.viableHeads_subset hW
  have hSel : ∀ X ∈ q.frame.tree, q.frame.Anc X W → X ∈ voterDomainSet sp A q.frame q.time := by
    intro X hX hXW
    rw [voterDomainSet_eq (sp := sp) (A := A) (Φ := q.frame) (t := q.time)]
    split
    · exact hX
    · exact voterSet_iff.mpr ⟨hX, Or.inr ⟨W, hWt, hWs, hXW⟩⟩
  exact dq_pending_of_selected hA hd
    ⟨hSel B hB hBW, hΦ.rooted.2 B hB, W, hSel W hWt .refl, hW, hBW⟩

open Classical in
/-- **A selected viable witness selects the line below it.** A block below a viable head `W`
that is selected by the voter (its PENDING stamp is before the freeze, with every ancestor's
stamp then also before the freeze, or it has a current-slot descendant) is in the viable tree
of the recorded domain set. -/
theorem viableTree_selected_of_witness {sp : ACParams} {q : Tally sp.n} {A : State sp.n}
    (hΦ : FrameOK q.frame) {W : Beacon sp.n} (hW : W ∈ q.frame.viableHeads)
    (hWsel : (A.targetStamp ⟨W.root, .pending⟩ <
        ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∧
        ∀ C ∈ q.frame.tree, q.frame.Anc C W → A.targetStamp ⟨C.root, .pending⟩ <
          ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time))) ∨
      ∃ D ∈ q.frame.tree, D.slot = sp.slot q.time ∧ q.frame.Anc W D)
    {B : Beacon sp.n} (hB : B ∈ q.frame.tree) (hBW : q.frame.Anc B W) :
    B ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time) := by
  have hWt := hΦ.viableHeads_subset hW
  have hSel : ∀ X ∈ q.frame.tree, q.frame.Anc X W → X ∈ voterDomainSet sp A q.frame q.time := by
    intro X hX hXW
    rw [voterDomainSet_eq (sp := sp) (A := A) (Φ := q.frame) (t := q.time)]
    split
    · exact hX
    · rcases hWsel with ⟨-, hanc⟩ | ⟨D, hD, hDs, hWD⟩
      · exact voterSet_iff.mpr ⟨hX, Or.inl (hanc X hX hXW)⟩
      · exact voterSet_iff.mpr ⟨hX, Or.inr ⟨D, hD, hDs, hXW.trans hWD⟩⟩
  exact ⟨hSel B hB hBW, hΦ.rooted.2 B hB, W, hSel W hWt .refl, hW, hBW⟩

/-- **From whole-frame domain to the recorded domain** (the inherited-clip obligations, exposed).
A node in the whole-frame domain (`AC.domain … Φ.tree`, the domain of a live clip) is in the
recorded domain when its beacon and, at a non-viable FULL or EMPTY beacon, its binding child are
in the viable tree of the recorded domain set (`viableTree_selected_of_witness`), and for FULL the
voter's fresh gate and `freshFullReady` hold: a FULL stamp before the freeze or a current-slot
continuation (or an empty restricted tree), and at a fresh split `fullBound` or pre-freeze block,
envelope and observation receipts. -/
theorem dq_of_domain_selected {sp : ACParams} {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq)) {x : Node}
    (hdom : AC.domain sp A q.frame q.frame.tree x)
    (hsel : ∀ B ∈ q.frame.tree, B.root = x.root →
      B ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time) ∧
        ∀ C ∈ q.frame.viableTree q.frame.tree, ChildBinds B C x.status →
          C ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time))
    (hgate : x.status = .full →
      q.frame.viableTree (voterSet sp A q.frame q.time) = ∅ ∨
        A.targetStamp x < ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ Extends q.frame x ⟨C.root, .pending⟩)
    (hfresh : AC.freshFullReady sp A q.frame (sp.slot q.time) x) : dq x := by
  obtain ⟨B, hB, hBr, hcase⟩ := hdom
  have hBt : B ∈ q.frame.tree := hB.1
  obtain ⟨hBS, hC⟩ := hsel B hBt hBr
  refine (walkDomain_voter_iff hA hd x).mpr ⟨⟨B, hBS, hBr, ?_⟩, ?_, hfresh⟩
  · rcases hcase with h | ⟨hready, h | ⟨C, hCv, hbind⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨hready, Or.inl h⟩
    · exact Or.inr ⟨hready, Or.inr ⟨C, hC C hCv hbind, hbind⟩⟩
  · by_cases hf : x.status = .full
    · rcases hgate hf with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl hf)

/-- A refined anchor below a current-slot viable witness either gives the walk conclusion
directly at the fresh split or belongs to the selected starting domain. -/
theorem walk_start_or_gate_of_current_witness {sp : ACParams} {q : Tally sp.n}
    {A R : State sp.n} (hA : WalkInput sp q false A) (hR : WalkInput sp q false R)
    (hΦ : FrameOK q.frame)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq))
    (hslots : ∀ X ∈ q.frame.tree, X.slot ≤ sp.slot q.time)
    (hready : ∀ B ∈ q.frame.tree, ∀ C ∈ q.frame.tree, ChildBinds B C .full →
      ReadyPayload B R.holds R.sampled id)
    {B W : Beacon sp.n} (hB : B ∈ q.frame.tree) (hBr : B.root = aq.root)
    (hW : W ∈ q.frame.viableHeads) (hWs : W.slot = sp.slot q.time)
    (hpath : Extends q.frame aq ⟨W.root, .pending⟩) :
    (dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq)) ∨
      let H := AC.beacon sp q.frame (AC.walk sp A q.frame q.time false).2.1
      H ∈ q.frame.viableHeads ∨ ∃ C ∈ q.frame.viableHeads,
        C.parent = some H.root ∧ C.slot = sp.slot q.time := by
  let s := sp.slot q.time
  have hWt := hΦ.viableHeads_subset hW
  rcases aq with ⟨u, st⟩
  change B.root = u at hBr
  subst u
  obtain ⟨X, hX, hXr, hBX⟩ := anc_of_extends hΦ.coherent.1 hB hpath
  have hXW := hΦ.coherent.1 hX hWt hXr
  subst X
  have hBP := dq_pending_below_current_head hR hΦ hd hW hWs hB hBX
  by_cases hst : st = .pending
  · exact Or.inl ⟨hBP, Or.inl hst⟩
  have hn : W.root ≠ B.root := by
    intro he
    have heq : W = B := hΦ.coherent.1 hWt hB he
    subst W
    have hsplit := split_extends (Φ := q.frame) hB .pending st (fun h => (h rfl).elim)
    exact hst (congrArg Node.status (extends_antisymm hΦ.finite hΦ.coherent.1 hpath hsplit))
  obtain ⟨st', C, hC, hBC, hst', hCW⟩ := extends_child hΦ.coherent.1 hB hpath hn
  obtain rfl : st = st' := hst'.resolve_left hst
  obtain ⟨Y, hY, hYr, hCY⟩ := anc_of_extends hΦ.coherent.1 hC hCW
  have hYW := hΦ.coherent.1 hY hWt hYr
  subst Y
  have hBCs := hBC.2.1
  have hCs := (Anc.slot_le hΦ.coherent hCY).1
  by_cases hf : B.slot + 1 = s
  · have hEq : C = W := by
      by_contra hne
      have hlt := (Anc.slot_le hΦ.coherent hCY).2 hne
      omega
    exact Or.inr (walk_beacon_viable_or_gate_of_fresh_anchor hA hΦ hd hslots hB rfl hf
      hW (hEq ▸ hBC.1) hWs)
  have hSel {D : Beacon sp.n} (hD : D ∈ q.frame.tree) (hDW : q.frame.Anc D W) :=
    viableTree_selected_of_witness (A := R) hΦ hW (Or.inr ⟨W, hWt, hWs, .refl⟩) hD hDW
  refine Or.inl ⟨hBP, Or.inr ((walkDomain_voter_iff hR hd _).mpr ⟨
    ⟨B, hSel hB hBX, rfl, Or.inr ⟨fun h => hready B hB C hC (h ▸ hBC),
      Or.inr ⟨C, hSel hC hCY, hBC⟩⟩⟩, Or.inr (Or.inr (Or.inr ⟨W, hWt, hWs, hpath⟩)), ?_⟩)⟩
  intro D hD hDs hEq
  have he := hΦ.coherent.1 hB hD (congrArg Node.root hEq)
  exact (hf (he ▸ hDs)).elim

section FreshFull

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- At an actual HEAD cast, only a non-floor anchor needs a separate viable line argument.
The recorded domain transports the start from the lock replay to the presentation replay;
the actual receipt replay supplies availability along the subsequent walk. -/
theorem walk_beacon_viable_or_gate_of_anchor {y : V} {j : Nat}
    (hc : CleanRun r) (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a) (hs : 0 < a.slot) :
    let sp := Family.params (Reads.atCut r y j)
    ∀ A, WalkInput sp q false A →
      (∀ aq dq, q.walkDomain = some (aq, dq) → aq ≠ ⟨q.frame.F.root, .pending⟩ →
        (dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq)) ∨
          let H := AC.beacon sp q.frame (AC.walk sp A q.frame q.time false).2.1
          H ∈ q.frame.viableHeads ∨ ∃ C ∈ q.frame.viableHeads,
            C.parent = some H.root ∧ C.slot = sp.slot q.time) →
      let H := AC.beacon sp q.frame (AC.walk sp A q.frame q.time false).2.1
      H ∈ q.frame.viableHeads ∨ ∃ C ∈ q.frame.viableHeads,
        C.parent = some H.root ∧ C.slot = sp.slot q.time := by
  intro sp A hA hanchor
  have hv := hc.1
  have hD : ∃ aq dq, (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
      some (aq, dq) := ⟨_, _, rfl⟩
  rw [hA] at hD
  obtain ⟨aq, dq, hD⟩ : ∃ aq dq, q.walkDomain = some (aq, dq) := hD
  obtain ⟨R, hR, -, hready, hEarly⟩ := walkHeadReceipts hv hq hqa hs
  have hΦ := deadline_cast_frame_ok hv hq hqa
  obtain ⟨-, -, hslot, -, _⟩ := walkInput_of_head_cast r hv hq hqa
  have hslots : ∀ B ∈ q.frame.tree, B.slot ≤ sp.slot q.time :=
    hslot ▸ cast_frame_slot_le hv hq hqa
  have hj := (head_cast_sends hv hq hqa).1.2.1
  have hKeep := (tally_frame_retained r.2 hv y j hj q hq).2
  have hBind : BoundTree q.frame.tree := by
    have hB := boundTree_erase
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
    exact boundTree_iff.mpr fun B hB' C hC => boundTree_iff.mp hB B (hKeep hB') C (hKeep hC)
  have walk := walk_beacon_viable_or_gate hA hD hΦ.finite hΦ.coherent hslots
  have havail B hB hP hv hold :=
    older_binding_in_voter_domain hR hD hΦ.coherent hBind hready hEarly (B := B) hB hP hv hold
  by_cases hf : aq = ⟨q.frame.F.root, .pending⟩
  · subst aq
    exact walk ⟨floor_in_voter_domain hR hD hΦ (cast_viableHeads_nonempty hc hmargin hq hqa)
      (fun W hW hw => (hEarly W hW hw).1 _ hΦ.rooted.1 (hΦ.rooted.2 W hW)), Or.inl rfl⟩ havail
  · exact (hanchor aq dq hD hf).elim (fun h => walk h havail) id

/-- At the deadline the recorded start either comes from an older pre-cut lock or is
settled by an early same-slot supporter of the native confirmation. -/
theorem deadline_walk_start_or_older {g hi : Time} {s M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hW : FrameWindow r (slotStart r s) hi M top J)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : slotStart r s ≤ evtTime r j)
    (hjh : evtTime r j ≤ hi) (hg : g ≤ slotStart r (a.slot - 1)) (hs : 0 < a.slot)
    (ht : evtTime r j = slotStart r a.slot + r.1.ΔAC)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq))
    (hf : aq ≠ ⟨q.frame.F.root, .pending⟩) {A : State (Fintype.card V)}
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A) :
    let sp := Family.params (Reads.atCut r y j)
    (∃ L ∈ (Reads.atCut r y j).node.ac.locks,
      L.slot ≠ a.slot ∧ Extends q.frame aq L.target ∧ ∃ B ∈ q.frame.tree, B.root = aq.root) ∨
    (dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq)) ∨
      let H := AC.beacon sp q.frame (AC.walk sp A q.frame q.time false).2.1
      H ∈ q.frame.viableHeads ∨ ∃ C ∈ q.frame.viableHeads,
        C.parent = some H.root ∧ C.slot = sp.slot q.time := by
  classical
  intro sp
  have hv := hh.1.1
  have hH := hh.2.2
  obtain ⟨-, hjt, -, -⟩ := head_cast_sends hv hq hqa
  have hslot := (cast_times hv hq hqa hs).1
  change sp.slot q.time = a.slot at hslot
  have hΦ := deadline_cast_frame_ok hv hq hqa
  have htick := deadline_cast_is_tick hv hH hq hqa hg hs ht
  have hj := (List.getElem?_eq_some_iff.mp htick).1
  have htime : q.time = sp.ts (sp.slot q.time) + sp.Δ := by rw [hslot, ← hjt]; exact ht
  obtain ⟨U, hU, hlocks⟩ := deadline_walk_preCut_locks hv hH hq hqa hg hs htime
  have hKeep := (tally_frame_retained r.2 hv y j (Nat.succ_le_of_lt hj) q hq).2
  have hBind : BoundTree q.frame.tree := by
    have hB := boundTree_erase
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
    exact boundTree_iff.mpr fun B hB' C hC => boundTree_iff.mp hB B (hKeep hB') C (hKeep hC)
  obtain hFloor | ⟨-, -, -, hroot, L, hL, -, -, haL, -⟩ := voter_anchor_lock hU hd hΦ hBind
  · exact (hf hFloor).elim
  rw [hlocks] at hL
  by_cases hLs : L.slot = a.slot
  · have hΔ := r.1.ΔAC_pos
    have hgs : g ≤ slotStart r a.slot := hg.trans
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.sub_le _ _)) (by positivity))
    have hhorizon := (hv.in_horizon _ (List.mem_of_getElem? htick)).2
    have hsh : slotStart r a.slot ≤ r.2.horizon := by
      change slotStart r a.slot + r.1.ΔAC ≤ r.2.horizon at hhorizon
      exact (le_add_of_nonneg_right hΔ.le).trans hhorizon
    have : Nonempty V := ⟨y⟩
    have hhead := committeeHonestHalf_iff.mp (committeeHonestHalf_of_healthy_gst hv hH hgs)
      a.slot le_rfl hsh
    obtain ⟨i, hij, p, hp, b, k, hkj, hb, hbs, hkt, hLb, hr⟩ :=
      deadline_sameSlot_lock_support hv hq hqa (hjt ▸ hy) htick hhead hL hLs
    obtain ⟨W, hWV, hWr, hWs⟩ := sameSlot_support_viable_of_prior_read hh hW hb hkj hbs
      (hbs.symm ▸ hkt) hjl hjh hq hqa hy hij hp hr
    obtain ⟨B, hB, hBr⟩ := hroot
    have hWt := hΦ.viableHeads_subset hWV
    have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
    have haR := runExtends_of_tally hv hj hyj hq haL
    have hab := runExtends_in_cast hv hh.1.2 hq hqa (Nat.succ_le_of_lt hj) hyj
      (runExtends_trans haR hLb) ⟨B, hB, hBr⟩ ⟨W, hWt, hWr⟩
    have hbp : b.target.status = .pending := by
      obtain ⟨u, hu, hub, -⟩ := emittedAt_iff.mp hb
      have hkt' := (head_cast_sends hv hu hub).2.1
      obtain ⟨X, hX, hXr, hXs⟩ := early_cast_target_slot hv hu hub (hkt' ▸ (hbs.symm ▸ hkt))
      obtain ⟨D, hD, hDX⟩ := (tally_frame_retained r.2 hv _ k (hkj.trans hj) u hu).2 hX
      exact emitted_target_pending hv hb hD ((congrArg Block.root hDX).trans hXr)
        ((congrArg Block.slot hDX).trans hXs)
    have heq : b.target = ⟨W.root, .pending⟩ := by
      cases hbT : b.target
      rw [hbT] at hWr hbp
      simp only [Node.mk.injEq]
      exact ⟨hWr.symm, hbp⟩
    rw [heq] at hab
    have hslots : ∀ X ∈ q.frame.tree, X.slot ≤ sp.slot q.time :=
      hslot.symm ▸ cast_frame_slot_le hv hq hqa
    obtain ⟨R, hR, -, hready, -⟩ := walkHeadReceipts hv hq hqa hs
    rcases walk_start_or_gate_of_current_witness hA hR hΦ hd hslots hready hB hBr hWV
        (hWs.trans hslot.symm) hab with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inl ⟨L, hL, hLs, haL, hroot⟩

/-- Early casts and deadline casts reduce the warm-window obligation to an older lock on
the actual pre-cut anchor line. -/
theorem walkHeadViable_of_older_anchor {g hi : Time} {s M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hW : FrameWindow r (slotStart r s) hi M top J)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : slotStart r s ≤ evtTime r j)
    (hjh : evtTime r j ≤ hi) (hg : g ≤ slotStart r (a.slot - 1)) (hs : 0 < a.slot) :
    let sp := Family.params (Reads.atCut r y j)
    ∀ A, WalkInput sp q false A →
      let x := (AC.walk sp A q.frame q.time false).2.1
      let H := AC.beacon sp q.frame x
      a.target = AC.present x (H.slot == sp.slot q.time) →
      (∀ aq dq, q.walkDomain = some (aq, dq) → aq ≠ ⟨q.frame.F.root, .pending⟩ →
        ∀ L ∈ (Reads.atCut r y j).node.ac.locks, L.slot ≠ a.slot → Extends q.frame aq L.target →
          (∃ B ∈ q.frame.tree, B.root = aq.root) →
          (dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq)) ∨
            H ∈ q.frame.viableHeads ∨ ∃ C ∈ q.frame.viableHeads,
              C.parent = some H.root ∧ C.slot = sp.slot q.time) →
      H ∈ q.frame.viableHeads ∨ ∃ C ∈ q.frame.viableHeads,
        C.parent = some H.root ∧ C.slot = sp.slot q.time := by
  intro sp A hA x H htarget hOlder
  have hv := hh.1.1
  obtain ⟨-, -, -, hle⟩ := head_cast_sends hv hq hqa
  rcases hle.lt_or_eq with he | hd
  · exact Or.inl (early_cast_walk_beacon_viable hh hW hq hqa hy hjl hjh he A htarget)
  apply walk_beacon_viable_or_gate_of_anchor hh.1
    (horizon_faults_below_intersection hh.2.2.2.1.1) hq hqa hs A hA
  intro aq dq ha hf
  rcases deadline_walk_start_or_older hh hW hq hqa hy hjl hjh hg hs hd ha hf hA with
      ⟨L, hL, hLs, haL, hroot⟩ | h
  · exact hOlder aq dq ha hf L hL hLs haL hroot
  · exact h

/-- **A viable prior-walk witness selects its line at the receiving cast.** This uses the
receiver's receipts, without identifying its walk input with the prior call's replay state. -/
theorem dq_below_priorWalkWitness {g lo hi : Time} {M : Nat} {top : Prop}
    {J W : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g hi)
    (hW : FrameWindow r lo hi M top J)
    {y : V} {i j p : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : lo ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    (hg : g ≤ slotStart r (a.slot - 1)) (hs : 0 < a.slot)
    (hij : i < j) (hp : p < (eventLog r y i).length) (hil : lo ≤ evtTime r i)
    (hclock : evtTime r i ≤ slotStart r (a.slot - 1) + r.1.ΔAC)
    (hWt : W ∈ (fgBeforeCall r y i p).tree) (hWV : (fgBeforeCall r y i p).IsViable W)
    {A : State (Fintype.card V)} (hA : CastState r y j q a A) (hΦ : FrameOK q.frame)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq)) :
    eraseBlock W ∈ q.frame.viableHeads ∧ ∀ x, Extends q.frame x ⟨W.root, .pending⟩ → dq x := by
  obtain ⟨hv, hslot, k, hkj, hk, hkf⟩ := priorWalkWitness_viable_in_cast hh hnet hW
    hq hqa hy hjl hjh hg hs hij hp hil hclock hWt hWV
  refine ⟨hv, voter_domain_below_early_head hh.1.1 hq hqa hs hA hΦ hd hv hslot hkj hk ?_⟩
  dsimp only
  rw [(cast_times hh.1.1 hq hqa hs).1]
  exact hkf

/-- **A fresh FULL split is ready at the cast when its payload was ready at an earlier cut.**
If the caster held the beacon `B₀` with a binding envelope and sample at a cut `k ≤ j` strictly
before the cast's freeze, the cast state keeps the block, envelope and observation receipts with
their first stamps (all at most the cut's time), so the receipt arm of `freshFullReady` holds.
No current-slot proposal (`fullBound`) is used. -/
theorem freshFullReady_of_early_ready (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {A : State (Fintype.card V)} (hA : CastState r y j q a A) {k : Nat} (hkj : k ≤ j)
    (hkf : r.2.cutTime k <
      freeze (Family.params (Reads.atCut r y j)) ((Family.params (Reads.atCut r y j)).slot q.time))
    {B₀ : Beacon (Fintype.card V)} (hB₀ : B₀ ∈ (Reads.atCut r y k).node.fg.tree)
    (hrdy : ReadyPayload B₀ (Reads.atCut r y k).node.ac.holds
      (Reads.atCut r y k).node.ac.sampled id) :
    let sp := Family.params (Reads.atCut r y j)
    (∀ B ∈ q.frame.tree, B.root = B₀.root → ReadyPayload B A.holds A.sampled id) ∧
    A.targetStamp ⟨B₀.root, .full⟩ < ETime.of (freeze sp (sp.slot q.time)) ∧
    AC.freshFullReady sp A q.frame (sp.slot q.time) ⟨B₀.root, .full⟩ := by
  intro sp
  have hc := castState_iff.mp hA
  obtain ⟨hKeep, hEnv, hObs⟩ := hc.1.2
  have hUniq := hc.2.2.2.2.2.2.2.2.2.2.1
  have hjl := (head_cast_sends hv hq ha).1.2.1
  have hkl : k ≤ r.2.events.length := hkj.trans hjl.le
  obtain ⟨w, hwt, hw⟩ := block_entry_of_early_cut hv hjl hkj hB₀
  have hAw : (eraseBlock B₀, w) ∈ A.blocks := by
    rcases hKeep _ hw with h | h
    · exact h
    · rwa [Family.blocks_erased hv y j _ hw] at h
  obtain ⟨P, ⟨u, hu⟩, hPb, τ, hτ⟩ := hrdy
  obtain ⟨m, hm, hmu, -⟩ := envelope_receipt_cut r.2 hv y hkl hu
  have hmk := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono m k hm hkl
  change r.2.cutTime m ≤ r.2.cutTime k at hmk
  rw [hmu] at hmk
  have hτk : τ ≤ r.2.cutTime k := sample_time_le_cut r.2 hv y hkl hτ
  have hPu := hEnv _ (envelope_mono r.2 hv y hkj hjl.le hu)
  have hPτ := hObs _ (samples_mono r.2 y hkj hτ)
  have hPb' : P.Binds (eraseBlock B₀) id := hPb
  refine ⟨?_, ?_, ?_⟩
  · intro C hC hCr
    rw [hUniq _ w hAw C hC hCr]
    exact ⟨P, ⟨u, hPu⟩, hPb', τ, hPτ⟩
  · simp only [State.targetStamp, ↓reduceIte, max_lt_iff]
    exact ⟨stamp_lt_of_entry hAw rfl (hwt.trans_lt hkf),
      stamp_lt_of_entry hPu ⟨eraseBlock B₀, w, hAw, rfl, hPb'⟩ (hmk.trans_lt hkf)⟩
  intro C hC _ hCx
  have hCe : C = eraseBlock B₀ := hUniq _ w hAw C hC (congrArg Node.root hCx).symm
  subst hCe
  obtain ⟨h0, h1, h2, h3⟩ := hPb
  right
  refine ⟨⟨(eraseBlock B₀, w), hAw, rfl, hwt.trans_lt hkf⟩,
    (P, u), hPu, ⟨h0, h1, h2, h3⟩, hmk.trans_lt hkf,
    (⟨P.slot, P.root, P.payload⟩, τ), hPτ, ?_, hτk.trans_lt hkf⟩
  change (⟨P.slot, P.root, P.payload⟩ : PayloadId) = ⟨B₀.slot, B₀.root, B₀.acPayload.bid.digest⟩
  rw [h1, h2, ← h3]
  rfl

/-- **The prior call's FULL clip node gives fresh FULL readiness at the cast.** A FULL node
`⟨X, FULL⟩` in the domain of an earlier walk over `(oA, oΦ)` has a ready payload in `oA`; when
`oA`'s envelopes and observations are held at a cut `k ≤ j` before the cast's freeze and the
domain's beacon is held there (same root, slot and bid), `freshFullReady_of_early_ready` applies.
This covers the equal-root FULL clip; a strict FULL-binding child held at cut `k` gives the same
readiness through `full_parent_ready`. -/
theorem freshFullReady_of_prior_domain (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {A : State (Fintype.card V)} (hA : CastState r y j q a A) {k : Nat} (hkj : k ≤ j)
    (hkf : r.2.cutTime k <
      freeze (Family.params (Reads.atCut r y j)) ((Family.params (Reads.atCut r y j)).slot q.time))
    {i : Nat} {oA : State (Fintype.card V)} {oΦ : Frame (Fintype.card V)}
    {S : Set (Beacon (Fintype.card V))} {X : Nat}
    (hdom : AC.domain (Family.params (Reads.atCut r y i)) oA oΦ S ⟨X, .full⟩)
    (hE : oA.envelopes ⊆ (Reads.atCut r y k).node.ac.envelopes)
    (hO : oA.observations ⊆ (Reads.atCut r y k).node.ac.observations)
    (hΦk : ∀ D ∈ S, ∃ D₀ ∈ (Reads.atCut r y k).node.fg.tree,
      D₀.root = D.root ∧ D₀.slot = D.slot ∧ D₀.acPayload.bid = D.acPayload.bid) :
    let sp := Family.params (Reads.atCut r y j)
    (∀ B ∈ q.frame.tree, B.root = X → ReadyPayload B A.holds A.sampled id) ∧
    A.targetStamp ⟨X, .full⟩ < ETime.of (freeze sp (sp.slot q.time)) ∧
    AC.freshFullReady sp A q.frame (sp.slot q.time) ⟨X, .full⟩ := by
  obtain ⟨D, hD, hDr, hcase⟩ := hdom
  rcases hcase with h | ⟨hready, -⟩
  · cases h
  obtain ⟨P, ⟨u, hu⟩, ⟨hb1, hb2, hb3, hb4⟩, τ, hτ⟩ := hready rfl
  obtain ⟨D₀, hD₀, hr, hs, hbid⟩ := hΦk D hD.1
  have h := freshFullReady_of_early_ready hv hq ha hA hkj hkf hD₀
    ⟨P, ⟨u, hE hu⟩, ⟨hb1.trans (by rw [hbid]), hb2.trans hs.symm, hb3.trans hr.symm,
      hb4.trans (by rw [hbid])⟩, τ, hO hτ⟩
  have hDX : D.root = X := hDr
  rwa [hr, hDX] at h

end FreshFull

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A preceding-batch optimistic writer has an honest counted HEAD in the served window. -/
theorem preceding_optimistic_support {g hi : Time} {s : Nat} (hh : HealthyRun r g)
    (hslack : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hjl : slotStart r (s + 1) ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    {L : Lock} {i : Nat} {p : Tally (Fintype.card V)} {x : Node} (hij : i < j)
    (hw : WrittenBy r L (j + 1) y i p x) (hopt : p.kind = .optimistic)
    (hfast : L.fast = true) (hLs : L.slot + 1 = a.slot) :
    ∃ b k, k < j ∧ EmittedAt r b k ∧ b.slot = L.slot ∧ RunExtends r L.target b.target ∧
      g ≤ slotStart r b.slot ∧ slotStart r s ≤ evtTime r k ∧ evtTime r k ≤ hi := by
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  have hΔ' : 0 ≤ 4 * r.1.ΔAC := by positivity
  have hbound := (head_cast_sends hv hq hqa).2.2.2
  have hfloor : s ≤ L.slot := by
    by_contra! h
    have h' : (a.slot : Int) + 1 ≤ ((s + 1 : Nat) : Int) := by omega
    have hm := mul_le_mul_of_nonneg_left h' hΔ'
    rw [mul_add, mul_one] at hm
    change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) ≤ evtTime r j at hjl
    linarith only [hm, hjl, hbound, hΔ]
  have hsl : slotStart r s ≤ slotStart r L.slot :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hfloor) hΔ'
  have hg : g ≤ slotStart r L.slot := (le_max_left g 0).trans (by linarith only [hslack, hsl, hΔ])
  let _ : Nonempty V := ⟨y⟩
  obtain ⟨-, hi, -, -, -, -, -, -⟩ := writtenBy_iff.mp hw
  have hit : evtTime r i ≤ r.2.horizon := by
    rw [Family.evtTime_of (List.getElem?_eq_getElem hi)]
    exact (hv.in_horizon _ (List.getElem_mem hi)).2
  have hLhi := (slotStart_le_of_writtenBy hv hw).trans hit
  have hhalf := committeeHonestHalf_iff.mp (committeeHonestHalf_of_healthy_gst hv hh.2.2 hg)
    L.slot le_rfl hLhi
  obtain ⟨b, k, hki, hb, hbs, hLb, -⟩ := fastWriter_countedBallot hv hw
    (fastWriter_iff.mpr fun hr => by rw [hopt] at hr; cases hr) hfast hhalf
  have hkj := hki.trans_lt hij
  have hj := (head_cast_sends hv hq hqa).1.2.1
  exact ⟨b, k, hkj, hb, hbs, hLb, hbs ▸ hg,
    hsl.trans (hbs ▸ (emittedAt_time hv hb).1), (Family.evtTime_le_evtTime hv hkj.le hj).trans hjh⟩

/-- A strict supporting beacon supplies a selected binding line for the receiving anchor. -/
theorem deadline_start_of_strict_support {g hi : Time} {s M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g hi)
    (hWindow : FrameWindow r (slotStart r s) hi M top J)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : slotStart r s ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    {b : HeadVote (Fintype.card V)} {k : Nat} (hb : EmittedAt r b k) (hbs : b.slot < a.slot)
    (hg : g ≤ slotStart r b.slot) (hkl : slotStart r s ≤ evtTime r k) (hkh : evtTime r k ≤ hi)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq))
    (hroot : ∃ B ∈ q.frame.tree, B.root = aq.root)
    (hab : RunExtends r aq b.target) (hne : aq.root ≠ b.target.root) :
    dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq) := by
  have hv := hh.1.1
  have hkey := emitted_signer_key hv hq hqa
  have ha : EmittedAt r a j := emittedAt_iff.mpr ⟨q, hkey.symm ▸ hq, hqa, hkey.symm ▸ hy⟩
  have hq' := hkey.symm ▸ hq
  obtain ⟨p, hp, W, hWt, hWV, hW⟩ :=
    cast_binding_witness_of_strict_support hh hWindow hb hkl hkh hab hne
  obtain ⟨B, hB, hBr⟩ := hroot
  have hsplit : Extends q.frame ⟨aq.root, .pending⟩ aq := by
    have h := split_extends (Φ := q.frame) hB .pending aq.status (fun h => (h rfl).elim)
    rwa [hBr] at h
  have hyj : r.2.point.HonestAt y (evtTime r j) := (head_cast_sends hv hq hqa).2.1 ▸ hy
  have hsplit' := runExtends_of_tally hv (emittedAt_lt_length hv ha) hyj hq hsplit
  have hroot' : ∃ B ∈ q.frame.tree, B.root = (⟨aq.root, .pending⟩ : Node).root := ⟨B, hB, hBr⟩
  exact ⟨castDomain_status_of_binding_witness hh hnet hWindow hb ha hbs hg hjh hkl hkh hjl hjh
      hp hWt hWV hq' hqa hroot' (runExtends_trans hsplit' hW) hd,
    Or.inr (castDomain_status_of_binding_witness hh hnet hWindow hb ha hbs hg hjh hkl hkh hjl hjh
      hp hWt hWV hq' hqa ⟨B, hB, hBr⟩ hW hd)⟩

/-- A PENDING anchor at the supporter's root needs only a viable beacon continuation,
regardless of the status the supporting ballot presented there. -/
theorem deadline_start_of_pending_support {g hi : Time} {s M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g hi)
    (hWindow : FrameWindow r (slotStart r s) hi M top J)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : slotStart r s ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    {b : HeadVote (Fintype.card V)} {k : Nat} (hb : EmittedAt r b k) (hbs : b.slot < a.slot)
    (hg : g ≤ slotStart r b.slot) (hkl : slotStart r s ≤ evtTime r k) (hkh : evtTime r k ≤ hi)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq))
    (hroot : ∃ B ∈ q.frame.tree, B.root = aq.root)
    (hr : aq.root = b.target.root) (hst : aq.status = .pending) :
    dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq) := by
  have hv := hh.1.1
  have hkey := emitted_signer_key hv hq hqa
  have ha : EmittedAt r a j := emittedAt_iff.mpr ⟨q, hkey.symm ▸ hq, hqa, hkey.symm ▸ hy⟩
  obtain ⟨p, hp, hpb, hhon⟩ := emittedAt_iff.mp hb
  have htime := (head_cast_sends hv hp hpb).2.1
  have hk := emittedAt_lt_length hv hb
  obtain ⟨Q, hQ, hQr⟩ := emitted_target_held hv hp hpb
  have hHon : r.2.point.HonestAt (r.2.key b.signer) (evtTime r k) := htime ▸ hhon
  have hQ' := store_subset_honestBlocks hv (Nat.succ_le_of_lt hk) hHon hQ
  obtain ⟨i, hi, W, hWt, hWV, hQW⟩ := emitted_target_viable_descendant hWindow hh.1 hb
    hHon hkl hkh (horizon_faults_below_intersection hh.2.2.2.1.1) hQ' hQr
  have hpath := runExtends_pending_of_anc (honestChildBinds hv hh.1.2) hQ' hQW .pending
  rw [hQr, ← hr] at hpath
  have hroot' : ∃ B ∈ q.frame.tree, B.root = (⟨aq.root, .pending⟩ : Node).root := hroot
  exact ⟨castDomain_status_of_binding_witness hh hnet hWindow hb ha hbs hg hjh hkl hkh hjl hjh
    hi hWt hWV (hkey.symm ▸ hq) hqa hroot' hpath hd, Or.inl hst⟩

end Consensus.EpbsGoldilocks

end
