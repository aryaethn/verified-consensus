module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WildcardLead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastViewCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice

/-! # The recorded deadline walk follows the proposer's prefix

A supported cover of the proposer anchor supplies the scores of every child and split on the
way to it. This works for an honest majority or for a relayed quorum counting equivocations. -/

public section

namespace Consensus.EpbsGoldilocks

variable {sp : Goldilocks.AC.ACParams}

open Classical in
/-- A strict score lead determines a split whenever the winning side is eligible. At the
immediate parent no PTC tie break is needed. -/
private theorem chooseStatus_of_prefix_scores {Φ : Frame sp.n} {H : Declaration sp.n Node}
    {a : Node} {s : Nat} {B : Beacon sp.n} {P : PtcCount sp.n} {d : Node → Prop}
    {held : Envelope sp.n → Prop} {st : Status} (hs : B.slot < s) (hst : st ≠ .pending)
    (hd : d ⟨B.root, st⟩)
    (hReady : st = .full → FullHeld held id B)
    (hMaj : H.participants.card < 2 * H.score (Extends Φ ⟨B.root, st⟩) true)
    (hLead : ∀ t : Status, t ≠ .pending → t ≠ st →
      H.score (Extends Φ ⟨B.root, t⟩) true < H.score (Extends Φ ⟨B.root, st⟩) true) :
    chooseStatus Φ a s B H P d held id = st := by
  have hn := Nat.not_le.mpr hs
  cases st with
  | pending => exact (hst rfl).elim
  | full =>
    have hlt := hLead .empty (by decide) (by decide)
    by_cases hFresh : s = B.slot + 1
    · simp [chooseStatus, hFresh, hd, hReady rfl, hlt]
    · simp [chooseStatus, hn, hFresh, ForkChoice.olderStatus, hd, hMaj, hlt.le]
  | empty =>
    have hlt := hLead .full (by decide) (by decide)
    by_cases hFresh : s = B.slot + 1
    · simp [chooseStatus, hFresh, hd, Nat.not_lt_of_ge hlt.le, Nat.ne_of_gt hlt]
    · simp [chooseStatus, hn, hFresh, ForkChoice.olderStatus, hd, Nat.not_le_of_lt hlt]

open Classical in
/-- The status, child and end callbacks for a covered proposer anchor. The domain premises
refer only to the status nodes which the callbacks ask the cast to select. -/
theorem deadline_prefix_of_cover {q : Tally sp.n} {A : State sp.n} {ap aq : Node}
    {dq : Node → Prop} (hRoot : Set.InjOn Goldilocks.Block.root q.frame.tree)
    (S E : Finset (Fin sp.n))
    (hS : ∀ k ∈ S, k ∈ q.heads.participants ∧
      (1 < (q.heads.held.filter fun a => a.signer = k).card ∨
        ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧ Extends q.frame ap a.target))
    (hE : ∀ k ∈ S, 1 < (q.heads.held.filter fun a => a.signer = k).card → k ∈ E)
    (hCount : q.heads.participants.card + E.card < 2 * S.card)
    (hDomain : ∀ B ∈ q.frame.tree, ∀ st : Status, st ≠ .pending →
      Extends q.frame ⟨B.root, st⟩ ap →
      B.slot < sp.slot q.time ∧ dq ⟨B.root, st⟩ ∧ (st = .full → FullHeld A.holds id B)) :
    (∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) B q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = st) ∧
    (∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ ap →
      let score (D : Beacon sp.n) := q.heads.score (Extends q.frame ⟨D.root, .pending⟩) true
      (B ∉ q.frame.viableHeads ∨ C.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score C) ∧
      ∀ D ∈ q.frame.tree, ChildBinds B D st → D ≠ C → score D < score C) ∧
    (∀ B ∈ q.frame.tree, ap.root = B.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) B q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = ap.status) := by
  have hSP : S ⊆ q.heads.participants := fun k hk => (hS k hk).1
  have hBad : (q.heads.participants.filter fun k => k ∉ S ∨
      1 < (q.heads.held.filter fun a => a.signer = k).card).card < S.card := by
    have hSub : (q.heads.participants.filter fun k => k ∉ S ∨
        1 < (q.heads.held.filter fun a => a.signer = k).card) ⊆ (q.heads.participants \ S) ∪ E := by
      intro k hk
      obtain ⟨hp, hb⟩ := Finset.mem_filter.mp hk
      by_cases hkS : k ∈ S
      · exact Finset.mem_union_right _ (hE k hkS (hb.resolve_left (not_not.mpr hkS)))
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hkS⟩)
    have h₁ := Finset.card_le_card hSub
    have h₂ := Finset.card_union_le (q.heads.participants \ S) E
    have h₃ := Finset.card_sdiff_add_card_eq_card hSP
    omega
  have status B (hB : B ∈ q.frame.tree) st (hst : st ≠ .pending)
      (hBA : Extends q.frame ⟨B.root, st⟩ ap) :
      chooseStatus q.frame aq (sp.slot q.time) B q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = st := by
    obtain ⟨hs, hd, hr⟩ := hDomain B hB st hst hBA
    have hScore := (AC.score_bounds_cover (sp := sp) hRoot S hS).1 hBA
    refine chooseStatus_of_prefix_scores hs hst hd hr (by omega) fun t ht hne => ?_
    have hOff : ¬ Extends q.frame ⟨B.root, t⟩ ap := fun h =>
      hne (split_exclusive hRoot hB ht h hBA hst)
    have hOff' : ¬ Extends q.frame ap ⟨B.root, t⟩ := fun h =>
      hne (split_exclusive hRoot hB ht .refl (hBA.trans h) hst)
    have hUpper := (AC.score_bounds_cover (sp := sp) hRoot S hS).2 hOff hOff'
    exact (hUpper.trans_lt (by convert hBad)).trans_le hScore
  refine ⟨?_, ?_, ?_⟩
  · intro B C st hB hC hBind _ hCA
    have hBC : Extends q.frame ⟨B.root, st⟩ ⟨C.root, .pending⟩ :=
      .single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hBind⟩⟩
    exact status B hB st (fun h => by rw [h] at hBind; exact hBind.2.2) (hBC.trans hCA)
  · intro B C st hB hC hBind _ hCA
    obtain ⟨hg, hb⟩ := AC.covered_child_leads hRoot S E hS hE hCount hB hC hBind hCA
    exact ⟨Or.inr (Or.inr hg), hb⟩
  · intro B hB hr hst
    have he : (⟨B.root, ap.status⟩ : Node) = ap := by cases ap; simp_all
    exact status B hB ap.status hst (he ▸ .refl)

/-- A viable current proposal above the proposer anchor supplies the split eligibility in
`deadline_prefix_of_cover` from the readiness of the proposal line. -/
theorem deadline_prefix_domain {q : Tally sp.n} {A : State sp.n} {ap aq : Node} {dq : Node → Prop}
    (hA : WalkInput sp q false A) (hd : q.walkDomain = some (aq, dq))
    (hFrame : Goldilocks.FrameOK q.frame) (hBound : BoundTree q.frame.tree) {Q : Beacon sp.n}
    (hQ : AC.uniqueProposal sp A q.frame (sp.slot q.time) Q) (hV : Q ∈ q.frame.viableHeads)
    (hLine : Extends q.frame ap ⟨Q.root, .pending⟩)
    (hReady : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload B A.holds A.sampled id) :
    ∀ B ∈ q.frame.tree, ∀ st : Status, st ≠ .pending → Extends q.frame ⟨B.root, st⟩ ap →
      B.slot < sp.slot q.time ∧ dq ⟨B.root, st⟩ ∧ (st = .full → FullHeld A.holds id B) := by
  intro B hB st hst hBA
  have hBQ := hBA.trans hLine
  have hSlot : B.slot < Q.slot := by
    rcases root_or_slot_lt hFrame.coherent.1 hBQ hB rfl with ⟨_, he | he⟩ | ⟨C, hC, hr, hlt⟩
    · exact (hst he).elim
    · exact (hst (congrArg Node.status he)).elim
    · exact (hFrame.coherent.1 hC hQ.1 hr) ▸ hlt
  refine ⟨hSlot.trans_eq hQ.2.1, ?_, ?_⟩
  · exact cast_domain_of_proposal_line hA hd hFrame.finite hFrame.coherent.1 hFrame.rooted.1
      hQ hReady ⟨Q, hV, hQ.1, .refl, Or.inr ⟨Q, hQ.1, hQ.2.1, .refl⟩⟩ _
      (anchored_of_bound hFrame.rooted.2 hBound ⟨B, hB, rfl⟩) hBQ
  · intro h
    obtain ⟨P, hP, hBind, -⟩ := hReady B hB (h ▸ hBQ)
    exact ⟨P, hP, hBind⟩

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- The previous committee is a cover of a frame node carried by all its honest HEADs, under
network service to `z ≤ horizon` in a Healthy run. -/
theorem deadline_prefix_honest_cover_of_service (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} {k j : Nat}
    (hHl : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) {y : V} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hy : r.2.point.HonestAt y q.time) (hSlot : h.slot = k + 1)
    (hGST : g ≤ slotStart r (k - 1)) (hk : 1 ≤ k) (hz : slotStart r k + 3 * r.1.ΔAC ≤ z)
    {A : State (Fintype.card V)} (hCS : CastState r y j q h A) {ap : Node}
    (hap : ∃ B ∈ q.frame.tree, B.root = ap.root)
    (hCarry : ∀ a e, EmittedAt r a e → a.slot = k →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → RunExtends r ap a.target) :
    ∃ S : Finset (Fin (Fintype.card V)), q.heads.participants.card < 2 * S.card ∧
      ∀ i ∈ S, i ∈ q.heads.participants ∧
        ∃ a ∈ q.heads.held, a.signer = i ∧ a ∈ q.heads.support ∧ Extends q.frame ap a.target ∧
          ∀ a' ∈ q.heads.held, a'.signer = i → a' = a := by
  obtain ⟨-, hKind, hTime, -, -, -, hWI, -⟩ := castState_iff.mp hCS
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have ht : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, hev] using het
  have hHon := ht.symm ▸ hy
  obtain ⟨q', hq', -, hs, -⟩ :=
    walk_head_fields (sp := Family.params (Reads.atCut r y j)) A q.frame q.time
  rw [hWI] at hq'
  have hqSlot : q.slot = k := by
    have he := congrArg Tally.slot (Option.some.inj hq')
    change q.slot = q'.slot at he
    omega
  have hRoot := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  obtain ⟨B, hB, hBr⟩ := hap
  have hAbove a e (ha : EmittedAt r a e) (has : a.slot = k)
      (hah : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon) :
      ∃ R ∈ q.frame.tree, ∀ R₀ ∈ HonestBlocks r, R₀.root = R.root →
        ∀ T ∈ HonestBlocks r, T.root = a.target.root → Goldilocks.Anc (HonestBlocks r) R₀ T := by
    refine ⟨B, hB, fun R hR hr T hT ht' => ?_⟩
    obtain ⟨F, -, hPath⟩ := runExtends_iff.mp (hCarry a e ha has hah)
    have hStart : (⟨R.root, ap.status⟩ : Node) = ap := by rw [hr, hBr]
    rw [← hStart] at hPath
    obtain ⟨T', hT', hr', hRT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hRoot hR hPath
    exact (hRoot hT' hT (hr'.trans ht'.symm)) ▸ hRT
  obtain ⟨S, hS, hCount, -, hVotes⟩ := castViewMajority_above_of_service hv hnc hHl hnet
    (honest_seat_casts hv hzH hHl.2.1.2) y j q k hj hHon hq hKind hqSlot
    hk hGST hz hh hAbove (fun _ _ ha _ _ _ hT hr => emitted_target_shape hv hnc ha hT hr)
  obtain ⟨st, hr, -, hSub, hf⟩ :=
    castFrameStore_iff.mp (castFrameStore_of_run hv) y j q h hq hh hHon
  refine ⟨S, hCount, fun i hi => ⟨hS hi, ?_⟩⟩
  obtain ⟨-, haH, a, ha, hai, has, hSup, hOne, ⟨T, hT, hTr⟩, e, -, hEm⟩ := hVotes i hi
  refine ⟨a, ha, hai, hSup, ?_, hOne⟩
  rw [hf] at hB hT ⊢
  exact frame_extends_of_runExtends hRoot hr hSub ⟨B, hB, hBr⟩ ⟨T, hT, hTr⟩
    (hCarry a e hEm has (hai ▸ haH))

open Classical in
/-- The previous committee is a cover of a frame node carried by all its honest HEADs
(`deadline_prefix_honest_cover_of_service` in a drained run). -/
theorem deadline_prefix_honest_cover (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u k j : Nat}
    (hD : DrainedAt ep r g aR u z) {y : V} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hy : r.2.point.HonestAt y q.time) (hSlot : h.slot = k + 1)
    (hGST : g ≤ slotStart r (k - 1)) (hk : 1 ≤ k) (hz : slotStart r k + 3 * r.1.ΔAC ≤ z)
    {A : State (Fintype.card V)} (hCS : CastState r y j q h A) {ap : Node}
    (hap : ∃ B ∈ q.frame.tree, B.root = ap.root)
    (hCarry : ∀ a e, EmittedAt r a e → a.slot = k →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → RunExtends r ap a.target) :
    ∃ S : Finset (Fin (Fintype.card V)), q.heads.participants.card < 2 * S.card ∧
      ∀ i ∈ S, i ∈ q.heads.participants ∧
        ∃ a ∈ q.heads.held, a.signer = i ∧ a ∈ q.heads.support ∧ Extends q.frame ap a.target ∧
          ∀ a' ∈ q.heads.held, a'.signer = i → a' = a :=
  deadline_prefix_honest_cover_of_service hv hnc hD.2.2.1 hD.2.2.2.1.1 hD.2.2.2.2.2 hq hh hy hSlot
    hGST hk hz hCS hap hCarry

end Consensus.EpbsGoldilocks

end
