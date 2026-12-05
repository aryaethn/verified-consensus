module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusFirst
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The voter cover at the cast

`CastVoterCover` (JointCarry.lean): at the state `A` the emitting `tryHead` of a later honest
HEAD reads, a set `S` of at least half the committee, each member equivocating or holding a
resolved ballot above the lock's block `b`, outnumbering the participants outside `S`. Stock
Goldilocks' transfers supply it: the next transfer from the previous slot's honest votes
(Goldilocks/Lemmas/Growing/AC/Next.lean:18-34), the first transfer from the lock's own write
(Transfer.lean:112-139).

* Next transfer (`a.slot - 1 > l.slot`): `S` is the seats of committee `a.slot - 1` honest at
  the horizon, more than half of it (`CommitteeHonestHalf`). Each casts a ballot of slot
  `a.slot - 1` (`honest_seat_casts`), above the lock (the induction hypothesis `hprior`), pooled
  and resolved at the cast before the freeze (`RelayedHeads`, `RelayedResolved`), so held and
  supported in the cast's views (`honest_votes_in_early_view`); honest seats emit once, and every
  held ballot of an honest seat was emitted, so none equivocates; every participant is a seat. -/

set_option linter.style.longFile 1600

public section

namespace Consensus.EpbsGoldilocks

open Family FGProjection.RunCuts

/-! ### The cast views -/

section Views

open Goldilocks.AC (ACParams ETime)

variable {n : Nat} {α : Type}

/-- The declaration merge only adds held and supported ballots. -/
private theorem merge_mono (base : Declaration n α) (slot : Nat) (decls : List (Declaration n α))
    (va res : Ballot n α → Prop) :
    base.held ⊆ (base.merge slot decls va res).held ∧
      base.support ⊆ (base.merge slot decls va res).support := by
  classical
  unfold Declaration.merge
  apply List.foldlRecOn (motive := fun d : Declaration n α =>
    base.held ⊆ d.held ∧ base.support ⊆ d.support)
  · exact ⟨fun _ h => h, fun _ h => h⟩
  · intro d hd _ _
    exact ⟨fun _ h => Finset.mem_union_left _ (hd.1 h),
      fun _ h => Finset.mem_union_left _ (hd.2 h)⟩

/-- Every held ballot of the merge is of the merge's slot or held by the base. -/
private theorem merge_held {base : Declaration n α} {slot : Nat} {decls : List (Declaration n α)}
    {va res : Ballot n α → Prop} {c : Ballot n α} (hc : c ∈ (base.merge slot decls va res).held) :
    c ∈ base.held ∨ (c.slot = slot ∧ va c) := by
  classical
  revert hc
  unfold Declaration.merge
  apply List.foldlRecOn (motive := fun d : Declaration n α =>
    c ∈ d.held → c ∈ base.held ∨ (c.slot = slot ∧ va c))
  · exact Or.inl
  · intro d hd e _ h
    simp only [Finset.mem_union, Finset.mem_filter] at h
    rcases h with h | h
    · exact hd h
    · exact Or.inr h.2

variable {sp : ACParams}

/-- The held ballots of a voter's views, at a slot `s ≠ 0`: of slot `s - 1`, and pooled or
counted with a pooled pair. -/
theorem views_held_slot {A : State sp.n} {Φ : Frame sp.n} {t : Time} {c : HeadVote sp.n}
    (hc : c ∈ (AC.views sp A Φ t false).held) :
    c.slot = sp.slot t - 1 ∧ ((∃ u, (c, u) ∈ A.heads) ∨ A.heads.counts c) := by
  classical
  unfold AC.views at hc
  dsimp only at hc
  by_cases hz : sp.slot t = 0
  · simp only [hz, ↓reduceDIte, Finset.notMem_empty] at hc
  simp only [hz, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hc
  rcases merge_held hc with h | ⟨hs, hcount⟩
  · unfold State.headView Pool.read at h
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at h
    obtain ⟨⟨c', u⟩, ⟨hu, hd⟩, rfl⟩ := h
    exact ⟨(of_decide_eq_true hd).1, Or.inl ⟨u, hu⟩⟩
  · exact ⟨hs, Or.inr hcount⟩

/-- A ballot pooled before the freeze, with its target resolved before it, is held and
supported in the voter's views. -/
theorem views_of_frozen {A : State sp.n} {Φ : Frame sp.n} {t : Time} {c : HeadVote sp.n}
    (hz : sp.slot t ≠ 0)
    (hs : c.slot = sp.slot t - 1)
    (hVote : ∃ u < Goldilocks.AC.freeze sp (sp.slot t), (c, u) ∈ A.heads)
    (hRoot : ∃ B ∈ Φ.tree, B.root = c.target.root ∧ B.slot ≤ c.slot ∧
      (B.slot = c.slot → c.target.status = .pending))
    (hBlock : ∃ B u, (B, u) ∈ A.blocks ∧ B.root = c.target.root ∧
      u < Goldilocks.AC.freeze sp (sp.slot t))
    (hFull : c.target.status = .full → ∃ P p B u, (P, p) ∈ A.envelopes ∧
      p < Goldilocks.AC.freeze sp (sp.slot t) ∧ (B, u) ∈ A.blocks ∧ B.root = c.target.root ∧
      P.Binds B id) :
    c ∈ (AC.views sp A Φ t false).held ∧ c ∈ (AC.views sp A Φ t false).support := by
  classical
  have hsu := honest_votes_in_early_view hs hVote hRoot hBlock hFull
  have hhe : c ∈ (A.headView Φ (sp.slot t - 1)
      (ETime.of (Goldilocks.AC.freeze sp (sp.slot t)))).held := by
    unfold State.headView Pool.read at hsu ⊢
    exact (Finset.mem_filter.mp hsu).1
  unfold AC.views
  simp only [hz, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  exact ⟨(merge_mono _ _ _ _ _).1 hhe, (merge_mono _ _ _ _ _).2 hsu⟩

/-- A ballot pooled before the freeze is held in the voter's views. -/
theorem views_held_of_frozen {A : State sp.n} {Φ : Frame sp.n} {t : Time} {c : HeadVote sp.n}
    (hz : sp.slot t ≠ 0) (hs : c.slot = sp.slot t - 1)
    (hVote : ∃ u < Goldilocks.AC.freeze sp (sp.slot t), (c, u) ∈ A.heads) :
    c ∈ (AC.views sp A Φ t false).held := by
  classical
  obtain ⟨u, hu, hm⟩ := hVote
  have hhe : c ∈ (A.headView Φ (sp.slot t - 1)
      (ETime.of (Goldilocks.AC.freeze sp (sp.slot t)))).held := by
    unfold State.headView Pool.read
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨(c, u), ⟨hm, decide_eq_true ⟨hs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hu)⟩⟩,
      rfl⟩
  unfold AC.views
  simp only [hz, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  exact (merge_mono _ _ _ _ _).1 hhe

end Views

/-! ### The run -/

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Ancestry among the held blocks, down to a block of a reachable store of held blocks, is
store ancestry (`store_anc_of_held_anc`, for any such store). -/
private theorem store_anc_of_held_anc' (hcoh : Goldilocks.Coherent (HeldBlocks r))
    {L : Family.Local ep (Model.pubOf r.1)}
    {st : Goldilocks.Store (params L).toParams (epbsAC (params L)).Payload}
    (hr : st.Reachable (epbsAC (params L)).genesisPayload) (hsub : st.tree ⊆ HeldBlocks r)
    {X Y : Beacon (Fintype.card V)} (h : Goldilocks.Anc (HeldBlocks r) X Y) (hY : Y ∈ st.tree) :
    st.Anc X Y := by
  induction h with
  | refl => exact .refl
  | tail _ hYC ih =>
    rcases ((Goldilocks.Store.accepted_tree _ _ _ _ hr).2.2.2 _ hY).cases_tail with
      hg | ⟨Z, -, hZ⟩
    · exact absurd hYC.2.2 (by rw [hg]; simp [Goldilocks.Params.genesisBlock])
    · obtain rfl : Z = _ := hcoh.1 (hsub hZ.1) hYC.1 (Option.some.inj (hZ.2.2.symm.trans hYC.2.2))
      exact (ih hZ.1).tail hZ

/-- **An honest HEAD's target shape** (`emitted_target_slot_le`, `emitted_target_pending`, C-rows'
TargetSlot.lean): every honest block of its target root is of its slot or earlier, and of its
slot only for a PENDING target. -/
theorem emitted_target_shape (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    {T : Beacon (Fintype.card V)} (hT : T ∈ HonestBlocks r) (hTr : T.root = c.target.root) :
    T.slot ≤ c.slot ∧ (T.slot = c.slot → c.target.status = .pending) := by
  have hcoh := heldBlocks_coherent hv hnc
  obtain ⟨T', hT', hT'r, hT's⟩ := emitted_target_slot_le hv hc
  obtain ⟨Q, hQ, hQa, hQh⟩ := emittedAt_iff.mp hc
  have hjl := emittedAt_lt_length hv hc
  have hcut : r.2.cutTime (j + 1) = Q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hQ hQa
    simp only [Model.Run.cutTime, hev]; exact het
  have hT'H := store_subset_honestBlocks hv (z := r.2.key c.signer) (k := j + 1) hjl
    (hcut ▸ hQh) hT'
  obtain rfl : T' = T := hcoh.1 (honestBlocks_subset_held hT'H) (honestBlocks_subset_held hT)
    (hT'r.trans hTr.symm)
  exact ⟨hT's, fun hs => emitted_target_pending hv hc hT' hT'r hs⟩

/-- **The cast store, at the lock's block.** The cast frame is the erasure of a reachable bound
store `st` of honest blocks that extends the voter's store at the cut, and a frame block `b` with
the root of an honest block `P` is `P`'s erasure, with `P` in `st` above its root; so the voter's
finalized block at the cut is an honest ancestor of `P`. -/
theorem castStore_facts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {a : HeadVote (Fintype.card V)} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) {b : Beacon (Fintype.card V)}
    (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    ∃ st : Goldilocks.Store (params (Reads.atCut r (r.2.key a.signer) j)).toParams
        (epbsAC (params (Reads.atCut r (r.2.key a.signer) j))).Payload,
      q.frame = eraseFrame st.toFrame ∧ st.tree ⊆ HonestBlocks r ∧
      st.Reachable (epbsAC (params (Reads.atCut r (r.2.key a.signer) j))).genesisPayload ∧
      BoundTree st.tree ∧ P ∈ st.tree ∧ st.Anc st.F P ∧ b = eraseBlock P ∧
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P ∧
      ∀ ρ X, (Reads.atCut r (r.2.key a.signer) j).node.fg.blocks ρ = some X →
        st.blocks ρ = some X := by
  obtain ⟨-, -, -, hfa⟩ := mem_talliesAt hv hq hqa
  obtain ⟨st, hst, hT, hA, hσ, hρ⟩ := frameAbove_iff.mp hfa
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hjl : j < r.2.events.length := by
    obtain ⟨ev, hev, -⟩ := cast_event r hv hq hqa
    exact (List.getElem?_eq_some_iff.mp hev).1
  have hsub := store_subset_honestBlocks hv (z := r.2.key a.signer) (k := j + 1) hjl
    (hcut ▸ hqh)
  have hstH : st.tree ⊆ HonestBlocks r := fun X h => hsub (hT X h)
  obtain ⟨-, hbound, -, -⟩ :=
    AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key a.signer) (j + 1))
  have hreach := hρ _ (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key a.signer) j)).1
  rw [hst] at hb
  obtain ⟨b₀, ⟨hb₀, hFb₀⟩, rfl⟩ := hb
  obtain rfl : b₀ = P := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held (hstH hb₀))
    (honestBlocks_subset_held hP) hbr
  exact ⟨st, hst, hstH, hreach, boundTree_iff.mpr fun C hC Q hQ =>
    boundTree_iff.mp hbound C (hT C hC) Q (hT Q hQ), hb₀, hFb₀, rfl,
    (hA.mono hsub).trans (hFb₀.mono hstH), hσ⟩

/-- **A previous-slot ballot pooled and resolved before the freeze covers the lock at the
cast.** A ballot `c` of slot `a.slot - 1`, pooled at the voter's cut before the freeze, whose
target names an honest block `T` above the lock's block `P` (of `c`'s slot or earlier, PENDING
when equal) with its block entry (and envelope, when FULL) received before the freeze, is held
and supported in the cast's views, and its target extends the lock's block `b` in the cast
frame. -/
theorem ballot_cover (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) {b : Beacon (Fintype.card V)}
    (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) (ha1 : 1 ≤ a.slot)
    {c : HeadVote (Fintype.card V)} (hcs : c.slot = a.slot - 1)
    (hpool : ∃ u, u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧
      (c, u) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.heads)
    {T : Beacon (Fintype.card V)} (hT : T ∈ HonestBlocks r) (hTr : T.root = c.target.root)
    (hRT : Goldilocks.Anc (HonestBlocks r) P T)
    (hshape : T.slot ≤ c.slot ∧ (T.slot = c.slot → c.target.status = .pending))
    (hres : (∃ B u, (B, u) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.blocks ∧
        B.root = c.target.root ∧ u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC) ∧
      (c.target.status = .full → ∃ B e u,
        (B, u) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.blocks ∧
        B.root = c.target.root ∧ e.Binds B id ∧
        ∃ u', u' < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧
          (e, u') ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.envelopes)) :
    c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false).held ∧
      c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false).support ∧
      Extends q.frame ⟨b.root, .pending⟩ c.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  set v := r.2.key a.signer with hvdef
  set sp := params (Reads.atCut r v j) with hspdef
  obtain ⟨⟨hLH, hLB, hLE, -⟩, -, has, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := castState_iff.mp hA
  obtain ⟨st, hst, hstH, hreach, hbound, hPst, hFP, rfl, -, hσ⟩ :=
    castStore_facts hv hnc hq hqa hqh hP hb hbr
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hjq : r.2.cutTime j ≤ q.time :=
    hcut ▸ cutTime_le hv (Nat.le_succ j) (by omega : j + 1 ≤ r.2.events.length)
  have hvj : r.2.point.HonestAt v (r.2.cutTime j) := fun hf =>
    hqh (r.2.point.faultyAt_mono hjq hf)
  obtain ⟨⟨B, u, hBm, hBr, hu⟩, hfull⟩ := hres
  -- the freeze is `ts (a.slot - 1) + 3Δ`
  have hs0 : sp.slot q.time ≠ 0 := by rw [← has]; omega
  have hF : Goldilocks.AC.freeze sp (sp.slot q.time) =
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC := by
    rw [← has]
    unfold Goldilocks.AC.freeze
    rw [show ((a.slot : Nat) : Int) - 1 = ((a.slot - 1 : Nat) : Int) by omega]
    rfl
  -- `T` is in the cast store above its root
  obtain ⟨D, hD, hDB⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v j)).2.1 B u hBm
  have hDBr : (eraseBlock D).root = B.root := congrArg Goldilocks.Block.root hDB
  have hDH := store_subset_honestBlocks hv (z := v) (k := j) hjl.le hvj hD
  obtain rfl : D = T := hcoh.1 (honestBlocks_subset_held hDH) (honestBlocks_subset_held hT)
    ((hDBr : D.root = B.root).trans (hBr.trans hTr.symm))
  have hTst : D ∈ st.tree := hσ D.root D hD
  have hPT : st.Anc P D :=
    store_anc_of_held_anc' hcoh hreach (fun X h => honestBlocks_subset_held (hstH h))
      (hRT.mono honestBlocks_subset_held) hTst
  have hTΦ : eraseBlock D ∈ q.frame.tree := by
    rw [hst]; exact ⟨D, ⟨hTst, hFP.trans hPT⟩, rfl⟩
  obtain ⟨hsl, hpend⟩ := hshape
  have hVote : ∃ u < Goldilocks.AC.freeze sp (sp.slot q.time), (c, u) ∈ A.heads := by
    obtain ⟨u, hu, hm⟩ := hpool
    exact ⟨u, by rw [hF]; exact hu, hLH hm⟩
  have hBlock : ∃ B u, (B, u) ∈ A.blocks ∧ B.root = c.target.root ∧
      u < Goldilocks.AC.freeze sp (sp.slot q.time) := by
    rcases hLB _ hBm with h | h
    · exact ⟨B, u, h, hBr, by rw [hF]; exact hu⟩
    · exact ⟨eraseBlock B, u, h, hBr, by rw [hF]; exact hu⟩
  have hFull : c.target.status = .full → ∃ E p B u, (E, p) ∈ A.envelopes ∧
      p < Goldilocks.AC.freeze sp (sp.slot q.time) ∧ (B, u) ∈ A.blocks ∧
      B.root = c.target.root ∧ E.Binds B id := by
    intro hf
    obtain ⟨B', e, u', hB'm, hB'r, hbind, u'', hu'', hem⟩ := hfull hf
    rcases hLB _ hB'm with h | h
    · exact ⟨e, u'', B', u', hLE _ hem, by rw [hF]; exact hu'', h, hB'r, hbind⟩
    · exact ⟨e, u'', eraseBlock B', u', hLE _ hem, by rw [hF]; exact hu'', h, hB'r, hbind⟩
  have hview := views_of_frozen hs0 (by rw [← has]; exact hcs) hVote
    ⟨eraseBlock D, hTΦ, hTr, hsl, hpend⟩ hBlock hFull
  refine ⟨hview.1, hview.2, ?_⟩
  -- the target extends the lock's block in the cast frame
  have hΦanc : q.frame.Anc (eraseBlock P) (eraseBlock D) := by
    rw [hst]; exact anc_erase (Goldilocks.Anc.restrict hFP hPT)
  have hbt : BoundTree q.frame.tree := by
    rw [hst]
    exact boundTree_erase (boundTree_iff.mpr fun C hC Q hQ => boundTree_iff.mp hbound C hC.1 Q hQ.1)
  have hgeo : ∀ {X Y : Beacon (Fintype.card V)}, Goldilocks.ParentIn q.frame.tree X Y →
      X.slot < Y.slot ∧ (Y.acPayload.parentPayload = none ∨
        Y.acPayload.parentPayload = some X.acPayload.bid.digest) := by
    intro X Y hXY
    obtain ⟨st', -, hlt, hm⟩ := boundTree_iff.mp hbt Y hXY.2.1 X hXY.1 hXY.2.2
    refine ⟨hlt, ?_⟩
    cases st' <;> first | exact hm.elim | exact Or.inl hm | exact Or.inr hm
  have he := extends_pending_of_anc hgeo hΦanc
  have hsplit := split_extends hTΦ .pending c.target.status (fun h => (h rfl).elim)
  have hct : (⟨(eraseBlock D).root, c.target.status⟩ : Node) = c.target := by
    change (⟨D.root, c.target.status⟩ : Node) = c.target
    rw [hTr]
  exact hct ▸ he.trans hsplit



/-- **An honest seat's ballot of the previous slot covers the lock at the cast.** An honest ballot
`c` of slot `a.slot - 1`, above the lock (`hprior`), pooled and resolved at the voter's cut
before the freeze (`RelayedHeads`, `RelayedResolved`; the pair case is impossible, honest seats
emitting once): `ballot_cover`. -/
private theorem seat_cover (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) {b : Beacon (Fintype.card V)}
    (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) {l : Lock} (hPr : P.root = l.target.root)
    (hprior : ∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot →
      BallotAbove r l.target.root b)
    (hRH : RelayedHeads r (a.slot - 1) (r.2.key a.signer) j)
    (hRR : RelayedResolved r (a.slot - 1) (r.2.key a.signer) j)
    {c : HeadVote (Fintype.card V)} {jc : Nat} (hc : EmittedAt r c jc)
    (hcs : c.slot = a.slot - 1) (hlc : l.slot < c.slot)
    (hck : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon) :
    c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false).held ∧
      c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false).support ∧
      Extends q.frame ⟨b.root, .pending⟩ c.target := by
  have hcoh := heldBlocks_coherent hv hnc
  obtain ⟨-, -, -, -, -, -, -, -, hFjP, -⟩ := castStore_facts hv hnc hq hqa hqh hP hb hbr
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  have hjH : r.2.cutTime j ≤ r.2.horizon := by
    have h1 := cutTime_le hv (Nat.le_succ j) (by omega : j + 1 ≤ r.2.events.length)
    have h2 : r.2.cutTime (j + 1) ≤ r.2.horizon := by
      simp only [Model.Run.cutTime, List.getElem?_eq_getElem hjl]
      exact ((show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)).2
    exact h1.trans h2
  have hcj : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime j) :=
    fun hf => hck (r.2.point.faultyAt_mono hjH hf)
  have hjc : jc < j := by
    by_contra hn
    have h1 := cutTime_le hv (show j + 1 ≤ jc + 1 by omega)
      (by have := emittedAt_lt_length hv hc; omega)
    have h2 := emittedAt_time_lt hv hc ha (by omega)
    linarith
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp (hprior c jc hjc hc hlc)
  have hRP : R = P := hcoh.1 (honestBlocks_subset_held hR) (honestBlocks_subset_held hP)
    (hRr.trans hPr.symm)
  rw [hRP] at hRT
  refine ballot_cover hv hnc ha hq hqa hqh hA hP hb hbr (by omega) hcs ?_ hT hTr hRT
    (emitted_target_shape hv hnc hc hT hTr)
    (relayedResolved_iff.mp hRR c jc hc hcs T hT hTr (hFjP.trans hRT))
  rcases relayedHeads_iff.mp hRH c jc hc hcs with h |
      ⟨c₁, c₂, -, h1, -, hk1, -, hs1, -, ⟨u₁, -, hm1⟩, -⟩
  · exact h
  · obtain ⟨j₁, -, he₁⟩ := pool_ballot_emitted hv (i := j) hjl.le hm1 (by rw [hk1]; exact hcj)
    exact absurd (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c₁ c j₁ jc he₁ hc hk1
      (hs1.trans hcs.symm)) h1

/-- Every held ballot of the cast's views is pooled at the next cut, as itself or through a pooled
pair of its seat and slot, and is of the previous slot. -/
private theorem views_held_pooled {a : HeadVote (Fintype.card V)} {j : Nat}
    {q : Tally (Fintype.card V)} {A : State (Fintype.card V)}
    (hA : CastState r (r.2.key a.signer) j q a A) {c : HeadVote (Fintype.card V)}
    (hc : c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).held) :
    c.slot = a.slot - 1 ∧
      ∃ c₀ u, (c₀, u) ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.ac.heads ∧
      c₀.signer = c.signer ∧ c₀.slot = c.slot ∧ (c₀ ≠ c → ∃ c₁ u₁,
        (c₁, u₁) ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.ac.heads ∧ c₁ ≠ c₀ ∧
        c₁.signer = c.signer ∧ c₁.slot = c.slot) := by
  obtain ⟨-, -, has, -, -, -, -, hAH, -⟩ := castState_iff.mp hA
  obtain ⟨hs, hsrc⟩ := views_held_slot hc
  refine ⟨has ▸ hs, ?_⟩
  rcases hsrc with ⟨u, hu⟩ | hcnt | ⟨x, hx, y, hy, hxy, hxs, hys, hxk, hyk⟩
  · exact ⟨c, u, hAH hu, rfl, rfl, fun h => (h rfl).elim⟩
  · obtain ⟨⟨c', u⟩, hu, rfl⟩ := List.mem_map.mp hcnt
    exact ⟨c', u, hAH hu, rfl, rfl, fun h => (h rfl).elim⟩
  · obtain ⟨⟨x', ux⟩, hux, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨y', uy⟩, huy, rfl⟩ := List.mem_map.mp hy
    exact ⟨x', ux, hAH hux, hxk, hxs, fun _ => ⟨y', uy, hAH huy, fun h => hxy h.symm, hyk, hys⟩⟩

/-- **The participants of the cast's views are seats** of the previous slot's committee. -/
private theorem views_participants_seated (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} {q : Tally (Fintype.card V)}
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A) :
    (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false).participants ⊆
      r.2.sel (.c1 (a.slot - 1)) := by
  classical
  intro k hk
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hs, c₀, u, hu, hk₀, hs₀, -⟩ := views_held_pooled hA hc
  have h := (Compat.seated_iff.mp (Compat.seated_atCut hv (r.2.key a.signer) (j + 1))).2 _ hu
  rw [← hs, ← hs₀, ← hk₀]
  exact h

/-- **An honest seat holds one ballot in the cast's views**: every held ballot of a seat honest at
the horizon, which emitted `c` of the previous slot, is `c`. -/
private theorem views_seat_unique (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} {A : State (Fintype.card V)}
    (hA : CastState r (r.2.key a.signer) j q a A)
    {c : HeadVote (Fintype.card V)} {jc : Nat} (hc : EmittedAt r c jc)
    (hcs : c.slot = a.slot - 1) (hck : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon)
    {c' : HeadVote (Fintype.card V)}
    (hc' : c' ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).held) (hk' : c'.signer = c.signer) : c' = c := by
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  have hjH : r.2.cutTime (j + 1) ≤ r.2.horizon := by
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hjl]
    exact ((show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)).2
  have honest : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) :=
    fun hf => hck (r.2.point.faultyAt_mono hjH hf)
  have once := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)
  have pooled : ∀ x u, (x, u) ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.ac.heads →
      x.signer = c.signer → x.slot = c.slot → x = c := by
    intro x u hx hxk hxs
    obtain ⟨jx, -, hex⟩ := pool_ballot_emitted hv (i := j + 1) hjl hx (by rw [hxk]; exact honest)
    exact once x c jx jc hex hc hxk hxs
  obtain ⟨hs', c₀, u, hu, hk₀, hs₀, hpair⟩ := views_held_pooled hA hc'
  have hcs' : c'.slot = c.slot := hs'.trans hcs.symm
  have h₀ := pooled c₀ u hu (hk₀.trans hk') (hs₀.trans hcs')
  by_contra hne
  obtain ⟨c₁, u₁, hu₁, h10, hk₁, hs₁⟩ := hpair (fun h => hne (h ▸ h₀))
  exact h10 ((pooled c₁ u₁ hu₁ (hk₁.trans hk') (hs₁.trans hcs')).trans h₀.symm)


/-- **A held ballot of a seat honest at the horizon was emitted.** -/
private theorem views_held_emitted (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} {A : State (Fintype.card V)}
    (hA : CastState r (r.2.key a.signer) j q a A) {c : HeadVote (Fintype.card V)}
    (hc : c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).held) (hck : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon) :
    ∃ jc, EmittedAt r c jc := by
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  have hjH : r.2.cutTime (j + 1) ≤ r.2.horizon := by
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hjl]
    exact ((show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)).2
  have honest : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) :=
    fun hf => hck (r.2.point.faultyAt_mono hjH hf)
  have once := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)
  obtain ⟨-, c₀, u, hu, hk₀, hs₀, hpair⟩ := views_held_pooled hA hc
  obtain ⟨j₀, -, he₀⟩ := pool_ballot_emitted hv (i := j + 1) hjl hu (by rw [hk₀]; exact honest)
  by_cases h : c₀ = c
  · exact ⟨j₀, h ▸ he₀⟩
  · obtain ⟨c₁, u₁, hu₁, h10, hk₁, hs₁⟩ := hpair h
    obtain ⟨j₁, -, he₁⟩ := pool_ballot_emitted hv (i := j + 1) hjl hu₁ (by rw [hk₁]; exact honest)
    exact absurd (once c₁ c₀ j₁ j₀ he₁ he₀ (hk₁.trans hk₀.symm) (hs₁.trans hs₀.symm)) h10

/-- **A seat honest at the horizon holds at most one ballot in the cast's views.** -/
theorem views_honest_unique (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} {A : State (Fintype.card V)}
    (hA : CastState r (r.2.key a.signer) j q a A) {c c' : HeadVote (Fintype.card V)}
    (hc : c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).held)
    (hc' : c' ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).held)
    (hk : c'.signer = c.signer) (hck : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon) :
    c' = c := by
  obtain ⟨jc, hec⟩ := views_held_emitted hv ha hA hc hck
  obtain ⟨hs, -⟩ := views_held_pooled hA hc
  exact views_seat_unique hv ha hA hec hs hck hc' hk

/-- **An optimistic writer's supporter reaches the voter before the freeze.** A ballot an honest
optimistic read of slot `a.slot - 1` supports was admitted by the reader at or before the read,
so before `ts(a.slot - 1) + 2Δ` (`tally_frame_retained`, `pool_head_admitted`); after the GST it
is pooled at the voter's cut before the freeze, or two other ballots of its seat and slot are
(`head_held_before_freeze_of_max`). -/
theorem optSupporter_relayed (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) {v₀ : V} {j' : Nat} (hj'l : j' < r.2.events.length)
    (hv₀ : r.2.point.HonestAt v₀ (r.2.cutTime (j' + 1)))
    {q' : Tally (Fintype.card V)} (hq' : q' ∈ Reads.talliesAt r v₀ j')
    (hk' : q'.kind = .optimistic) (hqs : q'.slot = a.slot - 1) (ha2 : 1 ≤ a.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    {c : HeadVote (Fintype.card V)} (hc : c ∈ q'.heads.support) :
    let H := (Reads.atCut r (r.2.key a.signer) j).node.ac.heads
    c.slot = a.slot - 1 ∧
    ((∃ u, u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧ (c, u) ∈ H) ∨
      ∃ c₁ c₂ : HeadVote (Fintype.card V), c₁ ≠ c₂ ∧ c₁ ≠ c ∧ c₂ ≠ c ∧
        c₁.signer = c.signer ∧ c₂.signer = c.signer ∧ c₁.slot = c.slot ∧ c₂.slot = c.slot ∧
        (∃ u, u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧ (c₁, u) ∈ H) ∧
        ∃ u, u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧ (c₂, u) ∈ H) := by
  intro H
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hs1 : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
  obtain ⟨hqs', htime, hsup⟩ := AC.optTally_iff.mp (optimistic_event hv v₀ hq' hk')
  obtain ⟨u, hu, hcs⟩ := hsup c hc
  have hcs' : c.slot = a.slot - 1 := hcs.trans hqs
  obtain ⟨e, he, hsend, heu⟩ := pool_head_admitted hv hu
  have hqt : q'.time = r.2.cutTime (j' + 1) :=
    (tally_frame_retained r.2 hv v₀ j' hj'l q' hq').1
  have hej : evtTime r e ≤ evtTime r j' := cutTime_le hv (by omega) (by omega)
  have hτ0 : evtTime r j' < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC := by
    change r.2.cutTime (j' + 1) < _
    rw [← hqt, ← hqs]
    exact htime
  have hve : r.2.point.HonestAt v₀ (evtTime r e) :=
    fun hf => hv₀ (r.2.point.faultyAt_mono hej hf)
  obtain ⟨Q, hQ, hQa, hQh⟩ := emittedAt_iff.mp ha
  obtain ⟨⟨-, hjl, cc, hcc, -⟩, ht, hlow, -⟩ := head_cast_sends hv hQ hQa
  have hrs := head_cast_restarts hv hQ hQa
  have hCall : IsCall r (r.2.key a.signer) j := ⟨hjl, List.ne_nil_of_mem hcc⟩
  have hdead := deadline_le (r := r) (y := r.2.key a.signer) (k := j)
    (τ := max (evtTime r e) g) (δ := r.1.ΔAC) hrs
  refine ⟨hcs', ?_⟩
  rw [← hcs'] at hτ0 hdead hg hrs ⊢
  have h := head_held_before_freeze_of_max hv hnet hve hsend
    (max_lt (lt_of_le_of_lt hej hτ0) (by linarith)) (ht ▸ hQh) hCall hjz
    (by
      refine hdead.trans ?_
      have : max (max (evtTime r e) g) (4 * r.1.ΔAC * (c.slot : Nat)) ≤
          4 * r.1.ΔAC * c.slot + 2 * r.1.ΔAC :=
        max_le (max_le (by linarith) (by linarith)) (by linarith)
      linarith)
    (by
      have h1 : (4 * r.1.ΔAC * (a.slot : Int) : Time) ≤ evtTime r j := hlow
      rw [hcs', hs1]
      linarith)
    (fun j₁ hj₁ hR => hrs j₁ hj₁ hR)
  rcases h with ⟨u, hu, hm⟩ | h
  · exact Or.inl ⟨u, hu, hm⟩
  · obtain ⟨c₁, c₂, h12, h1, h2, hk1, hk2, hs1', hs2', ⟨u₁, hu₁, hm1⟩, u₂, hu₂, hm2⟩ := h
    exact Or.inr ⟨c₁, c₂, h12, h1, h2, hk1, hk2, hs1', hs2', ⟨u₁, hu₁, hm1⟩, u₂, hu₂, hm2⟩

open Family in
/-- `readEnvelope_before_successor` from the cut `i` itself: the source need only be honest at
`cutTime i`, with `i ≤` the run length, so a read's own next cut serves. -/
private theorem readEnvelope_before_cast (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w : V} {i j s : Nat}
    {b : HeadVote (Fintype.card V)} (hil : i ≤ r.2.events.length)
    (hi : r.2.point.HonestAt w (r.2.cutTime i)) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hb : EmittedAt r b j) (hbs : b.slot = s + 1) (hjz : r.2.cutTime (j + 1) ≤ z)
    {P : Envelope (Fintype.card V)} {u : Time}
    (hP : (P, u) ∈ (Reads.atCut r w i).node.ac.envelopes)
    (hu : u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
      (P, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.envelopes := by
  obtain ⟨m, hm, hmu, hmP⟩ := envelope_receipt_cut r.2 hv w hil hP
  obtain ⟨e, he, heP⟩ := envelope_admitted hv w ⟨u, hmP⟩
  have heu : evtTime r e ≤ u :=
    (cutTime_le hv (Nat.succ_le_of_lt he) (hm.trans hil)).trans_eq hmu
  have hHon : r.2.point.HonestAt w (evtTime r e) :=
    fun hf => hi (r.2.point.faultyAt_mono (cutTime_le hv (by omega) hil) hf)
  obtain ⟨Q, hQ, hQb, hQh⟩ := emittedAt_iff.mp hb
  obtain ⟨⟨-, hjl, c, hc, -⟩, ht, hlow, -⟩ := head_cast_sends hv hQ hQb
  have hCall : IsCall r (r.2.key b.signer) j := ⟨hjl, List.ne_nil_of_mem hc⟩
  have hrs := head_cast_restarts hv hQ hQb
  rw [hbs, Nat.add_sub_cancel] at hrs
  have hΔ := r.1.ΔAC_pos
  have hD := deadline_le (r := r) (y := r.2.key b.signer) (k := j)
    (τ := max (evtTime r e) g) (δ := r.1.ΔAC) hrs
  have hEarly : max (max (evtTime r e) g) (4 * r.1.ΔAC * s) <
      4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
    max_lt (max_lt (heu.trans_lt hu) (by linarith)) (by linarith)
  rw [hbs] at hlow
  push_cast at hlow
  exact envelope_held_before_of_max hv hnet hHon heP (ht ▸ hQh) hCall hjz
    (by linarith) (by linarith)

open Family in
/-- `readBlock_before_successor` from the cut `i` itself (see `readEnvelope_before_cast`). -/
private theorem readBlock_before_cast (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w : V} {i j s : Nat}
    {b : HeadVote (Fintype.card V)} (hil : i ≤ r.2.events.length)
    (hi : r.2.point.HonestAt w (r.2.cutTime i)) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hb : EmittedAt r b j) (hbs : b.slot = s + 1) (hjz : r.2.cutTime (j + 1) ≤ z)
    {B : Beacon (Fintype.card V)} {e : Nat} (he : e < i) (hB : AcceptAt r w e B)
    (hearly : evtTime r e < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key b.signer) j).node.fg.F B) :
    ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
      (eraseBlock B, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.blocks := by
  have hHon : r.2.point.HonestAt w (evtTime r e) :=
    fun hf => hi (r.2.point.faultyAt_mono (cutTime_le hv (by omega) hil) hf)
  obtain ⟨Q, hQ, hQb, hQh⟩ := emittedAt_iff.mp hb
  obtain ⟨⟨-, hjl, c, hc, -⟩, ht, hlow, -⟩ := head_cast_sends hv hQ hQb
  have hCall : IsCall r (r.2.key b.signer) j := ⟨hjl, List.ne_nil_of_mem hc⟩
  have hrs := head_cast_restarts hv hQ hQb
  rw [hbs, Nat.add_sub_cancel] at hrs
  have hΔ := r.1.ΔAC_pos
  have hEarly : max (max (evtTime r e) g) (4 * r.1.ΔAC * s) + r.1.ΔAC <
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    have := max_lt (max_lt hearly (show g < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC by linarith))
      (show 4 * r.1.ΔAC * s < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC by linarith)
    linarith
  rw [hbs] at hlow
  push_cast at hlow
  obtain ⟨k, hkj, hkB, hkt⟩ := hnet.block w e B hHon (Or.inl hB) _ j (ht ▸ hQh) hCall hjz
    ((deadline_le (r := r) hrs).trans (by linarith)) ha
  have hkt' : evtTime r k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC :=
    hkt.trans_le ((deadline_le (r := r)
      (fun l hl hRst => hrs l (hl.trans hkj) hRst)).trans hEarly.le)
  have hk : k < j := lt_of_le_of_ne hkj fun h => by subst k; linarith
  obtain ⟨t, hB, htime⟩ := stored_block_entry hv _ hkB.1 hk (accept_tree hv hkB)
  exact ⟨t, htime.trans_lt hkt', hB⟩

open Family CallLog in
/-- **A regular read's support is early**: an honest regular tally of event `i` reads the
erased pre-event state in the pre-event erased frame, and supports only ballots in its early
view (cut `ts s + 2Δ`) there (`regularTally_native`). -/
private theorem regular_early (hv : (epbsSystem ep V).Valid r) {w : V} {i : Nat}
    {R : Tally (Fintype.card V)} (hR : R ∈ Reads.talliesAt r w i) (hk : R.kind = .regular) :
    let L := Reads.atCut r w i
    R.frame = eraseFrame (Goldilocks.Node.frame L.node) ∧
      R.heads.support ⊆ ((eraseState L.node.ac).headView
        (eraseFrame (Goldilocks.Node.frame L.node)) R.slot
        (.of (4 * r.1.ΔAC * R.slot + 2 * r.1.ΔAC))).support := by
  intro L
  obtain ⟨t, s, -, -, -, -, hRe⟩ := regularTally_native (y := w) (i := i)
    ((mem_talliesAt_iff hv).trans (by simp only [tallyDelta_eq]))
    (fun {e} he {ℓ} hℓ => eventLog_ac_step r hv he hℓ) hR hk
  subst hRe
  exact ⟨rfl, fun a ha => ha⟩

omit [Fintype V] [DecidableEq V] in
/-- Ancestry into a parentless block is equality. -/
private theorem anc_parentless {n : Nat} {S : Set (Beacon n)} {B C : Beacon n}
    (h : Goldilocks.Anc S B C) (hC : C.parent = none) : B = C := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨D, -, hDC⟩
  · rfl
  · obtain ⟨-, -, hp⟩ := hDC
    rw [hC] at hp
    cases hp

/-- **A ballot above a non-genesis node of an honest read's frame is off genesis.** -/
private theorem target_off_genesis (hv : (epbsSystem ep V).Valid r) {w : V} {i : Nat}
    {R : Tally (Fintype.card V)} (hR : R ∈ Reads.talliesAt r w i) (hk : R.kind = .regular)
    {f y : Node} (hfy : Extends R.frame f y) {Bf : Beacon (Fintype.card V)}
    (hBf : Bf ∈ R.frame.tree) (hBfr : Bf.root = f.root)
    (hfg : f.root ≠ (Family.params (Reads.atCut r w i)).genesisRoot) :
    y.root ≠ (Family.params (Reads.atCut r w i)).genesisRoot := by
  intro hyg
  obtain ⟨hf, -⟩ := regular_early hv hR hk
  have hinj := erased_frame_root_unique (Reads.atCut r w i)
  rw [hf] at hfy hBf
  have hfy' : Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r w i).node))
      ⟨Bf.root, f.status⟩ y := by rw [hBfr]; exact hfy
  obtain ⟨C, hC, hCr, hBC⟩ := anc_of_extends (fun B hB C hC h => hinj B hB C hC h) hBf hfy'
  obtain ⟨D, hD, rfl⟩ := hC
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w i)).1
  have hDg := hacc.2.1.1 hD.1 hacc.2.2.1 (show D.root = _ from hCr.trans hyg)
  have hpar : (eraseBlock D).parent = none := by rw [hDg]; rfl
  have := anc_parentless hBC hpar
  exact hfg (hBfr.symm.trans (congrArg Goldilocks.Block.root this |>.trans hCr |>.trans hyg))

/-- Refined extension in the honest tree, from an honest block at its start, reaches an honest
block at its end. -/
private theorem honest_anc_of_runExtends (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y z : Node} (h : RunExtends r y z)
    {Y Z : Beacon (Fintype.card V)} (hY : Y ∈ HonestBlocks r) (hYr : Y.root = y.root)
    (hZ : Z ∈ HonestBlocks r) (hZr : Z.root = z.root) : Goldilocks.Anc (HonestBlocks r) Y Z := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨C₀, -, hext⟩ := runExtends_iff.mp h
  have hext' : Extends ⟨HonestBlocks r, C₀, ∅⟩ ⟨Y.root, y.status⟩ z := by rw [hYr]; exact hext
  obtain ⟨C, hC, hCr, hYC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, C₀, ∅⟩) hinj hY hext'
  obtain rfl : C = Z := hinj hC hZ (hCr.trans hZr.symm)
  exact hYC

/-- `regularMajority_successor_cover` (SuccessorCover.lean) keeping the cover's size: the cover
is the read's score set at `p`. -/
private theorem regular_score_cover {n : Nat} (R M : Declaration n Node)
    (p q : Node → Prop) (hRM : ∀ a ∈ R.support, HoldsOrEquivocates M a)
    (hMR : ∀ a ∈ M.held, HoldsOrEquivocates R a)
    (hSupport : ∀ a ∈ R.support, p a.target → (∀ b ∈ M.held, b.signer = a.signer → b = a) →
      a ∈ M.support ∧ q a.target)
    (hR : R.participants.card < 2 * R.score p) :
    ∃ S : Finset (Fin n), M.participants.card < 2 * S.card ∧ R.score p ≤ S.card ∧
      ∀ k ∈ S, ∃ a ∈ M.held, a.signer = k ∧ a ∈ M.support ∧ q a.target ∧
        ∀ b ∈ M.held, b.signer = k → b = a := by
  classical
  have relay {D : Declaration n Node} {a : HeadVote n} (ha : HoldsOrEquivocates D a) :
      a.signer ∈ D.participants ∧
      ((D.held.filter fun b => b.signer = a.signer).card ≤ 1 → a ∈ D.held) := by
    rcases holdsOrEquivocates_iff.mp ha with h | ⟨b, hb, c, hc, hbc, -, -, hba, hca, -⟩
    · exact ⟨Finset.mem_image.mpr ⟨a, h, rfl⟩, fun _ => h⟩
    · refine ⟨Finset.mem_image.mpr ⟨b, hb, hba⟩, fun h => ?_⟩
      exact (hbc (Finset.card_le_one.mp h b (Finset.mem_filter.mpr ⟨hb, hba⟩)
        c (Finset.mem_filter.mpr ⟨hc, hca⟩))).elim
  have hpart : M.participants ⊆ R.participants := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact (relay (hMR a ha)).1
  let S := R.participants.filter fun k =>
    let own := R.held.filter fun a => a.signer = k
    if 1 < own.card then false = true else ∃ a ∈ own, a ∈ R.support ∧ p a.target
  have hscore : R.score p ≤ S.card := by
    unfold Declaration.score
    apply Finset.card_le_card
    intro k hk
    simp only [S, Finset.mem_filter] at hk ⊢
    exact hk
  refine ⟨S, (Finset.card_le_card hpart).trans_lt (hR.trans_le (by omega)), hscore,
    fun k hk => ?_⟩
  have hs := (Finset.mem_filter.mp hk).2
  dsimp only at hs
  split at hs
  · cases hs
  rename_i hsize
  obtain ⟨a, haOwn, hSa, hpa⟩ := hs
  obtain ⟨ha, rfl⟩ := Finset.mem_filter.mp haOwn
  have huniq : ∀ b ∈ M.held, b.signer = a.signer → b = a := by
    intro b hb hba
    have hc : (R.held.filter fun c => c.signer = b.signer).card ≤ 1 := by
      rw [hba]; omega
    exact Finset.card_le_one.mp (Nat.le_of_not_gt hsize)
      b (Finset.mem_filter.mpr ⟨(relay (hMR b hb)).2 hc, hba⟩) a
      (Finset.mem_filter.mpr ⟨ha, rfl⟩)
  have haM : a ∈ M.held := by
    apply (relay (hRM a hSa)).2
    exact Finset.card_le_one.mpr fun b hb c hc =>
      (huniq b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).trans
        (huniq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).symm
  obtain ⟨hMa, hqa⟩ := hSupport a hSa hpa huniq
  exact ⟨a, haM, rfl, hMa, hqa, huniq⟩

/-- The score grows with its positive predicate. -/
private theorem score_mono {n : Nat} (d : Declaration n Node) {p p' : Node → Prop}
    (h : ∀ y, p y → p' y) : d.score p ≤ d.score p' := by
  classical
  unfold Declaration.score
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter] at hk ⊢
  refine ⟨hk.1, ?_⟩
  have h2 := hk.2
  split_ifs at h2 ⊢
  obtain ⟨v, hv, hs, hp⟩ := h2
  exact ⟨v, hv, hs, h _ hp⟩

/-- The count of a three-quarter cover: participants outside a cover `S` of a committee `sel`,
or in it but faulty (`Fs`, fewer than half), are fewer than `S`, and `S` is half the committee. -/
private theorem quorum_count {N C : Nat} (sel S Fs bad : Finset (Fin N)) (hsel : sel.card = C)
    (hS : S ⊆ sel) (hq : 3 * C ≤ 4 * S.card) (hF : 2 * Fs.card < C)
    (hbad : ∀ k ∈ bad, (k ∈ sel ∧ k ∉ S) ∨ (k ∈ S ∧ k ∈ Fs)) :
    bad.card < S.card ∧ C ≤ 2 * S.card := by
  have h1 : bad ⊆ (sel \ S) ∪ (S ∩ Fs) := fun k hk => by
    rcases hbad k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h1, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h1, h2⟩)
  have := Finset.card_le_card h1
  have := Finset.card_union_le (sel \ S) (S ∩ Fs)
  have := Finset.card_sdiff_of_subset hS
  have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := Fs))
  have := Finset.card_le_card hS
  omega

/-- **An optimistic writer's pooled supporter covers the lock at the cast.** For a ballot `c`
that an honest optimistic read of slot `a.slot − 1` supports above its selection `x`, with the
lock's block `P` at the root of a node `y` below `x`, and `c` pooled at the voter's cut before
the freeze: `c` is held and supported in the cast's views and extends the frame block `b` of
`P`. The read's receipts (`optimistic_tally_receipts`) give `c`'s target block in the reader's
store and, when FULL, a binding envelope; both are relayed to the voter before the freeze. -/
private theorem optSupporter_cover (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) {b : Beacon (Fintype.card V)}
    (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) (ha1 : 1 ≤ a.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    {v₀ : V} {j' : Nat} (hj'l : j' < r.2.events.length)
    (hv₀ : r.2.point.HonestAt v₀ (r.2.cutTime (j' + 1)))
    {q' : Tally (Fintype.card V)} (hq' : q' ∈ Reads.talliesAt r v₀ j')
    (hk' : q'.kind = .optimistic) (hqs : q'.slot = a.slot - 1)
    {y x : Node} (hPy : P.root = y.root) (hyx : RunExtends r y x)
    {c : HeadVote (Fintype.card V)} (hc : c ∈ q'.heads.support)
    (hcx : Extends q'.frame x c.target) (hcs : c.slot = a.slot - 1)
    (hpool : ∃ u, u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧
      (c, u) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.heads) :
    c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false).held ∧
      c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false).support ∧
      Extends q.frame ⟨b.root, .pending⟩ c.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hv' : r.2.ExecutionValid := hv
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  obtain ⟨hqt, htree⟩ := tally_frame_retained r.2 hv' v₀ j' hj'l q' hq'
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hj'l) hv₀
  obtain ⟨⟨B₁, hB₁, hB₁r, hB₁s, hB₁sh⟩, -, hfull⟩ :=
    (optReceipts_iff _ _ _).mp (optimistic_tally_receipts r hv hq') hk' c hc
  obtain ⟨T, hT, rfl⟩ := htree hB₁
  have hTH : T ∈ HonestBlocks r := hsub hT
  have hTr : T.root = c.target.root := hB₁r
  -- `T` is above `P`
  have hyc : RunExtends r y c.target :=
    runExtends_trans hyx (runExtends_of_tally hv hj'l hv₀ hq' hcx)
  obtain ⟨C₀, -, hext⟩ := runExtends_iff.mp hyc
  have hext' : Extends ⟨HonestBlocks r, C₀, ∅⟩ ⟨P.root, y.status⟩ c.target := by
    rw [hPy]; exact hext
  obtain ⟨C, hC, hCr, hPC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, C₀, ∅⟩) hinj hP hext'
  obtain rfl : C = T := hinj hC hTH (hCr.trans hTr.symm)
  have hPT : Goldilocks.Anc (HonestBlocks r) P C := hPC
  -- the read is early
  obtain ⟨-, htime, -⟩ := AC.optTally_iff.mp (optimistic_event hv v₀ hq' hk')
  have hτ0 : evtTime r j' < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC := by
    change r.2.cutTime (j' + 1) < _
    rw [← hqt, ← hqs]
    exact htime
  have hbs : a.slot = (a.slot - 1) + 1 := by omega
  obtain ⟨-, -, -, -, -, -, -, -, hFP, -⟩ := castStore_facts hv hnc hq hqa hqh hP hb hbr
  -- the block entry at the voter
  have hent : ∃ u, (eraseBlock C, u) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.blocks ∧
      u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC := by
    rcases tree_first v₀ hT with h0 | ⟨i, hi, hn, hP1⟩
    · have h0' : C ∈ (Reads.atCut r (r.2.key a.signer) 0).node.fg.tree := h0
      obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp
        (blockCorrespondence_atCut r (r.2.key a.signer) 0)).1 C h0'
      have hu0 : u = 0 := by
        change (eraseBlock C, u) ∈
          [((params (Reads.atCut r (r.2.key a.signer) 0)).toParams.genesisBlock
            (epbsAC (params (Reads.atCut r (r.2.key a.signer) 0))).genesisPayload,
            (0 : Time))] at hu
        exact (Prod.mk.inj (List.mem_singleton.mp hu)).2
      subst hu0
      exact ⟨0, blocks_persist hv _ (Nat.zero_le j) hu, by positivity⟩
    · obtain ⟨hacc, -⟩ := new_block hv v₀ hn hP1
      obtain ⟨t, ht, hm⟩ := readBlock_before_cast hv hnet (Nat.succ_le_of_lt hj'l) hv₀ hg ha hbs
        hjz hi hacc ((cutTime_le hv (by omega) (by omega)).trans_lt hτ0) (hFP.trans hPT)
      exact ⟨t, hm, ht⟩
  obtain ⟨u, hu, huF⟩ := hent
  refine ballot_cover hv hnc ha hq hqa hqh hA hP hb hbr ha1 hcs hpool hTH hTr hPT
    ⟨hB₁s, hB₁sh⟩ ⟨⟨eraseBlock C, u, hu, hTr, huF⟩, fun hf => ?_⟩
  obtain ⟨E, w, hE, B, w', hB, hBr, hBind⟩ := hfull hf
  -- the binding block is `C`
  have hbc := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v₀ (j' + 1))).2.1
  have hBind' : E.Binds (eraseBlock C) id := by
    rcases hB with hB | hB
    · obtain ⟨D, hD, rfl⟩ := hbc B w' hB
      obtain rfl : D = C := hinj (hsub hD) hTH (hBr.trans hTr.symm)
      exact hBind
    · obtain ⟨D, hD, hDe⟩ := hbc _ w' hB
      have hDr : D.root = B.root := by
        have := congrArg Goldilocks.Block.root hDe
        exact this
      obtain rfl : D = C := hinj (hsub hD) hTH (hDr.trans (hBr.trans hTr.symm))
      have h : E.Binds (eraseBlock B) id := hBind
      rwa [← hDe] at h
  -- the envelope at the voter
  obtain ⟨m, hm, hmw, -⟩ := envelope_receipt_cut r.2 hv' v₀ (Nat.succ_le_of_lt hj'l) hE
  have hmw' : r.2.cutTime m = w := hmw
  have hw : w < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC := by
    rw [← hmw']
    exact (cutTime_le hv hm (Nat.succ_le_of_lt hj'l)).trans_lt hτ0
  obtain ⟨t, ht, hEt⟩ := readEnvelope_before_cast hv hnet (Nat.succ_le_of_lt hj'l) hv₀ hg ha hbs
    hjz hE hw
  exact ⟨eraseBlock C, E, u, hu, hTr, hBind', t, ht, hEt⟩

/-- **An optimistic read's supporters in a later cast's views** (the optimistic writer's quorum
relayed to the voter). For an honest optimistic read `q'` of slot `a.slot − 1` selecting `x`,
an honest HEAD `a` cast by `z` at event `j` after the GST, at its cast state `A`, and an honest
block `P` at the root of a node `y` below `x`, with `P`'s erasure `b` in the cast frame: every
optimistic supporter of `q'` at `x` participates in the cast's views, and is held there,
supported (its stamp is finite) and above `b`, or its seat holds two ballots there. -/
theorem optSupporters_in_cast_views (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) {b : Beacon (Fintype.card V)}
    (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) (ha1 : 1 ≤ a.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    {v₀ : V} {j' : Nat} (hj'l : j' < r.2.events.length)
    (hv₀ : r.2.point.HonestAt v₀ (r.2.cutTime (j' + 1)))
    {q' : Tally (Fintype.card V)} (hq' : q' ∈ Reads.talliesAt r v₀ j')
    (hk' : q'.kind = .optimistic) (hqs : q'.slot = a.slot - 1)
    {y x : Node} (hPy : P.root = y.root) (hyx : RunExtends r y x)
    (hconf : Compat.Confirms (Family.params (Reads.atCut r v₀ j')) q' x) :
    let M := AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false
    ∀ c ∈ optimisticSupporters q' x, c.signer ∈ M.participants ∧
      ((c ∈ M.held ∧ c ∈ M.support ∧ Extends q.frame ⟨b.root, .pending⟩ c.target) ∨
        1 < (M.held.filter fun v : HeadVote (Fintype.card V) => v.signer = c.signer).card) := by
  intro M c hcm
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨-, hsupp⟩ := optimistic_quorum hk' hconf
  obtain ⟨hcsup, hcx⟩ := hsupp c hcm
  obtain ⟨⟨hLH, -, -, -⟩, -, has, -⟩ := castState_iff.mp hA
  have hs0 : (params (Reads.atCut r (r.2.key a.signer) j)).slot q.time ≠ 0 := by
    rw [← has]; omega
  have hF : Goldilocks.AC.freeze (params (Reads.atCut r (r.2.key a.signer) j))
      ((params (Reads.atCut r (r.2.key a.signer) j)).slot q.time) =
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC := by
    rw [← has]
    unfold Goldilocks.AC.freeze
    rw [show ((a.slot : Nat) : Int) - 1 = ((a.slot - 1 : Nat) : Int) by omega]
    rfl
  have held_of_pooled : ∀ d : HeadVote (Fintype.card V), d.slot = a.slot - 1 →
      (∃ u, u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧
        (d, u) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.heads) → d ∈ M.held := by
    intro d hds ⟨u, hu, hm⟩
    exact views_held_of_frozen hs0 (by rw [hds, has]) ⟨u, hF ▸ hu, hLH hm⟩
  obtain ⟨hcs, hrel⟩ := optSupporter_relayed hv hnet ha hjz hj'l hv₀ hq' hk' hqs ha1 hg hcsup
  rcases hrel with hpool | ⟨c₁, c₂, h12, -, -, hk1, hk2, hs1, hs2, hp1, hp2⟩
  · obtain ⟨hh, hsu, hext⟩ := optSupporter_cover hv hnc hnet ha hjz hq hqa hqh hA hP hb hbr
      ha1 hg hj'l hv₀ hq' hk' hqs hPy hyx hcsup hcx hcs hpool
    exact ⟨Finset.mem_image.mpr ⟨c, hh, rfl⟩, Or.inl ⟨hh, hsu, hext⟩⟩
  · have h1 := held_of_pooled c₁ (hs1.trans hcs) hp1
    have h2 := held_of_pooled c₂ (hs2.trans hcs) hp2
    exact ⟨Finset.mem_image.mpr ⟨c₁, h1, hk1⟩, Or.inr (Finset.one_lt_card.mpr
      ⟨c₁, Finset.mem_filter.mpr ⟨h1, hk1⟩, c₂, Finset.mem_filter.mpr ⟨h2, hk2⟩, h12⟩)⟩

/-- The tip of an extension in a frame is in the frame when its ancestor is. -/
private theorem extends_tip_mem {n : Nat} {Φ : Frame n} {x y : Node} (h : Extends Φ x y)
    (hx : ∃ X ∈ Φ.tree, X.root = x.root) : ∃ Y ∈ Φ.tree, Y.root = y.root := by
  induction h with
  | refl => exact hx
  | tail _ e _ =>
    obtain ⟨B, hB, -, h | ⟨-, C, hC, hCr, -⟩⟩ := e
    · exact ⟨B, hB, h.2.1.symm⟩
    · exact ⟨C, hC, hCr⟩

/-- A node of a frame block's root extends the block's PENDING node. -/
private theorem extends_pending_target {n : Nat} {Φ : Frame n} {b : Beacon n} (hb : b ∈ Φ.tree)
    {y : Node} (hy : b.root = y.root) : Extends Φ ⟨b.root, .pending⟩ y := by
  by_cases hs : y.status = .pending
  · have : y = ⟨b.root, .pending⟩ := by cases y; simp_all
    rw [this]
  · exact Relation.ReflTransGen.single ⟨b, hb, rfl, Or.inl ⟨rfl, hy.symm, hs⟩⟩

/-- The regular read's majority above `f` transfers to the next cast, preserving any
refined prefix `y` below `f`. No half-committee lower bound on the score is needed, and `f` may
be of the genesis root (`regularSupport_in_successor_any`). -/
theorem regular_score_cover_at_any (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {v₀ : V} {j' s : Nat} {q' : Tally (Fintype.card V)} {x' : Node}
    (hRR : RegularRead r v₀ j' q' s x') (hj'z : evtTime r j' ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * s)
    (hrs : ∀ k ≤ j', RestartAt r v₀ k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    {f y : Node} (hfx : Extends q'.frame f x')
    (hyf : RunExtends r y f) {P : Beacon (Fintype.card V)}
    (hP : P ∈ HonestBlocks r) (hPr : P.root = y.root)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hbs : a.slot = s + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let M := AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false
    ∃ S : Finset (Fin (Fintype.card V)), M.participants.card < 2 * S.card ∧
      q'.heads.score (Extends q'.frame f) ≤ S.card ∧
      ∀ k ∈ S, ∃ c ∈ M.held, c.signer = k ∧ c ∈ M.support ∧ Extends q.frame y c.target ∧
        ∀ d ∈ M.held, d.signer = k → d = c := by
  intro M
  obtain ⟨hj'l, hv₀, hq', hkreg, hq's, hgc⟩ := regularRead_iff.mp hRR
  obtain ⟨⟨hLH, hLB, hLE, -⟩, -, has, -, -, -, -, hAH, -, -, hKeyed, -⟩ := castState_iff.mp hA
  have hjl1 : j + 1 ≤ r.2.events.length := emittedAt_lt_length hv ha
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hvh : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := hcut ▸ hqh
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  obtain ⟨st, hst, hstH, -, -, _, hFP, -, hFPv, -⟩ := castStore_facts hv hnc hq hqa hqh hP hb hbr
  have hsubv := store_subset_honestBlocks hv (z := v₀) (k := j' + 1) (Nat.succ_le_of_lt hj'l) hv₀
  have hsubv' : (Reads.atCut r v₀ j').node.fg.tree ⊆ HonestBlocks r :=
    (store_grows_atCut_succ v₀).trans hsubv
  have hRM := regularRead_relayed_to_castView hv hnet (A := A) (Q := q) hRR hg ha hbs hjz has hLH
  have hMR := regularRead_holds_castView_of_service hv hnet (A := A) (w := q)
    hRR hj'z hg hrs ha hbs has hAH
  have hscore : q'.heads.participants.card < 2 * q'.heads.score (Extends q'.frame f) :=
    ((Confirmation.deepest_spec (hq's.symm ▸ hgc)).1.2).trans_le (Nat.mul_le_mul_left 2
      (score_mono _ fun _ hy => hfx.trans hy))
  apply regular_score_cover q'.heads M (Extends q'.frame f) (Extends q.frame y) hRM hMR _ hscore
  intro c hc hfc huniq
  have hyc := runExtends_trans hyf (runExtends_of_tally hv hj'l hv₀ hq' hfc)
  have hearly := (regular_early hv hq' hkreg).2 hc
  rw [hq's] at hearly
  have hline : ∀ B ∈ (Reads.atCut r v₀ j').node.fg.tree, B.root = c.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F B ∧
      (B ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree →
        ∀ F ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
          F.root = q.frame.F.root →
          (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.Anc F B) := by
    intro B hB hBr
    have hPB := honest_anc_of_runExtends hv hnc hyc hP hPr (hsubv' hB) hBr
    refine ⟨hFPv.trans hPB, fun hBpost F hF hFr => ?_⟩
    have hFH := store_subset_honestBlocks hv hjl1 hvh hF
    have hstF : st.F ∈ HonestBlocks r := by
      by_cases he : st.F = P
      · exact he ▸ hP
      · exact hstH (Goldilocks.Anc.mem hFP he).1
    have hFr' : F.root = st.F.root := by rw [hFr, hst]; rfl
    obtain rfl : F = st.F := hinj hFH hstF hFr'
    exact store_anc_of_held_anc hcoh
      (Goldilocks.Anc.mono honestBlocks_subset_held ((hFP.mono hstH).trans hPB)) hBpost
  obtain ⟨hsu, hy⟩ := regularSupport_in_successor_any hv hnc hnet hRR hg ha hbs hjz hq hqa
    hLH hLB hLE hKeyed has hc hearly huniq
    (fun B hB _ hBg u hu => stamp_of_block_entry hv hnc hB hBg hu) hline
  exact ⟨hsu, runExtends_in_cast hv hnc hq hqa hjl1 hvh hyc ⟨b, hb, hbr.trans hPr⟩ hy⟩

/-- `regular_score_cover_at_any` under its original off-genesis premises. -/
theorem regular_score_cover_at (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {v₀ : V} {j' s : Nat} {q' : Tally (Fintype.card V)} {x' : Node}
    (hRR : RegularRead r v₀ j' q' s x') (hj'z : evtTime r j' ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * s)
    (hrs : ∀ k ≤ j', RestartAt r v₀ k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    {f y : Node} (hfx : Extends q'.frame f x')
    (_hFB : ∃ B ∈ q'.frame.tree, B.root = f.root) (_hfg : f.root ≠ ep.genesisRoot)
    (hyf : RunExtends r y f) {P : Beacon (Fintype.card V)}
    (hP : P ∈ HonestBlocks r) (hPr : P.root = y.root)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hbs : a.slot = s + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let M := AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false
    ∃ S : Finset (Fin (Fintype.card V)), M.participants.card < 2 * S.card ∧
      q'.heads.score (Extends q'.frame f) ≤ S.card ∧
      ∀ k ∈ S, ∃ c ∈ M.held, c.signer = k ∧ c ∈ M.support ∧ Extends q.frame y c.target ∧
        ∀ d ∈ M.held, d.signer = k → d = c :=
  regular_score_cover_at_any hv hnc hnet hRR hj'z hg hrs hfx hyf hP hPr ha hjz hbs hq hqa hqh hA
    hb hbr

/-- **The first transfer's cover at the cast.** For a fast lock `l` written by an honest read
`q'` of slot `l.slot` (`WrittenBy`, `FastWriter`), held at a cut `n` by `z`, an honest block `P`
at `l.target`'s root with erasure `b` in the cast frame, and an honest HEAD `a` of slot
`l.slot + 1` cast by `z` at its cast state `A`: at least half the committee, each member
equivocating in the cast's views or holding a supported ballot there above `l.target`,
outnumbering the participants outside the set or equivocating. A regular writer's score set at
its fast node (stock Transfer.lean:112-139); an optimistic writer's three-quarter quorum of
supporters, whose faulty members are fewer than half the committee (`CommitteeHonestHalf`). -/
theorem first_transfer_cover_of_service (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * σ) {l : Lock} {n : Nat} (hσl : σ ≤ l.slot)
    (hnl : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z)
    {v₀ : V} {j' : Nat} {q' : Tally (Fintype.card V)} {x : Node}
    (hW : WrittenBy r l n v₀ j' q' x) (hFW : FastWriter r l v₀ j' q') (hlfast : l.fast = true)
    (hrs : ∀ k ≤ j', RestartAt r v₀ k → evtTime r k ≤ 4 * r.1.ΔAC * l.slot)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hls : a.slot = l.slot + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    let Φ := q.frame
    let t := q.time
    ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
      (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
        (1 < ((AC.views sp A Φ t false).held.filter
            fun (v : HeadVote sp.n) => v.signer = k).card ∨
          ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
            c ∈ (AC.views sp A Φ t false).support ∧ Extends Φ l.target c.target)) ∧
      ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
        1 < ((AC.views sp A Φ t false).held.filter
          fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := by
  intro sp Φ t
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hjl1 : j + 1 ≤ r.2.events.length := emittedAt_lt_length hv ha
  have hvh : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    have hcut : r.2.cutTime (j + 1) = q.time := by
      simp only [Model.Run.cutTime, hev]; exact het
    exact hcut ▸ hqh
  obtain ⟨hj'n, hj'l, hv₀, hq', hq's, hRP, hconf, hlx⟩ := writtenBy_iff.mp hW
  have hqs : q'.slot = a.slot - 1 := by omega
  rcases Compat.confirms_iff.mp hconf with ⟨hkreg, -⟩ | ⟨hkopt, -⟩
  · -- a regular writer: its score set at the fast node `f`
    obtain ⟨f, x', hlf, hfx, hc', hCf, ⟨Bf, hBf, hBfr⟩, hfg⟩ := fastWriter_iff.mp hFW hkreg hlfast
    have hgc : Confirmation.getConfirmation q'.frame q'.slot q'.heads = some x' := by
      rcases Compat.confirms_iff.mp hc' with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · rw [hkreg] at h; cases h
    have hRR : RegularRead r v₀ j' q' l.slot x' :=
      regularRead_iff.mpr ⟨hj'l, hv₀, hq', hkreg, hq's, hq's ▸ hgc⟩
    have hg' : g ≤ 4 * r.1.ΔAC * l.slot :=
      hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hσl) (by linarith))
    have hj'z : evtTime r j' ≤ z :=
      (cutTime_le hv (Nat.succ_le_of_lt hj'n) hnl).trans hnz
    obtain ⟨S, hSp, hSs, hSm⟩ : ∃ S : Finset (Fin sp.n),
        (AC.views sp A Φ t false).participants.card < 2 * S.card ∧
        q'.heads.score (Extends q'.frame f) ≤ S.card ∧
        ∀ k ∈ S, ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
          c ∈ (AC.views sp A Φ t false).support ∧ Extends Φ l.target c.target ∧
          ∀ d ∈ (AC.views sp A Φ t false).held, d.signer = k → d = c :=
      regular_score_cover_at hv hnc hnet hRR hj'z hg' hrs hfx
        ⟨Bf, hBf, hBfr⟩ hfg hlf hP hPr ha hjz hls hq hqa hqh hA hb hbr
    have hCf' : min (Fintype.card V) ep.headSeats ≤
        2 * q'.heads.score (Extends q'.frame f) := hCf
    have hSsub : S ⊆ (AC.views sp A Φ t false).participants := fun k hk =>
      let ⟨c, hc, hck, _⟩ := hSm k hk
      Finset.mem_image.mpr ⟨c, hc, hck⟩
    refine ⟨S, ?_, fun k hk => ?_, ?_⟩
    · change min (Fintype.card V) ep.headSeats ≤ 2 * S.card
      omega
    · obtain ⟨c, hc, hck, hsu, hext, -⟩ := hSm k hk
      exact ⟨hSsub hk, Or.inr ⟨c, hc, hck, hsu, hext⟩⟩
    · refine (Finset.card_le_card (t := (AC.views sp A Φ t false).participants \ S)
        fun k hk => ?_).trans_lt ?_
      · obtain ⟨hkp, hko⟩ := Finset.mem_filter.mp hk
        refine Finset.mem_sdiff.mpr ⟨hkp, fun hkS => ?_⟩
        rcases hko with h | h
        · exact h hkS
        · obtain ⟨c, -, -, -, -, huniq⟩ := hSm k hkS
          exact absurd (signer_filter_card_le_one _ k c huniq) (by omega)
      · rw [Finset.card_sdiff_of_subset hSsub]
        omega
  · -- an optimistic writer: its three-quarter quorum of supporters
    obtain ⟨hquo, hsupp⟩ := optimistic_quorum hkopt hconf
    set S : Finset (Fin sp.n) := (optimisticSupporters q' x).image Ballot.signer with hSdef
    have hquo' : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card := hquo
    have ha1 : 1 ≤ a.slot := by omega
    have hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) :=
      hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show σ ≤ a.slot - 1 by omega))
        (by linarith))
    obtain ⟨⟨hLH, -, -, -⟩, -, has, -⟩ := castState_iff.mp hA
    have hs0 : sp.slot t ≠ 0 := by rw [← has]; omega
    have hF : Goldilocks.AC.freeze sp (sp.slot t) =
        4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC := by
      rw [← has]
      unfold Goldilocks.AC.freeze
      rw [show ((a.slot : Nat) : Int) - 1 = ((a.slot - 1 : Nat) : Int) by omega]
      rfl
    have held_of_pooled : ∀ c : HeadVote (Fintype.card V), c.slot = a.slot - 1 →
        (∃ u, u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧
          (c, u) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.heads) →
        c ∈ (AC.views sp A Φ t false).held := by
      intro c hcs ⟨u, hu, hm⟩
      exact views_held_of_frozen hs0 (by rw [hcs, has]) ⟨u, hF ▸ hu, hLH hm⟩
    have cover : ∀ k : Fin sp.n, k ∈ S → k ∈ (AC.views sp A Φ t false).participants ∧
        (1 < ((AC.views sp A Φ t false).held.filter
            fun (v : HeadVote sp.n) => v.signer = k).card ∨
          ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
            c ∈ (AC.views sp A Φ t false).support ∧
            Extends Φ l.target c.target) := by
      intro k hk
      obtain ⟨c, hcm, hck⟩ := Finset.mem_image.mp hk
      obtain ⟨hcsup, hcx⟩ := hsupp c hcm
      obtain ⟨hcs, hrel⟩ :=
        optSupporter_relayed hv hnet ha hjz hj'l hv₀ hq' hkopt hqs ha1 hg hcsup
      rcases hrel with hpool | ⟨c₁, c₂, h12, -, -, hk1, hk2, hs1, hs2, hp1, hp2⟩
      · obtain ⟨hh, hsu, hext⟩ := optSupporter_cover hv hnc hnet ha hjz hq hqa hqh hA hP hb hbr
          ha1 hg hj'l hv₀ hq' hkopt hqs hPr hlx hcsup hcx hcs hpool
        have hyc : RunExtends r l.target c.target :=
          runExtends_trans hlx (runExtends_of_tally hv hj'l hv₀ hq' hcx)
        exact ⟨Finset.mem_image.mpr ⟨c, hh, hck⟩, Or.inr ⟨c, hh, hck, hsu,
          runExtends_in_cast hv hnc hq hqa hjl1 hvh hyc ⟨b, hb, hbr.trans hPr⟩
            (extends_tip_mem hext ⟨b, hb, rfl⟩)⟩⟩
      · have h1 := held_of_pooled c₁ (hs1.trans hcs) hp1
        have h2 := held_of_pooled c₂ (hs2.trans hcs) hp2
        refine ⟨Finset.mem_image.mpr ⟨c₁, h1, hk1.trans hck⟩, Or.inl ?_⟩
        exact Finset.one_lt_card.mpr ⟨c₁, Finset.mem_filter.mpr ⟨h1, hk1.trans hck⟩,
          c₂, Finset.mem_filter.mpr ⟨h2, hk2.trans hck⟩, h12⟩
    -- the counts
    have hSsel : S ⊆ r.2.sel (.c1 (a.slot - 1)) := by
      intro k hk
      obtain ⟨c, hcm, rfl⟩ := Finset.mem_image.mp hk
      have h := hRP.seated hv c (Finset.mem_union_right _ (hsupp c hcm).1)
      rwa [hqs] at h
    have hcard : (r.2.sel (.c1 (a.slot - 1))).card = min (Fintype.card V) ep.headSeats := by
      have h := (show r.2.ExecutionValid from hv).selValid (.c1 (a.slot - 1))
      change (r.2.sel (.c1 (a.slot - 1))).card = min ep.headSeats (Fintype.card V) at h
      rw [h, min_comm]
    have hta := (emittedAt_time hv ha).1
    have hcast : (4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC : Time) ≤ z := by
      have h1 : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
      rw [h1]
      linarith
    have hhalf := committeeHonestHalf_iff.mp hCH (a.slot - 1) (by omega) (by
      have h1 : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
      rw [h1]; linarith)
    obtain ⟨Fs, hFs, hFmem⟩ : ∃ Fs : Finset (Fin (Fintype.card V)),
        2 * Fs.card < min (Fintype.card V) ep.headSeats ∧
        ∀ k ∈ r.2.sel (.c1 (a.slot - 1)), ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon →
          k ∈ Fs := by
      classical
      exact ⟨_, hhalf, fun k hk hn => Finset.mem_filter.mpr ⟨hk, hn⟩⟩
    have hbad : ∀ k ∈ ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
        1 < ((AC.views sp A Φ t false).held.filter
          fun (v : HeadVote sp.n) => v.signer = k).card),
        (k ∈ r.2.sel (.c1 (a.slot - 1)) ∧ k ∉ S) ∨ (k ∈ S ∧ k ∈ Fs) := by
      intro k hk
      obtain ⟨hkp, hko⟩ := Finset.mem_filter.mp hk
      have hks := views_participants_seated hv hA hkp
      by_cases hkS : k ∈ S
      · rcases hko with h | h
        · exact (h hkS).elim
        refine Or.inr ⟨hkS, hFmem k hks fun hkh => ?_⟩
        obtain ⟨c, hc, c', hc', hne⟩ := Finset.one_lt_card.mp h
        rw [Finset.mem_filter] at hc hc'
        obtain ⟨hcm, hck⟩ := hc
        obtain ⟨hcm', hck'⟩ := hc'
        exact hne (views_honest_unique hv ha hA hcm hcm' (hck'.trans hck.symm)
          (by rw [hck]; exact hkh)).symm
      · exact Or.inl ⟨hks, hkS⟩
    obtain ⟨hlt, hle⟩ := quorum_count _ _ _ _ hcard hSsel hquo' hFs hbad
    exact ⟨S, hle, cover, hlt⟩

/-- The first-transfer cover in a drained run. -/
theorem first_transfer_cover (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * σ) {l : Lock} {n : Nat} (hσl : σ ≤ l.slot)
    (hnl : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z)
    {v₀ : V} {j' : Nat} {q' : Tally (Fintype.card V)} {x : Node}
    (hW : WrittenBy r l n v₀ j' q' x) (hFW : FastWriter r l v₀ j' q') (hlfast : l.fast = true)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hls : a.slot = l.slot + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    let Φ := q.frame
    let t := q.time
    ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
      (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
        (1 < ((AC.views sp A Φ t false).held.filter
            fun (v : HeadVote sp.n) => v.signer = k).card ∨
          ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
            c ∈ (AC.views sp A Φ t false).support ∧ Extends Φ l.target c.target)) ∧
      ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
        1 < ((AC.views sp A Φ t false).held.filter
          fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := by
  refine first_transfer_cover_of_service hv hnc hD.2.2.2.1.1 hD.2.2.2.2.2 hCH
    hgσ hσl hnl hnz hW hFW hlfast ?_ hP hPr ha hjz hls hq hqa hqh hA hb hbr
  intro k hk hr
  obtain ⟨hj'n, hj'l, hv₀, -⟩ := writtenBy_iff.mp hW
  have hle := Family.evtTime_le_evtTime hv hk hj'l
  have hj'z := (cutTime_le hv (Nat.succ_le_of_lt hj'n) hnl).trans hnz
  have hhon : r.2.point.HonestAt v₀ (evtTime r k) :=
    fun hf => hv₀ (r.2.point.faultyAt_mono hle hf)
  obtain ⟨-, -, -, -, -, hrestart⟩ := hD.2.2.2.1
  have hΔ := r.1.ΔAC_pos
  have hg : g ≤ 4 * r.1.ΔAC * l.slot :=
    hgσ.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hσl) (by linarith))
  exact (hrestart v₀ k hhon hr (hle.trans hj'z)).trans (max_le hg (by positivity))

/-- **`seat_cover` with a slot floor**: the lock enters only through its root `ρ` and its slot
`m`. An honest ballot `c` of slot `a.slot - 1` above `m`, where every earlier honest ballot above
`m` is above `ρ`, is held and supported in the cast's views and above the frame block `b` of `ρ`. -/
theorem seat_cover_floor (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) {b : Beacon (Fintype.card V)}
    (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) {ρ m : Nat} (hPr : P.root = ρ)
    (hprior : ∀ b j', j' < j → EmittedAt r b j' → m < b.slot → BallotAbove r ρ b)
    (hRH : RelayedHeads r (a.slot - 1) (r.2.key a.signer) j)
    (hRR : RelayedResolved r (a.slot - 1) (r.2.key a.signer) j)
    {c : HeadVote (Fintype.card V)} {jc : Nat} (hc : EmittedAt r c jc)
    (hcs : c.slot = a.slot - 1) (hlc : m < c.slot)
    (hck : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon) :
    c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false).held ∧
      c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false).support ∧
      Extends q.frame ⟨b.root, .pending⟩ c.target :=
  seat_cover (l := ⟨⟨ρ, .pending⟩, m, false, 0⟩) hv hnc ha hq hqa hqh hA hP hb hbr hPr hprior hRH
    hRR hc hcs hlc hck

/-- **The later-slot voter cover** (the next transfer, stock Goldilocks/Lemmas/Growing/AC/
Next.lean:18-34). In a drained run with the committee bound from `σ`, at an honest HEAD `a`
cast by `z` at its cast state `A`, for a slot floor `m` with `σ ≤ m` and `m + 1 < a.slot`, an
honest block `P` with erasure `b` in the cast frame, and every earlier honest ballot above `m`
above `P` (`hprior`), with the cast's relays: the seats of committee `a.slot - 1` honest at the
horizon, more than half of it, each hold one ballot in the cast's views, supported and above
`b`, and outnumber the other participants. -/
theorem laterSlot_voterCover_of_service (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hzH : z ≤ r.2.horizon) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * σ) {m : Nat} (hσl : σ ≤ m)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hnext : m + 1 < a.slot)
    (hprior : ∀ b j', j' < j → EmittedAt r b j' → m < b.slot → BallotAbove r P.root b)
    (hRH : RelayedHeads r (a.slot - 1) (r.2.key a.signer) j)
    (hRR : RelayedResolved r (a.slot - 1) (r.2.key a.signer) j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    let Φ := q.frame
    let t := q.time
    ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
      (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
        (1 < ((AC.views sp A Φ t false).held.filter
            fun (v : HeadVote sp.n) => v.signer = k).card ∨
          ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
            c ∈ (AC.views sp A Φ t false).support ∧
            Extends Φ ⟨b.root, .pending⟩ c.target)) ∧
      ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
        1 < ((AC.views sp A Φ t false).held.filter
          fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := by
  intro sp Φ t
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hPr : P.root = P.root := rfl
  let _ : DecidablePred fun k : Fin (Fintype.card V) =>
      r.2.point.HonestAt (r.2.key k) r.2.horizon := Classical.decPred _
  set S := (r.2.sel (.c1 (a.slot - 1))).filter
    (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon) with hSdef
  have hawake : ∀ v t, max g 0 ≤ t → t ≤ r.2.horizon → r.2.point.HonestAt v t →
      r.1.awake v t = true := hH.2.1.2
  have hta := (emittedAt_time hv ha).1
  have hcast : (4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC : Time) ≤ z := by
    have h1 : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
    rw [h1]
    linarith
  have hgs : g ≤ 4 * r.1.ΔAC * ((a.slot - 1 : Nat) - 1 : Nat) := by
    refine hgσ.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact_mod_cast (show σ ≤ a.slot - 1 - 1 by omega)
  -- each horizon-honest seat holds one ballot, supported and above `b`
  have seat : ∀ k ∈ S, ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
      c ∈ (AC.views sp A Φ t false).support ∧ Extends Φ ⟨b.root, .pending⟩ c.target ∧
      ∀ c' ∈ (AC.views sp A Φ t false).held, c'.signer = k → c' = c := by
    intro k hk
    obtain ⟨hkS, hkh⟩ := Finset.mem_filter.mp hk
    obtain ⟨c, jc, hc, hck, hcs⟩ := honest_seat_casts hv hzH hawake (a.slot - 1) (by omega)
      hgs hcast k hkS hkh
    have hck' : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon := hck ▸ hkh
    obtain ⟨h1, h2, h3⟩ := seat_cover_floor hv hnc ha hq hqa hqh hA hP hb hbr hPr hprior hRH hRR hc
      hcs (by omega) hck'
    exact ⟨c, h1, hck, h2, h3, fun c' hc' hk' =>
      views_seat_unique hv ha hA hc hcs hck' hc' (hk'.trans hck.symm)⟩
  have own : ∀ k : Fin sp.n, k ∈ S → ((AC.views sp A Φ t false).held.filter
      fun (v : HeadVote sp.n) => v.signer = k).card ≤ 1 := by
    intro k hk
    obtain ⟨c, -, -, -, -, huniq⟩ := seat k hk
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hx, hxk⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hyk⟩ := Finset.mem_filter.mp hy
    exact (huniq x hx hxk).trans (huniq y hy hyk).symm
  have hsub := views_participants_seated hv hA
  have hcard : (r.2.sel (.c1 (a.slot - 1))).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 (a.slot - 1))
    change (r.2.sel (.c1 (a.slot - 1))).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hhalf := committeeHonestHalf_iff.mp hCH (a.slot - 1) (by omega) (by
    have h1 : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
    rw [h1]; linarith)
  have hsplit : S.card + ((r.2.sel (.c1 (a.slot - 1))).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card =
      (r.2.sel (.c1 (a.slot - 1))).card := by
    rw [hSdef]
    convert Finset.card_filter_add_card_filter_not (s := r.2.sel (.c1 (a.slot - 1)))
      (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hhalf' : 2 * ((r.2.sel (.c1 (a.slot - 1))).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card <
      min (Fintype.card V) ep.headSeats := by
    convert hhalf
  have hSsub : S ⊆ r.2.sel (.c1 (a.slot - 1)) := Finset.filter_subset _ _
  refine ⟨S, ?_, fun k hk => ?_, ?_⟩
  · change min (Fintype.card V) ep.headSeats ≤ 2 * S.card
    omega
  · obtain ⟨c, hc, hck, hcs, hext, -⟩ := seat k hk
    exact ⟨Finset.mem_image.mpr ⟨c, hc, hck⟩, Or.inr ⟨c, hc, hck, hcs, hext⟩⟩
  · have hlt : (r.2.sel (.c1 (a.slot - 1)) \ S).card < S.card := by
      rw [Finset.card_sdiff_of_subset hSsub]; omega
    refine lt_of_le_of_lt (Finset.card_le_card fun k hk => ?_) hlt
    simp only [Finset.mem_filter] at hk
    obtain ⟨hkp, hko⟩ := hk
    refine Finset.mem_sdiff.mpr ⟨hsub hkp, fun hkS => ?_⟩
    rcases hko with h | h
    · exact h hkS
    · exact absurd (own k hkS) (by omega)

/-- The later-slot voter cover in a drained run. -/
theorem laterSlot_voterCover (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * σ) {m : Nat} (hσl : σ ≤ m)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hnext : m + 1 < a.slot)
    (hprior : ∀ b j', j' < j → EmittedAt r b j' → m < b.slot → BallotAbove r P.root b)
    (hRH : RelayedHeads r (a.slot - 1) (r.2.key a.signer) j)
    (hRR : RelayedResolved r (a.slot - 1) (r.2.key a.signer) j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    let Φ := q.frame
    let t := q.time
    ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
      (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
        (1 < ((AC.views sp A Φ t false).held.filter
            fun (v : HeadVote sp.n) => v.signer = k).card ∨
          ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
            c ∈ (AC.views sp A Φ t false).support ∧
            Extends Φ ⟨b.root, .pending⟩ c.target)) ∧
      ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
        1 < ((AC.views sp A Φ t false).held.filter
          fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card :=
  laterSlot_voterCover_of_service hv hnc hD.2.2.1 hD.2.2.2.2.2 hCH hgσ hσl
    hP ha hjz hnext hprior hRH hRR hq hqa hqh hA hb hbr

/-- **The voter cover at the cast** (`CastVoterCover`). The next transfer: the seats of committee
`a.slot - 1` honest at the horizon. -/
theorem castVoterCover_holds (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {σ : Nat} {g z : Time} : CastVoterCover r σ g z := by
  refine castVoterCover_iff.mpr ?_
  intro aR u hD hCH hgσ l n hl hnl hnz P hP hPr a j ha hjz hlt hprior hRH hRR q hq hqa hqh A hA sp
    Φ t b hb hbr hFb
  have hH := hD.2.2.1
  have hzH : z ≤ r.2.horizon := hD.2.2.2.2.2
  have hnet : NetService r g z := hD.2.2.2.1.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hσl := jointLock_slot_ge hl
  by_cases hnext : l.slot + 1 < a.slot
  · exact laterSlot_voterCover hv hnc hD hCH hgσ hσl hP ha hjz hnext
      (fun b j' hj' hb' hs => hPr ▸ hprior b j' hj' hb' hs) hRH hRR hq hqa hqh hA hb hbr
  · -- the first transfer: the lock's writing read is of the previous slot
    have hls : a.slot = l.slot + 1 := by omega
    obtain ⟨v₀, j', q', x, hW, -, hFW⟩ := jointLock_writer_fast hv hl
    have hlfast : l.fast = true := by
      rcases jointLock_iff.mp hl with h | ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _⟩
      · obtain ⟨-, -, -, -, hf, -⟩ := honestFastLock_iff.mp h
        exact hf
      · exact hf
    obtain ⟨S, hle, hcov, hlt⟩ := first_transfer_cover hv hnc hD hCH hgσ hσl hnl hnz hW hFW
      hlfast hP hPr ha hjz hls hq hqa hqh hA hb hbr
    refine ⟨S, hle, fun k hk => ?_, hlt⟩
    obtain ⟨hp, h | ⟨c, hc, hck, hsu, hext⟩⟩ := hcov k hk
    · exact ⟨hp, Or.inl h⟩
    · exact ⟨hp, Or.inr ⟨c, hc, hck, hsu,
        (extends_pending_target hb (hbr.trans hPr)).trans hext⟩⟩


/-- **The first-successor cover of a fast source** (`StatusFirstCountFast`), from each fast
source's writing read (`WrittenBy`, `FastWriter`; `lock_writer_atCut_fast`,
`jointLock_writer_fast`), under the committee bound from `σ`: the source's block in the cast
frame is the erasure of an honest store block, and `first_transfer_cover` at the cast state
gives the cover; the cast's views are its tally's (`WalkInput`). Stock's optimistic and regular
first transfers, Transfer.lean:112-139. -/
theorem statusFirstCountFast_of_writers (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * σ) {Q : Lock → Nat → Prop} (hσ : ∀ L n, Q L n → σ ≤ L.slot)
    (hQn : ∀ L n, Q L n → n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)
    (hW : ∀ L n, Q L n → L.fast = true →
      ∃ v j q x, WrittenBy r L n v j q x ∧ FastWriter r L v j q) :
    StatusFirstCountFast r Q z := by
  refine statusFirstCountFast_iff.mpr (statusFirstCount_iff.mpr ?_)
  intro L n ⟨hL, hf⟩ _ c j hc hjz h1 _ q hq hqe hBf
  obtain ⟨v₀, j', q', x, hWr, hFW⟩ := hW L n hL hf
  obtain ⟨hnl, hnz⟩ := hQn L n hL
  have hi : j < r.2.events.length := emittedAt_lt_length hv hc
  have hvh : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) := by
    obtain ⟨q₀, hq₀, -, hhon⟩ := emittedAt_iff.mp hc
    exact (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hi q₀ hq₀).1 ▸ hhon
  have hqh : r.2.point.HonestAt (r.2.key c.signer) q.time := by
    rw [(tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hi q hq).1]
    exact hvh
  obtain ⟨st, hst, hT, -⟩ := castFrame_facts hv hq hqe
  obtain ⟨B, hB, hBr⟩ := hBf
  have hB' := hB
  rw [hst] at hB'
  obtain ⟨B₀, ⟨hB₀, -⟩, rfl⟩ := hB'
  have hP : B₀ ∈ HonestBlocks r :=
    store_subset_honestBlocks hv (Nat.succ_le_of_lt hi) hvh (hT hB₀)
  obtain ⟨A, hA⟩ := castState_of_tally hv hq hqe
  obtain ⟨-, -, -, -, -, -, hWI, -⟩ := castState_iff.mp hA
  have hV : AC.views (Family.params (Reads.atCut r (r.2.key c.signer) j)) A q.frame q.time
      false = q.heads := by
    obtain ⟨q'', hq'', hq''h, -⟩ := walk_head_fields A q.frame q.time
    rw [hWI] at hq''
    obtain rfl := (Option.some.inj hq'').symm
    exact hq''h.symm
  obtain ⟨S, -, hcov, hlt⟩ := first_transfer_cover hv hnc hD hCH hgσ (hσ L n hL) hnl hnz hWr hFW
    hf hP hBr hc hjz h1 hq hqe hqh hA hB rfl
  rw [hV] at hcov hlt
  exact Or.inl ⟨S, hcov, hlt⟩

end Run

end Consensus.EpbsGoldilocks

end
