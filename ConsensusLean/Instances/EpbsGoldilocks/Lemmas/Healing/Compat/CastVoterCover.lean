module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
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
private theorem castStore_facts (hv : (epbsSystem ep V).Valid r)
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
private theorem ballot_cover (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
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
private theorem views_honest_unique (hv : (epbsSystem ep V).Valid r)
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
private theorem optSupporter_relayed (hv : (epbsSystem ep V).Valid r) {g z : Time}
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
  · let _ : DecidablePred fun k : Fin (Fintype.card V) =>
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
      obtain ⟨h1, h2, h3⟩ := seat_cover hv hnc ha hq hqa hqh hA hP hb hbr hPr hprior hRH hRR hc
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
  · sorry

end Run

end Consensus.EpbsGoldilocks

end
