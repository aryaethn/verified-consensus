module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalParent
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.AfterReset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The proposal walk line from next-slot ballots

At any gap of at least two, the predecessor committee's ballots above an earlier
honest proposal `C` put the later proposer's walk above `C`, once `C` is viable in
the proposal frame. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

private theorem proposal_views_eq' {j s : Nat} {D : Beacon (Fintype.card V)}
    (hs : D.slot = s + 1) :
    let L := proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    AC.views (Family.params L) A Φ (slotStart r D.slot) true = A.headView Φ s ⊤ := by
  intro L A Φ
  have hslot : (Family.params L).slot (slotStart r D.slot) = s + 1 := by
    rw [hs]
    exact Family.slot_slotStart L s
  unfold AC.views
  rw [hslot]
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem proposal_participants_seated' (hv : (epbsSystem ep V).Valid r)
    {j s : Nat} {D : Beacon (Fintype.card V)} (hD : Proposed ep r j D) :
    let L := proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    (A.headView Φ s ⊤).participants ⊆ r.2.sel (.c1 s) := by
  intro L A Φ k hk
  classical
  let y := r.2.key D.proposer
  obtain ⟨_, hhi⟩ := proposalRead_grows hv hD
  have hhi : A.heads ⊆ (Reads.atCut r y (j + 1)).node.ac.heads := (Compat.grows_iff.mp hhi).1
  have hseat := (Compat.seated_iff.mp (Compat.seated_atCut hv y (j + 1))).2
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
  unfold State.headView Pool.read at hb
  simp only [List.mem_toFinset, List.mem_map] at hb
  obtain ⟨⟨b, w⟩, hw, rfl⟩ := hb
  obtain ⟨hm, ht⟩ := List.mem_filter.mp hw
  rw [← (of_decide_eq_true ht).1]
  exact hseat (b, w) (hhi hm)

open Goldilocks Family in
/-- **Proposal walk line from next-slot ballots.** Let `D` be an honest proposal of slot
`s + 1` and `C` an earlier honest proposal with `u ≤ C.slot < s`, in the drained window
(`slotStart D.slot ≤ z`). If every horizon-honest seat of committee `s` casts its slot-`s`
ballot above `⟨C, PENDING⟩` in the honest tree (`NextBallotsAbove C.root s`, unfolded) and
`C` is viable in the proposer's frame, then the proposer's walk head lies in that frame, extending
`⟨C, PENDING⟩`. This is the gap-two argument without its timing specialisation. -/
theorem proposal_walk_line_of_next_ballots {g a z : Time} {u j s : Nat}
    (healthy : HealthyRun r g) (drained : DrainedAt ep r g a u z)
    {C D : Beacon (Fintype.card V)} (proposed : HonestProposal r j D)
    (hu : u ≤ C.slot) (hs : D.slot = s + 1) (hCs : C.slot < s) (hz : slotStart r D.slot ≤ z)
    (hcall : IsCall r (r.2.key D.proposer) j)
    (next : ∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.signer ∈ r.2.sel (.c1 s) → c.slot = s → RunExtends r ⟨C.root, .pending⟩ c.target) :
    let L := proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)
    let Φ := Node.frame L.node
    let w := AC.walk (params L) (eraseState L.node.ac) (eraseFrame Φ) (slotStart r D.slot) true
    C ∈ Φ.viableTree Φ.tree →
    ∃ B ∈ Φ.tree, Φ.tree ⊆ HonestBlocks r ∧ Anc (HonestBlocks r) C B ∧
      w.2.2.head ∈ (eraseFrame Φ).tree ∧ Extends (eraseFrame Φ) ⟨B.root, .pending⟩
        ⟨w.2.2.head.root, w.2.1.status⟩ := by
  intro L raw w viable
  classical
  let y := r.2.key D.proposer
  have hv := healthy.1.1
  have : Nonempty V := ⟨y⟩
  have hΔ := r.1.ΔAC_pos
  have mono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.mul_nonneg (by decide) hΔ.le)
  have hg₀ : g ≤ slotStart r (s - 1) := (gst_le_of_drained drained).trans (mono (by omega))
  have hg : g ≤ slotStart r s := hg₀.trans (mono (Nat.sub_le _ _))
  have hdeadline : slotStart r s + 3 * r.1.ΔAC ≤ z := by
    have hstart : slotStart r D.slot = slotStart r s + 4 * r.1.ΔAC := by
      rw [hs, slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one, slotStart]
    linarith only [hz, hstart, hΔ]
  have hsy : slotStart r s ≤ r.2.horizon :=
    (mono (show s ≤ D.slot by omega)).trans (hz.trans drained.2.2.2.2.2)
  have hfg : L.node.fg = (Reads.atCut r y j).node.fg := by
    change (proposalRead ep r j y (slotStart r D.slot)).node.fg = _
    rw [hs]
    exact proposalRead_fg_eq_atCut r y j s
  have half : CommitteeHonestHalf r s := committeeHonestHalf_of_healthy_gst hv healthy.2.2 hg
  have emits := honest_seat_casts hv drained.2.2.2.2.2 healthy.2.2.2.1.2 s (by omega) hg₀
    hdeadline
  have bad := committeeHonestHalf_iff.mp half s le_rfl hsy
  let seats := r.2.sel (.c1 s)
  let honest := fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  let H := seats.filter honest
  have size := hv.selValid (.c1 s)
  change seats.card = min ep.headSeats (Fintype.card V) at size
  have hcard := Finset.card_filter_add_card_filter_not (s := seats) honest
  have majority : seats.card < 2 * H.card := by
    change 2 * (seats.filter fun k => ¬ honest k).card < min (Fintype.card V) ep.headSeats at bad
    rw [Nat.min_comm, ← size] at bad
    change seats.card < 2 * (seats.filter honest).card
    omega
  have casts : ∀ k ∈ H, honest k ∧ ∃ b i, b.signer = k ∧ b.slot = s ∧ EmittedAt r b i ∧
      RunExtends r ⟨C.root, .pending⟩ b.target := by
    intro k hk
    obtain ⟨hseat, hh⟩ := Finset.mem_filter.mp hk
    obtain ⟨b, i, hb, hkey, bs⟩ := emits k hseat hh
    exact ⟨hh, b, i, hkey, bs, hb, next b i hb (hkey.symm ▸ hh) (hkey.symm ▸ hseat) bs⟩
  have votes := proposal_votes_of_emitted_casts healthy.1 drained proposed hs hg hz hcall H
    hfg viable casts
  let Φ := eraseFrame raw
  let A := eraseState L.node.ac
  let sp := params L
  let t := slotStart r D.slot
  have hΦ : Φ = eraseFrame (Node.frame (Reads.atCut r y j).node) := by
    change eraseFrame L.node.fg.toFrame = _
    rw [hfg]
    rfl
  obtain ⟨htree, hR, hFm, hF, _⟩ := frame_wellFormed_atCut r y j
  have hroots : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree := by
    rw [hΦ]; exact hR
  have floor : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨C.root, .pending⟩ := by
    rw [hΦ]
    exact hF _ ⟨eraseBlock C, hΦ ▸ ⟨C, viable.1, rfl⟩, rfl⟩
  have hmajority : sp.committeeSize ≤ 2 * H.card := by
    change min (Fintype.card V) ep.headSeats ≤ 2 * H.card
    rw [Nat.min_comm, ← size]
    exact majority.le
  have hslot : sp.slot t = s + 1 := by
    change (params L).slot (slotStart r D.slot) = s + 1
    rw [hs]
    exact slot_slotStart L s
  have recent := final_recent_lock_comparable_of_next_ballots healthy.1 proposed hs half
    next viable.1
  have anchor := proposer_anchor_of_directional_votes hroots floor H hmajority
    (fun k hk => by
      obtain ⟨b, held, key, support, path, _⟩ := votes k hk
      exact ⟨b, support, held, key, path⟩)
    (fun l hl hls => by
      change sp.slot t - 1 ≤ l.slot at hls
      rw [hslot, Nat.add_sub_cancel] at hls
      exact recent l hl hls)
  have hraw : raw.tree ⊆ HonestBlocks r := by
    have hj := (List.getElem?_eq_some_iff.mp proposed.1.1).1
    have hDtime := proposed_evtTime proposed.1
    intro X hX
    refine store_subset_honestBlocks hv hj.le (fun hf => proposed.2 ?_) (hfg ▸ hX.1)
    apply r.2.point.faultyAt_mono _ hf
    exact (cutTime_le hv (Nat.le_succ j) hj).trans
      (hDtime.symm ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le)
  have hpart : (AC.views sp A Φ t true).participants ⊆ seats := by
    rw [show AC.views sp A Φ t true = _ from proposal_views_eq' (r := r) (j := j) hs]
    exact proposal_participants_seated' hv proposed.1
  have hBs : (eraseBlock C).slot < sp.slot t := by
    rw [hslot]; exact Nat.lt_succ_of_lt hCs
  have hV : eraseBlock C ∈ Φ.viableTree Φ.tree := by
    obtain ⟨hB, hFB, W, hW, hv', hBW⟩ := viable
    exact ⟨⟨C, hB, rfl⟩, anc_erase hFB, eraseBlock W, ⟨W, hW, rfl⟩, ⟨W, hv', rfl⟩,
      anc_erase hBW⟩
  have hFault : 2 * (seats \ H).card < seats.card := by
    have hdiff : (seats \ H).card + H.card = seats.card := by
      have h := Finset.card_sdiff_add_card_inter seats H
      rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at h
    clear_value H seats
    omega
  obtain ⟨hw, he⟩ := proposer_walk_extends_sampled_viable_carrier (Φ := Φ)
    (hΦ.symm ▸ htree) (hΦ.symm ▸ hR) (hΦ.symm ▸ hFm) hV hBs (hΦ.symm ▸ hF)
    (sampled_full_prefix_of_proposal (B := C) hv proposed.1 hfg) seats H
    (Finset.filter_subset _ _) hFault hpart votes anchor
  exact ⟨C, viable.1, hraw, .refl, hw, he⟩

open Goldilocks Family in
/-- **`FinalParentLine` from next-slot ballots and viability.** At gaps of at least three,
it suffices that the slot-`(D.slot - 1)` honest ballots lie above `⟨C, PENDING⟩` and that
`C` is either below the accepting floor or viable in the proposal frame. -/
theorem finalParentLine_of_next_ballots {g a z : Time}
    (inputs : ∀ u i j (C D : Beacon (Fintype.card V)), HealthyRun r g →
      DrainedAt ep r g a u z → HonestProposal r i C → HonestProposal r j D → u ≤ C.slot →
      C.slot + 3 ≤ D.slot → slotStart r C.slot + 6 * r.1.ΔAC ≤ z → slotStart r D.slot ≤ z →
      ∀ p e, (eventLog r (r.2.key D.proposer) j)[p]? = some e → e.cut = .fg (.block D true) →
      (∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
        c.signer ∈ r.2.sel (.c1 (D.slot - 1)) → c.slot = D.slot - 1 →
        RunExtends r ⟨C.root, .pending⟩ c.target) ∧
        (Anc (HonestBlocks r) C (fgBeforeCall r (r.2.key D.proposer) j p).F ∨
          let raw := Node.frame (proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)).node
          C ∈ raw.viableTree raw.tree)) :
    FinalParentLine r g a z := by
  refine ⟨fun u i j C D healthy drained hC hD hu hgap hclose hz p e he hc => ?_⟩
  obtain ⟨next, hcase⟩ := inputs u i j C D healthy drained hC hD hu hgap hclose hz p e he hc
  refine hcase.imp id fun viable => ?_
  exact proposal_walk_line_of_next_ballots healthy drained hD hu
    (show D.slot = (D.slot - 1) + 1 by omega) (by omega) hz
    (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1) next viable

open Goldilocks Family in
/-- **`FinalParentLine` from next-slot ballots, a high source and its lock lines.** At gaps of
at least three it suffices that the slot-`(D.slot - 1)` honest ballots lie above
`⟨C, PENDING⟩` (`NextBallotsAbove`, unfolded), that `C` is high above the reset height, and
that every reset-family high lock written at an event `n ≤ j` (up to `D`'s proposal tick) has a
target root comparable with `C`'s. Viability of `C` in the proposal frame, or `C` below the
accepting floor, then follows from `final_seed_viable_or_below_floor_of_lines`. -/
theorem finalParentLine_of_lines {g a z : Time}
    (inputs : ∀ u i j (C D : Beacon (Fintype.card V)), HealthyRun r g →
      DrainedAt ep r g a u z → HonestProposal r i C → HonestProposal r j D → u ≤ C.slot →
      C.slot + 3 ≤ D.slot → slotStart r C.slot + 6 * r.1.ΔAC ≤ z → slotStart r D.slot ≤ z →
      (∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
        c.signer ∈ r.2.sel (.c1 (D.slot - 1)) → c.slot = D.slot - 1 →
        RunExtends r ⟨C.root, .pending⟩ c.target) ∧
      HighAt r (resetHeight r g) C.root ∧
      (∀ l n, n ≤ j → HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
        RootsComparable r l.target.root C.root)) :
    FinalParentLine r g a z := by
  refine finalParentLine_of_next_ballots
    fun u i j C D healthy drained hC hD hu hgap hclose hz p e he hc => ?_
  obtain ⟨next, high, lines⟩ := inputs u i j C D healthy drained hC hD hu hgap hclose hz
  refine ⟨next, ?_⟩
  classical
  let s := D.slot - 1
  have hs : D.slot = s + 1 := by omega
  have hv := healthy.1.1
  have : Nonempty V := ⟨r.2.key D.proposer⟩
  have hΔ := r.1.ΔAC_pos
  have mono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.mul_nonneg (by decide) hΔ.le)
  have hg₀ : g ≤ slotStart r (s - 1) := (gst_le_of_drained drained).trans (mono (by omega))
  have hg : g ≤ slotStart r s := hg₀.trans (mono (Nat.sub_le _ _))
  have hdeadline : slotStart r s + 3 * r.1.ΔAC ≤ z := by
    have hstart : slotStart r D.slot = slotStart r s + 4 * r.1.ΔAC := by
      rw [hs, slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one, slotStart]
    linarith only [hz, hstart, hΔ]
  have hsy : slotStart r s ≤ r.2.horizon :=
    (mono (show s ≤ D.slot by omega)).trans (hz.trans drained.2.2.2.2.2)
  have half : CommitteeHonestHalf r s := committeeHonestHalf_of_healthy_gst hv healthy.2.2 hg
  have bad := committeeHonestHalf_iff.mp half s le_rfl hsy
  have emits := honest_seat_casts hv drained.2.2.2.2.2 healthy.2.2.2.1.2 s (by omega) hg₀
    hdeadline
  -- some seat of committee `s` is honest at the horizon
  obtain ⟨k, hk⟩ : ((r.2.sel (.c1 s)).filter
      fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon).Nonempty := by
    rw [← Finset.card_pos]
    have size := hv.selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at size
    have hcard := Finset.card_filter_add_card_filter_not (s := r.2.sel (.c1 s))
      fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
    change 2 * ((r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card
      < min (Fintype.card V) ep.headSeats at bad
    rw [Nat.min_comm] at bad
    omega
  obtain ⟨hseat, hh⟩ := Finset.mem_filter.mp hk
  obtain ⟨b, ib, hb, hkey, hbs⟩ := emits k hseat hh
  have held := honestProposal_mem_honestBlocks hv healthy.1.2 hC (proposed_slot_pos hC.1)
  exact final_seed_viable_or_below_floor_of_lines healthy drained held high hD hs hg hz hb hbs
    (next b ib hb (hkey.symm ▸ hh) (hkey.symm ▸ hseat) hbs) lines he

end Consensus.EpbsGoldilocks

end
