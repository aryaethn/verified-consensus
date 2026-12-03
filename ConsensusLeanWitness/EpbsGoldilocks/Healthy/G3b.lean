module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.G3

@[expose] public section

/-! # Healthy kit: `g3_bundle`

See `G3.lean` for the run. The bundle states every premise of `HonestProposerPaid` at B1, paid by
`C2`, and its four conclusions. B1 is the only wire proposal of slot 1: a signed part of a wire
object was released by its signer (`Unforgeable`, with every release delivered), and HK releases
one object with an item of slot 1 (`ItemsOk`). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- With `ItemsOk`, two entries of a release list with items of one slot are one entry. -/
theorem ItemsOk.entry_eq : ∀ {R : Rel}, ItemsOk R → ∀ {x y : VH × Time × PH.Object}
    {a b : PH.Item}, x ∈ R → y ∈ R → x.2.2.item? = some a → y.2.2.item? = some b →
    a.slot = b.slot → x = y
  | [], _, _, _, _, _, hx, _, _, _, _ => by cases hx
  | r :: R, h, x, y, a, b, hx, hy, ha, hb, hs => by
    unfold ItemsOk at h
    have ht : ItemsOk R := by
      unfold ItemsOk
      cases hr : r.2.2.item? with
      | none => rw [List.filterMap_cons, hr] at h; exact h
      | some c => rw [List.filterMap_cons, hr, List.map_cons] at h; exact (List.nodup_cons.1 h).2
    have hnot : ∀ {z : VH × Time × PH.Object} {c d : PH.Item}, z ∈ R → r.2.2.item? = some c →
        z.2.2.item? = some d → c.slot ≠ d.slot := by
      intro z c d hz hc hd hcd
      rw [List.filterMap_cons, hc, List.map_cons] at h
      exact (List.nodup_cons.1 h).1 (hcd ▸ List.mem_map_of_mem (List.mem_filterMap.2 ⟨z, hz, hd⟩))
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact absurd hs (hnot hy' ha hb)
    · exact absurd hs.symm (hnot hx' hb ha)
    · exact ItemsOk.entry_eq ht hx' hy' ha hb hs

theorem item?_of_msg {o : PH.Object} {it : PH.Item} (h : o.msg = .item it) : o.item? = some it := by
  cases o; cases h; rfl

/-- A signed part of an object released or received in HK was itself released. -/
theorem wire_released (h : HKOk) {v : VH} {outer : PH.Object} {t : Time}
    (hor : RH.2.releases v outer t ∨ RH.2.receives v outer t) {p : PH.Object}
    (hp : p ∈ outer.parts) {k : Fin N} {ρ : PH.Role} (hauth : p.auth = .signed k ρ) :
    ∃ j, p ∈ RH.2.releasesAt j := by
  have hdel : ∃ (i : Nat) (w : VH) (τ : Time),
      (runH esH).events[i]? = some (Event.deliver w outer τ) := by
    rcases hor with ⟨i, -, ho⟩ | ⟨i, hi⟩
    · obtain ⟨e, he⟩ : ∃ e, esH[i]? = some e := by
        cases he : esH[i]? with
        | none => simp [Run.releasesAt, he] at ho
        | some e => exact ⟨e, rfl⟩
      have hm := mem_relOf_of h.1 he ho
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (h.2.2.2.2 _ hm)
      exact ⟨n, _, _, hn⟩
    · exact ⟨i, v, t, hi⟩
  obtain ⟨i, w, τ, hi⟩ := hdel
  obtain ⟨j, -, -, -, hj⟩ := hk_unforgeable h.1 h.2.1 i w outer τ hi p hp (RH.2.key k)
    (by simp [Run.signerOf, Obj.signer?, hauth]) (Finset.notMem_empty _)
  exact ⟨j, hj⟩

/-- B1 is the only wire proposal of its slot. -/
theorem wire_unique (h : HKOk) {o : PH.Object} (ho : o ∈ (stepE (worldH 3) (.tick v0 4)).2)
    {x : Wire.Item N × Fin N × Nat} (hxo : itemData o = some x) (hs : x.1.slot = x.2.2)
    (hs1 : x.2.2 = 1) {C : Blk} (hC : WireProposal epH RH C) (hCs : C.slot = 1) :
    C = beaconOf x := by
  obtain ⟨v, t, outer, hor, p, hp, it, hpm, hpa, hCit⟩ := hC
  obtain ⟨j, hj⟩ := wire_released h hor hp hpa
  obtain ⟨e, he⟩ : ∃ e, esH[j]? = some e := by
    cases he : esH[j]? with
    | none => simp [Run.releasesAt, he] at hj
    | some e => exact ⟨e, rfl⟩
  have hmp := mem_relOf_of h.1 he hj
  have hoR : o ∈ (runH esH).releasesAt (cutH 3) := by
    rw [releasesAt_sim h.1 esH_B1, simW_cutH (by decide)]; exact ho
  have hmo := mem_relOf_of h.1 esH_B1 hoR
  obtain ⟨hom, hoa⟩ := itemData_some hxo
  have hits : it.slot = x.1.slot := by
    have : C.slot = it.slot := by rw [hCit]; rfl
    rw [← this, hCs, hs, hs1]
  have heq := h.2.2.1.entry_eq hmp hmo (item?_of_msg hpm) (item?_of_msg hom) hits
  have hpo : p = o := congrArg (fun z => z.2.2) heq
  subst hpo
  rw [hom] at hpm
  obtain rfl : x.1 = it := by cases hpm; rfl
  rw [hoa] at hpa
  obtain ⟨hk, -⟩ := Auth.signed.inj hpa
  rw [hCit, ← hk]
  rfl

theorem heldHeads_mem (h : HKOk) (he : EndOk) {z : Nat} (hz : z < 19) (v : VH) (B : Blk)
    (h0 : heldC (worldH z v).S B.slot B k0) (h1 : heldC (worldH z v).S B.slot B k1)
    (k : Fin (Fintype.card VH)) : k ∈ heldHeads epH RH v (z : Time) B := by
  have h2 := heldHeads_ge h he hz v B h0 h1
  rw [Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (le_trans (by simp) h2))]
  exact Finset.mem_univ k

/-- A prompt HEAD vote, released, is disclosed. -/
theorem vote_disclosed (h : HKOk) {i : Nat} {e : Ev} (he : esH[i]? = some e) {W : Wd}
    (hW : simW w0 (esH.take i) = W) {v : VH} {j s tt : Nat} {u : Time} {tgt : Node → Bool}
    {pt : Option (PtcCount N) → Bool} (hok : VoteOk W e v j s u tt tgt pt) :
    ∃ a : HeadVote (Fintype.card VH), a.slot = s ∧ a.signer.val = v.val ∧ tgt a.target = true ∧
      Disclosed epH RH (.head a) := by
  obtain ⟨hs, o, ho, ha⟩ := hok
  obtain ⟨a, hao, hab⟩ := opt_any ha
  obtain ⟨hauth, hsig, hslot, htgt, -⟩ := of_decide_eq_true hab
  exact ⟨a, hslot, hsig, htgt, v, u, o, Or.inl (releases_of h he hW hs ho), o, self_mem_parts o,
    headOf_some hao, hauth⟩

theorem headOf_of_msg {o : PH.Object} {a : HeadVote N} (h : o.msg = .data (.ac (.head a))) :
    headOf o = some a := by
  unfold headOf; rw [h]

theorem loc_seen (S : Sym) (rc : List (Family.ReleaseCheck N)) : (S.loc rc).seen = S.seen := rfl

theorem ndW_st (W : Wd) (v : VH) : (ndW W v).st = (W v).S.loc (W v).rc := rfl

theorem atCut_W8 (h : HKOk) : Reads.atCut RH v1 (cutH 7 + 1) = (W8 v1).S.loc (W8 v1).rc := by
  change ((runH esH).stateBefore (cutH 7 + 1) v1).st = _
  rw [stateBefore_hk h, W8_eq]; exact ndW_st W8 v1

theorem atCut_W8' (h : HKOk) :
    Reads.atCut RH v1 (cutH 7 + 1 + 1) = (W8' v1).S.loc (W8' v1).rc := by
  change ((runH esH).stateBefore (cutH 7 + 1 + 1) v1).st = _
  rw [stateBefore_hk h, simW_take_succ esH_C2, W8_eq]; exact ndW_st W8' v1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
-- One long proof over many reads of the run.
/-- **G3 bundle on HK.** -/
theorem g3_bundle : (epbsSystem epH VH).Valid RH ∧ ¬ (epbsSystem epH VH).Excuse RH ∧
    ∃ (i : Nat) (B : Blk), Proposed epH RH i B ∧
    ReadyRead epH RH (RH.2.key B.proposer) (4 * RH.1.ΔAC * B.slot) ∧ AlignedStart epH RH B.slot ∧
    HeadFaultBound epH RH B.slot 5 (4 * RH.1.ΔAC * B.slot + RH.1.ΔAC) ∧
    (∀ C, WireProposal epH RH C → C.slot = B.slot → C = B) ∧
    B.proposer ≠ B.acPayload.bid.builder ∧
    B.acPayload.bid.value ≤ epH.collateral B.acPayload.bid.builder.val ∧
    ∃ receiver : VH,
      HonestRead RH receiver
        (4 * RH.1.ΔAC * B.slot + RH.1.ΔAC + min RH.1.ΔAC (epH.builderDelay : Time)) ∧
      TimelyIngress epH RH B receiver (4 * RH.1.ΔAC * B.slot + RH.1.ΔAC)
        (4 * RH.1.ΔAC * B.slot + RH.1.ΔAC + min RH.1.ΔAC (epH.builderDelay : Time)) ∧
    ∃ (j : Nat) (C : Blk), Proposed epH RH j C ∧ B.slot < C.slot ∧ C.slot ≤ B.slot + 2 ∧
      ReadyRead epH RH (RH.2.key C.proposer) (4 * RH.1.ΔAC * C.slot) ∧
      (∃ w z status, z ≤ 4 * RH.1.ΔAC * B.slot + 14 * RH.1.ΔAC ∧ ReadyRead epH RH w z ∧
        OnChain epH RH .confirmed w z C status) ∧
      (∀ a : HeadVote (Fintype.card VH), a.slot = B.slot → a.target.root = B.root →
        RH.2.point.HonestAt (RH.2.key a.signer) (4 * RH.1.ΔAC * B.slot + RH.1.ΔAC) →
        ∀ o τ, τ ≤ 4 * RH.1.ΔAC * B.slot + RH.1.ΔAC →
        RH.2.releases (RH.2.key a.signer) o τ → Family.backed o.parts (.head a) →
        Family.backed (Reads.atCut RH (RH.2.key C.proposer) j).seen (.head a)) ∧
      paymentCount (RH.2.sel (.c1 B.slot)).card ≤ (eventualKeys epH RH B).card ∧
      releaseCount (RH.2.sel (.c1 B.slot)).card ≤ (heldHeads epH RH receiver
        (4 * RH.1.ΔAC * B.slot + RH.1.ΔAC + min RH.1.ΔAC (epH.builderDelay : Time)) B).card ∧
      (Goldilocks.Node.frame (Reads.atCut RH (RH.2.key C.proposer) (j + 1)).node).Anc B C ∧
      ∀ v u, 4 * RH.1.ΔAC * B.slot + 14 * RH.1.ΔAC ≤ u → HonestRead RH v u →
        PaidOn epH RH v u .confirmed B := by
  obtain ⟨-, -, -, -, o, ho, hx⟩ := g1Facts
  obtain ⟨x, hxo, hb⟩ := opt_any hx
  obtain ⟨hbp, hg⟩ := of_decide_eq_true hb
  obtain ⟨hs, hs1, hk, hbld, -, -, -, -, hv0, hv1, -⟩ := hbp
  obtain ⟨-, -, -, -, -, -, hlate⟩ := hg
  obtain ⟨hprop, hkey, hslot, hsl⟩ := proposed_B1 hkOk ho hxo hs hs1 hk
  obtain ⟨hlateOk, hall⟩ := g3Facts
  have hG3 : decide (x.2.2 = 1 → G3B x) = true := by
    have := hall o ho; rw [hxo] at this; exact this
  obtain ⟨hval, h50, h51, hparts, hCf⟩ := of_decide_eq_true hG3 hs1
  obtain ⟨-, -, -, o', ho', hx'⟩ := nextFacts
  obtain ⟨y, hyo, hny⟩ := opt_any hx'
  have hGC : decide (nextB y = true → G3C x y) = true := by
    have := hCf o' ho'; rw [hyo] at this; exact this
  obtain ⟨hBc, hCc, p, hpm, hp1⟩ := of_decide_eq_true hGC hny
  simp only [nextB, decide_eq_true_eq] at hny
  obtain ⟨hys, hys2, hyk, -, -, -, -⟩ := hny
  have hkeyC : RH.2.key (beaconOf y).proposer = v1 := hyk
  have hslC : (beaconOf y).slot = 2 := by change y.1.slot = 2; rw [hys, hys2]
  have hslotC : (4 * RH.1.ΔAC * (beaconOf y).slot : Time) = 8 := by rw [hslC]; rfl
  have hcut : (4 * RH.1.ΔAC * (beaconOf x).slot + RH.1.ΔAC +
      min RH.1.ΔAC (epH.builderDelay : Time) : Time) = ((5 : Nat) : Time) := by
    rw [hslot]; rfl
  have hne : (beaconOf x).acPayload.bid.builder ≠ (beaconOf x).proposer := by
    intro h
    have := congrArg Fin.val h; rw [hbld] at this
    change 1 = x.2.1.val at this; rw [hk] at this; cases this
  have hk2 : 2 < (evs 3).length := by have := lens.1; omega
  refine ⟨hk_valid', hk_noExcuse', cutH 3, beaconOf x, hprop, ?_, ?_, headFault_at _ _ _, ?_,
    fun h => hne h.symm, hval, v0, ?_, ?_, cutH 7 + 1, beaconOf y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  -- ReadyRead of B1's proposer
  · rw [hkey, hslot]; exact readyRead_H (by decide) (by decide)
  -- AlignedStart
  · rw [hsl]; exact (healthyBatch1 hkOk endOk 3 hv0 hv1).1
  -- B1 is the only wire proposal of slot 1
  · intro C hC hCs
    rw [hsl] at hCs
    exact wire_unique hkOk ho hxo hs hs1 hC hCs
  -- the receiver `v0`
  · rw [hcut]; exact honestRead_H' (by decide) (by decide)
  · intro a _ _ _ _ _ _ _ _
    rw [hcut]
    exact heldHeads_mem hkOk endOk (z := 5) (by decide) v0 _ h50 h51 a.signer
  -- C2
  · refine ⟨?_, o', ?_, signedProposal_of hyo hys⟩
    · rw [hkeyC, hslotC, events_RH]; exact esH_C2
    · change o' ∈ (runH esH).releasesAt _
      rw [releasesAt_sim hkOk.1 esH_C2, W8_eq]; exact ho'
  · rw [hsl, hslC]; decide
  · rw [hsl, hslC]; decide
  · rw [hkeyC, hslotC]; exact readyRead_H (by decide) (by decide)
  · refine ⟨v0, ((12 : Nat) : Time), p.2, ?_, readyRead_H (by decide) (by decide), ?_⟩
    · rw [hslot]; decide
    · refine onChain_H hkOk endOk (z := 12) (by decide) ?_
      rw [← hp1]; exact hpm
  -- every timely HEAD vote for B1 is in `v1`'s seen log at its proposal
  · intro a ha1 har _ o τ hτ hrel hback
    rw [hslot] at hτ
    have hτ5 : τ ≤ 5 := hτ
    obtain ⟨i, hS, hoi⟩ := hrel
    obtain ⟨e, he, het⟩ : ∃ e, esH[i]? = some e ∧ e.time = τ := by
      rcases hS with hS | ⟨_, hS⟩
      · exact ⟨_, hS, rfl⟩
      · exact ⟨_, hS, rfl⟩
    have hi : i < cutH 5 := by
      by_contra hge
      have hmem : e ∈ esH.drop (cutH 5) := List.mem_iff_getElem?.2
        ⟨i - cutH 5, by rw [List.getElem?_drop, Nat.add_sub_cancel' (by omega)]; exact he⟩
      have := hlateOk e hmem
      rw [het] at this
      exact absurd (le_trans this hτ5) (by decide)
    have hte : (esH.take (cutH 5))[i]? = some e := by rw [List.getElem?_take_of_lt hi, he]
    change o ∈ (runH esH).releasesAt i at hoi
    have hoe : o ∈ (stepE (simW w0 ((esH.take (cutH 5)).take i)) e).2 := by
      rw [List.take_take, Nat.min_eq_left hi.le, ← releasesAt_sim hkOk.1 he]; exact hoi
    obtain ⟨q, hq, hqm, -⟩ := hback
    have hQ := @allParts_at (headQ (beaconOf x) (W8 v1).S.seen) (esH.take (cutH 5)) w0 i e
      hparts hte o hoe q hq
    unfold headQ at hQ
    rw [headOf_of_msg hqm] at hQ
    have hb' := of_decide_eq_true hQ (by rw [ha1, hsl]) har
    rw [hkeyC, atCut_W8 hkOk, loc_seen]
    exact (backed_iff _ _).2 hb'
  -- eventual keys
  · rw [card_sel (fun _ h => by cases h)]
    refine le_trans (by decide : paymentCount 2 ≤ 2) (le_trans
      (by decide : 2 ≤ ({k0, k1} : Finset (Fin N)).card) (Finset.card_le_card ?_))
    intro k hk
    simp only [eventualKeys, Finset.mem_filter]
    refine ⟨sel_univ (fun _ h => by cases h) k, ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · obtain ⟨a, has, hasig, hat, hd⟩ :=
        vote_disclosed hkOk esH_B1 (simW_cutH (by decide)) hv0
      exact ⟨a, by rw [has, hsl], by rw [of_decide_eq_true hat], Fin.ext hasig, hd⟩
    · rw [Finset.mem_singleton] at hk; subst hk
      obtain ⟨a, has, hasig, hat, hd⟩ :=
        vote_disclosed hkOk (esH_at (hz := 18) (z := 3) (by decide) hk2)
          (simW_at (hz := 18) (by decide) hk2.le) hv1
      exact ⟨a, by rw [has, hsl], by rw [of_decide_eq_true hat], Fin.ext hasig, hd⟩
  -- held exact signers at the cutoff
  · rw [card_sel (fun _ h => by cases h), hcut]
    exact heldHeads_ge hkOk endOk (z := 5) (by decide) v0 _ h50 h51
  -- B1 is an ancestor of C2 in `v1`'s frame right after proposing it
  · have hok : (W8' v1).S.Ok := (good_post hkOk esH_C2 W8_eq v1).ok
    rw [hkeyC, atCut_W8' hkOk, hok.frame_loc]
    change Goldilocks.Anc (chainFrame _ _ _).tree _ _
    erw [tree_eq_true]
    simp only [and_true]
    exact (hok.rawRooted.chain.anc_iff_slot hBc hCc).2 (by rw [hsl, hslC]; decide)
  -- paid from `t + 14Δ`
  · intro v u hu hr
    rw [hslot] at hu
    obtain ⟨m, rfl, hm1, hm2⟩ := time_nat (a := 18) (b := 18) hu hr.2.1
    obtain ⟨hfull, e', he', hbind'⟩ := hlate m (List.mem_range'_1.2 ⟨by omega, by omega⟩) v
    exact paid_at hkOk endOk (by omega) v hfull ⟨e', he', hbind'⟩ hne

end Consensus.EpbsGoldilocks.Healthy

end
