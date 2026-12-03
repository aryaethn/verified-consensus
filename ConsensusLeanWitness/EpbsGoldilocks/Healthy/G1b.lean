module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.G1

@[expose] public section

/-! # Healthy kit: `g1_bundle`

See `G1.lean` for the run. The bundle states every premise of `WaitingRevealCanonicalFull` at B1
and of its persistence part (`RetainedViable`, `PtcHonestMajority`, `FastHop`), and both
conclusions: the first qualifying release check fires with the envelope release, and every ready
reader from `t + 10Δ` reads `(B1, FULL)` and sees B1's bid paid. The minimality of the fired check
is shown against every earlier check, eligible or not. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- G1's `qualifies`, on HK. -/
def G1Qual (B : Blk) (q : Family.ReleaseCheck N) : Prop :=
  q.slot = B.slot ∧ 4 * RH.1.ΔAC * B.slot ≤ q.time ∧
    q.time ≤ 4 * RH.1.ΔAC * B.slot + RH.1.ΔAC + min RH.1.ΔAC (epH.builderDelay : Time) ∧
    releaseCount (RH.2.sel (.c1 B.slot)).card ≤ q.signers.card

theorem card_sel {r : Role} (h : ∀ s, r ≠ .proposer s) : (RH.2.sel r).card = 2 := by
  rw [Finset.eq_univ_of_forall (sel_univ h)]; rfl

theorem qual_iff {B : Blk} (hsl : B.slot = 1) (q : Family.ReleaseCheck N) :
    G1Qual B q ↔ QualN q := by
  have h4 : (4 * RH.1.ΔAC * B.slot : Time) = 4 := by rw [hsl]; rfl
  have h5 : (4 + RH.1.ΔAC + min RH.1.ΔAC (epH.builderDelay : Time) : Time) = 5 := rfl
  unfold G1Qual QualN
  rw [h4, h5, card_sel (fun _ h => by cases h), hsl]
  rfl

theorem headFault_at (s den : Nat) (t : Time) : HeadFaultBound epH RH s den t := by
  unfold HeadFaultBound
  dsimp only
  rw [show RH.2.point.faultyAt t = ∅ from rfl, Finset.inter_empty, Finset.card_empty, Nat.mul_zero]
  exact Finset.card_pos.2 ⟨_, Finset.mem_map_of_mem _ (sel_univ (fun _ h => by cases h) k0)⟩

theorem time_nat {d : Time} {a b : Nat} (ha : (a : Time) ≤ d) (hb : d ≤ (b : Time)) :
    ∃ m : Nat, d = m ∧ a ≤ m ∧ m ≤ b := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg _) ha)
  exact ⟨m, rfl, by exact_mod_cast ha, by exact_mod_cast hb⟩

theorem esH_bid : esH[cutH 1 + 1]? = some (.tick v1 2) := esH_tick1 (hz := 18) (z := 1) (by decide)
theorem W2_eq : simW w0 (esH.take (cutH 1 + 1)) = W2 := simW_tick0 (hz := 18) (z := 1) (by decide)
theorem esH_p0 : esH[cutH 5]? = some (.tick v0 6) := esH_tick0 (hz := 18) (z := 5) (by decide)
theorem esH_p1 : esH[cutH 5 + 1]? = some (.tick v1 6) := esH_tick1 (hz := 18) (z := 5) (by decide)
theorem W6_eq : simW w0 (esH.take (cutH 5 + 1)) = W6 := simW_tick0 (hz := 18) (z := 5) (by decide)

theorem releases_of (h : HKOk) {i : Nat} {e : Ev} (he : esH[i]? = some e) {W : Wd}
    (hW : simW w0 (esH.take i) = W) {v : VH} {u : Time} (hs : sendsB v u e = true)
    {o : PH.Object} (ho : o ∈ (stepE W e).2) : RH.2.releases v o u := by
  refine ⟨i, sendsAt_of he hs, ?_⟩
  change o ∈ (runH esH).releasesAt i
  rw [releasesAt_sim h.1 he, hW]; exact ho

theorem ptc_release (h : HKOk) {i : Nat} {e : Ev} (he : esH[i]? = some e) {W : Wd}
    (hW : simW w0 (esH.take i) = W) {v : VH} (hs : sendsB v 6 e = true) (hp : PtcOk W e v)
    {k : Fin (Fintype.card VH)} (hkv : RH.2.key k = v) :
    ∃ a : PtcVote (Fintype.card VH), a.slot = 1 ∧ a.signer = k ∧ ∃ o,
      RH.2.releases (RH.2.key k) o 6 ∧ o.msg = .data (.ac (.ptc a)) ∧
        Wire.authentic o (.ptc a) := by
  obtain ⟨o, ho, ha⟩ := hp
  obtain ⟨a, hao, hab⟩ := opt_any ha
  obtain ⟨hs1, hsig, hauth⟩ := of_decide_eq_true hab
  have hk : a.signer = k := Fin.ext (by rw [hsig, ← hkv]; rfl)
  refine ⟨a, hs1, hk, o, ?_, ptcOf_some hao, ?_⟩
  · rw [hkv]; exact releases_of h he hW hs ho
  · change o.auth = Auth.signed a.signer (.ptc a.slot); rw [hs1]; exact hauth

/-- The ledger at a cut pays a FULL block of the confirmed chain there whose envelope is held. -/
theorem ledger_spent {v : VH} {i : Nat} {L : Loc} (hL : Reads.atCut RH v i = L)
    {B : Blk} (hB : (B, Status.full) ∈ Family.chain L .confirmed)
    (hf : FullHeld L.node.ac.holds id B) (hne : B.acPayload.bid.builder ≠ B.proposer) :
    B.acPayload.bid ∈ (Reads.ledger RH v i .confirmed).spent := by
  subst hL
  unfold Reads.ledger
  exact spent_of_full _ _ _ _ _ _ hB hf hne

/-- A FULL block on a node's confirmed chain at a cut whose envelope the node holds has its bid
spent in that node's ledger at the cut. The cut index is a variable: elaborating terms that
contain `endCut` of HK unfolds the run. -/
theorem spent_at (h : HKOk) (he : EndOk) {z : Nat} (hz : z < 19) (v : VH) {B : Blk} {i : Nat}
    (hi : ((epbsSystem epH VH).trace RH).endCut (z : Time) = i)
    (hB : (B, Status.full) ∈ chainC (worldH z v).S)
    (hf : ∃ e ∈ (worldH z v).S.ac.envelopes, e.1.Binds B id)
    (hne : B.acPayload.bid.builder ≠ B.proposer) :
    B.acPayload.bid ∈ (Reads.ledger RH v i .confirmed).spent := by
  have hok := (good_worldH h hz v).ok
  have h1 : Family.chain ((worldH z v).S.loc (worldH z v).rc) .confirmed = chainC (worldH z v).S :=
    chain_eq hok _
  have h2 : FullHeld ((worldH z v).S.loc (worldH z v).rc).node.ac.holds id B := by
    obtain ⟨e, he', hb⟩ := hf
    exact ⟨e.1, ⟨e.2, he'⟩, hb⟩
  have hB' : (B, Status.full) ∈
      Family.chain ((worldH z v).S.loc (worldH z v).rc) .confirmed := by rw [h1]; exact hB
  have hL : Reads.atCut RH v (((epbsSystem epH VH).trace RH).endCut (z : Time)) =
      (worldH z v).S.loc (worldH z v).rc := localAt_eq h he hz v
  rw [hi] at hL
  exact ledger_spent hL hB' h2 hne

theorem paid_at (h : HKOk) (he : EndOk) {z : Nat} (hz : z < 19) (v : VH) {B : Blk}
    (hB : (B, Status.full) ∈ chainC (worldH z v).S)
    (hf : ∃ e ∈ (worldH z v).S.ac.envelopes, e.1.Binds B id)
    (hne : B.acPayload.bid.builder ≠ B.proposer) :
    PaidOn epH RH v (z : Time) .confirmed B := by
  have h0 := onChain_H h he hz hB
  unfold PaidOn
  dsimp only
  generalize hi : ((epbsSystem epH VH).trace RH).endCut (z : Time) = i
  exact ⟨⟨_, h0⟩, spent_at h he hz v hi hB hf hne⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
-- One long proof over many reads of the run.
/-- **G1 bundle on HK.** -/
theorem g1_bundle : (epbsSystem epH VH).Valid RH ∧ ¬ (epbsSystem epH VH).Excuse RH ∧
    Admissible epH RH availH ∧ ∃ B : Blk, WireProposal epH RH B ∧ Waiting epH RH B ∧
    AlignedStart epH RH B.slot ∧ HeadFaultBound epH RH B.slot 5 (4 * RH.1.ΔAC * B.slot + RH.1.ΔAC) ∧
    (∃ i < RH.2.events.length, ∃ q ∈ Reads.releaseChecksAt RH (RH.2.key B.acPayload.bid.builder) i,
      q.root = B.root ∧ G1Qual B q) ∧
    (∃ i j : Nat, ∃ q,
      (Reads.releaseChecksAt RH (RH.2.key B.acPayload.bid.builder) i)[j]? = some q ∧
      q.root = B.root ∧ G1Qual B q ∧
      (∀ i' j' : Nat, ∀ c, i' < i ∨ (i' = i ∧ j' < j) →
        (Reads.releaseChecksAt RH (RH.2.key B.acPayload.bid.builder) i')[j']? = some c →
          ¬ G1Qual B c) ∧ q.fired = true ∧
      ∃ P : Envelope N, ∃ o ∈ RH.2.releasesAt i, P.Binds B id ∧
        o.msg = .data (.ac (.envelope P)) ∧ Wire.authentic o (.envelope P)) ∧
    RetainedViable epH RH B (4 * RH.1.ΔAC * B.slot + 10 * RH.1.ΔAC) ∧
    PtcHonestMajority epH RH B.slot ∧ FastHop epH RH B ∧ OptimisticFullRead epH RH B ∧
    ∀ v u, 4 * RH.1.ΔAC * B.slot + 10 * RH.1.ΔAC ≤ u → ReadyRead epH RH v u →
      OnChain epH RH .confirmed v u B .full ∧ PaidOn epH RH v u .confirmed B := by
  obtain ⟨heager, hp0, hp1, hnoc, o, ho, hx⟩ := g1Facts
  obtain ⟨x, hxo, hb⟩ := opt_any hx
  obtain ⟨hbp, hg⟩ := of_decide_eq_true hb
  obtain ⟨hs, hs1, hk, hbld, -, h8, -, -, hv0, hv1, -, -, hsend, oe, hoe, he⟩ := hbp
  obtain ⟨hbs, ⟨ob, hob, hbid⟩, hrc, hpre, hvt, hfh, hlate⟩ := hg
  obtain ⟨hprop, hkey, hslot, hsl⟩ := proposed_B1 hkOk ho hxo hs hs1 hk
  have hb1 : RH.2.key (beaconOf x).acPayload.bid.builder = v1 := Fin.ext hbld
  have hk3 : 3 < (evs 3).length := lens.1
  have hev25 := esH_at (hz := 18) (z := 3) (by decide) hk3
  have hW25 := simW_at (hz := 18) (z := 3) (by decide) hk3.le
  obtain ⟨P, hP, hPb⟩ := opt_any he
  obtain ⟨hPa, hPbind⟩ := of_decide_eq_true hPb
  obtain ⟨q, hq19, hqb⟩ := opt_any hrc
  obtain ⟨hqr, hqq, hqf⟩ := of_decide_eq_true hqb
  have hchk : ∀ i (e : Ev), esH[i]? = some e →
      Reads.releaseChecksAt RH (RH.2.key (beaconOf x).acPayload.bid.builder) i =
        rcW (simW w0 (esH.take i)) e v1 := fun i e hie => by
    rw [hb1]; exact releaseChecksAt_eq hkOk hie v1
  have hlen : cutH 3 + 3 < RH.2.events.length := by
    rw [events_RH]; exact (List.getElem?_eq_some_iff.1 hev25).1
  refine ⟨hk_valid', hk_noExcuse', hk_admissible', beaconOf x,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- WireProposal
  · exact ⟨v0, 4, o, Or.inl (releases_of hkOk esH_B1 (simW_cutH (by decide)) (by decide) ho), o,
      self_mem_parts o, signedProposal_of hxo hs⟩
  -- Waiting
  · obtain ⟨b', hb', hbb⟩ := opt_any hbid
    obtain ⟨rfl, hba⟩ := of_decide_eq_true hbb
    refine ⟨fun h => ?_, ?_, ⟨v1, 2, ob, Or.inl (releases_of hkOk esH_bid W2_eq (by decide) hob),
      ob, self_mem_parts ob, bidMsg_some hb', hba⟩, hbs, honest_H _ _⟩
    · have := congrArg Fin.val h; rw [hbld] at this
      change 1 = x.2.1.val at this; rw [hk] at this; cases this
    · rw [hbld]; exact heager
  -- AlignedStart
  · rw [hsl]; exact (healthyBatch1 hkOk endOk 3 hv0 hv1).1
  · exact headFault_at _ _ _
  -- a qualifying check
  · refine ⟨cutH 3 + 3, hlen, q, ?_, hqr, (qual_iff hsl q).2 hqq⟩
    rw [hchk _ _ hev25, hW25]; exact List.mem_of_getElem? hq19
  -- the first qualifying check fires, with the envelope release
  · refine ⟨cutH 3 + 3, 19, q, ?_, hqr, (qual_iff hsl q).2 hqq, ?_, hqf, P, oe, ?_, hPbind,
      envOf_some hP, ?_⟩
    · rw [hchk _ _ hev25, hW25]; exact hq19
    · intro i' j' c hij hc hqc
      have hlt : i' ≤ cutH 3 + 3 := by omega
      have hi' : i' < esH.length := by rw [show esH = RH.2.events from rfl]; omega
      have hev' : esH[i']? = some (esH[i']'hi') := List.getElem?_eq_getElem hi'
      have hcq := (qual_iff hsl c).1 hqc
      rcases hij with hlt' | ⟨hii, hj⟩
      · rw [hchk _ _ hev'] at hc
        have hte : (esH.take (cutH 3 + 3))[i']? = some (esH[i']'hi') := by
          rw [List.getElem?_take_of_lt hlt', hev']
        have := noCheck_at _ w0 hnoc hte c
        rw [List.take_take, Nat.min_eq_left hlt'.le] at this
        exact absurd (decide_eq_true hcq) (by rw [this (List.mem_of_getElem? hc)]; decide)
      · rw [hii, hchk _ _ hev25, hW25] at hc
        have := hpre j' hj
        rw [hc] at this
        simp only [Option.all_some, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not] at this
        exact this hcq
    · rw [releasesAt_at hkOk (by decide) hk3]; exact hoe
    · exact hPa
  -- RetainedViable
  · intro v u hu1 hu2 _ _
    rw [hslot] at hu1 hu2
    obtain ⟨m, rfl, hm1, hm2⟩ := time_nat (a := 4) (b := 14) hu1 (le_of_le_of_eq hu2 rfl)
    have hm19 : m < 19 := by omega
    have hok := (good_worldH hkOk hm19 v).ok
    dsimp only
    rw [localAt_eq hkOk endOk hm19, hok.frame_loc]
    erw [tree_eq_true, hok.rawRooted.mem_viableTree]
    exact hvt m (List.mem_range'_1.2 ⟨hm1, by omega⟩) v
  -- PtcHonestMajority
  · rw [hsl]
    unfold PtcHonestMajority
    dsimp only
    have h6 : (4 * RH.1.ΔAC * ((1 : Nat) : Time) + 2 * RH.1.ΔAC : Time) = 6 := rfl
    have h8 : (6 + 2 * RH.1.ΔAC : Time) = 8 := rfl
    rw [h6, h8]
    classical
    refine lt_of_le_of_lt (Finset.card_filter_le _ _) ?_
    rw [card_sel (fun _ h => by cases h)]
    refine lt_of_lt_of_le (by decide : 2 < 2 * 2) (Nat.mul_le_mul_left 2
      (le_trans (by decide : 2 ≤ ({k0, k1} : Finset (Fin N)).card) (Finset.card_le_card ?_)))
    intro k hk
    have hrel : ∃ a : PtcVote (Fintype.card VH), a.slot = 1 ∧ a.signer = k ∧ ∃ o,
        RH.2.releases (RH.2.key k) o 6 ∧ o.msg = .data (.ac (.ptc a)) ∧
          Wire.authentic o (.ptc a) := by
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact ptc_release hkOk esH_p0 (simW_cutH (by decide)) (by decide) hp0 rfl
      · rw [Finset.mem_singleton] at hk; subst hk
        exact ptc_release hkOk esH_p1 W6_eq (by decide) hp1 rfl
    obtain ⟨a, ha1, hak, op, hop, hom, hoa⟩ := hrel
    simp only [Finset.mem_filter]
    exact ⟨⟨sel_univ (fun _ h => by cases h) k, a, ha1, hak, RH.2.key k, 6, op, by decide,
      Or.inl hop, op, self_mem_parts op, hom, hoa⟩, honest_H _ _, a, ha1, hak, op, hop, hom, hoa⟩
  -- FastHop
  · intro k _ v _
    rw [hslot]
    refine ⟨((4 : Nat) : Time), by decide, by decide, ?_⟩
    dsimp only
    obtain ⟨hmem, ⟨e', he', hbind', ob', hob', hobe⟩, hk0, hk1⟩ := hfh v
    have hok := (good_worldH hkOk (z := 4) (by decide) v).ok
    refine ⟨?_, ?_, ?_⟩
    · rw [localAt_eq hkOk endOk (z := 4) (by decide), hok.frame_loc]; exact hmem
    · rw [localAt_eq hkOk endOk (z := 4) (by decide), loc_ac]
      exact ⟨e'.1, ⟨e'.2, he'⟩, hbind', ⟨ob'.2, by rw [← hobe]; exact hob'⟩⟩
    · rw [card_sel (fun _ h => by cases h)]
      exact heldHeads_ge hkOk endOk (z := 4) (by decide) _ (beaconOf x) hk0 hk1
  -- OptimisticFullRead
  · intro _ _ _ v _ _
    rw [hslot]
    exact ⟨8, by decide, by decide, honestRead_H' (by decide) (by decide),
      onChain_H hkOk endOk (z := 8) (by decide) (h8 v)⟩
  -- persistence and payment from `t + 10Δ`
  · intro v u hu hr
    rw [hslot] at hu
    obtain ⟨m, rfl, hm1, hm2⟩ := time_nat (a := 14) (b := 18) hu hr.2.1
    have hm19 : m < 19 := by omega
    obtain ⟨hfull, e', he', hbind'⟩ := hlate m (List.mem_range'_1.2 ⟨hm1, by omega⟩) v
    have hon := onChain_H hkOk endOk hm19 hfull
    refine ⟨hon, paid_at hkOk endOk hm19 v hfull ⟨e', he', hbind'⟩ ?_⟩
    intro h
    have := congrArg Fin.val h; rw [hbld] at this
    change 1 = x.2.1.val at this; rw [hk] at this; cases this

end Consensus.EpbsGoldilocks.Healthy

end
