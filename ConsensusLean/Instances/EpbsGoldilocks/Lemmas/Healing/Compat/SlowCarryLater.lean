module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import Mathlib.Tactic.Ring

/-! # The later-slot majority for a slow source -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A regular confirmation counts a horizon-honest signer. The honest committee's
HEADs only need to be held; the confirmation's score supplies resolution for the
intersection. In particular this does not assume any honest target descends
from the reader's finalized block. -/
theorem slowCarry_regularSupporter (hv : (epbsSystem ep V).Valid r)
    {g aR z : Time} {u : Nat} (hD : DrainedAt ep r g aR u z)
    {v : V} {i s : Nat} {R : Tally (Fintype.card V)} {x : Node}
    (hR : RegularRead r v i R s x) (hiZ : r.2.cutTime (i + 1) ≤ z)
    (hs : 1 ≤ s) (hg : g ≤ 4 * r.1.ΔAC * (s - 1 : Nat)) :
    ∃ a ∈ R.heads.support, ∃ j ≤ i, EmittedAt r a j ∧ a.slot = s ∧
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon ∧ Extends R.frame x a.target := by
  classical
  obtain ⟨hi, hvi, hRin, hk, hRs, hconf⟩ := regularRead_iff.mp hR
  obtain ⟨-, hcall, hn, htime, A, hAT, hpre, hpost, hstart, -⟩ := regular_event hv v hRin hk
  obtain ⟨ht, hjoin, hh, -, hpooled, -⟩ := AC.regTally_iff.mp hAT
  rw [hRs] at ht
  have hΔ := r.1.ΔAC_pos
  have ht' : R.time = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := by
    rw [ht]; change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC = _
    push_cast; ring
  have hts : (params (Reads.atCut r v i)).slot R.time = s + 1 := by
    apply ProtocolBlocks.slot_of_mem
    · change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) ≤ R.time
      rw [ht']; push_cast; linarith
    · change R.time < 4 * r.1.ΔAC * ((s + 1 + 1 : Nat) : Int)
      rw [ht']; push_cast; linarith
  have hrest : ∀ j ≤ i, RestartAt r v j → evtTime r j ≤ 4 * r.1.ΔAC * s := by
    intro j hj hr
    obtain ⟨w, hw⟩ := restart_event hv hr
    have hji : j < i := lt_of_le_of_ne hj (by rintro rfl; exact hn w hw)
    have h := restart_le_atCut r hv v hji hw
    unfold AC.joined at hjoin
    rw [hts] at hjoin
    have he := WithBot.coe_le_coe.mp (h.trans (hstart ▸ hjoin))
    rw [evtTime_of hw]
    refine he.trans (le_of_eq ?_)
    change 4 * r.1.ΔAC * (((s + 1 : Nat) : Int) - 1) = 4 * r.1.ΔAC * (s : Int)
    push_cast; ring
  have hfreeze : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ evtTime r i := by linarith
  have hg' : g ≤ 4 * r.1.ΔAC * s := hg.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.sub_le s 1) (by linarith))
  let H := (r.2.sel (.c1 s)).filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  have hH : H ⊆ R.heads.participants := by
    intro k hkH
    obtain ⟨hkS, hkh⟩ := Finset.mem_filter.mp hkH
    obtain ⟨a, j, ha, hak, has⟩ := honest_seat_casts hv hD.2.2.2.2.2 hD.2.2.1.2.1.2
      s hs hg (hfreeze.trans hiZ) k hkS hkh
    obtain ⟨Q, hQ, hQa, hqh⟩ := emittedAt_iff.mp ha
    obtain ⟨hSend, hqt, -, hupper⟩ := head_cast_sends hv hQ hQa
    rw [has] at hupper
    have hτ : max (max (evtTime r j) g) (4 * r.1.ΔAC * s) ≤
        4 * r.1.ΔAC * s + r.1.ΔAC := max_le (max_le hupper (by linarith)) (by linarith)
    have hbound := deadline_le (r := r) (y := v) (k := i) (τ := max (evtTime r j) g)
      (δ := r.1.ΔAC) hrest
    have hold (b : HeadVote (Fintype.card V)) (hb : b.slot = a.slot) w
        (hm : (b, w) ∈ (Reads.atCut r v i).node.ac.heads) : b ∈ R.heads.held :=
      hh b w (hpre _ hm) (hb.trans (has.trans hRs.symm))
    rcases head_held_before_of_max hv hD.2.2.2.1.1 (hqt ▸ hqh) hSend
        (T := 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) (by rw [has]; linarith)
        (by rw [has]; linarith) hvi ⟨hi, hcall⟩ hiZ (by rw [has]; linarith)
        (has.symm ▸ hfreeze) (has.symm ▸ hrest) with h | h
    · obtain ⟨w, -, hw⟩ := h
      exact Finset.mem_image.mpr ⟨a, hold a rfl w hw, hak⟩
    · obtain ⟨b, -, -, -, -, hbk, -, hbs, -, ⟨w, -, hw⟩, -⟩ := h
      exact Finset.mem_image.mpr ⟨b, hold b hbs w hw, hbk.trans hak⟩
  have hsub : R.heads.participants ⊆ r.2.sel (.c1 s) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨w, hw, hbs⟩ := hpooled b hb
    exact (hbs.trans hRs) ▸
      (Compat.seated_iff.mp (Compat.seated_atCut hv v (i + 1))).2 _ (hpost _ hw)
  have hsize : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
    have h := hv.selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hsize]; exact lt_min (Fintype.card_pos_iff.mpr ⟨v⟩) ep.headSeats_pos)
  have hiH : evtTime r i ≤ r.2.horizon := hiZ.trans hD.2.2.2.2.2
  have hSeat := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hD.2.2.1 (s := s)
    (max_le (by linarith) (by positivity)) (by linarith)) hne
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := r.2.sel (.c1 s)) (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hHc : R.heads.participants.card < 2 * H.card := by
    dsimp only [H]
    rw [hsize] at hSeat
    have := Finset.card_le_card hsub
    omega
  obtain ⟨S, hSc, hSP, hSV⟩ := Compat.exists_score_set (D := R.heads) (P := Extends R.frame x)
  have hScore : R.heads.participants.card < 2 * S.card :=
    hSc ▸ (Confirmation.deepest_spec hconf).1.2
  obtain ⟨k, hkH, hkS⟩ : ∃ k ∈ H, k ∈ S := by
    by_contra! h
    have hDisj : Disjoint H S := Finset.disjoint_left.mpr h
    have hle := Finset.card_le_card (Finset.union_subset hH hSP)
    rw [Finset.card_union_of_disjoint hDisj] at hle
    omega
  obtain ⟨a, haH, hak, haS, hax, -⟩ := hSV k hkS
  have hhon := (Finset.mem_filter.mp hkH).2
  obtain ⟨w, hw, has⟩ := hpooled a haH
  obtain ⟨j, hj, hjE⟩ := pool_ballot_emitted hv (i := i + 1) hi (hpost _ hw) (by
    rw [hak]; exact fun hf => hhon (r.2.point.faultyAt_mono (hiZ.trans hD.2.2.2.2.2) hf))
  have haj : j ≤ i := by omega
  have hah : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := by rw [hak]; exact hhon
  exact ⟨a, haS, j, haj, hjE, has.trans hRs, hah, hax⟩

/-- The counted supporter of the slow source's writing confirmation is above the
source itself and was emitted by the horizon of the drain. -/
theorem slowCarry_sourceSupporter (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ)
    {L : Lock} {n i : Nat} {w : V} {R : Tally (Fintype.card V)} {x : Node}
    (hL : SourceLock r σ L n) (hR : RegularRead r w i R L.slot x)
    (hiZ : r.2.cutTime (i + 1) ≤ z) (hLx : RunExtends r L.target x) :
    ∃ a j, EmittedAt r a j ∧ a.slot = L.slot ∧ r.2.cutTime (j + 1) ≤ z ∧
      BallotAbove r L.target.root a := by
  obtain ⟨hs, hg⟩ := slowSource_prevSlot_after_gst hD hσ hL
  obtain ⟨a, -, j, hj, ha, has, -, hxa⟩ := slowCarry_regularSupporter hv hD hR hiZ hs hg
  obtain ⟨hi, hih, hRin, -, -, -⟩ := regularRead_iff.mp hR
  have hsup := runExtends_of_tally hv hi hih hRin hxa
  obtain ⟨C, hC, hLa⟩ := runExtends_trans hLx hsup
  obtain ⟨Q, hQ, hQa, hHon⟩ := emittedAt_iff.mp ha
  obtain ⟨T, hTs, hTr⟩ := emitted_target_held hv hQ hQa
  have ht : r.2.cutTime (j + 1) = Q.time := (head_cast_sends hv hQ hQa).2.1
  have hT := store_subset_honestBlocks hv (emittedAt_lt_length hv ha) (ht ▸ hHon) hTs
  let Φ : Frame (Fintype.card V) := ⟨HonestBlocks r, C, ∅⟩
  have hroot := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  obtain ⟨P, hP, hPr⟩ := root_of_extends_left (Φ := Φ) ⟨T, hT, hTr⟩ hLa
  have hPa : Extends Φ ⟨P.root, L.target.status⟩ a.target := by
    rw [hPr, show (⟨L.target.root, L.target.status⟩ : Node) = L.target by cases L.target; rfl]
    exact hLa
  obtain ⟨B, hB, hBr, hPB⟩ := anc_of_extends (Φ := Φ) hroot hP hPa
  exact ⟨a, j, ha, has, (cutTime_le hv (by omega) (by omega)).trans hiZ,
    ballotAbove_iff.mpr ⟨P, hP, hPr, B, hB, hBr, hPB⟩⟩

/-- Compare a slow source with a high source at the cast. An older high source
is carried by one honest supporter of the slow source, an equal-label source
compares by its actual writing read, and a newer source uses the induction
hypothesis on its counted ballot before the cast. -/
theorem slowCarry_highSource_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {L K : Lock} {n i j σ H : Nat} {w : V} {R : Tally (Fintype.card V)} {x : Node}
    (hR : RegularRead r w i R L.slot x) (hLx : RunExtends r L.target x)
    (hg : g ≤ 4 * r.1.ΔAC * L.slot) (hz : 4 * r.1.ΔAC * L.slot + 3 * r.1.ΔAC ≤ z)
    (hK : HighLock r σ H K n) (hn : n ≤ j) (hF : CommitteeHonestHalf r σ)
    (hFast : ∀ a i', EmittedAt r a i' → r.2.cutTime (i' + 1) ≤ z → K.slot < a.slot →
      BallotAbove r K.target.root a)
    (hSupport : ∃ a i', EmittedAt r a i' ∧ a.slot = L.slot ∧ r.2.cutTime (i' + 1) ≤ z ∧
      BallotAbove r L.target.root a)
    (hPrior : ∀ a i', i' < j → EmittedAt r a i' → L.slot < a.slot → BallotAbove r L.target.root a) :
    RootsComparable r K.target.root L.target.root := by
  have hcoh := heldBlocks_coherent hv hnc
  rcases lt_trichotomy K.slot L.slot with hlt | heq | hgt
  · obtain ⟨a, k, ha, has, hkz, hLa⟩ := hSupport
    exact rootsComparable_of_common_ballot hcoh (hFast a k ha hkz (has ▸ hlt)) hLa
  · obtain ⟨v, k, Q, y, hQ, -⟩ := jointLock_writer hv (highLock_iff.mp hK).1
    have hC := olderLock_comparable_of_savedRead hv hnc hnet hQ (heq.symm ▸ hR)
      hLx (heq.symm ▸ hg) (heq.symm ▸ hz)
    obtain ⟨a, k', -, -, -, hKa, -⟩ := countedBallot_joint hv hF (highLock_iff.mp hK).1
    obtain ⟨b, k'', -, -, -, hLb⟩ := hSupport
    exact rootsComparable_of_nodesComparable hv hnc (exists_of_ballotAbove hKa)
      (exists_of_ballotAbove hLb) (nodesComparable_iff.mpr (nodesComparable_iff.mp hC).symm)
  · obtain ⟨a, k, hk, ha, has, hKa, -⟩ := countedBallot_joint hv hF (highLock_iff.mp hK).1
    exact rootsComparable_of_common_ballot hcoh hKa (hPrior a k (hk.trans_le hn) ha (has ▸ hgt))

/-- After the first successor, the honest strict majority of the preceding
batch supports the slow source in the cast's actual walk. Unlike the first
successor, this transfer does not use a regular writer's particular tally. -/
theorem slowCarry_laterMajority (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ)
    {L : Lock} {n : Nat} (hL : SourceLock r σ L n)
    {j : Nat} {b : HeadVote (Fintype.card V)} {Q : Tally (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r (r.2.key b.signer) j) (hQb : Q.emittedHead = some b)
    (hHon : r.2.point.HonestAt (r.2.key b.signer) Q.time) (hjz : r.2.cutTime (j + 1) ≤ z)
    (hGap : L.slot + 1 < b.slot)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = L.target.root)
    (hPQ : ∃ B ∈ Q.frame.tree, B.root = P.root)
    (hPrior : ∀ a i, i < j → EmittedAt r a i → a.slot = b.slot - 1 →
      BallotAbove r L.target.root a)
    (hFinal : ∀ a i, EmittedAt r a i → a.slot = b.slot - 1 → ∀ B ∈ HonestBlocks r,
      B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key b.signer) (j + 1)).node.fg.F B)
    (hShape : ∀ a i, EmittedAt r a i → a.slot = b.slot - 1 → ∀ B ∈ HonestBlocks r,
      B.root = a.target.root → B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending))
    {A : State (Fintype.card V)}
    (hWalk : WalkInput (params (Reads.atCut r (r.2.key b.signer) j)) Q false A) :
    let M := AC.views (params (Reads.atCut r (r.2.key b.signer) j)) A Q.frame Q.time false
    ∃ S : Finset (Fin (Fintype.card V)), M.participants.card < 2 * S.card ∧
      ∀ k ∈ S, ∃ a ∈ M.held, a.signer = k ∧ a ∈ M.support ∧
        Extends Q.frame ⟨P.root, .pending⟩ a.target ∧
        ∀ c ∈ M.held, c.signer = k → c = a := by
  intro M
  have hb : EmittedAt r b j := emittedAt_iff.mpr ⟨Q, hQ, hQb, hHon⟩
  have hj := emittedAt_lt_length hv hb
  have hcut : r.2.cutTime (j + 1) = Q.time := by
    obtain ⟨e, he, ht⟩ := cast_event r hv hQ hQb
    simp only [Model.Run.cutTime, he]; exact ht
  have hHon' := hcut ▸ hHon
  obtain ⟨A', hkind, hslot, -, -⟩ := walkInput_of_head_cast r hv hQ hQb
  obtain ⟨-, -, -, -, W, hW, -⟩ := voter_event hv _ hQ hkind
  have hQs : Q.slot = b.slot - 1 := (AC.voterTally_iff.mp hW).2.1.trans (by rw [← hslot])
  have hg := (slowSource_window_after_gst hD hσ hL
    (show (L.slot : Int) - ep.k < (b.slot - 1 - 1 : Nat) by
      have := ep.two_le_k
      omega)).2
  have hz : 4 * r.1.ΔAC * (b.slot - 1 : Nat) + 3 * r.1.ΔAC ≤ z := by
    have hΔ := r.1.ΔAC_pos
    have ht := (emittedAt_time hv hb).1.trans hjz
    rw [show ((b.slot - 1 : Nat) : Int) = (b.slot : Int) - 1 by omega]
    linarith
  have hMaj := honestViewMajority_iff.mp (honestViewMajority_of_drained hv hnc hD)
  obtain ⟨S, -, hS, -, hVotes⟩ :=
    hMaj _ j Q (b.slot - 1) hj hHon' hQ hkind hQs (by omega) hg hz hFinal hShape
  have hM : Q.heads = M := (congrArg Tally.heads (List.cons.inj hWalk).1).symm
  refine ⟨S, hM ▸ hS, fun k hk => ?_⟩
  obtain ⟨-, -, a, ha, hak, has, hsup, hu, hT, i, hij, hi⟩ := hVotes k hk
  obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp (hPrior a i hij hi has)
  have hRP : R = P := (heldBlocks_coherent hv hnc).1
    (honestBlocks_subset_held hR) (honestBlocks_subset_held hP) (hRr.trans hPr.symm)
  have hExt : RunExtends r ⟨P.root, .pending⟩ a.target := by
    rw [← hRP]
    rw [show a.target = ⟨a.target.root, a.target.status⟩ by cases a.target; rfl, ← hTr]
    exact runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT _
  exact ⟨a, hM ▸ ha, hak, hM ▸ hsup, runExtends_in_cast hv hnc hQ hQb hj hHon' hExt hPQ hT,
    fun c hc hck => hu c (hM.symm ▸ hc) hck⟩

end Consensus.EpbsGoldilocks

end
