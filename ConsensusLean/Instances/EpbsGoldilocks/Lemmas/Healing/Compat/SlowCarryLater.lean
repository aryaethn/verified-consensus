module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RegularSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SlotStartOwn
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import Mathlib.Tactic.Ring

/-! # The later-slot majority for a slow source -/

public section

namespace Consensus.EpbsGoldilocks

open Family FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Two live targets at the same honest cut are refined-comparable in the run.
This is the native local lock chain, regardless of their labels or write kinds. -/
theorem liveLocks_comparable_atCut (hv : (epbsSystem ep V).Valid r)
    {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hh : r.2.point.HonestAt v (r.2.cutTime i))
    {t : Time} {l m : Lock} :
    let L := Reads.atCut r v i
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    l ∈ AC.live (Family.params L) L.node.ac Φ t →
    m ∈ AC.live (Family.params L) L.node.ac Φ t → NodesComparable r l.target m.target := by
  intro L Φ hl hm
  obtain ⟨-, hRoot, -, -, hChain⟩ := Family.frame_wellFormed_atCut r v i
  have h := AC.locksComparable_iff.mp (AC.live_comparable_of_chain (t := t) hRoot hChain)
    l hl m hm (AC.live_root hl) (AC.live_root hm)
  have hsub := store_subset_honestBlocks hv hi hh
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1).1
  exact nodesComparable_iff.mpr (h.imp
    (fun hx => runExtends_of_local hsub (hsub hF) (LocalExtends.of_erase hx))
    (fun hx => runExtends_of_local hsub (hsub hF) (LocalExtends.of_erase hx)))

/-- A regular confirmation counts a horizon-honest signer. The honest committee's
HEADs only need to be held; the confirmation's score supplies resolution for the
intersection. In particular this does not assume any honest target descends
from the reader's finalized block. -/
theorem slowCarry_regularSupporter_of_service (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hHl : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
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
    obtain ⟨a, j, ha, hak, has⟩ := honest_seat_casts hv hzH hHl.2.1.2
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
    rcases head_held_before_of_max hv hnet (hqt ▸ hqh) hSend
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
  have hiH : evtTime r i ≤ r.2.horizon := hiZ.trans hzH
  have hSeat := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hHl (s := s)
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
    rw [hak]; exact fun hf => hhon (r.2.point.faultyAt_mono (hiZ.trans hzH) hf))
  have haj : j ≤ i := by omega
  have hah : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := by rw [hak]; exact hhon
  exact ⟨a, haS, j, haj, hjE, has.trans hRs, hah, hax⟩

/-- `slowCarry_regularSupporter_of_service` in a drained run. -/
theorem slowCarry_regularSupporter (hv : (epbsSystem ep V).Valid r)
    {g aR z : Time} {u : Nat} (hD : DrainedAt ep r g aR u z)
    {v : V} {i s : Nat} {R : Tally (Fintype.card V)} {x : Node}
    (hR : RegularRead r v i R s x) (hiZ : r.2.cutTime (i + 1) ≤ z)
    (hs : 1 ≤ s) (hg : g ≤ 4 * r.1.ΔAC * (s - 1 : Nat)) :
    ∃ a ∈ R.heads.support, ∃ j ≤ i, EmittedAt r a j ∧ a.slot = s ∧
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon ∧ Extends R.frame x a.target :=
  slowCarry_regularSupporter_of_service hv hD.2.2.2.1.1 hD.2.2.2.2.2 hD.2.2.1 hR hiZ hs hg

/-- The counted supporter of the slow source's writing confirmation is above the
source itself and was emitted by the horizon of the drain. -/
theorem slowCarry_sourceSupporter (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    {L : Lock} {i : Nat} {w : V} {R : Tally (Fintype.card V)} {x : Node}
    (hs : 1 ≤ L.slot) (hg : g ≤ 4 * r.1.ΔAC * (L.slot - 1 : Nat))
    (hR : RegularRead r w i R L.slot x)
    (hiZ : r.2.cutTime (i + 1) ≤ z) (hLx : RunExtends r L.target x) :
    ∃ a j, EmittedAt r a j ∧ a.slot = L.slot ∧ r.2.cutTime (j + 1) ≤ z ∧
      BallotAbove r L.target.root a ∧ RunExtends r L.target a.target := by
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
    ballotAbove_iff.mpr ⟨P, hP, hPr, B, hB, hBr, hPB⟩, C, hC, hLa⟩

/-- The source is already held honestly by the deadline of its counted ballot.
The regular write itself can occur after that deadline. -/
theorem slowCarry_held_early (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {P : Beacon (Fintype.card V)}
    (hP : P ∈ HonestBlocks r) {a : HeadVote (Fintype.card V)} {j : Nat}
    (ha : EmittedAt r a j) (hPa : BallotAbove r P.root a) :
    ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      P ∈ (Reads.atCut r x i).node.fg.tree ∧
      r.2.cutTime i ≤ 4 * r.1.ΔAC * a.slot + r.1.ΔAC := by
  obtain ⟨q, hq, hqa, hh⟩ := emittedAt_iff.mp ha
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
  obtain ⟨P', hP', hP'r, T', hT', hT'r, hPT⟩ := ballotAbove_iff.mp hPa
  have hc := heldBlocks_coherent hv hnc
  obtain rfl : P' = P := hc.1 (honestBlocks_subset_held hP') (honestBlocks_subset_held hP) hP'r
  obtain rfl : T' = T := hc.1 (honestBlocks_subset_held hT')
    (mem_heldBlocks.mpr ⟨_, _, hT⟩) (hT'r.trans hTr.symm)
  have ht : r.2.cutTime (j + 1) = q.time := (head_cast_sends hv hq hqa).2.1
  refine ⟨r.2.key a.signer, j + 1, emittedAt_lt_length hv ha,
    ht ▸ hh, ?_, (emittedAt_time hv ha).2⟩
  exact anc_stored hv _ le_rfl hT (store_anc_of_held_anc hc (hPT.mono honestBlocks_subset_held) hT)

/-- Compare the slow source with an older reset seed through the counted ballot.
If the seed is above the source, seed carry suffices. Otherwise the source has
at least the seed's FG height in the source writer's store. -/
theorem slowCarry_seed_split (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {z : Time} {H q : Nat}
    {P : Beacon (Fintype.card V)} {v : V} {i : Nat} {ρ : Nat}
    (hi : i ≤ r.2.events.length) (hHon : r.2.point.HonestAt v (r.2.cutTime i))
    (hP : P ∈ (Reads.atCut r v i).node.fg.tree) (hSeed : HighAt r H ρ)
    {a : HeadVote (Fintype.card V)} (hPa : BallotAbove r P.root a)
    (hSa : BallotAbove r ρ a)
    (hFast : ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → q < b.slot → BallotAbove r ρ b) :
    (∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → q < b.slot → BallotAbove r P.root b) ∨
      HighAt r H P.root := by
  have hcoh := heldBlocks_coherent hv hnc
  have hHeld (w : V) (k : Nat) : (Reads.atCut r w k).node.fg.tree ⊆ HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, k, h⟩
  obtain ⟨w, k, hk, hwh, S, hS, hSr, hSh⟩ := highAt_iff.mp hSeed
  have hC := rootsComparable_of_common_ballot hcoh hPa hSa
  rcases rootsComparable_iff.mp hC P (hHeld v i hP) rfl S (hHeld w k hS) hSr with hPS | hSP
  · left
    intro b j hb hjz hq
    have hPS' := (store_anc_of_held_anc hcoh hPS hS).mono (store_subset_honestBlocks hv hk hwh)
    obtain ⟨S', hS', hS'r, B, hB, hBr, hSB⟩ := ballotAbove_iff.mp (hFast b j hb hjz hq)
    have he : S' = S := hcoh.1 (honestBlocks_subset_held hS') (hHeld w k hS) (hS'r.trans hSr.symm)
    exact ballotAbove_iff.mpr ⟨P, store_subset_honestBlocks hv hi hHon hP, rfl,
      B, hB, hBr, hPS'.trans (he ▸ hSB)⟩
  · right
    have hSP' := store_anc_of_held_anc hcoh hSP hP
    have hSi : S ∈ (Reads.atCut r v i).node.fg.tree :=
      anc_stored hv v le_rfl hP hSP'
    have hr (w : V) (k : Nat) := (AC.nodeChain_iff.mp (nodeChain_atCut r w k)).1
    have hσ := ProtocolBlocks.σ_eq_of_mem (hr w k) (hr v i) hcoh.1
      (hHeld w k) (hHeld v i) hS hSi
    exact highAt_iff.mpr ⟨v, i, hi, hHon, P, hP, rfl,
      lt_of_lt_of_le (hσ ▸ hSh) (Goldilocks.Healing.h_le_of_store_anc (hr v i) hSP')⟩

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
      BallotAbove r L.target.root a ∧ RunExtends r L.target a.target)
    (hPrior : ∀ a i', i' < j → EmittedAt r a i' → L.slot < a.slot → BallotAbove r L.target.root a) :
    RootsComparable r K.target.root L.target.root := by
  have hcoh := heldBlocks_coherent hv hnc
  rcases lt_trichotomy K.slot L.slot with hlt | heq | hgt
  · obtain ⟨a, k, ha, has, hkz, hLa, -⟩ := hSupport
    exact rootsComparable_of_common_ballot hcoh (hFast a k ha hkz (has ▸ hlt)) hLa
  · obtain ⟨v, k, Q, y, hQ, -⟩ := jointLock_writer hv (highLock_iff.mp hK).1
    have hC := olderLock_comparable_of_savedRead hv hnc hnet hQ (heq.symm ▸ hR)
      hLx (heq.symm ▸ hg) (heq.symm ▸ hz)
    obtain ⟨a, k', -, -, -, hKa, -⟩ := countedBallot_joint hv hF (highLock_iff.mp hK).1
    obtain ⟨b, k'', -, -, -, hLb, -⟩ := hSupport
    exact rootsComparable_of_nodesComparable hv hnc (exists_of_ballotAbove hKa)
      (exists_of_ballotAbove hLb) (nodesComparable_iff.mpr (nodesComparable_iff.mp hC).symm)
  · obtain ⟨a, k, hk, ha, has, hKa, -⟩ := countedBallot_joint hv hF (highLock_iff.mp hK).1
    exact rootsComparable_of_common_ballot hcoh hKa (hPrior a k (hk.trans_le hn) ha (has ▸ hgt))

/-- At a later cast either the finalized block carries the slow source already,
or the source is above that finalized block and all earlier honest high
attestation targets compare with the source. -/
theorem slowCarry_castLine_of_high (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    {L : Lock} {i j : Nat} {w : V} {R Q : Tally (Fintype.card V)} {x : Node}
    {b : HeadVote (Fintype.card V)} (hg : g ≤ 4 * r.1.ΔAC * L.slot)
    (hR : RegularRead r w i R L.slot x) (hiZ : r.2.cutTime (i + 1) ≤ z)
    (hLx : RunExtends r L.target x)
    (hSupport : ∃ a k, EmittedAt r a k ∧ a.slot = L.slot ∧ r.2.cutTime (k + 1) ≤ z ∧
      BallotAbove r L.target.root a ∧ RunExtends r L.target a.target)
    (hQ : Q ∈ Reads.talliesAt r (r.2.key b.signer) j) (hQb : Q.emittedHead = some b)
    (hHon : r.2.point.HonestAt (r.2.key b.signer) Q.time)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = L.target.root)
    (hHigh : HighAt r (resetHeight r g) P.root)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hFast : ∀ K m, m ≤ j →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) K m →
      ∀ a i', EmittedAt r a i' → r.2.cutTime (i' + 1) ≤ z → K.slot < a.slot →
        BallotAbove r K.target.root a)
    (hPrior : ∀ a i', i' < j → EmittedAt r a i' → L.slot < a.slot → BallotAbove r L.target.root a) :
    BallotAbove r P.root b ∨
      ((∀ K m, m ≤ j → HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) K m →
        RootsComparable r K.target.root P.root) ∧
      HonestTargetsOnLineBefore r (resetHeight r g) P j ∧
      ∀ F ∈ (Reads.atCut r (r.2.key b.signer) (j + 1)).node.fg.tree,
        F.root = Q.frame.F.root → Goldilocks.Anc (HonestBlocks r) F P) := by
  have hD₀ := hD.2.2.2.1.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨-, -, hRq, hk, hRs, -⟩ := regularRead_iff.mp hR
  obtain ⟨-, -, -, ht, _, hAT, -⟩ := regular_event hv w hRq hk
  have htime := (AC.regTally_iff.mp hAT).1
  rw [hRs] at htime
  change R.time = 4 * r.1.ΔAC * ((L.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at htime
  push_cast at htime
  have hz : 4 * r.1.ΔAC * L.slot + 3 * r.1.ΔAC ≤ z :=
    (show _ ≤ evtTime r i by linarith).trans hiZ
  have hLines K m hm hK := slowCarry_highSource_comparable hv hnc hD₀ hR hLx hg hz hK hm hF
    (hFast K m hm hK) hSupport hPrior
  have hA := attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD hF)
  have hPLine K m hm hK := hPr.symm ▸ hLines K m hm hK
  rcases slowCarry_castFinalized_of_sources hv hnc hD.2.2.1.2.1.1 hA hP hHigh
    hQ hQb hHon hPLine with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hPLine,
      honestTargetsOnLineBefore_of_lines (heldBlocks_coherent hv hnc) hA hPLine, h⟩

/-- A newer inherited lock compares through an honest supporter of its actual
writing read. The writer may be regular, unlike a same-slot optimistic lock. -/
theorem slowCarry_inheritedLock_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    {L : Lock} (hGST : g ≤ 4 * r.1.ΔAC * L.slot)
    {K : Lock} {v : V} {i j : Nat} {R : Tally (Fintype.card V)} {x P : Node}
    (hK : WrittenBy r K j v i R x) (hiZ : r.2.cutTime (i + 1) ≤ z) (hLK : L.slot < K.slot)
    (hF : CommitteeHonestHalf r L.slot)
    (hPrior : ∀ a k, k < j → EmittedAt r a k → L.slot < a.slot → RunExtends r P a.target) :
    NodesComparable r P K.target := by
  obtain ⟨hij, hi, hih, hR, hRs, -, hConf, hKx⟩ := writtenBy_iff.mp hK
  have compare {a k} (hk : k ≤ i) (ha : EmittedAt r a k) (has : a.slot = K.slot)
      (hxa : RunExtends r x a.target) : NodesComparable r P K.target :=
    nodesComparable_of_common hv hnc (hPrior a k (hk.trans_lt hij) ha (has ▸ hLK))
      (runExtends_trans hKx hxa)
  rcases Compat.confirms_iff.mp hConf with ⟨hReg, hGet⟩ | ⟨hOpt, -⟩
  · have hΔ := r.1.ΔAC_pos
    have hg := hGST.trans (mul_le_mul_of_nonneg_left
      (show (L.slot : Int) ≤ (K.slot - 1 : Nat) by omega) (by positivity))
    have hRead : RegularRead r v i R K.slot x :=
      regularRead_iff.mpr ⟨hi, hih, hR, hReg, hRs, hRs ▸ hGet⟩
    obtain ⟨a, -, k, hk, ha, has, -, hxa⟩ :=
      slowCarry_regularSupporter hv hD hRead hiZ (by omega) hg
    exact compare hk ha has (runExtends_of_tally hv hi hih hR hxa)
  · obtain ⟨hS3, hS⟩ := optimistic_quorum (L := Reads.atCut r v i) hOpt hConf
    have hTime := (AC.optTally_iff.mp (optimistic_event hv v hR hOpt)).1
    have hTime' := (tally_frame_retained r.2 hv v i hi R hR).1
    have hT : 4 * r.1.ΔAC * R.slot ≤ r.2.horizon := by
      have h := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r v i))
        (show 0 ≤ R.time from hTime' ▸ (cutTime_le hv (Nat.zero_le _) hi : _)) (R.slot : Int)).mpr
        (by rw [hTime])
      exact (h.trans (le_of_eq hTime')).trans (hiZ.trans hD.2.2.2.2.2)
    obtain ⟨a, k, hk, ha, has, hxa, -, -⟩ := optimistic_supporter_emitted hv hi hih hR hOpt
      (hiZ.trans hD.2.2.2.2.2) (committeeHonestHalf_iff.mp hF R.slot
        (by omega) hT) hS3 hS
    exact compare hk ha (has.trans hRs) hxa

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

/-- Earlier carrying ballots give a refined comparison with the PENDING source. -/
private theorem slowCarry_pending_of_ballot (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {P : Beacon (Fintype.card V)}
    (hP : P ∈ HonestBlocks r) {b : HeadVote (Fintype.card V)}
    (hb : BallotAbove r P.root b) : RunExtends r ⟨P.root, .pending⟩ b.target := by
  obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hb
  have hr : R = P := (heldBlocks_coherent hv hnc).1
    (honestBlocks_subset_held hR) (honestBlocks_subset_held hP) hRr
  rw [← hr, show b.target = ⟨b.target.root, b.target.status⟩ by cases b.target; rfl, ← hTr]
  exact runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT _

/-- A non-high slow source is carried with its exact status. Its regular supporter
extends the source through the high reset seed's PENDING node, and later casts
extend that same PENDING node by seed carry. -/
theorem slowStatus_of_not_high_of_fastCarry (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {L : Lock} {n : Nat} (hL : SourceLock r σ L n) (hnz : r.2.cutTime n ≤ z)
    (hf : L.fast = false) (hLow : ¬ HighAt r (resetHeight r g) L.target.root) :
    ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      RunExtends r L.target b.target := by
  obtain ⟨K, m, hKhigh, hm, hmz, hKslot, -⟩ := highSeed_of_drained_held hv hnc hD hF
  have hLslot := hL.slot_ge
  have hKL : K.slot < L.slot := by omega
  have hFast := highCarry_of_drained hv hnc hD hF hK K m hKhigh hm hmz
  obtain ⟨w, i, R, x, hiz, hRead, hLx⟩ := slowSource_regularRead_by hv hL hnz hf
  obtain ⟨X, hX, hXr, -⟩ := regularRead_beacon hv hnc hRead
  obtain ⟨P, hP, hPr, -, -⟩ := slowSource_beacon_line hv hnc hRead hLx hX hXr
  obtain ⟨hi, hHon, -, -, -, -⟩ := regularRead_iff.mp hRead
  obtain ⟨hs, hg⟩ := slowSource_prevSlot_after_gst hD hσ hL
  obtain ⟨a, k, ha, has, hkz, hLa, hExt⟩ := slowCarry_sourceSupporter hv hnc hD hs hg hRead hiz hLx
  have hKa := hFast a k ha hkz (has ▸ hKL)
  obtain ⟨S, hS, hSr, T, hT, hTr, hST⟩ := ballotAbove_iff.mp hKa
  have hcoh := heldBlocks_coherent hv hnc
  have hinj := hcoh.1.mono (honestBlocks_subset_held (r := r))
  have hPH := store_subset_honestBlocks hv hi hHon hP
  have hHigh := (highLock_iff.mp hKhigh).2
  obtain ⟨v, l, hl, hvl, S', hS', hSr', -⟩ := highAt_iff.mp hHigh
  have hEq : S' = S := hinj (store_subset_honestBlocks hv hl hvl hS') hS (hSr'.trans hSr.symm)
  subst S'
  have hcmp := rootsComparable_of_common_ballot hcoh hLa hKa
  have hPHeld := honestBlocks_subset_held hPH
  have hSHeld := honestBlocks_subset_held hS
  have hCB := honestChildBinds hv hnc
  have hPS : Goldilocks.Anc (HonestBlocks r) P S := by
    rcases rootsComparable_iff.mp hcmp P hPHeld hPr S hSHeld hSr with h | h
    · exact (store_anc_of_held_anc hcoh h hS').mono (store_subset_honestBlocks hv hl hvl)
    · exfalso
      have hSP := (store_anc_of_held_anc hcoh h hP).mono (store_subset_honestBlocks hv hi hHon)
      have hExt' := runExtends_pending_of_anc hCB hS hSP .pending
      exact hLow (hPr ▸ highAt_of_runExtends hv hnc (hSr.symm ▸ hHigh)
        hExt' hi hHon ⟨P, hP, rfl⟩)
  have hgeo {B C : Beacon (Fintype.card V)} (he : Goldilocks.ParentIn (HonestBlocks r) B C) :
      B.slot < C.slot := by
    rcases honestChildBinds_iff.mp hCB B he.1 C he.2.1 he.2.2 with h | h <;> exact h.2.1
  obtain ⟨F, hFmem, hPath⟩ := runExtends_iff.mp hExt
  let Φ : Frame (Fintype.card V) := ⟨HonestBlocks r, F, ∅⟩
  have hlt : P.slot < S.slot := by
    rcases hPS.cases_tail with he | ⟨B, hPB, hBS⟩
    · exact (hLow ((hSr.symm.trans ((congrArg (·.root) he).trans hPr)) ▸ hHigh)).elim
    · exact (slot_le_of_frame_anc (Φ := Φ) hgeo hPB).trans_lt (hgeo hBS)
  have hSeed : RunExtends r L.target ⟨S.root, .pending⟩ :=
    runExtends_iff.mpr ⟨F, hFmem,
      extends_through_pending (Φ := Φ) hinj hgeo hPath hPH hPr hlt T hT hTr hST⟩
  intro b j hb hjz hbslot
  exact runExtends_trans hSeed
    (slowCarry_pending_of_ballot hv hnc hS (hSr ▸ hFast b j hb hjz (hKL.trans hbslot)))

/-- A fixed slow source needs induction only on earlier casts. The two transfers
share the resulting hypothesis, even if the source's write is after the first cast. -/
theorem slowCarry_of_steps (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {z : Time} {L : Lock}
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = L.target.root)
    (hStep : ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      (∀ a k, k < j → EmittedAt r a k → L.slot < a.slot → BallotAbove r L.target.root a) →
      (∀ a k, k < j → EmittedAt r a k → L.slot < a.slot →
        RunExtends r ⟨P.root, .pending⟩ a.target) →
      BallotAbove r P.root b) :
    ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      BallotAbove r L.target.root b := by
  suffices h : ∀ j b, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      BallotAbove r L.target.root b from fun b j => h j b
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro b hb hjz hslot
    have hPrior a k hkj ha hslot' := ih k hkj a ha
      ((cutTime_le hv (by omega) (emittedAt_lt_length hv hb)).trans hjz) hslot'
    exact hPr ▸ hStep b j hb hjz hslot hPrior fun a k hk ha hslot' =>
      slowCarry_pending_of_ballot hv hnc hP (hPr.symm ▸ hPrior a k hk ha hslot')

/-- Later transfers use the honest prior-slot cover to unlock older labels.
The preceding slot's inherited lock compares through its writer; for the cast's
own slot, the cast ballot is excluded from that comparison. -/
theorem slowCarry_laterCast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {L : Lock}
    (hGST : g ≤ 4 * r.1.ΔAC * L.slot) (hF : CommitteeHonestHalf r L.slot)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    {b : HeadVote (Fintype.card V)} {j : Nat} {Q : Tally (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r (r.2.key b.signer) j) (hQb : Q.emittedHead = some b)
    (hHon : r.2.point.HonestAt (r.2.key b.signer) Q.time) (hjz : r.2.cutTime (j + 1) ≤ z)
    (hGap : L.slot + 1 < b.slot) (hPslot : P.slot < b.slot)
    (hPB : eraseBlock P ∈ Q.frame.tree)
    (hPrior : ∀ a i, i < j → EmittedAt r a i → L.slot < a.slot →
      RunExtends r ⟨P.root, .pending⟩ a.target)
    (hReady : CastLineReady r P b (r.2.key b.signer) j) :
    let sp := params (Reads.atCut r (r.2.key b.signer) j)
    (∀ A, CastState r (r.2.key b.signer) j Q b A →
      let M := AC.views sp A Q.frame Q.time false
      ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
        (∀ k ∈ S, k ∈ M.participants ∧
          (1 < (M.held.filter fun a => a.signer = k).card ∨
            ∃ a ∈ M.held, a.signer = k ∧ a ∈ M.support ∧
              Extends Q.frame ⟨P.root, .pending⟩ a.target)) ∧
        (M.participants.filter fun k => k ∉ S ∨
          1 < (M.held.filter fun a => a.signer = k).card).card < S.card) →
    (∀ A, CastState r (r.2.key b.signer) j Q b A →
      ∀ a d, (AC.walk sp A Q.frame Q.time false).1.tallies.head?.bind Tally.walkDomain =
        some (a, d) → ∀ y, Extends Q.frame ⟨Q.frame.F.root, .pending⟩ y →
          Extends Q.frame y ⟨P.root, .pending⟩ → d y) → BallotAbove r P.root b := by
  intro sp hCover hDomain
  have hb : EmittedAt r b j := emittedAt_iff.mpr ⟨Q, hQ, hQb, hHon⟩
  have hj := emittedAt_lt_length hv hb
  have ht : r.2.cutTime (j + 1) = Q.time := (head_cast_sends hv hQ hQb).2.1
  have hvj : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime j) := by
    intro hf
    exact (ht ▸ hHon) (r.2.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hj) hf)
  obtain ⟨A, hOwn, hKeep, hk, hs, hd, hJoined, hRoot, hWalk, hHeads, hPtc, hBlocks,
    hKeyed, hEmit, hRec, hEnv, hObs, hDecl, -, hOrigins, -⟩ :=
    walkInput_of_head_cast_locks_own hv hQ hQb (ht ▸ hHon)
  have hA : CastState r (r.2.key b.signer) j Q b A :=
    castState_iff.mpr ⟨hKeep, hk, hs, hd, hJoined, hRoot, hWalk, hHeads, hPtc, hBlocks, hKeyed,
      hEmit, hRec, hEnv, hObs, hDecl⟩
  have hF' : CommitteeHonestHalf r b.slot := committeeHonestHalf_iff.mpr fun s hsl =>
    committeeHonestHalf_iff.mp hF s (by omega)
  have hLocks : ∀ K ∈ A.locks, sp.slot Q.time - 1 ≤ K.slot → sp.slot Q.time ≤ K.expiry →
      (∃ B ∈ Q.frame.tree, B.root = K.target.root) →
      Extends Q.frame ⟨P.root, .pending⟩ K.target ∨
        Extends Q.frame K.target ⟨P.root, .pending⟩ := by
    intro K hK hSlot _ hRootK
    have hSlot' : b.slot - 1 ≤ K.slot := hs ▸ hSlot
    have hCmp : NodesComparable r ⟨P.root, .pending⟩ K.target := by
      have hOrigin := hOrigins K hK
      by_cases hRecent : b.slot ≤ K.slot
      · apply slowCarry_higherCastLock_comparable hv hnc hQ hQb rfl (ht ▸ hHon) hF'
          (fun a i hi ha _ _ has => nodesComparable_iff.mpr (Or.inl (hPrior a i hi ha (by omega))))
          hOwn hRecent
        rcases hOrigin with ⟨K₀, hK₀, hslot, -, -, hp⟩ | ⟨q', hq', hslot, -, hp, -, hp'⟩
        · exact Or.inl ⟨K₀, hK₀, hslot, hp⟩
        · exact Or.inr ⟨q', hq', hslot, hp, fun c hc => (hp' c (Finset.mem_union_right _ hc)).2⟩
      obtain ⟨K₀, hK₀, hslot, -, -, hp⟩ := olderCastLock_from_cut hv hQ hQb (l := K)
        (by omega) (by
          rcases hOrigin with h | ⟨q', hq', hslot, -, ⟨x, hx, -⟩, -, -⟩
          · exact Or.inl h
          · exact Or.inr ⟨q', hq', hslot, x, hx⟩)
      obtain ⟨v, i, q', x, hw, -⟩ := lock_writer_atCut hv (n := j) hj.le hvj hK₀
      have hi := (writtenBy_iff.mp hw).1
      have hSub := store_subset_honestBlocks hv hj (ht ▸ hHon)
      have hFin := (Goldilocks.Store.cache_invariants _ _ _ _
        (AC.nodeChain_iff.mp (nodeChain_atCut r (r.2.key b.signer) (j + 1))).1).1
      have hPath := runExtends_of_local hSub (hSub hFin) hp
      have hCmp := slowCarry_inheritedLock_comparable hv hnc hD hGST hw
        ((cutTime_le hv (by omega) hj).trans hjz) (by omega) hF hPrior
      rcases nodesComparable_iff.mp hCmp with h | h
      · exact nodesComparable_of_common hv hnc h hPath
      · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans hPath h))
    have hRootP : ∃ B ∈ Q.frame.tree, B.root = P.root := ⟨eraseBlock P, hPB, rfl⟩
    exact (nodesComparable_iff.mp hCmp).imp
      (fun h => runExtends_in_cast hv hnc hQ hQb hj (ht ▸ hHon) h hRootP hRootK)
      (fun h => runExtends_in_cast hv hnc hQ hQb hj (ht ▸ hHon) h hRootK hRootP)
  obtain ⟨-, -, -, -, hTree, -, hFin, hAnch⟩ := castFrame_facts hv hQ hQb
  obtain ⟨S, hc, hS, hCount⟩ := hCover A hA
  obtain ⟨self, e, he, hm⟩ := hEmit
  have hReady' := (castLineReady_iff.mp hReady).2.2 Q hQ hQb A hKeep.2.2.1 hKeep.2.2.2
  exact ballotAbove_of_cast hv hnc hQ hQb hHon hP hPB rfl
    (AC.tryHead_carry (sp := sp) (A := A) (b := eraseBlock P)
      hTree hRoot hFin hPB (hs ▸ hPslot) (hAnch _ ⟨_, hPB, rfl⟩) S hc hS hCount hLocks
      (hDomain A hA) hAnch hReady' self e he b hm)

/-- Choose the slow source's honest beacon and compare it to the carried reset
seed. The remaining transfers concern only sources above the reset height. -/
private theorem slowCarry_from_source (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z)
    {L : Lock} {n : Nat} (hL : SourceLock r σ L n) (hnz : r.2.cutTime n ≤ z)
    (hf : L.fast = false) (hs : 1 ≤ L.slot) (hg : g ≤ 4 * r.1.ΔAC * (L.slot - 1 : Nat))
    (hHigh : HighAt r (resetHeight r g) L.target.root ∨
      ∃ K : Lock, HighAt r (resetHeight r g) K.target.root ∧ K.slot < L.slot ∧
        ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → K.slot < b.slot →
          BallotAbove r K.target.root b)
    (hStep : ∀ {w i R x X P}, RegularRead r w i R L.slot x → r.2.cutTime (i + 1) ≤ z →
      RunExtends r L.target x → X ∈ HonestBlocks r → X.root = x.root → X.slot ≤ L.slot →
      P ∈ HonestBlocks r → P.root = L.target.root → Goldilocks.Anc (HonestBlocks r) P X →
      P.slot ≤ L.slot → RunExtends r ⟨P.root, .pending⟩ x → HighAt r (resetHeight r g) P.root →
      (∃ v k, k ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime k) ∧
        P ∈ (Reads.atCut r v k).node.fg.tree ∧ r.2.cutTime k ≤ 4 * r.1.ΔAC * L.slot + r.1.ΔAC) →
      ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
        (∀ a k, k < j → EmittedAt r a k → L.slot < a.slot → BallotAbove r L.target.root a) →
        (∀ a k, k < j → EmittedAt r a k → L.slot < a.slot →
          RunExtends r ⟨P.root, .pending⟩ a.target) → BallotAbove r P.root b) :
    ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      BallotAbove r L.target.root b := by
  obtain ⟨w, i, R, x, hiz, hRead, hLx⟩ := slowSource_regularRead_by hv hL hnz hf
  obtain ⟨X, hX, hXr, hXs⟩ := regularRead_beacon hv hnc hRead
  obtain ⟨P, hP, hPr, hPX, hExt⟩ := slowSource_beacon_line hv hnc hRead hLx hX hXr
  obtain ⟨hi, hHon, -, -, -, -⟩ := regularRead_iff.mp hRead
  have hSub := store_subset_honestBlocks hv hi hHon
  obtain ⟨a, k, ha, has, hkz, hLa, -⟩ := slowCarry_sourceSupporter hv hnc hD hs hg hRead hiz hLx
  have hPa : BallotAbove r P.root a := hPr.symm ▸ hLa
  have hSplit : (∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      BallotAbove r P.root b) ∨ HighAt r (resetHeight r g) P.root := by
    rcases hHigh with h | ⟨K, hK, hKL, hFast⟩
    · exact Or.inr (hPr.symm ▸ h)
    · exact slowCarry_seed_split hv hnc (q := L.slot) hi hHon hP hK hPa
        (hFast a k ha hkz (has ▸ hKL))
        (fun b j hb hjz hlt => hFast b j hb hjz (hKL.trans hlt))
  rcases hSplit with h | h
  · exact hPr ▸ h
  have hEarly := has ▸ slowCarry_held_early hv hnc (hSub hP) ha hPa
  have hPs : P.slot ≤ L.slot := by
    obtain ⟨v, k, hk, _, hPv, htime⟩ := hEarly
    exact (AC.lockSlot_iff.mp (Family.lockSlot_atCut r hv v hk L.slot (fun j hj e he _ _ => by
      have ht : r.2.cutTime (j + 1) = e.time := by simp only [Model.Run.cutTime, he]
      rw [← ht]
      exact (cutTime_le hv (by omega) hk).trans_lt (htime.trans_lt (by
        push_cast
        linarith [r.1.ΔAC_pos]))))).1 P hPv
  exact slowCarry_of_steps hv hnc (hSub hP) hPr
    (hStep hRead hiz hLx (hSub hX) hXr hXs (hSub hP) hPr hPX hPs hExt h hEarly)

/-- The first successor uses the saved regular majority; every later cast
uses the previous-slot cover. -/
private theorem ballotAbove_of_slow_of_labels (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) [Nonempty V]
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {L : Lock} {n : Nat} (hL : SourceLock r σ L n) (hnz : r.2.cutTime n ≤ z)
    (hf : L.fast = false) (hs : 1 ≤ L.slot)
    (hgPrev : g ≤ 4 * r.1.ΔAC * (L.slot - 1 : Nat))
    (hLabels : ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → b.slot = L.slot + 1 →
      ∀ l₀ ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.locks,
        b.slot ≤ l₀.expiry → l₀.slot ≤ L.slot → g ≤ 4 * r.1.ΔAC * l₀.slot)
    (hHigh : HighAt r (resetHeight r g) L.target.root ∨
      ∃ K : Lock, HighAt r (resetHeight r g) K.target.root ∧ K.slot < L.slot ∧
        ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → K.slot < b.slot →
          BallotAbove r K.target.root b) :
    ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      BallotAbove r L.target.root b := by
  have hΔ := r.1.ΔAC_pos
  have hg := hgPrev.trans (mul_le_mul_of_nonneg_left
    (show ((L.slot - 1 : Nat) : Int) ≤ L.slot by omega) (by positivity))
  have hFL := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hg
  have hFast := highCarry_of_drained hv hnc hD hF hK
  by_cases hGen : L.target.root = ep.genesisRoot
  · intro b j hb _ _
    rw [hGen]
    exact ballotAbove_genesis hv hb
  apply slowCarry_from_source hv hnc hD hL hnz hf hs hgPrev hHigh
  intro w i R x X P hR hiz hLx hX hXr hXs hP hPr hPX hPs hExt hHigh hEarly b j hb hjz hlt
    hPrior hPriorExt
  have hj := emittedAt_lt_length hv hb
  obtain ⟨Q, hQ, hQb, hHon⟩ := emittedAt_iff.mp hb
  have hgb : g ≤ 4 * r.1.ΔAC * (b.slot - 1 : Nat) := hg.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show L.slot ≤ b.slot - 1 by omega))
      (by linarith))
  rcases slowCarry_castLine_of_high hv hnc hD hg hR hiz hLx
    (slowCarry_sourceSupporter hv hnc hD hs hgPrev hR hiz hLx) hQ hQb hHon hP hPr hHigh hF
    (fun K m hm hK => hFast K m hK (by omega) ((cutTime_le hv (by omega) hj).trans hjz))
    hPrior with h | ⟨hLines, hT, hFP⟩
  · exact h
  obtain ⟨st, hr, -, hFrame, hlo, hhi, -⟩ := castStore_of_cast hQ hQb
  have ht := (head_cast_sends hv hQ hQb).2.1
  have hSub := store_subset_honestBlocks hv hj (ht ▸ hHon)
  have hFst := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hFpost := hFP st.F (hhi hFst) (by rw [hFrame]; rfl)
  by_cases hnPF : Goldilocks.Anc (HonestBlocks r) P st.F
  · exact ballotAbove_of_le_castF hv hQ hQb hHon hFrame hhi hP hnPF
  have hFpre := cast_pre_finalized_anc hv hQ hQb hr hFrame hhi
  have hFpreP := (Goldilocks.Anc.mono hSub hFpre).trans hFpost
  obtain ⟨k, hkj, hPk, _⟩ := line_stored_before_cast_freeze hv hD.2.2.2.1.1
    (ht ▸ hHon) hjz hQ hQb hgb hlt hEarly hFpreP
  have hPj := fg_blocks_mono hv _ hkj hPk
  have hReady : CastLineReady r P b (r.2.key b.signer) j :=
    castLineReady_iff.mpr ⟨by omega, hPj, fun q hq hqb A hEnv hObs =>
      cast_full_line_ready_of_relay hv hD.2.2.2.1.1 (ht ▸ hHon) hjz hq hqb hgb hlt
        hEarly hFpreP hEnv hObs⟩
  have hPst := hlo hPj
  have hFPst := storeAnc_of_held_anc (heldBlocks_coherent hv hnc) hr
    (fun Y hY => mem_heldBlocks.mpr ⟨_, _, hhi hY⟩)
    (hFpost.mono honestBlocks_subset_held) hPst
  have hPB : eraseBlock P ∈ Q.frame.tree := by rw [hFrame]; exact ⟨P, ⟨hPst, hFPst⟩, rfl⟩
  have hA := attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD hF)
  have hRows := cast_rows_of_slot_start_proposal hv hnc hD (slotStart_block_own hv)
    (countedHonest_iff.mp (countedHonest_high hv hF)) hA
    hQ hQb hHon hjz (by omega) hgb hr hFrame hlo hhi hPst hFPst hLines
  have hDomain A hState := castWalkDomain_iff.mp (castWalkDomain_of_drained hv hnc)
    aR u hD b j hb hjz hgb Q hQ hQb hHon A hState st hr hFrame hlo hhi P hP hPst hFPst hnPF
    ⟨L.slot, hlt, hEarly⟩ hHigh ⟨_, countedBefore_high hv hF, hRows, hLines⟩ hT
  by_cases hFirst : b.slot = L.slot + 1
  · have hxg : x.root ≠ ep.genesisRoot := by
      intro he
      let G := (params (Reads.atCut r (r.2.key b.signer) (j + 1))).toParams.genesisBlock
        (epbsAC (params (Reads.atCut r (r.2.key b.signer) (j + 1)))).genesisPayload
      have hG : G ∈ st.tree := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.2.1
      have hEq := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held hX)
        (mem_heldBlocks.mpr ⟨_, _, hhi hG⟩) (hXr.trans he)
      have hParent : X.parent = none := by rw [hEq]; rfl
      rcases Relation.ReflTransGen.cases_tail hPX with h | ⟨_, -, hEdge⟩
      · exact hGen (hPr.symm.trans ((congrArg (·.root) h.symm).trans (hXr.trans he)))
      · cases hParent.symm.trans hEdge.2.2
    exact regularConfirmation_carried_by_successor hv hnc hD hL hf rfl hR hiz hg hFirst hjz
      (hLabels b j hb hjz hFirst)
      hQ hQb hHon (fun _ h => regularRead_exact_support hv hR ▸ h) hX hXr hxg
      hP hPs hPr hPX hExt hFP
      (committeeHonestHalf_iff.mpr fun s hs => committeeHonestHalf_iff.mp hFL s (by omega))
      (fun a k hk ha _ _ hs => nodesComparable_iff.mpr (Or.inl (hPriorExt a k hk ha (by omega))))
      hDomain
  have hGap : L.slot + 1 < b.slot := by omega
  refine slowCarry_laterCast hv hnc hD hg hFL hP hQ hQb hHon hjz hGap (by omega) hPB
    hPriorExt hReady ?_ hDomain
  intro A hState
  have hRH : RelayedHeads r (b.slot - 1) (r.2.key b.signer) j := by
    refine relayedHeads_iff.mpr ?_
    intro c i hc hcs
    obtain ⟨q, hq, hqc, hqh⟩ := emittedAt_iff.mp hc
    exact heads_relayed_at_cast hv hD.2.2.2.1.1 hQ hQb hHon (by omega) hgb hjz _ c i q
      hq hqc hqh hcs
  have hRR : RelayedResolved r (b.slot - 1) (r.2.key b.signer) j := by
    refine relayedResolved_iff.mpr ?_
    intro c i hc hcs T hT hTr hAnc
    obtain ⟨q, hq, hqc, hqh⟩ := emittedAt_iff.mp hc
    obtain ⟨B, hB, hBr⟩ := emitted_target_held hv hq hqc
    have hEq := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held hT)
      (mem_heldBlocks.mpr ⟨_, _, hB⟩) (hTr.trans hBr.symm)
    exact resolved_relayed hv hD.2.2.2.1.1 hQ hQb hHon (by omega) hgb hjz hq hqc hqh hcs
      hB hBr (hEq ▸ hAnc)
  exact laterSlot_voterCover hv hnc hD hFL hg le_rfl hP hb hjz hGap
    (b := eraseBlock P)
    (fun a k hk ha haSlot => hPr.symm ▸ hPrior a k hk ha haSlot) hRH hRR hQ hQb hHon hState hPB rfl

private theorem ballotAbove_of_slow_of_window (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) [Nonempty V]
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {L : Lock} {n : Nat} (hL : SourceLock r σ L n) (hnz : r.2.cutTime n ≤ z)
    (hf : L.fast = false) (hs : 1 ≤ L.slot)
    (hWindow : g ≤ 4 * r.1.ΔAC * (L.slot + 1 - ep.k : Nat))
    (hHigh : HighAt r (resetHeight r g) L.target.root ∨
      ∃ K : Lock, HighAt r (resetHeight r g) K.target.root ∧ K.slot < L.slot ∧
        ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → K.slot < b.slot →
          BallotAbove r K.target.root b) :
    ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      BallotAbove r L.target.root b := by
  have hΔ := r.1.ΔAC_pos
  refine ballotAbove_of_slow_of_labels hv hnc hD hF hK hL hnz hf hs
    (hWindow.trans (mul_le_mul_of_nonneg_left
      (show ((L.slot + 1 - ep.k : Nat) : Int) ≤ (L.slot - 1 : Nat) by
        have := ep.two_le_k
        omega) (by positivity))) ?_ hHigh
  intro b j _ _ hbs l₀ hl₀ hLive _
  have hExpiry := lockExpiry_atCut r (r.2.key b.signer) j l₀ hl₀
  change l₀.expiry ≤ l₀.slot + ep.k at hExpiry
  exact hWindow.trans (mul_le_mul_of_nonneg_left
    (show ((L.slot + 1 - ep.k : Nat) : Int) ≤ l₀.slot by omega) (by positivity))

/-- Slow carry assembly after the reset's fast transfer. -/
theorem ballotAbove_of_slow_of_fastCarry (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {L : Lock} {n : Nat} (hL : SourceLock r σ L n) (hnz : r.2.cutTime n ≤ z)
    (hf : L.fast = false) :
    ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      BallotAbove r L.target.root b := by
  intro b j hb hjz hslot
  let _ : Nonempty V := ⟨r.2.key b.signer⟩
  obtain ⟨K, m, hKhigh, hm, hmz, hKslot, -⟩ := highSeed_of_drained_held hv hnc hD hF
  have hσL := hL.slot_ge
  have hs : 1 ≤ L.slot := by omega
  have hKL : K.slot < L.slot := by omega
  have hWindow := (slowSource_window_after_gst hD hσ hL (q := L.slot + 1 - ep.k) (by omega)).2
  exact ballotAbove_of_slow_of_window hv hnc hD hF hK hL hnz hf hs hWindow
    (Or.inr ⟨K, (highLock_iff.mp hKhigh).2, hKL,
      highCarry_of_drained hv hnc hD hF hK K m hKhigh hm hmz⟩)
    b j hb hjz hslot

/-- A high slow source carries without an older reset seed. GST must precede
the oldest label that can still constrain the first successor's cast. -/
theorem ballotAbove_of_high_slow (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) {L : Lock} {n : Nat}
    (hL : HighSourceLock r σ (resetHeight r g) L n) (hnz : r.2.cutTime n ≤ z)
    (hf : L.fast = false) (hs : 1 ≤ L.slot)
    (hWindow : g ≤ 4 * r.1.ΔAC * (L.slot + 1 - ep.k : Nat)) :
    ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      BallotAbove r L.target.root b := by
  intro b j hb hjz hslot
  let _ : Nonempty V := ⟨r.2.key b.signer⟩
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
    (g_le_floor g _ (by linarith [r.1.ΔAC_pos]))
  have hK := jointCarryStep_of_rowSources hv hnc (g := g)
    (fun _ _ _ hDrain _ => castRowSources_of_drained hv hnc hDrain)
  obtain ⟨hSource, hHigh⟩ := highSourceLock_iff.mp hL
  exact ballotAbove_of_slow_of_window hv hnc hD hF hK hSource hnz hf hs hWindow
    (Or.inl hHigh) b j hb hjz hslot

/-- High slow carry needs GST only at the actual older labels inherited by the
first successor, rather than at the start of the entire potential lock window. -/
theorem ballotAbove_of_high_slow_of_labels (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) {L : Lock} {n : Nat}
    (hL : HighSourceLock r σ (resetHeight r g) L n) (hnz : r.2.cutTime n ≤ z)
    (hf : L.fast = false) (hs : 1 ≤ L.slot) (hg : g ≤ 4 * r.1.ΔAC * (L.slot - 1 : Nat))
    (hLabels : ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → b.slot = L.slot + 1 →
      ∀ l₀ ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.locks,
        b.slot ≤ l₀.expiry → l₀.slot ≤ L.slot → g ≤ 4 * r.1.ΔAC * l₀.slot) :
    ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      BallotAbove r L.target.root b := by
  intro b j hb hjz hslot
  let _ : Nonempty V := ⟨r.2.key b.signer⟩
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
    (g_le_floor g _ (by linarith [r.1.ΔAC_pos]))
  have hK := jointCarryStep_of_rowSources hv hnc (g := g)
    (fun _ _ _ hDrain _ => castRowSources_of_drained hv hnc hDrain)
  obtain ⟨hSource, hHigh⟩ := highSourceLock_iff.mp hL
  exact ballotAbove_of_slow_of_labels hv hnc hD hF hK hSource hnz hf hs hg hLabels
    (Or.inl hHigh) b j hb hjz hslot

/-- The oldest saved confirmation required to write a high slow lock is already high.
It therefore occurs after the reset cut, not merely after GST. -/
theorem slowSource_slot_floor (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g : Time} {L : Lock} {n : Nat}
    (hL : HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n)
    (hf : L.fast = false) :
    (g / (4 * r.1.ΔAC)).toNat + ep.k + 1 ≤ L.slot := by
  obtain ⟨hSrc, hHigh⟩ := highSourceLock_iff.mp hL
  have hσ := hSrc.slot_ge
  rcases sourceLock_iff.mp hSrc with hJ | ⟨hn, v, hvn, hl, -⟩
  · have hFast : L.fast = true := by
      rcases jointLock_iff.mp hJ with h | ⟨_, _, _, _, _, _, _, _, _, _, _, hFast, _⟩
      · obtain ⟨_, _, _, _, hFast, _⟩ := honestFastLock_iff.mp h
        exact hFast
      · exact hFast
    cases hf.symm.trans hFast
  have hΔ := r.1.ΔAC_pos
  have hk := ep.two_le_k
  have readTime {i s : Nat} {R : Tally (Fintype.card V)} {x : Node}
      (hR : RegularRead r v i R s x) :
      r.2.cutTime (i + 1) = 4 * r.1.ΔAC * (s : Int) + 6 * r.1.ΔAC := by
    obtain ⟨hi, -, hRead, hKind, hSlot, -⟩ := regularRead_iff.mp hR
    obtain ⟨-, -, -, -, _, hReg, -⟩ := regular_event hv v hRead hKind
    have ht := (AC.regTally_iff.mp hReg).1
    change R.time = 4 * r.1.ΔAC * ((R.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at ht
    rw [hSlot] at ht
    rw [← (tally_frame_retained r.2 hv v i hi R hRead).1, ht]
    push_cast
    ring
  obtain ⟨j, hj, R, x, hR, -⟩ :=
    slowLock_window_reads hv hn hvn hl hf (s := L.slot) (by omega) le_rfl
  have hbefore : resetCut r g ≤ r.2.cutTime n := by
    rw [resetCut_eq]
    have hSlots : (((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Int) ≤ (L.slot : Int) + 1 := by
      exact_mod_cast Nat.succ_le_succ hσ
    have h := mul_le_mul_of_nonneg_left hSlots (show 0 ≤ 4 * r.1.ΔAC by positivity)
    have ht := readTime hR
    exact le_trans (by linarith) (cutTime_le hv (by omega) hn)
  have hResetHon : r.2.point.HonestAt v (resetCut r g) :=
    fun h => hvn (r.2.point.faultyAt_mono hbefore h)
  let s := L.slot + 1 - ep.k
  obtain ⟨i, -, T, y, hT, hLy⟩ :=
    slowLock_window_reads hv hn hvn hl hf (s := s) (by dsimp [s]; omega) (by dsimp [s]; omega)
  obtain ⟨hi, hih, -, -, -, -⟩ := regularRead_iff.mp hT
  obtain ⟨Y, hY, hYr, -⟩ := regularRead_beacon hv hnc hT
  obtain ⟨w, m, -, -, B, hB, hBr, hBh⟩ := highAt_iff.mp
    (highAt_of_runExtends hv hnc hHigh hLy (Nat.succ_le_of_lt hi) hih ⟨Y, hY, hYr⟩)
  have held {u : V} {k : Nat} {C : Beacon (Fintype.card V)}
      (h : C ∈ (Reads.atCut r u k).node.fg.tree) : C ∈ HeldBlocks r :=
    mem_heldBlocks.mpr ⟨u, k, h⟩
  have hcoh := (heldBlocks_coherent hv hnc).1
  obtain rfl : B = Y := hcoh (held hB) (held hY) (hBr.trans hYr.symm)
  have hr (u : V) (k : Nat) := (AC.nodeChain_iff.mp (nodeChain_atCut r u k)).1
  rw [ProtocolBlocks.σ_eq_of_mem (hr w m) (hr v (i + 1)) hcoh (fun _ h => held h)
    (fun _ h => held h) hB hY] at hBh
  have ht := resetCut_lt_of_high hv hnc hResetHon (Nat.succ_le_of_lt hi) hY hBh
  rw [resetCut_eq, readTime hT] at ht
  by_contra! hfloor
  have hs : (s : Int) + 2 ≤ (((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Int) := by
    dsimp [s]
    omega
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * r.1.ΔAC by positivity)
  linarith

/-- A high slow source at the reset floor carries at every later honest cast.
Its oldest saved confirmation clears GST, so even the first successor is at or after
`slot(max g 0) + k + 2`; the caller does not need to supply this cutoff. -/
theorem ballotAbove_of_high_slow_of_reset_floor (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {L : Lock} {n : Nat}
    (hL : HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n)
    (hnz : r.2.cutTime n ≤ z) (hf : L.fast = false) :
    ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      BallotAbove r L.target.root b := by
  have hFloor := slowSource_slot_floor hv hnc hL hf
  have hk := ep.two_le_k
  have hΔ := r.1.ΔAC_pos
  refine ballotAbove_of_high_slow hv hnc hD hL hnz hf (by omega) ?_
  exact (g_lt_slot_start g _ (by positivity)).le.trans (mul_le_mul_of_nonneg_left
    (show (((g / (4 * r.1.ΔAC)).toNat + 1 : Nat) : Int) ≤ (L.slot + 1 - ep.k : Nat) by omega)
    (by positivity))

/-- A drained consumer's own live root clears the whole first-successor window. -/
theorem ballotAbove_of_high_slow_of_drained_root (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) {L : Lock} {n : Nat}
    (hL : HighSourceLock r σ (resetHeight r g) L n) (hnz : r.2.cutTime n ≤ z)
    (hf : L.fast = false) (hLive : u - ep.k ≤ L.slot) :
    ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      BallotAbove r L.target.root b := by
  have hDr := gstSlot_add_le_of_drained hD
  have hΔ := r.1.ΔAC_pos
  rw [toNat_max_ediv g _ (by positivity)] at hDr
  refine ballotAbove_of_high_slow hv hnc hD hL hnz hf (by omega) ?_
  exact (g_le_floor g _ (by positivity)).trans (mul_le_mul_of_nonneg_left
    (show (((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Int) ≤
      (L.slot + 1 - ep.k : Nat) by omega) (by positivity))

/-- Later honest ballots carry the beacon of a slow source written by the drain horizon. -/
theorem ballotAbove_of_slow (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ)
    {L : Lock} {n : Nat} (hL : SourceLock r σ L n) (hnz : r.2.cutTime n ≤ z)
    (hf : L.fast = false) :
    ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      BallotAbove r L.target.root b := by
  intro b j hb hjz hslot
  let _ : Nonempty V := ⟨r.2.key b.signer⟩
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
    (g_le_floor g _ (by linarith [r.1.ΔAC_pos]))
  have hK := jointCarryStep_of_rowSources hv hnc (g := g)
    (fun _ _ _ hDrain _ => castRowSources_of_drained hv hnc hDrain)
  exact ballotAbove_of_slow_of_fastCarry hv hnc hD hσ hF hK hL hnz hf b j hb hjz hslot

/-- Later honest ballots extend the exact refined target of a non-high slow source. -/
theorem slowStatus_of_not_high (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ)
    {L : Lock} {n : Nat} (hL : SourceLock r σ L n) (hnz : r.2.cutTime n ≤ z)
    (hf : L.fast = false) (hLow : ¬ HighAt r (resetHeight r g) L.target.root) :
    ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      RunExtends r L.target b.target := by
  intro b j hb hjz hslot
  let _ : Nonempty V := ⟨r.2.key b.signer⟩
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
    (g_le_floor g _ (by linarith [r.1.ΔAC_pos]))
  have hK := jointCarryStep_of_rowSources hv hnc (g := g)
    (fun _ _ _ hDrain _ => castRowSources_of_drained hv hnc hDrain)
  exact slowStatus_of_not_high_of_fastCarry hv hnc hD hσ hF hK hL hnz hf hLow b j hb hjz hslot

end Consensus.EpbsGoldilocks

end
