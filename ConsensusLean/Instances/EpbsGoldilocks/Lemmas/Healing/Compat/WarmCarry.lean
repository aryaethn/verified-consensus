module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarryLater
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastFinalized
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SlotStartOwn
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Honest ballots stay above a warm honest proposal

The carry of a block `L` whose own slot's honest HEADs all target it (`HeadsTargetProposal`) to
every later honest HEAD in a drained run (adversarial checks §28): the slow carry's later-cast
step (`slowCarry_laterCast`) with the source `L` in place of a regular result. Each later cast's
previous-slot honest seats cover `L` (`laterSlot_voterCover`, the slot-`L` ballots supplied by
`HeadsTargetProposal`, later ones by induction on events), so unlock keeps the anchor on `L`'s
line (the committee-size threshold) and the walk passes `L`; the high locks are on `L`'s line by
a common honest ballot (`highCarry_of_drained`, `countedBallot_joint`), which keeps `L`'s line
viable at the cast (`castWalkDomain_of_drained`) and its payloads relayed
(`cast_full_line_ready_of_relay`). No honest proposal is needed between `L` and the cast. -/

public section

namespace Consensus.EpbsGoldilocks

open Family FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A warm honest proposal carries to every later honest HEAD.** In a drained run with the
reset's committee bound and carry step, let `L` be an honest block of slot at least `max u 1`
held by an honest node by `ts(L.slot) + Δ`, all of whose own slot's honest HEADs target
`⟨L, PENDING⟩`, one of them cast by `z`, with the GST by `ts(L.slot − 1)`. Then every honest
HEAD of a later slot cast by `z` is above `L`. -/
theorem ballotAbove_of_headsTarget (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {L : Beacon (Fintype.card V)} (hL : L ∈ HonestBlocks r) (hHT : HeadsTargetProposal r L)
    (hs : 1 ≤ L.slot) (huL : u ≤ L.slot) (hg : g ≤ 4 * r.1.ΔAC * (L.slot - 1 : Nat))
    (hEarly : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      L ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * L.slot + r.1.ΔAC)
    (hSeat : ∃ a k, EmittedAt r a k ∧ a.slot = L.slot ∧ r.2.cutTime (k + 1) ≤ z) :
    ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      BallotAbove r L.root b := by
  have hΔ := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  -- the slot-`L` honest ballots are above `L`
  have hOwnSlot : ∀ a k, EmittedAt r a k → a.slot = L.slot → BallotAbove r L.root a :=
    fun a k ha has => ballotAbove_iff.mpr ⟨L, hL, rfl, L, hL,
      by rw [headsTargetProposal_iff.mp hHT a k ha has], .refl⟩
  have hOwnExt : ∀ a k, EmittedAt r a k → a.slot = L.slot →
      RunExtends r ⟨L.root, .pending⟩ a.target := fun a k ha has => by
    rw [headsTargetProposal_iff.mp hHT a k ha has]
    exact ⟨L, hL, .refl⟩
  -- `L` is above the reset height
  obtain ⟨a₀, k₀, ha₀, ha₀s, hk₀z⟩ := hSeat
  have hHigh : HighAt r (resetHeight r g) L.root := by
    obtain ⟨x, i, hi, hx, hLx, -⟩ := hEarly
    have h := hHigh_of_drained hv hnc hD hF hK ha₀ hk₀z (by omega) hL
      (by rw [headsTargetProposal_iff.mp hHT a₀ k₀ ha₀ ha₀s]) hLx
    exact highAt_iff.mpr ⟨x, i, hi, hx, L, hLx, rfl, by omega⟩
  have hFast := highCarry_of_drained hv hnc hD hF hK
  let L' : Lock := ⟨⟨L.root, .pending⟩, L.slot, false, 0⟩
  refine slowCarry_of_steps (L := L') hv hnc hL rfl ?_
  intro b j hb hjz hlt hPrior hPriorExt
  change L.slot < b.slot at hlt
  change ∀ a k, k < j → EmittedAt r a k → L.slot < a.slot → BallotAbove r L.root a at hPrior
  let _ : Nonempty V := ⟨r.2.key b.signer⟩
  have hj := emittedAt_lt_length hv hb
  obtain ⟨Q, hQ, hQb, hHon⟩ := emittedAt_iff.mp hb
  have hgb : g ≤ 4 * r.1.ΔAC * (b.slot - 1 : Nat) := hg.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show L.slot - 1 ≤ b.slot - 1 by omega))
      (by linarith))
  -- prior ballots of slot at least `L.slot` are above `L`
  have hPriorAll : ∀ a k, k < j → EmittedAt r a k → L.slot - 1 < a.slot →
      BallotAbove r L.root a := fun a k hk ha has => by
    rcases Nat.lt_or_ge L.slot a.slot with h | h
    · exact hPrior a k hk ha h
    · exact hOwnSlot a k ha (by omega)
  have hPriorAllExt : ∀ a k, k < j → EmittedAt r a k → L.slot - 1 < a.slot →
      RunExtends r ⟨L.root, .pending⟩ a.target := fun a k hk ha has => by
    rcases Nat.lt_or_ge L.slot a.slot with h | h
    · exact hPriorExt a k hk ha h
    · exact hOwnExt a k ha (by omega)
  -- the high locks held by the cast are on `L`'s line
  have hLines : ∀ K m, m ≤ j →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) K m →
      RootsComparable r K.target.root L.root := by
    intro K m hm hKl
    rcases lt_trichotomy K.slot L.slot with hKL | hKL | hKL
    · have hmz : r.2.cutTime m ≤ z := (cutTime_le hv (by omega) hj).trans
        ((cutTime_le hv (by omega) (by omega)).trans hjz)
      exact rootsComparable_of_common_ballot hcoh
        (hFast K m hKl (by omega) hmz a₀ k₀ ha₀ hk₀z (ha₀s ▸ hKL)) (hOwnSlot a₀ k₀ ha₀ ha₀s)
    · obtain ⟨a, k, -, ha, has, hKa, -⟩ := countedBallot_joint hv hF (highLock_iff.mp hKl).1
      exact rootsComparable_of_common_ballot hcoh hKa (hOwnSlot a k ha (has.trans hKL))
    · obtain ⟨a, k, hk, ha, has, hKa, -⟩ := countedBallot_joint hv hF (highLock_iff.mp hKl).1
      exact rootsComparable_of_common_ballot hcoh hKa
        (hPrior a k (hk.trans_le hm) ha (has ▸ hKL))
  have hA := attSourcedByLock_high hv hnc (resetCut_le_horizon hD)
    (highSourceFloor_of hv hnc hD hF)
  rcases slowCarry_castFinalized_of_sources hv hnc hD.2.2.1.2.1.1 hA hL hHigh hQ hQb hHon
    hLines with h | hFP
  · exact h
  have hT := honestTargetsOnLineBefore_of_lines hcoh hA hLines
  obtain ⟨st, hr, -, hFrame, hlo, hhi, -⟩ := castStore_of_cast hQ hQb
  have ht := (head_cast_sends hv hQ hQb).2.1
  have hSub := store_subset_honestBlocks hv hj (ht ▸ hHon)
  have hFst := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hFpost := hFP st.F (hhi hFst) (by rw [hFrame]; rfl)
  by_cases hnPF : Goldilocks.Anc (HonestBlocks r) L st.F
  · exact ballotAbove_of_le_castF hv hQ hQb hHon hFrame hhi hL hnPF
  have hFpre := cast_pre_finalized_anc hv hQ hQb hr hFrame hhi
  have hFpreP := (Goldilocks.Anc.mono hSub hFpre).trans hFpost
  obtain ⟨k, hkj, hPk, _⟩ := line_stored_before_cast_freeze hv hD.2.2.2.1.1
    (ht ▸ hHon) hjz hQ hQb hgb hlt hEarly hFpreP
  have hPj := fg_blocks_mono hv _ hkj hPk
  have hReady : CastLineReady r L b (r.2.key b.signer) j :=
    castLineReady_iff.mpr ⟨hlt, hPj, fun q hq hqb A hEnv hObs =>
      cast_full_line_ready_of_relay hv hD.2.2.2.1.1 (ht ▸ hHon) hjz hq hqb hgb hlt
        hEarly hFpreP hEnv hObs⟩
  have hPst := hlo hPj
  have hFPst := storeAnc_of_held_anc hcoh hr
    (fun Y hY => mem_heldBlocks.mpr ⟨_, _, hhi hY⟩)
    (hFpost.mono honestBlocks_subset_held) hPst
  have hPB : eraseBlock L ∈ Q.frame.tree := by rw [hFrame]; exact ⟨L, ⟨hPst, hFPst⟩, rfl⟩
  have hRows := cast_rows_of_slot_start_proposal hv hnc hD (slotStart_block_own hv)
    (countedHonest_iff.mp (countedHonest_high hv hF)) hA
    hQ hQb hHon hjz (by omega) hgb hr hFrame hlo hhi hPst hFPst hLines
  have hDomain A hState := castWalkDomain_iff.mp (castWalkDomain_of_drained hv hnc)
    aR u hD b j hb hjz hgb Q hQ hQb hHon A hState st hr hFrame hlo hhi L hL hPst hFPst hnPF
    ⟨L.slot, hlt, hEarly⟩ hHigh ⟨_, countedBefore_high hv hF, hRows, hLines⟩ hT
  have hFL : CommitteeHonestHalf r (L.slot - 1) :=
    committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hg
  let L'' : Lock := ⟨⟨L.root, .pending⟩, L.slot - 1, false, 0⟩
  refine slowCarry_laterCast (L := L'') hv hnc hD hg hFL hL hQ hQb hHon hjz
    (show L.slot - 1 + 1 < b.slot by omega) (by omega) hPB hPriorAllExt hReady ?_ hDomain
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
    have hEq := hcoh.1 (honestBlocks_subset_held hT)
      (mem_heldBlocks.mpr ⟨_, _, hB⟩) (hTr.trans hBr.symm)
    exact resolved_relayed hv hD.2.2.2.1.1 hQ hQb hHon (by omega) hgb hjz hq hqc hqh hcs
      hB hBr (hEq ▸ hAnc)
  exact laterSlot_voterCover hv hnc hD hFL hg le_rfl hL hb hjz (by omega)
    (b := eraseBlock L) hPriorAll hRH hRR hQ hQb hHon hState hPB rfl

end Consensus.EpbsGoldilocks

end
