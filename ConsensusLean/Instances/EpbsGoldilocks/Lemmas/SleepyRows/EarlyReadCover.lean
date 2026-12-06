module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadHeadCoverProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- A regular selection before the slot-1 update selects the pending genesis node. -/
private theorem early_regular_genesis (hv : (epbsSystem ep V).Valid r)
    {y : V} {j p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    (he : (eventLog r y j)[p]? = some e)
    {q : Tally (Fintype.card V)}
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .regular) {x : Node}
    (hx : Confirmation.getConfirmation q.frame q.slot q.heads = some x)
    (ht : evtTime r j < 10 * r.1.ΔAC) : x = ⟨ep.genesisRoot, .pending⟩ := by
  have hqr : q ∈ Reads.talliesAt r y j := (mem_talliesAt_iff hv).mpr
    ⟨p, e, he, by simpa only [tallyDelta_eq] using hq⟩
  obtain ⟨t, s, htick, -, hst, htime, hq'⟩ :=
    regularTally_native ((mem_talliesAt_iff hv).trans (by simp only [tallyDelta_eq]))
      (fun {e} he {ℓ} hℓ => eventLog_ac_step r hv he hℓ) hqr hk
  have hs0 : s = 0 := by
    have hΔ := r.1.ΔAC_pos
    change t = 4 * r.1.ΔAC * ((Family.params (Reads.atCut r y j)).slot t : Int) +
      2 * r.1.ΔAC at htime
    rw [hst] at htime
    have ht' : evtTime r j = t := Family.evtTime_of htick
    rw [ht'] at ht
    by_contra hn
    have hs : (2 : Int) ≤ (s + 1 : Nat) := by omega
    have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * r.1.ΔAC by linarith)
    linarith only [hmul, htime, ht]
  subst s
  let L := Reads.atCut r y j
  let Ψ := eraseFrame (Goldilocks.Node.frame L.node)
  let A := eraseState L.node.ac
  rw [hq'] at hx
  change Confirmation.getConfirmation Ψ 0
    {A.headView Ψ 0 ⊤ with support := (A.headView Ψ 0 (.of ((Family.params L).ts 0 +
      2 * (Family.params L).Δ))).support} = some x at hx
  let D := {A.headView Ψ 0 ⊤ with support := (A.headView Ψ 0 (.of ((Family.params L).ts 0 +
    2 * (Family.params L).Δ))).support}
  obtain ⟨hCand, hScore⟩ := (Confirmation.deepest_spec hx).1
  obtain ⟨S, hSc, -, hSV⟩ := Compat.exists_score_set (D := D) (P := Extends Ψ x)
  have hCount : D.participants.card < 2 * S.card := hSc ▸ hScore
  obtain ⟨key, hkey⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨a, -, -, hSup, hxa, -⟩ := hSV key hkey
  change a ∈ (A.headView Ψ 0 _).support at hSup
  have hshape := (headStamp_lt_iff_parts.mp (Finset.mem_filter.mp hSup).2).1
  have has : a.slot = 0 := by
    have hh := (Finset.mem_filter.mp hSup).1
    dsimp only at hh
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hh
    obtain ⟨⟨b, u⟩, ⟨-, hs, -⟩, rfl⟩ := hh
    exact hs
  obtain ⟨B, hB, hBr, hBs, -⟩ := hshape
  have hB0 : B.slot = 0 := by omega
  obtain ⟨X, hX, -, hXr, hxst⟩ := hCand
  have hxp : x.status = .pending := hxst.resolve_right (Nat.not_lt_zero _)
  obtain ⟨C, hC, hCr, hXC⟩ := slot_le_of_extends (by
    exact (Family.frame_wellFormed_atCut r y j).2.1) hxa hX hXr
  -- The regular batch supports only a slot-zero beacon, so the selected
  -- pending ancestor is also the genesis beacon.
  obtain ⟨B', hB', rfl⟩ := hB
  obtain ⟨X', hX', rfl⟩ := hX
  obtain ⟨C', hC', rfl⟩ := hC
  let st := L.node.fg
  obtain ⟨hr, hBound, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have hCB : C' = B' := hacc.2.1.1 hC'.1 hB'.1 (hCr.trans hBr.symm)
  subst C'
  change X'.slot ≤ B'.slot at hXC
  change B'.slot = 0 at hB0
  have hX0 : X'.slot = 0 := by omega
  rcases AC.slot_lt_of_store_anc hBound (hacc.2.2.2 _ hX'.1) with heq | hlt
  · have hroot : x.root = ep.genesisRoot := hXr.symm.trans (congrArg Goldilocks.Block.root heq.symm)
    exact Node.mk.injEq .. |>.mpr ⟨hroot, hxp⟩
  · omega

/-- Before the first positive-slot update, the record is genesis or was written by an
optimistic selection in slot 1 or 2. At 8Δ the second optimistic window already starts. -/
private theorem early_record_genesis_or_optimistic (hv : (epbsSystem ep V).Valid r)
    {y : V} {i : Nat} (hi : i ≤ r.2.events.length) (ht : r.2.cutTime i < 10 * r.1.ΔAC) :
    (Reads.atCut r y i).node.ac.latestConfirmed = ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ j < i, ∃ p s, 1 ≤ s ∧ s ≤ 2 ∧ s = (Family.params (Reads.atCut r y j)).slot (evtTime r j) ∧
        SlottedConfirmation r y j p s (Reads.atCut r y i).node.ac.latestConfirmed := by
  rcases Compat.latestConfirmed_writer r hv y i with hgen | ⟨j, hj, p, e, he, ℓ, hℓ, hw⟩
  · exact Or.inl hgen
  have hjt : evtTime r j < 10 * r.1.ΔAC := (cutTime_le hv hj hi).trans_lt ht
  rcases (Compat.recordWrite_iff.mp hw).2 with ⟨U, hU, hsel, -⟩ | ⟨q, hq, hk, -, hsel, -, -⟩
  · let s := (Family.params (Reads.atCut r y j)).slot (evtTime r j)
    have hs : SlottedConfirmation r y j p s (Reads.atCut r y i).node.ac.latestConfirmed :=
      slottedConfirmation_iff.mpr ⟨e, he, ℓ, hℓ, Or.inr ⟨rfl, U, hU, hsel⟩⟩
    have hlo : 1 ≤ s := by
      unfold Confirmation.optimisticSelect at hsel
      dsimp only at hsel
      split at hsel
      · rename_i hgate
        exact hgate.2.1
      · contradiction
    have hhi : s ≤ 2 := by
      have hΔ := r.1.ΔAC_pos
      by_contra hn
      have h3 : (3 : Int) ≤ s := by omega
      have hmul := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * r.1.ΔAC by linarith)
      linarith only [hmul, (slottedConfirmation_time hv hs).1, hjt, hΔ]
    exact Or.inr ⟨j, hj, p, s, hlo, hhi, rfl, hs⟩
  · exact Or.inl (early_regular_genesis hv he hq hk hsel hjt)

open Classical in
/-- Before the slot-1 update, either the finalized floor covers the earlier read or its
slot-1/2 optimistic origin is covered by the same-slot lock or wildcard replay. -/
theorem earlyReadCover_of_sameSlot (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    (hAt : ReadDomainAt r) (hFrame : ReadFrameAt r) (hSame : SameSlotCoverAt r) :
    EarlyReadCover r := by
  rw [earlyReadCover_iff]
  intro y i k hik hi hk hE
  have hv := hrun.1.1
  have hci : HonestCut r y i := ⟨hi.1, hi.2.1⟩
  have hck : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  let x := confirmedReadAtCut r y i
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  change RunExtends r x ⟨Φ.F.root, .pending⟩ ∨ Extends Φ x (headReadAtCut r y k)
  by_cases hF : RunExtends r x ⟨Φ.F.root, .pending⟩
  · exact Or.inl hF
  have noFloor : ¬ RunExtends r x ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ :=
    fun h => hF (runExtends_trans h (finalized_pending_runExtends hv hrun.1.2 hik hck))
  obtain ⟨hfx, htip | hxc⟩ := confirmedReadAtCut_record_or_floor r y i
  · have hself : RunExtends r ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩
        ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ := runExtends_of_honestCut hv hci .refl
    exact (noFloor (htip ▸ hself)).elim
  have hxcR := runExtends_of_honestCut hv hci hxc
  have hEi := (cutTime_le hv hik hk.1).trans_lt hE
  rcases early_record_genesis_or_optimistic hv (y := y) hi.1 hEi with
    hgen | ⟨j, hj, q, s, hs₁, -, hopt, hS⟩
  · exfalso
    have hFmem := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y i)).2.2.2
    have hf : (Goldilocks.Node.frame (Reads.atCut r y i).node).F ∈
        (Goldilocks.Node.frame (Reads.atCut r y i).node).tree := ⟨hFmem, .refl⟩
    obtain ⟨G, hG, hGr⟩ := root_of_extends ⟨_, hf, rfl⟩ (hfx.trans hxc)
    have hstore := Goldilocks.Store.accepted_tree _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
    have heq : G = (Family.params (Reads.atCut r y i)).toParams.genesisBlock
        (epbsAC (Family.params (Reads.atCut r y i))).genesisPayload :=
      hstore.2.1.1 hG.1 hstore.2.2.1 (hGr.trans (congrArg Node.root hgen))
    have hparent : G.parent = none := by rw [heq]; rfl
    have hFeq : (Reads.atCut r y i).node.fg.F = G := by
      rcases hG.2.cases_tail with h | ⟨P, _, hPG⟩
      · exact h.symm
      · exact absurd (hparent.symm.trans hPG.2.2) (by simp)
    have hgf : (⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ : Node) =
        (Reads.atCut r y i).node.ac.latestConfirmed := by rw [hFeq, hGr, hgen]
    exact noFloor (hgf ▸ hxcR)
  refine Or.inr ?_
  have hcE : EventWithin r k (Reads.atCut r y i).node.ac.latestConfirmed :=
    ⟨y, j, q, by omega, (honestCut_of_le hv (Nat.succ_le_of_lt hj) hci).2,
      confirmedEvent_iff_exists_slot.mpr ⟨s, hS⟩⟩
  obtain ⟨hxΦ, hsplit⟩ := readFrameAt_iff.mp hFrame y i k hik hi hk j q s hj hS hF
  have hterm := readDomainAt_iff.mp hAt y i k hik hi hk hF
  have hsl : (Family.params L).slot L.time ≤ s + 1 := by
    obtain ⟨-, h0, htime, -, -⟩ := Family.key_time_queuedHeads r hv y hk.1
    change 0 ≤ L.time at h0
    have ht : L.time ≤ r.2.cutTime k := by cases k <;> exact htime
    by_contra hn
    have hs3 := (ProtocolBlocks.ts_le_iff_le_slot (Family.params L) h0 3).mpr (by omega)
    change 4 * r.1.ΔAC * 3 ≤ L.time at hs3
    linarith [r.1.ΔAC_pos]
  rcases sameSlotCoverAt_iff.mp hSame y i k hik hi hk j q s hj hS hopt hsl hF with
    ⟨l₀, hl₀, hexp, hroot, hxl⟩ | hwild
  · exact headRead_extends_of_lock hrun hsvc hfr hsafe hck hcE hxcR hxΦ
      ⟨hl₀, hexp, hroot, hxl⟩ hterm
  obtain ⟨-, hR, -, -⟩ := rawFrame_wellFormed r y k
  have hdom := walkSpan_domain hrun hfr hsafe hck hcE hxcR
    (AC.anchor (Family.params L) L.node.ac Φ L.time) hterm
  refine headReadAtCut_extends_of_wildcardCover ⟨anchor_comparable_atCut_raw r hrun hsvc hfr
    hsafe hck le_rfl hk.1 hxΦ hcE hxcR L.time, hdom, fun C hC st hst hac hcx => ?_, hwild⟩
  refine ⟨hsplit C hC st hst hcx, fun _ hfull => ?_⟩
  subst hfull
  obtain ⟨B, hB, hBr, hp | ⟨hready, -⟩⟩ := hdom _ hac hcx
  · simp at hp
  obtain ⟨P, hP, hPB, -⟩ := hready rfl
  obtain rfl : B = C := hR (Goldilocks.Frame.viableTree_subset hB) hC hBr
  exact ⟨P, hP, hPB⟩

end Consensus.EpbsGoldilocks

end
