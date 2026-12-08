module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedRead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.HealedTipTerminalSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedReadOld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedOpening
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.DeadlineClip
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarryPrior
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastBeacon
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionOverlap
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteDomainBlock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.OpeningBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.OpeningProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadFullCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadHeadReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HealedCallDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HealedReselect
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ParentHighRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadsTargetSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.WriteDomainSleepy
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

namespace Consensus.EpbsGoldilocks

open Family Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A later ready cut has an actual update tick from the opening's slot or later.
The cut may end at the next update before the reader's tick, but none of the reader's own
events in the prefix can then be at that update. -/
private theorem healed_read_window (hv : (epbsSystem ep V).Valid r) {B : Beacon (Fintype.card V)}
    (hB : 0 < B.slot) {y : V} {k : Nat} (hk : ReadyCut r y k)
    (hdk : slotStart r B.slot + 6 * r.1.ΔAC < r.2.cutTime k) :
    ∃ m i, B.slot ≤ m ∧ i < k ∧ r.2.events[i]? = some (.tick y (updateTime r m)) ∧
      r.2.cutTime k ≤ updateTime r m + 4 * r.1.ΔAC ∧
      updateTime r m ≤ (Reads.atCut r y k).time ∧
      (Reads.atCut r y k).time < updateTime r m + 4 * r.1.ΔAC ∧
      ∀ j < k, ∀ e, r.2.events[j]? = some e → e.node = y →
        e.time < updateTime r m + 4 * r.1.ΔAC := by
  have hΔ := r.1.ΔAC_pos
  have hB' : (1 : Int) ≤ B.slot := by exact_mod_cast hB
  change 4 * r.1.ΔAC * (B.slot : Int) + 6 * r.1.ΔAC < _ at hdk
  have hT : 10 * r.1.ΔAC ≤ r.2.cutTime k := by
    nlinarith only [hdk, mul_nonneg hΔ.le (sub_nonneg.mpr hB')]
  obtain ⟨m, i, hi, hik, _, _, hcut, _, hlo, hhi, hbefore⟩ := readWindow_of_readyCut hv hk hT
  refine ⟨m, i, ?_, hik, hi, hcut, hlo, hhi, hbefore⟩
  by_contra! h
  have hm : (m : Int) + 1 ≤ B.slot := by omega
  change r.2.cutTime k ≤ 4 * r.1.ΔAC * (m : Int) + 6 * r.1.ΔAC + 4 * r.1.ΔAC at hcut
  nlinarith only [hcut, hdk, mul_nonneg hΔ.le (sub_nonneg.mpr hm)]

private theorem frame_floor_anc {P : Goldilocks.Params} {A : Type} {st : Goldilocks.Store P A}
    {X : NodeBlock P A} (h : st.Anc st.F X) : st.toFrame.Anc st.toFrame.F X := by
  induction h with
  | refl => exact .refl
  | @tail B C hFB hBC ih => exact ih.tail ⟨⟨hBC.1, hFB⟩, ⟨hBC.2.1, hFB.tail hBC⟩, hBC.2.2⟩

private theorem rooted_at_call_of_later_floor (clean : CleanRun r) {y : V} {j p k : Nat}
    (hjk : j < k) (hk : HonestCut r y k) {X : Beacon (Fintype.card V)}
    {en : LogEntry (params (Reads.atCut r y j))} {ℓ : ACLabel (epbsAC (params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hX : X ∈ (fgBeforeCall r y j p).tree)
    (hFX : (Reads.atCut r y k).node.fg.Anc (Reads.atCut r y k).node.fg.F X) :
    eraseBlock X ∈ (eraseFrame ℓ.frame).tree ∧
      (eraseFrame ℓ.frame).Anc (eraseFrame ℓ.frame).F (eraseBlock X) := by
  rw [acCall_frame_eq_replay he hc]
  obtain ⟨hsub, hFF⟩ := fgBeforeCall_F_anc (r := r) y p hjk
  have hheld : (Reads.atCut r y k).node.fg.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => honestBlocks_subset_held (store_subset_honestBlocks clean.1 hk.1 hk.2 h)
  have h := storeAnc_of_held_anc (heldBlocks_coherent clean.1 clean.2)
    (reachable_fgBeforeCall (r := r) y j p) (fun _ hx => hheld (hsub hx))
    (Goldilocks.Anc.mono hheld (hFF.trans hFX)) hX
  exact ⟨⟨X, ⟨hX, h⟩, rfl⟩, anc_erase (frame_floor_anc h)⟩

/-- A PENDING descendant held at the writer supplies readiness for its strict FULL prefix
at every later call whose floor is still below the prefix. -/
private theorem clip_full_ready_of_held_descendant (clean : CleanRun r)
    {y : V} {e p j p' k : Nat} (hej : e < j) (hjk : j < k) (hk : HonestCut r y k)
    {C X : Beacon (Fintype.card V)} (hC : C ∈ (fgBeforeCall r y e p).tree)
    (hX : X ∈ (fgBeforeCall r y e p).tree)
    (hFX : (Reads.atCut r y k).node.fg.Anc (Reads.atCut r y k).node.fg.F X)
    (hxC : RunExtends r ⟨X.root, .full⟩ ⟨C.root, .pending⟩)
    {en : LogEntry (params (Reads.atCut r y j))} {ℓ : ACLabel (epbsAC (params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p']? = some en) (hc : en.cut = .ac ℓ) :
    ∀ B ∈ (eraseFrame ℓ.frame).tree, B.root = X.root →
      ReadyPayload B en.acPre.holds en.acPre.sampled id := by
  have hinj := (heldBlocks_coherent clean.1 clean.2).1.mono (honestBlocks_subset_held (r := r))
  have hsub := store_subset_honestBlocks clean.1 hk.1 hk.2
  have hi := (fgBeforeCall_tree_bounds (r := r) y j p').1
  have he' := (fgBeforeCall_F_anc (r := r) y p hej).1
  have hX' := rooted_at_call_of_later_floor clean hjk hk he hc (hi (he' hX)) hFX
  have hpath : Extends (eraseFrame ℓ.frame) ⟨X.root, .full⟩ ⟨C.root, .pending⟩ := by
    rw [acCall_frame_eq_replay he hc] at hX' ⊢
    have hr := reachable_fgBeforeCall (r := r) y j p'
    have hsub' := (fgBeforeCall_F_anc (r := r) y p' hjk).1.trans hsub
    have hx : ∃ T ∈ (eraseFrame (fgBeforeCall r y j p').toFrame).tree,
        T.root = X.root := ⟨eraseBlock X, hX'.1, rfl⟩
    have hc' := frame_mem_of_runExtends (v := y) (j := j) hinj hr hsub'
      (hi (he' hC)) (x := ⟨X.root, .full⟩) (y := ⟨C.root, .pending⟩) hx rfl hxC
    exact frame_extends_of_runExtends (v := y) (j := j) hinj hr hsub' hx
      ⟨eraseBlock C, hc', rfl⟩ hxC
  intro B hB hBr
  exact armed_call_ready_below clean.1 he hc hpath
    (fun h => Status.noConfusion (congrArg Node.status h)) B hB (by rw [hBr])

private theorem writer_prefix_held (clean : CleanRun r) {y : V} {e p k : Nat}
    (hek : e < k) (hk : HonestCut r y k) {x q : Node}
    {en : LogEntry (params (Reads.atCut r y e))} {ℓ : ACLabel (epbsAC (params (Reads.atCut r y e)))}
    (he : (eventLog r y e)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hq : ∃ Q ∈ (eraseFrame ℓ.frame).tree, Q.root = q.root) (hxq : RunExtends r x q) :
    ∃ X ∈ (fgBeforeCall r y e p).tree, X.root = x.root := by
  rw [acCall_frame_eq_replay he hc] at hq
  obtain ⟨_, ⟨Q, hQ, rfl⟩, hQr⟩ := hq
  have hsub := (fgBeforeCall_F_anc (r := r) y p hek).1.trans
    (store_subset_honestBlocks clean.1 hk.1 hk.2)
  have hcoh := heldBlocks_coherent clean.1 clean.2
  obtain ⟨F, -, hpath⟩ := runExtends_iff.mp hxq
  change Extends ⟨HonestBlocks r, F, ∅⟩ x ⟨q.root, q.status⟩ at hpath
  change Q.root = q.root at hQr
  rw [← hQr] at hpath
  obtain ⟨X, _, hXr, hXQ⟩ := anc_of_extends_to (Φ := ⟨HonestBlocks r, F, ∅⟩)
    (hcoh.1.mono honestBlocks_subset_held) (hsub hQ.1) hpath
  have h := storeAnc_of_held_anc hcoh (reachable_fgBeforeCall (r := r) y e p)
    (fun _ hx => honestBlocks_subset_held (hsub hx))
    (Goldilocks.Anc.mono honestBlocks_subset_held hXQ) hQ.1
  exact ⟨X, anc_mem_left h hQ.1, hXr⟩

/-- Unlike an intervening replay, the final read needs the exact status in domain.
For FULL, use terminal readiness at a viable head, or readiness along its viable binding child. -/
private theorem healedRead_exact_domain (clean : CleanRun r) [Nonempty V]
    {g aR z b : Time} {u : Nat} (drained : DrainedAt ep r g aR u z)
    (hstatus : EffStatusCarried r (ResetSources r g z) z)
    {P : Node → Nat → Prop} (hcarry : CarriedOn r g z b z P)
    (hsame : SameSlotConfirmationsComparable r b z P) {x q : Node}
    (hq : HealedQ r g b z P q) (hxq : RunExtends r x q)
    {y : V} {k : Nat} (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z)
    {X : Beacon (Fintype.card V)} (hX : X ∈ (Reads.atCut r y k).node.fg.tree)
    (hXr : X.root = x.root)
    (hXh : resetHeight r g + 1 ≤ ((Reads.atCut r y k).node.fg.σ X.root).h)
    (hFX : (Reads.atCut r y k).node.fg.Anc (Reads.atCut r y k).node.fg.F X)
    (hready : x.status = .full → X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).viableHeads →
      ReadyPayload X (Reads.atCut r y k).node.ac.holds (Reads.atCut r y k).node.ac.sampled id) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    AC.domain (params L) L.node.ac Φ Φ.tree x := by
  intro L Φ
  obtain ⟨W, hW, hXW, hWv, hgood⟩ :=
    healedLine_viable clean drained hstatus hcarry hsame hq hxq hk hkz hX hXr hXh
  have hWh : W ∈ Φ.viableHeads := ⟨hW, hFX.trans hXW, hWv⟩
  have viable {C : Beacon (Fintype.card V)} (hC : C ∈ Φ.tree) (hCW : L.node.fg.Anc C W) :
      C ∈ Φ.viableTree Φ.tree :=
    ⟨hC, frame_floor_anc hC.2, W, ⟨hW, hFX.trans hXW⟩, hWh, Goldilocks.Anc.restrict hC.2 hCW⟩
  have hXΦ : X ∈ Φ.tree := ⟨hX, hFX⟩
  refine ⟨X, viable hXΦ hXW, hXr, ?_⟩
  by_cases hp : x.status = .pending
  · exact Or.inl hp
  right
  rcases hgood hp with rfl | ⟨C, hC, hbind, hCW⟩
  · exact ⟨fun hf => hready hf hWh, Or.inl hWh⟩
  · have hCΦ : C ∈ Φ.tree := ⟨hC, hFX.tail ⟨hX, hC, hbind.1⟩⟩
    refine ⟨fun hf => ?_, Or.inr ⟨C, viable hCΦ hCW, hbind⟩⟩
    have hedge : Extends Φ ⟨X.root, .full⟩ ⟨C.root, .pending⟩ :=
      Relation.ReflTransGen.single ⟨X, hXΦ, rfl, Or.inr ⟨rfl, C, hCΦ, rfl, hf ▸ hbind⟩⟩
    exact regular_full_line_ready clean.1 hk.1 C X hXΦ hedge

/-- A high prefix of the actual optimistic selection seeds the recent lock carry. The writer
frames must hold the prefix itself; the selected record is allowed to be strictly above it. -/
theorem recentHealedSeed_of_drained (clean : CleanRun r) {g aR z : Time} {u : Nat}
    (drained : DrainedAt ep r g aR u z) {y : V} {e p : Nat}
    {en : LogEntry (params (Reads.atCut r y e))}
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y e)))}
    {U : State (Fintype.card V)} {x q : Node}
    (he : (eventLog r y e)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hon : HonestCut r y (e + 1)) (hcut : resetCut r g < evtTime r e) (hez : evtTime r e ≤ z)
    (hU : OptimisticInput en ℓ (evtTime r e) U)
    (hsel : Confirmation.optimisticSelect (params (Reads.atCut r y e))
      (eraseFrame ℓ.frame) (evtTime r e) (AC.joined (params (Reads.atCut r y e)) U (evtTime r e))
      (AC.veto (params (Reads.atCut r y e)) U (eraseFrame ℓ.frame) (evtTime r e))
      (U.headView (eraseFrame ℓ.frame)
        ((params (Reads.atCut r y e)).slot (evtTime r e)) ⊤) = some q)
    (hxq : RunExtends r x q) (hHigh : HighAt r (resetHeight r g) x.root)
    (frames : ∀ p' (en' : LogEntry (params (Reads.atCut r y e))) ℓ', p ≤ p' →
      (eventLog r y e)[p']? = some en' → en'.cut = .ac ℓ' →
      ∃ X ∈ (eraseFrame ℓ'.frame).tree, (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧
        X.root = x.root) :
    let m := (params (Reads.atCut r y e)).slot (evtTime r e)
    ∃ seed ∈ (Reads.atCut r y (e + 1)).node.ac.locks, seed.slot = m ∧ m + 2 ≤ seed.expiry ∧
      RunExtends r x seed.target := by
  let sp := params (Reads.atCut r y e)
  have : Nonempty V := ⟨y⟩
  have h0 := evtTime_nonneg clean.1 e
  have hts := (ProtocolBlocks.ts_le_iff_le_slot sp h0 (sp.slot (evtTime r e) : Int)).mpr le_rfl
  have hσ : (g / (4 * r.1.ΔAC)).toNat + 3 ≤ sp.slot (evtTime r e) := by
    have h := (ProtocolBlocks.ts_le_iff_le_slot sp h0
      (((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Int)).mp (by
        change 4 * r.1.ΔAC * _ ≤ evtTime r e
        rw [resetCut_eq] at hcut
        exact hcut.le)
    exact_mod_cast h
  have hF := committeeHonestHalf_of_healthy_gst clean.1 drained.2.2.1
    (g_le_floor g _ (Int.mul_pos (by decide) r.1.ΔAC_pos))
  have hK := jointCarryStep_of_rowSources clean.1 clean.2 (g := g)
    (fun _ _ _ hdr _ => castRowSources_of_drained clean.1 clean.2 hdr)
  have hhor : evtTime r e ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1).cutTime_le_horizon
      (e + 1) hon.1
  have hq := AC.select_rooted hsel
  obtain ⟨X, hX, _, hXr⟩ := frames p en ℓ le_rfl he hc
  have hframe := acCall_frame_eq_replay he hc
  have hxc : Extends (eraseFrame ℓ.frame) x q := by
    rw [hframe] at hX hq ⊢
    exact frame_extends_of_runExtends (v := y) (j := e)
      ((heldBlocks_coherent clean.1 clean.2).1.mono honestBlocks_subset_held)
      (reachable_fgBeforeCall (r := r) y e p)
      (fun _ h => store_subset_honestBlocks clean.1 hon.1 hon.2
        ((fgBeforeCall_tree_bounds y e p).2 h))
      ⟨X, hX, hXr⟩ hq hxq
  have stable := selectionStable_of_committeeHonestHalf clean.1 clean.2 he hc hon.2 hU hsel hxc hF
    hσ (hts.trans hhor) hhor
  have domain : WriteDomain r y e p x := by
    rw [writeDomain_iff]
    intro p' en' ℓ' hp he' hc' habove hm hj hdl hvo A hg
    obtain ⟨C, b, jb, hE, hjb, hbC, hbH, htgt, hCH, hCs, hqC, hCp⟩ :=
      write_early_ballot clean (earlyCastSlot_of_valid clean.1)
        (currentSlotPending_of_valid clean.1) hF he hc hon.2 hU hsel hσ hdl
    have hVoted := lineVotedBy_iff.mpr ⟨b, jb, hE,
      (cutTime_le clean.1 (Nat.succ_le_succ hjb) hon.1).trans hez, hbC.ge,
      ballotAbove_iff.mpr ⟨C, hCH, rfl, C, hCH, by rw [htgt], .refl⟩⟩
    exact writeDomain_iff.mp (writeDomain_of_block clean.1 clean.2 drained hF hK
      (Nat.lt_of_succ_le hon.1) hon.2 hez hHigh (runExtends_trans hxq hqC) hCH hCs hCp hVoted
      ⟨b, jb, hE, hbC, hbH, by rw [htgt]⟩) p' en' ℓ' hp he' hc' habove hm hj hdl hvo A hg
  obtain ⟨seed, hs, _, hslot, hexp, hx, -⟩ :=
    optimistic_select_held_prefix_of_frames clean.1 clean.2 he hc hon.2 hU hsel hxc stable domain
      (deadlineClip_of_write clean.1 he hc hon.2 hU x) frames
  exact ⟨seed, hs, hslot, hexp, hx⟩

private theorem healedHeadCovers_of_below_opening (clean : CleanRun r)
    {B X : Beacon (Fintype.card V)} {y : V} {k : Nat} {x : Node} (hk : HonestCut r y k)
    (hX : X ∈ (Reads.atCut r y k).node.fg.tree) (hXr : X.root = x.root)
    (below : RunExtends r x ⟨B.root, .pending⟩)
    (covers : HealedHeadCovers r y k ⟨B.root, .pending⟩) : HealedHeadCovers r y k x := by
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  rcases healedHeadCovers_iff.mp covers with hBF | hBH
  · exact healedHeadCovers_iff.mpr (Or.inl (runExtends_trans below hBF))
  have hsub := store_subset_honestBlocks clean.1 hk.1 hk.2
  have hF := hsub (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2
  obtain ⟨_, _, hFΦ, hanch⟩ := rawFrame_wellFormed r y k
  have hroot := root_of_extends (AC.anchor_root (sp := params L) (A := L.node.ac)
    (t := L.time) hFΦ) (outputHead_extends_anchor (sp := params L) (A := L.node.ac)
      (t := L.time) hFΦ)
  have hBΦ := root_of_extends_left hroot hBH
  have hFB := runExtends_of_honestCut clean.1 hk (hanch _ hBΦ)
  rcases nodesComparable_iff.mp (nodesComparable_of_common clean.1 clean.2 below hFB)
    with hfloor | ⟨F, _, hpath⟩
  · exact healedHeadCovers_iff.mpr (Or.inl hfloor)
  have coherent := heldBlocks_coherent clean.1 clean.2
  obtain ⟨Y, hY, hYr, hFY⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩)
    (coherent.1.mono honestBlocks_subset_held) hF hpath
  have hYX := coherent.1 (honestBlocks_subset_held hY) (honestBlocks_subset_held (hsub hX))
    (hYr.trans hXr.symm)
  have hXΦ : X ∈ Φ.tree := ⟨hX, store_anc_of_held_anc coherent
    ((hYX ▸ hFY).mono honestBlocks_subset_held) hX⟩
  have hr := (AC.nodeChain_iff.mp (nodeChain_atCut r y k)).1
  have path := runExtends_to_frame clean.1 clean.2 (L := L) hr hsub ⟨X, hXΦ, hXr⟩ hBΦ below
  exact healedHeadCovers_iff.mpr (Or.inr ((extends_raw_of_erase path).trans hBH))

private theorem opening_slot_le_of_confirmed_descendant (clean : CleanRun r)
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    {y : V} {e p m : Nat} {q : Node} (write : ConfirmedEventAt r y e p q m)
    (hon : r.2.point.HonestAt y (evtTime r e))
    (path : RunExtends r ⟨B.root, .pending⟩ q) : slotStart r B.slot ≤ evtTime r e := by
  obtain ⟨he, t, ht, _, hc⟩ := write.read clean.1
  have root : ∃ C ∈ t.frame.tree, C.root = q.root := by
    rcases Compat.confirms_iff.mp hc with ⟨_, hs⟩ | ⟨_, jn, ve, hs⟩
    · obtain ⟨C, hC, _, hr, _⟩ := (Confirmation.deepest_spec hs).1.1
      exact ⟨C, hC, hr⟩
    · unfold Confirmation.optimisticSelect at hs
      dsimp only at hs
      split at hs
      · obtain ⟨C, hC, _, hr, _⟩ := (Confirmation.deepest_spec hs).1.1
        exact ⟨C, hC, hr⟩
      · cases hs
  obtain ⟨C, hC, hCr⟩ := root
  obtain ⟨X, hX, rfl⟩ := (tally_frame_retained r.2 clean.1 y e he t ht).2 hC
  have hXH := store_subset_honestBlocks clean.1 (Nat.succ_le_of_lt he) hon hX
  obtain ⟨F, _, hpath⟩ := path
  have hinj := (heldBlocks_coherent clean.1 clean.2).1.mono (honestBlocks_subset_held (r := r))
  obtain ⟨Z, hZ, hZr, hBZ⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hinj hB hpath
  rw [hinj hZ hXH (hZr.trans hCr.symm)] at hBZ
  have hs := slot_le_of_frame_anc (fun hp => by
    rcases honestChildBinds_iff.mp (honestChildBinds clean.1 clean.2) _ hp.1 _ hp.2.1 hp.2.2
      with h | h <;> exact h.2.1) hBZ
  have h0 := (clean.1.in_horizon _ (List.getElem_mem he)).1.trans_eq
    (Family.evtTime_of (List.getElem?_eq_getElem he)).symm
  exact (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y (e + 1))) h0 (B.slot : Int)).mpr
    (by exact_mod_cast hs.trans (store_slot_le clean.1 y he le_rfl hX))

/-- Below the opening, reuse its coverage at the same update. Above it, the older
writer supplies the score ballots and the opening supplies height for the healed walk.
Before the recent writer's score cutoff, its fresh stored lock covers the exact tip.
From the cutoff on, carry the root at PENDING and recover FULL in the read view. -/
theorem healedReadCovers_of_window_inputs (clean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (drained : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (adm : Relayed r avail) : HealedReadCovers r B z := by
  refine healedReadCovers_iff.mpr fun y j k hjk hd hkz hj hk hne => ?_
  have : Nonempty V := ⟨y⟩
  have hhonj : HonestCut r y j := ⟨hj.1, hj.2.1⟩
  have hhonk : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  let x := confirmedReadAtCut r y j
  by_cases hfloor : RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩
  · exact healedHeadCovers_iff.mpr (Or.inl hfloor)
  have hdk := hd.trans_le (cutTime_le clean.1 hjk hk.1)
  obtain ⟨s, a, hBs, hak, htick, hcut, hlo, hhi, hbefore⟩ :=
    healed_read_window clean.1 (proposed_slot_pos hB.1) hk hdk
  have hΔ := r.1.ΔAC_pos
  have hcut' : r.2.cutTime k ≤ 4 * r.1.ΔAC * (s + 1 + 1 : Nat) + 2 * r.1.ΔAC := by
    unfold updateTime at hcut
    push_cast
    linarith
  have ht0 : 0 ≤ r.2.cutTime k := by
    change 4 * r.1.ΔAC * (B.slot : Int) + 6 * r.1.ΔAC < _ at hdk
    linarith only [hdk, hΔ, mul_nonneg hΔ.le (Int.natCast_nonneg B.slot)]
  obtain ⟨e, hej, p, m, hehon, hwrite, hxq⟩ := confirmed_read_writer clean.1 hhonj hne
  have hek := hej.trans_le hjk
  have unanimous := openingHeadUnanimous_of_drained clean hB margin deadline drained adm
  have hBH := honestProposal_mem_honestBlocks clean.1 clean.2 hB (proposed_slot_pos hB.1)
  have batch := healed_opening_batch_heads clean hB margin deadline drained unanimous
    fun _ ready => openingBatchInputHeads_of_drained clean hB margin deadline drained adm
      unanimous ready
      (liveLockOrigins_of_drained clean hB margin deadline drained adm unanimous ready)
  have readyAt := readyAtOpening_of_drained drained
  have pre := preBaseTipCovered_of_drained clean drained hBH batch readyAt
  have hbase := Int.le_sub_one_of_lt (gst_margin_of_drained drained)
  have hbu : 4 * r.1.ΔAC * B.slot ≤ slotStart r B.slot - 1 + 1 := by
    rw [sub_add_cancel]; rfl
  have hmargin : g + 6 * r.1.ΔAC ≤ slotStart r B.slot - 1 := by
    linarith only [hbase, le_max_left g 0, hΔ]
  have hcarry := carriedOn_confLock_drained clean.1 clean.2 drained adm hbase hbu
  have hsame := sameSlotConfirmationsComparable_of_drained clean.1 clean.2 drained hmargin
    (fun _ _ => True)
  have hstatus := effStatusCarried_of_drained clean.1 clean.2 drained adm
  have hjz := (cutTime_le clean.1 hjk hk.1).trans hkz
  have ready := readyAtOpening_iff.mp readyAt y j hj hd hjz
  have hdz := (proposed_evtTime hB.1) ▸ deadline
  obtain ⟨q, hq, hxq'⟩ := healedQ_of_nonfloor_read clean.1 pre hj hd hjz hne
  obtain ⟨Q, hQ, hBQ⟩ := opening_carrier_of_batch_protection clean drained hBH hdz ready
    (batch y ready)
  have cmp := healedQ_compatible clean.1 clean.2 drained hstatus hcarry hsame hq hQ
  have common {A : Node} (ha : RunExtends r x A) (hb : RunExtends r ⟨B.root, .pending⟩ A) :=
    nodesComparable_of_common clean.1 clean.2 ha hb
  have hxB := cmp.elim (fun h => common (runExtends_trans hxq' h) hBQ)
    (fun h => common hxq' (runExtends_trans hBQ h))
  obtain ⟨X, hXj, hXr⟩ := root_of_extends ⟨_, (rawFrame_wellFormed r y j).2.2.1, rfl⟩
    (confirmedReadAtCut_record_or_floor r y j).1
  have hX := fg_blocks_mono clean.1 y hjk hXj.1
  rcases nodesComparable_iff.mp hxB with below | above
  · exact healedHeadCovers_of_below_opening clean hhonk hX hXr below
      (healedHeadCovers_opening_at_update clean hB margin deadline drained adm unanimous
        hhonk hkz hBs htick hak hlo hhi)
  have hes := opening_slot_le_of_confirmed_descendant clean hBH hwrite hehon
    (runExtends_trans above hxq)
  have hez := (cutTime_le clean.1 (Nat.succ_le_of_lt hej) hj.1).trans hjz
  obtain ⟨F, _, hpath⟩ := above
  have coh := heldBlocks_coherent clean.1 clean.2
  have hinj := coh.1.mono (honestBlocks_subset_held (r := r))
  obtain ⟨Y, hY, hYr, hBY⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hinj hBH hpath
  have hsub := store_subset_honestBlocks clean.1 hk.1 hhonk.2
  have hYX := hinj hY (hsub hX) (hYr.trans hXr.symm)
  have hHigh := highAt_proposal_of_drained clean.1 clean.2 drained adm hB le_rfl (by
    linarith only [hdz, hΔ])
  have hXh := Nat.succ_le_of_lt (height_lt_of_highAnchor clean.1 clean.2 hBH hHigh (hYX ▸ hBY) hX)
  obtain ⟨hXs, hterm, hready⟩ := healedTipTerminal_iff.mp (healedTipTerminal_of_clean clean B z)
    y j k hjk hd hkz hj hk hne X hX hXr
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  have hslotRead : B.slot + 1 ≤ (params L).slot L.time := by
    have h0 := (key_time_queuedHeads r clean.1 y hk.1).2.1
    have h := (ProtocolBlocks.ts_le_iff_le_slot (params L) h0 ((B.slot + 1 : Nat) : Int)).mp (by
      change 4 * r.1.ΔAC * ((B.slot + 1 : Nat) : Int) ≤ L.time
      unfold updateTime at hlo
      have hBs' : (B.slot : Int) ≤ s := by exact_mod_cast hBs
      push_cast
      nlinarith only [hlo, hΔ, mul_nonneg hΔ.le (sub_nonneg.mpr hBs')])
    exact_mod_cast h
  have hlockCmp : ∀ l ∈ L.node.ac.locks, (params L).slot L.time ≤ l.expiry →
      (∃ C ∈ Φ.tree, C.root = l.target.root) → CompatibleNodes r x l.target := by
    intro l hl hexp _
    obtain ⟨f, hfk, p', w, hw, hlw, hold⟩ := prebaseLock_carrier_of_drained
      clean hB margin deadline drained adm unanimous hk hdk hkz hl (hslotRead.trans hexp)
    exact readTip_comparable_of_lock_origin clean drained hstatus hcarry hsame pre
      hjk hj hhonk hd hkz hne hfk hw hlw hold
  rcases healed_writer_in_score_window (s := s + 1) clean.1 hek hwrite hcut' ht0 (by
      intro f hf ev hev hnode
      have h := hbefore f hf ev hev hnode
      unfold updateTime at h
      push_cast
      linarith) with hm | ⟨hbatch, en, ℓ, U, he, hc, hslot, hU, hsel⟩
  · have hballots := (carriedOn_iff.mp hcarry _ _ _ _ _ hwrite (by linarith only [hes])
      hez hehon trivial).2.1
    obtain ⟨hFx, hx, hcmp, hdom, hsplit⟩ := laterWalk_of_healedQ clean drained hstatus hcarry hsame
      hq hxq' hhonk hkz hX hXr hXh hXs hterm hready hlockCmp hfloor
    have hg : g ≤ 4 * r.1.ΔAC * s := by
      have hBs' : (B.slot : Int) ≤ s := by exact_mod_cast hBs
      change max g 0 + 10 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (B.slot : Int) - 1 at hbase
      nlinarith only [hbase, hΔ, le_max_left g 0, mul_nonneg hΔ.le (sub_nonneg.mpr hBs')]
    refine healedHeadCovers_iff.mpr (Or.inr (headReadAtCut_extends_of_drained_tick clean drained hg
      htick ?_ hak hhonk hkz hFx hx (fun c f hc hs _ => ?_) ⟨?_, ?_, hcmp, hdom, hsplit⟩))
    · unfold updateTime; push_cast; linarith
    · have hft := (emittedAt_time clean.1 hc).2
      rw [hs] at hft
      have hat := (evtTime_of htick).symm.trans_le ((cutTime_le clean.1 hak hk.1).trans hkz)
      change updateTime r s ≤ z at hat
      have hfz : r.2.cutTime (f + 1) ≤ z := by
        unfold updateTime at hat
        push_cast at hft
        linarith only [hat, hft, hΔ]
      exact runExtends_trans hxq (hballots c f hc (hs ▸ hm) hfz)
    · change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC ≤ _
      unfold updateTime at hlo
      push_cast
      linarith
    · change _ < 4 * r.1.ΔAC * ((s + 2 : Nat) : Int) + 2 * r.1.ΔAC
      unfold updateTime at hhi
      push_cast
      linarith
  · have hFX := healedLine_floor clean drained hstatus hcarry hsame hq hxq'
      hhonk hkz hX hXr hXh hfloor
    have hread := healedRead_exact_domain clean drained hstatus hcarry hsame hq hxq'
      hhonk hkz hX hXr hXh hFX hready
    have hhigh := highAt_iff.mpr ⟨y, k, hk.1, hhonk.2, X, hX, hXr, hXh⟩
    have hehon' := honestCut_of_le clean.1 (Nat.succ_le_of_lt hek) hhonk
    have hreset : resetCut r g < evtTime r e := by
      have hDr := gstSlot_add_le_of_drained drained
      have hΔ4 : 0 < 4 * r.1.ΔAC := by positivity
      rw [toNat_max_ediv _ _ hΔ4] at hDr
      rw [resetCut_eq]
      have hlt : ((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) < B.slot := by omega
      exact (mul_lt_mul_of_pos_left (by exact_mod_cast hlt :
        (((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Int) < B.slot) hΔ4).trans_le hes
    obtain ⟨X', hX'p, hX'r⟩ := writer_prefix_held clean hek hhonk he hc (AC.select_rooted hsel) hxq
    have heX := (fgBeforeCall_F_anc (r := r) y p hek).1 hX'p
    have hXX' := hinj (hsub heX) (hsub hX) (hX'r.trans hXr.symm)
    subst X'
    have writerFrames : ∀ p' (en' : LogEntry (params (Reads.atCut r y e))) ℓ', p ≤ p' →
        (eventLog r y e)[p']? = some en' → en'.cut = .ac ℓ' →
        ∃ X ∈ (eraseFrame ℓ'.frame).tree, (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧
          X.root = x.root := by
      intro p' en' ℓ' hpp he' hc'
      have h := rooted_at_call_of_later_floor clean hek hhonk he' hc'
        ((fgBeforeCall_mono (r := r) y e hpp).1 hX'p) hFX
      exact ⟨eraseBlock X, h.1, h.2, hXr⟩
    obtain ⟨seed, hs, hslt, hExpiry, hxseed⟩ := recentHealedSeed_of_drained clean drained
      he hc hehon' hreset hez hU hsel hxq hhigh writerFrames
    have hσ : (g / (4 * r.1.ΔAC)).toNat + 2 ≤ m := by
      have h := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y e))
        (evtTime_nonneg clean.1 e) (((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Int)).mp (by
          change 4 * r.1.ΔAC * _ ≤ evtTime r e
          rw [resetCut_eq] at hreset
          exact hreset.le)
      rw [hslot] at h
      omega
    rw [hslot] at hslt hExpiry
    let anchor := AC.anchor (params L) L.node.ac Φ L.time
    have ⟨hTree, hRoot, hFΦ, hanch⟩ := rawFrame_wellFormed r y k
    have replay {a : Node} (har : a.root = x.root) (ha : a.status ≠ .full)
        (hax : RunExtends r a x) (hdom : AC.domain (params L) L.node.ac Φ Φ.tree a) :
        RunExtends r a ⟨Φ.F.root, .pending⟩ ∨ Extends Φ a anchor := by
      have has := runExtends_trans hax hxseed
      refine healedAnchor_of_recent_lock clean (Nat.succ_le_of_lt hek) hhonk hs has
        (hbatch.trans (by omega)) (hslt ▸ hbatch) ?_ (fun _ _ _ => hdom)
      intro l hel hlk _ p' en' he' ℓ' hc' w hw haw
      have hlX := (fgBeforeCall_F_anc (r := r) y p (show e < l by omega)).1 hX'p
      have h := rooted_at_call_of_later_floor clean hlk hhonk he' hc'
        ((fgBeforeCall_tree_bounds (r := r) y l p').1 hlX) hFX
      exact recentHealedCall_domain clean drained adm (har.symm ▸ hhigh) hs hslt hσ has hhonk hkz
        hel hlk he' hc' hw haw ⟨eraseBlock X, h.1, h.2, hXr.trans har.symm⟩
        (fun hf => (ha hf).elim)
    by_cases hf : x.status = .full
    · let sp := params (Reads.atCut r y e)
      let cutoff := sp.ts m + 2 * sp.Δ
      by_cases hearly : L.time < cutoff
      · have hto : (params L).slot L.time ≤ m := by
          by_contra! hgt
          have hm : m + 1 ≤ (params L).slot L.time := hgt
          have hNext := (ProtocolBlocks.ts_le_iff_le_slot (params L)
            (key_time_queuedHeads r clean.1 y hk.1).2.1 ((m + 1 : Nat) : Int)).mpr
            (by exact_mod_cast hm)
          change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) ≤ L.time at hNext
          change L.time < 4 * r.1.ΔAC * (m : Int) + 2 * r.1.ΔAC at hearly
          push_cast at hNext
          linarith
        obtain ⟨l, hl, _, hle, hx⟩ := recentHealedLock_of_pre_cutoff clean drained adm
          hek hhonk hkz he hc hreset hU hsel hxq hhigh
          hX'p hXr (hFX.mono hsub) hX ⟨seed, hs, hslot.symm ▸ hslt, hslot.symm ▸ hExpiry, hxseed⟩
          (by
            dsimp only
            intro f hef hfk p' en' ℓ' he' hc' _ hjoin hdl hvoted A' hg hw
            let sf := params (Reads.atCut r y f)
            have hfl := hfk.trans_le hk.1
            have htime := evtTime_le_evtTime clean.1 hef.le hfl
            change evtTime r f ≤ sf.ts (sp.slot (evtTime r e)) + sf.Δ at hdl
            have hfs : sf.slot (evtTime r f) = sp.slot (evtTime r e) := by
              apply le_antisymm _ (params_slot_mono (Reads.atCut r y f) htime)
              by_contra! hgt
              have hnext := (ProtocolBlocks.ts_le_iff_le_slot sf (evtTime_nonneg clean.1 f)
                ((sp.slot (evtTime r e) + 1 : Nat) : Int)).mpr (by exact_mod_cast hgt)
              change 4 * r.1.ΔAC * ((sp.slot (evtTime r e) + 1 : Nat) : Int) ≤ _ at hnext
              change _ ≤ 4 * r.1.ΔAC * (sp.slot (evtTime r e) : Int) + r.1.ΔAC at hdl
              push_cast at hnext
              linarith only [hdl, hnext, hΔ]
            by_cases hde : evtTime r e < sp.ts (sp.slot (evtTime r e)) + sp.Δ
            · have hF := committeeHonestHalf_of_healthy_gst clean.1 drained.2.2.1
                (g_le_floor g _ (Int.mul_pos (by decide) hΔ))
              have hσ' : (g / (4 * r.1.ΔAC)).toNat + 3 ≤ sp.slot (evtTime r e) := by
                have h := (ProtocolBlocks.ts_le_iff_le_slot sp (evtTime_nonneg clean.1 e)
                  (((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Int)).mp (by
                    rw [resetCut_eq] at hreset
                    exact hreset.le)
                exact_mod_cast h
              obtain ⟨C, _, _, _, _, _, _, _, _, _, hqC, hCp⟩ :=
                write_early_ballot clean (earlyCastSlot_of_valid clean.1)
                  (currentSlotPending_of_valid clean.1) hF he hc hehon hU hsel hσ' hde
              have hxfull : x = ⟨X.root, .full⟩ := (Node.mk.injEq ..).mpr ⟨hXr.symm, hf⟩
              have hready' := clip_full_ready_of_held_descendant clean hef hfk hhonk hCp hX'p hFX
                (hxfull ▸ runExtends_trans hxq hqC) he' hc'
              have hroot := rooted_at_call_of_later_floor clean hfk hhonk he' hc'
                ((fgBeforeCall_tree_bounds (r := r) y f p').1
                  ((fgBeforeCall_F_anc (r := r) y p hef).1 hX'p)) hFX
              obtain ⟨w, hw, hws, hwe, hxw, hwr⟩ := hw
              obtain ⟨hpath, hdom⟩ := recentHealedCall_domain_of_rooted clean drained adm hhigh
                hs hslt hσ hxseed hhonk hkz (Nat.succ_le_of_lt hef) hfk he' hc'
                hwr hxw ⟨eraseBlock X, hroot.1, hroot.2, hXr⟩
                (fun _ _ T hT hTr => hready' T hT (hTr.trans hXr.symm))
              have hfr := acCall_frame_eq_replay he' hc'
              have hr := reachable_fgBeforeCall (r := r) y f p'
              have hg' : AC.GrowsPayload en'.acPre A' :=
                AC.growsPayload_iff.mpr ((AC.growsPayload_iff (A := eraseState en'.acPre)).mp hg)
              obtain ⟨v, hvl, hvs, _, hve, hxv⟩ := AC.exists_live
                (hfr ▸ AC.erase_finite hr) (hfr ▸ AC.erase_injOn hr) hw (hfs.symm ▸ hwe) hwr
                (domain_of_growsPayload hdom hg') hpath
              have hsub' := (fgBeforeCall_F_anc (r := r) y p' hfk).1.trans hsub
              rw [hfr] at hxv
              exact ⟨v, hvl, hvs.trans hws, hve.symm ▸ hwe,
                runExtends_of_erase (Φ := (fgBeforeCall r y f p').toFrame)
                  (fun _ hT => hsub' hT.1) ⟨X, hsub hX⟩ hxv⟩
            · have hlate : sp.ts (sp.slot (evtTime r e)) + sp.Δ ≤ evtTime r e := le_of_not_gt hde
              have htj : evtTime r f = evtTime r e := le_antisymm hdl (hlate.trans htime)
                |>.trans (le_antisymm hlate (htime.trans hdl))
              have hdl' := le_antisymm (htime.trans hdl) hlate
              exact False.elim ((deadlineGuard_of_later_eq_write clean.1 hef hfl he hc hehon hU
                hdl' htj he').elim (fun h => h hjoin) (fun h => hvoted (h.trans (congrArg _ hfs)))))
          (fun f _ hfk hfy => by
            obtain ⟨ev, hev, hnode⟩ := Option.map_eq_some_iff.mp hfy
            rw [hslot]
            have ht := (evtTime_of hev).trans_le (clock_ge_of_event clean.1 hev hnode hfk)
            exact ht.trans_lt hearly)
        exact healedHeadCovers_iff.mpr (Or.inr
          ((healedAnchor_of_stored_lock clean hhonk hl hx ((hto.trans_eq hslot.symm).trans hle)
            hread).trans (outputHead_extends_anchor hFΦ)))
      let a : Node := ⟨x.root, .pending⟩
      have hax : RunExtends r a x := by
        have h := runExtends_pending_of_anc (honestChildBinds clean.1 clean.2) (hsub hX)
          (.refl : Goldilocks.Anc (HonestBlocks r) X X) x.status
        simpa [a, hXr] using h
      have hadom : AC.domain (params L) L.node.ac Φ Φ.tree a := by
        obtain ⟨C, hC, hCr, _⟩ := hread
        exact ⟨C, hC, hCr, Or.inl rfl⟩
      have ha : Extends Φ a anchor := by
        rcases replay (a := a) rfl (fun h => Status.noConfusion h) hax hadom with haF | ha
        · obtain ⟨R, _, hpath⟩ := runExtends_iff.mp haF
          have hFH := hsub hFΦ.1
          have hpath' : Extends ⟨HonestBlocks r, R, ∅⟩ ⟨X.root, .pending⟩
              ⟨Φ.F.root, .pending⟩ := by simpa [a, hXr] using hpath
          obtain ⟨T, hTH, hTr, hXT⟩ := anc_of_extends hinj (hsub hX) hpath'
          have hXF : Goldilocks.Anc (HonestBlocks r) X Φ.F := hinj hTH hFH hTr ▸ hXT
          have heq := Goldilocks.Anc.antisymm coh
            (hXF.mono honestBlocks_subset_held) ((hFX.mono hsub).mono honestBlocks_subset_held)
          have har : a = ⟨Φ.F.root, .pending⟩ := by
            change (⟨x.root, .pending⟩ : Node) = _
            rw [← hXr, heq]
          rw [har]
          exact hanch _ (AC.anchor_root (sp := params L) (A := L.node.ac) (t := L.time) hFΦ)
        · exact ha
      have hcmp := anchor_comparable_of_locks clean hhonk ⟨X, ⟨hX, hFX⟩, hXr⟩ L.time hlockCmp
      have hanc : anchor = a ∨ Extends Φ x anchor := by
        rcases hcmp with h | h
        · exact Or.inr h
        rcases h.cases_tail with eq | ⟨w, haw, C, _, hCw, hsplit | hchild⟩
        · exact Or.inr (by rw [show x = anchor from eq])
        · have hw : w = a := (Node.mk.injEq ..).mpr
            ⟨hCw.symm.trans hsplit.2.1.symm, hsplit.1⟩
          exact Or.inl (extends_antisymm hTree hRoot (hw ▸ haw) ha)
        · exact False.elim (Status.noConfusion (hf.symm.trans hchild.1))
      have hstart := (ProtocolBlocks.ts_le_iff_le_slot sp (evtTime_nonneg clean.1 e)
        (m : Int)).mpr (by rw [hslot])
      have hno : ∀ f, e < f → f < k → ∀ w, r.2.events[f]? ≠ some (.restart y w) := by
        intro f hef hfk w hw
        have hfl := hfk.trans_le hk.1
        have hwlo : evtTime r e ≤ w :=
          (evtTime_le_evtTime clean.1 hef.le hfl).trans_eq (evtTime_of hw)
        have hwu := ((evtTime_of hw).symm.le.trans
          (cutTime_le clean.1 (Nat.succ_le_of_lt hfk) hk.1))
        have h := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
        have hreadyK : ReadyRead ep r y (r.2.cutTime k) :=
          ⟨ht0, h.cutTime_le_horizon k hk.1, hk.2⟩
        have hwake := ready_restart_event_le clean.1 hreadyK hw hwu
        have hcutRecent : r.2.cutTime k < (params L).ts ((m + 2 : Nat) : Int) := by
          refine lt_of_not_ge fun ht => ?_
          have h := (ProtocolBlocks.ts_le_iff_le_slot (params L) ht0 _).mp ht
          have hm : m + 2 ≤ (params (Reads.atCut r y k)).slot (r.2.cutTime k) := by
            exact_mod_cast h
          omega
        change 4 * r.1.ΔAC * (m : Int) ≤ evtTime r e at hstart
        change r.2.cutTime k < 4 * r.1.ΔAC * ((m + 2 : Nat) : Int) at hcutRecent
        push_cast at hcutRecent
        have hreset0 : 0 ≤ resetCut r g := by rw [resetCut_eq]; positivity
        exact (not_lt_of_ge hwake) (max_lt (hreset0.trans_lt (hreset.trans_le hwlo))
          (by linarith only [hcutRecent, hstart, hwlo, hΔ]))
      obtain ⟨ev, hev, hnode⟩ : ∃ ev, r.2.events[e]? = some ev ∧ ev.node = y := by
        unfold eventLog at he
        cases h : r.2.events[e]? with
        | none => simp [h] at he
        | some ev =>
          refine ⟨ev, rfl, ?_⟩
          cases ev <;> simp only [h] at he <;> split_ifs at he with hy
          all_goals first | exact hy.symm | simp at he
      have hmread : m ≤ (params L).slot L.time := by
        have ht := (evtTime_of hev).trans_le (clock_ge_of_event clean.1 hev hnode hek)
        have h := (ProtocolBlocks.ts_le_iff_le_slot (params L)
          (key_time_queuedHeads r clean.1 y hk.1).2.1 (m : Int)).mp (hstart.trans ht)
        exact_mod_cast h
      have hxfull : x = ⟨X.root, .full⟩ := (Node.mk.injEq ..).mpr ⟨hXr.symm, hf⟩
      refine healedHeadCovers_iff.mpr (Or.inr ?_)
      change Extends Φ x (headReadAtCut r y k)
      rw [hxfull]
      refine read_full_of_pending_anchor clean hB drained adm hjk hej hd hkz hj hk hes he hc
        hU hsel (hxfull ▸ hxq) hno ⟨hX, hFX⟩ (hxfull ▸ hread) ?_
        (hterm (fun hp => Status.noConfusion (hf.symm.trans hp))).1
        (hslot.symm ▸ hmread) (hslot.symm ▸ (params_slot_mono L
          (key_time_queuedHeads r clean.1 y hk.1).2.2.1).trans hbatch) ?_
      · change anchor = ⟨X.root, .pending⟩ ∨ Extends Φ ⟨X.root, .full⟩ anchor
        exact hanc.imp (fun h => h.trans (congrArg (Node.mk · .pending) hXr.symm))
          (fun h => hxfull ▸ h)
      · intro hs
        rw [hs, hslot]
        exact le_of_not_gt hearly
    · have hxx : RunExtends r x x := ⟨X, hsub hX, .refl⟩
      exact healedHeadCovers_iff.mpr ((replay rfl hf hxx hread).imp id
        (fun h => h.trans (outputHead_extends_anchor hFΦ)))

/-- The healed coverage input to the correctness assembly, from the drained opening. -/
theorem healedReadCovers_of_drained (r : (epbsSystem ep V).Run) (g a : Time) (i : Nat)
    (B : Beacon (Fintype.card V)) (z : Time) (clean : CleanRun r)
    (hadm : ∃ avail, Relayed r avail) (hB : HonestProposal r i B)
    (drained : DrainedAt ep r g a B.slot z) (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z) : HealedReadCovers r B z := by
  obtain ⟨_, adm⟩ := hadm
  exact healedReadCovers_of_window_inputs clean hB margin deadline drained adm

end Consensus.EpbsGoldilocks

end
