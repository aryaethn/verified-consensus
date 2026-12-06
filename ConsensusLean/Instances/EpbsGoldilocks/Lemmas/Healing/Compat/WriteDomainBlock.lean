module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteInputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteBlockInputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteEarlyBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadsTargetSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlotStartAttest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.DeadlineClip
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint

/-! # `WriteDomain` from the slot's honest early-voted block

The composition of the write-domain chain: the write's selection `x` is run-below the PENDING node
of an honest block `C` of the slot (part (a)); `C` is viable in every later call frame of the event
(`writeBlockViable_of_lineTargets`, with its height from `writeBlock_height` and honest targets on
its line from `writeBlock_lineTargets`), so the run path from `x` lies in each frame
(`writeLineViable_of_block`) and `x` is in its domain (`writeDomain_of_lineViable`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **`WriteDomain` from an honest early-voted block of the slot.** In a drained run, for an honest
writer `v` at event `a` no later than `z`, a high `x` run-below `⟨C, PENDING⟩` for an honest block
`C` of the event's slot held in the store at entry `p`, with `C`'s line voted by `z` and an
honest ballot of `C`'s slot targeting it, the
slot-start attestation locks comparable with `C` (`SlotStartAttestLocks`) and `x`'s block above the
finalized block at cut `a + 1`, stays in the domain of every later call of the event. (At or after
the HEAD deadline `WriteDomain` is vacuous; before it, the slot-start residual applies.) -/
theorem writeDomain_of_block (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {v : V} {a p : Nat} {x : Node} {C : Beacon (Fintype.card V)}
    (ha : a < r.2.events.length) (hon : r.2.point.HonestAt v (evtTime r a))
    (haz : evtTime r a ≤ z) (hH : HighAt r (resetHeight r g) x.root)
    (hxC : RunExtends r x ⟨C.root, .pending⟩) (hCH : C ∈ HonestBlocks r)
    (hCs : C.slot = (Family.params (Reads.atCut r v a)).slot (evtTime r a))
    (hCp : C ∈ (fgBeforeCall r v a p).tree) (hVoted : LineVotedBy r C z)
    (hCb : ∃ b jb, EmittedAt r b jb ∧ b.slot = C.slot ∧
      r.2.point.HonestAt (r.2.key b.signer) r.2.horizon ∧ b.target.root = C.root)
    (hS : SlotStartAttestLocks r C (a + 1))
    (hFX : ∃ X ∈ (Reads.atCut r v (a + 1)).node.fg.tree, X.root = x.root ∧
      (Reads.atCut r v (a + 1)).node.fg.Anc (Reads.atCut r v (a + 1)).node.fg.F X) :
    WriteDomain r v a p x := by
  by_cases hdl : evtTime r a < (Family.params (Reads.atCut r v a)).ts
      ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
      (Family.params (Reads.atCut r v a)).Δ
  swap
  · rw [writeDomain_iff]
    intro _ _ _ _ _ _ _ _ _ hlt
    exact absurd hlt hdl
  have hkt : r.2.cutTime (a + 1) < 4 * r.1.ΔAC * (C.slot : Int) + r.1.ΔAC := by
    have hts : (Family.params (Reads.atCut r v a)).ts
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) =
        4 * r.1.ΔAC * ((Family.params (Reads.atCut r v a)).slot (evtTime r a) : Int) := rfl
    have hΔ : (Family.params (Reads.atCut r v a)).Δ = r.1.ΔAC := rfl
    have he : r.2.cutTime (a + 1) = evtTime r a := rfl
    rw [hts, hΔ] at hdl
    rw [he, hCs]
    exact hdl
  exact writeDomain_of_lineViable hv <| writeLineViable_of_block hv hnc ha hon hxC <|
    writeBlockViable_of_lineTargets hv hnc hD ha hon hxC hCH hCs
      (writeBlock_lineTargets hv hnc hD hF hK hVoted (by omega) haz
        (earlyAttestLocksOld_of_slotStart hv hS hCb (by omega) hkt))
      hCp (writeBlock_height hv hnc ha hon hH hxC hCp) hFX

/-- **`WriteDomain` of an honest optimistic selection.** An optimistic selection of a high `x` at
`v`'s AC entry `p` of event `a`, by a node honest then, in a drained run with `a` no later than
`z`, stays in the domain of every later call of the event, given the slot-start attestation locks
(`SlotStartAttestLocks`, for every block of the slot), `x`'s block above the finalized block at
cut `a + 1`, after the reset cut. Before the HEAD
deadline the selection has an honest early ballot of the slot on `⟨C, PENDING⟩`
(`write_early_ballot`), which votes `C`'s line; at or after it `WriteDomain` is vacuous. -/
theorem writeDomain_of_select (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {v : V} {a p : Nat} {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {x : Node}
    {U : State (Fintype.card V)} (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hon : r.2.point.HonestAt v (evtTime r a))
    (hU : OptimisticInput en ℓ (evtTime r a) U)
    (hsel : Confirmation.optimisticSelect (Family.params (Reads.atCut r v a))
      (eraseFrame ℓ.frame) (evtTime r a) (AC.joined (Family.params (Reads.atCut r v a)) U
        (evtTime r a)) (AC.veto (Family.params (Reads.atCut r v a)) U (eraseFrame ℓ.frame)
        (evtTime r a)) (U.headView (eraseFrame ℓ.frame)
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ⊤) = some x)
    (haz : evtTime r a ≤ z) (hH : HighAt r (resetHeight r g) x.root)
    (hcut : resetCut r g < evtTime r a)
    (hS : ∀ C : Beacon (Fintype.card V), SlotStartAttestLocks r C (a + 1))
    (hFX : ∃ X ∈ (Reads.atCut r v (a + 1)).node.fg.tree, X.root = x.root ∧
      (Reads.atCut r v (a + 1)).node.fg.Anc (Reads.atCut r v (a + 1)).node.fg.F X) :
    WriteDomain r v a p x := by
  have ha : a < r.2.events.length := by
    by_contra h
    have hn : r.2.events[a]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    simp [eventLog, hn] at he
  by_cases hdl : evtTime r a < (Family.params (Reads.atCut r v a)).ts
      ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
      (Family.params (Reads.atCut r v a)).Δ
  swap
  · rw [writeDomain_iff]
    intro _ _ _ _ _ _ _ _ _ hlt
    exact absurd hlt hdl
  have hσ : (g / (4 * r.1.ΔAC)).toNat + 3 ≤
      (Family.params (Reads.atCut r v a)).slot (evtTime r a) := by
    have h0 : (0 : Time) ≤ evtTime r a := by
      have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
      exact hl.cutTime_zero ▸ hl.cutTime_mono 0 (a + 1) (Nat.zero_le _) ha
    have hts : (Family.params (Reads.atCut r v a)).ts
        (((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Int) ≤ evtTime r a := by
      have h : (Family.params (Reads.atCut r v a)).ts
          (((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Int) = resetCut r g := by
        rw [resetCut_eq]; rfl
      rw [h]; exact hcut.le
    exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot _ h0 _).mp hts
  obtain ⟨C, b, jb, hE, hjb, hbC, hbH, htgt, hCH, hCs, hxC, hCp⟩ :=
    write_early_ballot ⟨hv, hnc⟩ (earlyCastSlot_of_valid hv) (currentSlotPending_of_valid hv) hF
      he hc hon hU hsel hσ hdl
  have hVoted : LineVotedBy r C z := by
    refine lineVotedBy_iff.mpr ⟨b, jb, hE, ?_, hbC.ge, ?_⟩
    · exact (cutTime_le hv (by omega) (by omega)).trans haz
    · exact ballotAbove_iff.mpr ⟨C, hCH, rfl, C, hCH, by rw [htgt], .refl⟩
  exact writeDomain_of_block hv hnc hD hF hK ha hon haz hH hxC hCH hCs hCp hVoted
    ⟨b, jb, hE, hbC, hbH, by rw [htgt]⟩ (hS C) hFX

/-- **`WriteDomain` and `DeadlineClip` of an honest optimistic selection after the reset**, the
second and third named inputs of `OptimisticSelectionInputs` (PreBaseTip.lean), from `x`'s block
above the finalized block at cut `a + 1`: `writeDomain_of_select` with the slot-start
attestation locks (`slotStartAttestLocks_of_valid`), and `deadlineClip_of_write`. -/
theorem writeDomain_deadlineClip_of_select (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {v : V} {a p : Nat} {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {x : Node}
    {U : State (Fintype.card V)} (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hon : r.2.point.HonestAt v (evtTime r a))
    (hU : OptimisticInput en ℓ (evtTime r a) U)
    (hsel : Confirmation.optimisticSelect (Family.params (Reads.atCut r v a))
      (eraseFrame ℓ.frame) (evtTime r a) (AC.joined (Family.params (Reads.atCut r v a)) U
        (evtTime r a)) (AC.veto (Family.params (Reads.atCut r v a)) U (eraseFrame ℓ.frame)
        (evtTime r a)) (U.headView (eraseFrame ℓ.frame)
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ⊤) = some x)
    (haz : evtTime r a ≤ z) (hH : HighAt r (resetHeight r g) x.root)
    (hcut : resetCut r g < evtTime r a)
    (hFX : ∃ X ∈ (Reads.atCut r v (a + 1)).node.fg.tree, X.root = x.root ∧
      (Reads.atCut r v (a + 1)).node.fg.Anc (Reads.atCut r v (a + 1)).node.fg.F X) :
    WriteDomain r v a p x ∧ DeadlineClip r v a p x :=
  ⟨writeDomain_of_select hv hnc hD hF hK he hc hon hU hsel haz hH hcut
      (fun _ => slotStartAttestLocks_of_valid hv hnc) hFX,
    deadlineClip_of_write hv he hc hon hU x⟩

end Consensus.EpbsGoldilocks

end
