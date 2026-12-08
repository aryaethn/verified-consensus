module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.OutageCallDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The early-cast `timing` witness when the protected block is far below the top

The `timing` input of `restored_cast_walk_domain_ready_of` asks, when `P`'s block `Bx` is not
viable in the call store, for a viable block `W ⪰ Bx` whose line is stamped before the freeze or
below a current-slot block, with `P` below `⟨W, PENDING⟩` when `P` is not PENDING. When `Bx` is
at least three heights below the store's top, a viable current-slot block `W ⪰ Bx` serves: its
whole line is below `W` itself, and `P`'s binding comes from the honestly named entry of the
height below `W`'s, which lies strictly above `Bx` and is comparable with `P` through the honest
rows (`timing_of_current_slot_head`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical FGProjection.RunCuts in
/-- **A viable current-slot block above a deep protected block is a `timing` witness.** At an
honest call `(y, i, p)` whose honest rows are all comparable with `X`, let `Bx` (rooted at `X`)
be at least three heights below the store's top and `W ⪰ Bx` a viable store block of the
current slot. Then `W` satisfies the `timing` existential: its line is below a current-slot
block (itself), and `X` is below `⟨W, PENDING⟩` in the run through the honestly named entry at
height `h(W) − 1`, strictly above `Bx`. -/
theorem timing_of_current_slot_head (clean : CleanRun r) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) {y : V} {i p : Nat} (hi : HonestCut r y (i + 1)) {X : Node}
    {Bx : Beacon (Fintype.card V)} (hBx : Bx ∈ (fgBeforeCall r y i p).tree)
    (hBxr : Bx.root = X.root) (hFBx : (fgBeforeCall r y i p).Anc (fgBeforeCall r y i p).F Bx)
    (rows : ∀ Y ∈ (fgBeforeCall r y i p).tree, ∀ row ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1)) →
      CompatibleNodes r X ⟨row.T, .pending⟩)
    (hdeep : ((fgBeforeCall r y i p).σ Bx.root).h + 3 ≤ (fgBeforeCall r y i p).hmax)
    {A : State (Fintype.card V)} {t : Time} {W : Beacon (Fintype.card V)}
    (hW : W ∈ (fgBeforeCall r y i p).tree) (hWv : (fgBeforeCall r y i p).IsViable W)
    (hBxW : (fgBeforeCall r y i p).Anc Bx W)
    (hWs : W.slot = (Family.params (Reads.atCut r y i)).slot t) :
    ∃ W ∈ (fgBeforeCall r y i p).tree, (fgBeforeCall r y i p).Anc (fgBeforeCall r y i p).F W ∧
      (fgBeforeCall r y i p).IsViable W ∧ (fgBeforeCall r y i p).Anc Bx W ∧
      (X.status ≠ .pending → RunExtends r X ⟨W.root, .pending⟩) ∧
      ∀ B ∈ (fgBeforeCall r y i p).tree, (fgBeforeCall r y i p).Anc B W →
        A.targetStamp ⟨B.root, .pending⟩ < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze
          (Family.params (Reads.atCut r y i)) ((Family.params (Reads.atCut r y i)).slot t)) ∨
        ∃ C ∈ (fgBeforeCall r y i p).tree,
          (fgBeforeCall r y i p).Anc (fgBeforeCall r y i p).F C ∧
          C.slot = (Family.params (Reads.atCut r y i)).slot t ∧
          (fgBeforeCall r y i p).Anc B C := by
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hHon : (fgBeforeCall r y i p).tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks clean.1 hi.1 hi.2 ((fgBeforeCall_tree_bounds y i p).2 h)
  generalize fgBeforeCall r y i p = st at *
  have hstcoh := (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1
  have hinjst : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) st.tree := hstcoh.1
  have hinjF : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) st.toFrame.tree :=
    fun _ h _ h' e => hinjst h.1 h'.1 e
  let tc := r.2.cutTime (i + 1)
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) tc}
  have hq : Hᶜ.ncard < (Family.params (Reads.atCut r y i)).toParams.fg.q := by
    have hEq : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt tc) : Set V) := by
      ext k
      simp [H, EnvPoint.HonestAt]
    rw [hEq, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · have htrace := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
      exact outage_fg_faults_lt hout (htrace.cutTime_mono 0 (i + 1) (Nat.zero_le _) hi.1)
        (htrace.cutTime_le_horizon (i + 1) hi.1)
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hFW := hFBx.trans hBxW
  refine ⟨W, hW, hFW, hWv, hBxW, fun _ => ?_, fun B _ hBW => Or.inr ⟨W, hW, hFW, hWs, hBW⟩⟩
  have hBxF : Bx ∈ st.toFrame.tree := ⟨hBx, hFBx⟩
  have hxE : ∃ Z ∈ (eraseFrame st.toFrame).tree, Z.root = X.root :=
    ⟨eraseBlock Bx, ⟨Bx, hBxF, rfl⟩, hBxr⟩
  -- the honestly named entry of the height below `W`'s, strictly above `Bx`
  have hBxle := Healing.h_le_of_store_anc hr hBxW
  have hWh : st.hmax ≤ (st.σ W.root).h + 1 := by
    rcases hWv with h | ⟨h, -⟩ <;> omega
  obtain ⟨Z, -, hZW, hZh, Y', hY', a', ha', haH', hah', haT'⟩ :=
    entry_att_of_lt hr hq hW ((st.σ W.root).h - 1) (by omega)
      (show (st.σ W.root).h - 1 < (st.σ W.root).h by omega)
  obtain ⟨E', hE', hE'W, hE'h, hE'T⟩ := Goldilocks.Store.entry_at_height _ _ hr hW
    (h := (st.σ W.root).h - 1) (by omega) (show (st.σ W.root).h - 1 ≤ (st.σ W.root).h by omega)
  have hZT : (st.σ Z.root).Th = E'.root := by
    rcases Anc.total hstcoh hZW hE'W with h | h
    · exact (Healing.Th_eq_of_anc hr h (by omega)).symm.trans hE'T
    · exact (Healing.Th_eq_of_anc hr h (by omega)).trans hE'T
  have hBxE' : st.Anc Bx E' := by
    rcases Anc.total hstcoh hBxW hE'W with h | h
    · exact h
    · have : (st.σ E'.root).h ≤ (st.σ Bx.root).h := Healing.h_le_of_store_anc hr h
      omega
  have hE'F : E' ∈ st.toFrame.tree := ⟨hE', hFBx.trans hBxE'⟩
  have hcmp := rows Y' hY' a' ha' haH'
  rw [haT', hZT] at hcmp
  -- `⟨E', PENDING⟩` is not below `X`: that would force `E' = Bx`
  have hXE : RunExtends r X ⟨E'.root, .pending⟩ := by
    refine hcmp.resolve_right fun h => ?_
    have hf := frame_extends_of_runExtends (honestBlocks_root_inj clean) hr hHon
      ⟨eraseBlock E', ⟨E', hE'F, rfl⟩, rfl⟩ hxE h
    obtain ⟨D, hD, hDr, hED⟩ := anc_of_extends (AC.erase_injOn hr) ⟨E', hE'F, rfl⟩ hf
    obtain ⟨D₀, hD₀, hD₀e⟩ := hD
    subst hD₀e
    have hD₀x : D₀ = Bx := hinjF hD₀ hBxF (hDr.trans hBxr.symm)
    subst hD₀x
    obtain ⟨B₀, hB₀, hBe, hEB⟩ := anc_of_anc_erase hinjF hE'F hED
    have hB₀x : B₀ = D₀ := hinjF hB₀ hD₀ (root_of_erase hBe)
    subst hB₀x
    have he := Goldilocks.Anc.antisymm hstcoh (Goldilocks.Anc.mono (fun _ h => h.1) hEB) hBxE'
    subst he
    omega
  exact hXE.trans (runExtends_pending_of_anc
    (honestChildBinds_iff.mpr (honestChildBinds_of_run clean.1 clean.2))
    (hHon hE') (Goldilocks.Anc.mono hHon hE'W) .pending)

end Consensus.EpbsGoldilocks.Correct

end
