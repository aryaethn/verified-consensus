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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastBeacon
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LowFinalized
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ViableLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares

/-! # `WriteDomain` from the slot's honest early-voted block

The composition of the write-domain chain: the write's selection `x` is run-below the PENDING node
of an honest block `C` of the slot (part (a)); while a later call frame of the event holds `x`'s
block, `C` is viable there (`writeLineViable_of_lineTargets`, with its height from
`writeBlock_height` and honest targets on its line from `writeBlock_lineTargets`), so `x` is in its
domain (`writeDomain_of_lineViable`); once a frame loses `x`'s block, finality passed it on its
line (`writeFinalLine_of_lineTargets`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open FGProjection.RunCuts (HeldBlocks) in
set_option backward.isDefEq.respectTransparency false in
/-- **Finality passes the write only on its line** (`WriteFinalLine`). In a drained run, for an
honest writer at event `a` and a high `x` run-below a node of an honest block `C` held
before the call at `p`, with the honest FG targets released before cut `a + 1` comparable with
`C`, a later call frame that lost `x`'s block has it at or below its finalized block. The call
store's finalized block is below the cut's (`fgBeforeCall_F_anc`), and the cut's is comparable
with `C`: above the reset height its justification is honestly attested, on `C`'s line; at most
the reset height it is below every high block (`F_anc_of_hj_lt_h_of_safe`), so below `x`'s.
Either way the call's finalized block and `x`'s block have a common descendant, so they are
comparable, and `x`'s block is not above it. -/
theorem writeFinalLine_of_lineTargets (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {v : V} {a p : Nat} {x : Node}
    {C : Beacon (Fintype.card V)} (ha : a < r.2.events.length)
    (hon : r.2.point.HonestAt v (evtTime r a)) (hH : HighAt r (resetHeight r g) x.root)
    {i : Status} (hxC : RunExtends r x ⟨C.root, i⟩) (hCH : C ∈ HonestBlocks r)
    (hTL : HonestTargetsOnLineBefore r (resetHeight r g) C (a + 1))
    (hCp : C ∈ (fgBeforeCall r v a p).tree) : WriteFinalLine r v a p x := by
  classical
  rw [writeFinalLine_iff]
  intro p' e' ℓ' hpp he hc hlost
  have hcoh := heldBlocks_coherent hv hnc
  have hsubH := honestBlocks_subset_held (r := r)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono hsubH
  have hn0 : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  set K := (Reads.atCut r v (a + 1)).node.fg with hK
  let st := fgBeforeCall r v a p'
  have hr := reachable_fgBeforeCall (r := r) v a p'
  have hRK : K.Reachable (epbsAC (Family.params (Reads.atCut r v (a + 1)))).genesisPayload :=
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (a + 1))).1
  have hKH : K.tree ⊆ HonestBlocks r := store_subset_honestBlocks hv (k := a + 1) ha hon
  have hheldK : K.tree ⊆ HeldBlocks r := fun B hB => hsubH (hKH hB)
  have hstK : st.tree ⊆ K.tree := (fgBeforeCall_tree_bounds (r := r) v a p').2
  have hheld : ∀ B ∈ st.tree, B ∈ HeldBlocks r := fun B hB => hheldK (hstK hB)
  have toSt {X Y : Beacon (Fintype.card V)} (h : Goldilocks.Anc (HeldBlocks r) X Y)
      (hY : Y ∈ st.tree) : st.Anc X Y := storeAnc_of_held_anc hcoh hr hheld h hY
  have hCst : C ∈ st.tree := (fgBeforeCall_mono (r := r) v a hpp).1 hCp
  -- `x`'s block `L` below `C`
  obtain ⟨G0, -, hext⟩ := runExtends_iff.mp hxC
  obtain ⟨L, hL, hLr, hLC⟩ := anc_of_extends_to (Φ := ⟨HonestBlocks r, G0, ∅⟩) hinj hCH hext
  have hLC' : Goldilocks.Anc (HeldBlocks r) L C := Goldilocks.Anc.mono hsubH hLC
  have hLst : L ∈ st.tree := anc_mem_left (toSt hLC' hCst) hCst
  -- the call store's finalized block is below the cut's
  have hFst : st.F ∈ st.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hFF : Goldilocks.Anc (HeldBlocks r) st.F K.F := Goldilocks.Anc.mono hheldK
    (fgBeforeCall_F_anc (r := r) v p' (Nat.lt_succ_self a)).2
  -- `x`'s block and the call's finalized block are comparable
  have hcmp : Goldilocks.Anc (HeldBlocks r) L st.F ∨ Goldilocks.Anc (HeldBlocks r) st.F L := by
    -- fewer than `q` validators faulty at the horizon
    let Hs : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
    have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
      have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V :=
        hD.2.2.1.2.1.1
      exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
        linarith only [hf])
    have hcard : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
      have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
        ext k
        simp [Hs, EnvPoint.HonestAt]
      rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
        Set.ncard_coe_finset]
      · rfl
      · rw [r.2.key.surjective.range_eq]
        exact Set.subset_univ _
    have hV : Hsᶜ.ncard < 2 * (Family.params (Reads.atCut r v (a + 1))).toParams.fg.q -
        (Family.params (Reads.atCut r v (a + 1))).toParams.n := by
      rw [hcard]
      change r.2.point.faultCount r.2.horizon <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
      omega
    have hq : Hsᶜ.ncard < (Family.params (Reads.atCut r v (a + 1))).toParams.fg.q := by
      rw [hcard]
      change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
      omega
    have common {D : Beacon (Fintype.card V)} (h1 : Goldilocks.Anc (HeldBlocks r) L D)
        (h2 : Goldilocks.Anc (HeldBlocks r) st.F D) :
        Goldilocks.Anc (HeldBlocks r) L st.F ∨ Goldilocks.Anc (HeldBlocks r) st.F L :=
      Goldilocks.Anc.total hcoh h1 h2
    by_cases hhighJ : resetHeight r g + 1 ≤ K.hj
    · -- the justification is honestly attested above the reset height, on `C`'s line
      obtain ⟨Y, hY, a', ha', haH, hah, haT⟩ := ProtocolBlocks.J_honest_att hRK hq hhighJ
      obtain ⟨j', hj', t, o, hso, ho, hom⟩ := held_att_released hv hn0 hY ha' haH
      have hJm : K.J ∈ K.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hRK).2.1
      have hFJ : Goldilocks.Anc (HeldBlocks r) K.F K.J :=
        Goldilocks.Anc.mono hheldK (Goldilocks.Store.cache_invariants _ _ _ _ hRK).2.2.1
      have hJC := honestTargetsOnLineBefore_iff.mp hTL j' hj' _ t o hso ho haH a' hom hah v
        (a + 1) (Nat.succ_le_of_lt ha) K.J hJm haT.symm C (hstK hCst) rfl
      rcases hJC with hJC | hCJ
      · exact common hLC' ((hFF.trans hFJ).trans (Goldilocks.Anc.mono hheldK hJC))
      · exact common (hLC'.trans (Goldilocks.Anc.mono hheldK hCJ)) (hFF.trans hFJ)
    · -- a low justification: the cut's finalized block is below `x`'s high block
      obtain ⟨y, i', hi', hy, X, hX, hXr, hXh⟩ := highAt_iff.mp hH
      have hR₂ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i')).1
      have hheld₂ : (Reads.atCut r y i').node.fg.tree ⊆ HeldBlocks r :=
        fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, i', h⟩
      have hFX := ProtocolBlocks.F_anc_of_hj_lt_h_of_safe hRK hR₂ hcoh hheldK hheld₂ hV
        (fun a b ha hb hav => FGProjection.RunCuts.held_atts_not_slashable r hv
          (S := HeldBlocks r) (fun _ h => h) (let ⟨Y, hY, h⟩ := ha; ⟨Y, hheldK hY, h⟩)
          (let ⟨Y, hY, h⟩ := hb; ⟨Y, hheld₂ hY, h⟩) hav) hX (by omega)
      obtain rfl : X = L := hinj (store_subset_honestBlocks hv hi' hy hX) hL (hXr.trans hLr.symm)
      exact Or.inr (hFF.trans (Goldilocks.Anc.mono hheld₂ hFX))
  rcases hcmp with hLF | hFL
  · exact ⟨L, hLst, hLr, toSt hLF hFst⟩
  · exfalso
    apply hlost
    have hFLst : st.Anc st.F L := toSt hFL hLst
    have frame_anc : ∀ {Y : Beacon (Fintype.card V)}, st.Anc st.F Y →
        st.toFrame.Anc st.toFrame.F Y := by
      intro Y h
      induction h with
      | refl => exact .refl
      | @tail Y C' hFY hYC ih =>
        exact ih.tail ⟨⟨hYC.1, hFY⟩, ⟨hYC.2.1, hFY.tail hYC⟩, hYC.2.2⟩
    rw [acCall_frame_eq_replay he hc]
    exact ⟨eraseBlock L, ⟨L, ⟨hLst, hFLst⟩, rfl⟩, anc_erase (frame_anc hFLst), hLr⟩

open FGProjection.RunCuts (HeldBlocks) in
set_option backward.isDefEq.respectTransparency false in
/-- **`WriteLineViable` from the honest targets on `C`'s line** (`writeBlockViable_of_lineTargets`
per entry: at an entry whose frame still holds `x`'s block above its finalized block, `C` is above
it too, so a viable head of the erased frame (`viableHead_of_line`), and the run path from `x`
lies in the frame, `frame_extends_of_runExtends`). -/
theorem writeLineViable_of_lineTargets (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    {v : V} {a p : Nat} {x : Node} {C : Beacon (Fintype.card V)}
    (ha : a < r.2.events.length) (hon : r.2.point.HonestAt v (evtTime r a))
    (hxC : RunExtends r x ⟨C.root, .pending⟩) (hCH : C ∈ HonestBlocks r)
    (hCs : C.slot = (Family.params (Reads.atCut r v a)).slot (evtTime r a))
    (hTL : HonestTargetsOnLineBefore r (resetHeight r g) C (a + 1))
    (hCp : C ∈ (fgBeforeCall r v a p).tree)
    (hHC : resetHeight r g + 1 ≤ ((Reads.atCut r v (a + 1)).node.fg.σ C.root).h) :
    WriteLineViable r v a p x := by
  rw [writeLineViable_iff]
  intro p' e' ℓ' hpp he hc hX _ _ _ _
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  let K := (Reads.atCut r v (a + 1)).node.fg
  let st := fgBeforeCall r v a p'
  have hr := reachable_fgBeforeCall (r := r) v a p'
  have hKH : K.tree ⊆ HonestBlocks r := store_subset_honestBlocks hv (k := a + 1) ha hon
  have hstK : st.tree ⊆ K.tree := (fgBeforeCall_tree_bounds (r := r) v a p').2
  have hstH : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv ha hon
  have hheld : ∀ B ∈ st.tree, B ∈ HeldBlocks r :=
    fun B hB => honestBlocks_subset_held (hstH hB)
  have toSt {X Y : Beacon (Fintype.card V)} (h : Goldilocks.Anc (HonestBlocks r) X Y)
      (hY : Y ∈ st.tree) : st.Anc X Y :=
    storeAnc_of_held_anc hcoh hr hheld (Goldilocks.Anc.mono honestBlocks_subset_held h) hY
  have hCst : C ∈ st.tree := (fgBeforeCall_mono (r := r) v a hpp).1 hCp
  have hΦ : ℓ'.frame = st.toFrame := acCall_frame_eq_replay he hc
  -- `x`'s block, still above the call's finalized block, is below `C`
  rw [hΦ] at hX
  obtain ⟨_, ⟨X0, ⟨hX0, hFX0⟩, rfl⟩, -, hX0r⟩ := hX
  obtain ⟨G0, -, hext⟩ := runExtends_iff.mp hxC
  obtain ⟨L, hL, hLr, hLC⟩ := anc_of_extends_to (Φ := ⟨HonestBlocks r, G0, ∅⟩) hinj hCH hext
  obtain rfl : L = X0 := hinj hL (hstH hX0) (hLr.trans hX0r.symm)
  have hFC : st.Anc st.F C := hFX0.trans (toSt hLC hCst)
  -- `C` is a viable head of the call store's erased frame
  have hslot : ∀ Y ∈ K.tree, Y.slot ≤ C.slot + 1 := by
    intro Y hY
    have h := store_slot_le hv v (m := a) ha le_rfl hY
    have he : (Family.params (Reads.atCut r v (a + 1))).slot (evtTime r a) =
        (Family.params (Reads.atCut r v a)).slot (evtTime r a) := rfl
    omega
  obtain ⟨-, -, -, hvh⟩ := viableHead_of_line hv hD (k := a + 1) (Nat.succ_le_of_lt ha) hTL
    (hstK hCst) hHC hslot (Reads.atCut r v a) st hr hstK ⟨C, hCst, rfl, hFC⟩
  have frame_anc : ∀ {Y : Beacon (Fintype.card V)}, st.Anc st.F Y →
      st.toFrame.Anc st.toFrame.F Y := by
    intro Y h
    induction h with
    | refl => exact .refl
    | @tail Y C' hFY hYC ih =>
      exact ih.tail ⟨⟨hYC.1, hFY⟩, ⟨hYC.2.1, hFY.tail hYC⟩, hYC.2.2⟩
  rw [hΦ]
  have hCt : eraseBlock C ∈ (eraseFrame st.toFrame).tree := ⟨C, ⟨hCst, hFC⟩, rfl⟩
  refine ⟨eraseBlock C, ⟨hCt, anc_erase (frame_anc hFC), eraseBlock C, hCt, hvh, .refl⟩, ?_⟩
  exact frame_extends_of_runExtends hinj hr hstH ⟨_, ⟨L, ⟨hX0, hFX0⟩, rfl⟩, hX0r⟩
    ⟨eraseBlock C, hCt, rfl⟩ hxC

/-- The honest FG targets before cut `a + 1` are on `C`'s line, for `C` voted by an honest ballot
of its slot before its HEAD deadline (`writeBlock_lineTargets`, `earlyAttestLocksOld_of_slotStart`,
`slotStartAttestLocks_of_valid`). -/
private theorem block_lineTargets (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {v : V} {a : Nat} {C : Beacon (Fintype.card V)}
    (ha : a < r.2.events.length) (haz : evtTime r a ≤ z)
    (hCs : C.slot = (Family.params (Reads.atCut r v a)).slot (evtTime r a))
    (hVoted : LineVotedBy r C z)
    (hCb : ∃ b jb, EmittedAt r b jb ∧ b.slot = C.slot ∧
      r.2.point.HonestAt (r.2.key b.signer) r.2.horizon ∧ b.target.root = C.root)
    (hdl : evtTime r a < (Family.params (Reads.atCut r v a)).ts
      ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
      (Family.params (Reads.atCut r v a)).Δ) :
    HonestTargetsOnLineBefore r (resetHeight r g) C (a + 1) := by
  have hkt : r.2.cutTime (a + 1) < 4 * r.1.ΔAC * (C.slot : Int) + r.1.ΔAC := by
    have hts : (Family.params (Reads.atCut r v a)).ts
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) =
        4 * r.1.ΔAC * ((Family.params (Reads.atCut r v a)).slot (evtTime r a) : Int) := rfl
    have hΔ : (Family.params (Reads.atCut r v a)).Δ = r.1.ΔAC := rfl
    have he : r.2.cutTime (a + 1) = evtTime r a := rfl
    rw [hts, hΔ] at hdl
    rw [he, hCs]
    exact hdl
  exact writeBlock_lineTargets hv hnc hD hF hK hVoted (by omega) haz
    (earlyAttestLocksOld_of_slotStart hv (slotStartAttestLocks_of_valid hv hnc) hCb (by omega) hkt)

/-- **`WriteDomain` from an honest early-voted block of the slot.** In a drained run, for an honest
writer `v` at event `a` no later than `z`, a high `x` run-below `⟨C, PENDING⟩` for an honest block
`C` of the event's slot held in the store at entry `p`, with `C`'s line voted by `z` and an
honest ballot of `C`'s slot targeting it, stays in the domain of every later call of the event
whose frame still holds `x`'s block. (At or after the HEAD deadline `WriteDomain` is vacuous.) -/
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
      r.2.point.HonestAt (r.2.key b.signer) r.2.horizon ∧ b.target.root = C.root) :
    WriteDomain r v a p x := by
  by_cases hdl : evtTime r a < (Family.params (Reads.atCut r v a)).ts
      ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
      (Family.params (Reads.atCut r v a)).Δ
  swap
  · rw [writeDomain_iff]
    intro _ _ _ _ _ _ _ _ _ hlt
    exact absurd hlt hdl
  exact writeDomain_of_lineViable hv <| writeLineViable_of_lineTargets hv hnc hD ha hon hxC hCH
    hCs (block_lineTargets hv hnc hD hF hK ha haz hCs hVoted hCb hdl) hCp
    (writeBlock_height hv hnc ha hon hH hxC hCp)

/-- **The early ballot behind an optimistic selection after the reset, before the HEAD
deadline** (`write_early_ballot`, with the committee floor from the reset cut): an honest block
`C` of the slot held before the call, with `x` run-below `⟨C, PENDING⟩`, `C`'s line voted by `z`,
and an honest ballot of `C`'s slot targeting it. -/
private theorem select_block (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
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
    (haz : evtTime r a ≤ z) (hcut : resetCut r g < evtTime r a)
    (hdl : evtTime r a < (Family.params (Reads.atCut r v a)).ts
      ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
      (Family.params (Reads.atCut r v a)).Δ) :
    a < r.2.events.length ∧ ∃ C : Beacon (Fintype.card V),
      RunExtends r x ⟨C.root, .pending⟩ ∧ C ∈ HonestBlocks r ∧
      C.slot = (Family.params (Reads.atCut r v a)).slot (evtTime r a) ∧
      C ∈ (fgBeforeCall r v a p).tree ∧ LineVotedBy r C z ∧
      ∃ b jb, EmittedAt r b jb ∧ b.slot = C.slot ∧
        r.2.point.HonestAt (r.2.key b.signer) r.2.horizon ∧ b.target.root = C.root := by
  have ha : a < r.2.events.length := by
    by_contra h
    have hn : r.2.events[a]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    simp [eventLog, hn] at he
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
  refine ⟨ha, C, hxC, hCH, hCs, hCp, ?_, b, jb, hE, hbC, hbH, by rw [htgt]⟩
  refine lineVotedBy_iff.mpr ⟨b, jb, hE, ?_, hbC.ge, ?_⟩
  · exact (cutTime_le hv (by omega) (by omega)).trans haz
  · exact ballotAbove_iff.mpr ⟨C, hCH, rfl, C, hCH, by rw [htgt], .refl⟩

/-- **`WriteDomain`, `DeadlineClip` and, before the HEAD deadline, `WriteFinalLine` of an honest
optimistic selection after the reset**, the named inputs of `OptimisticSelectionInputs`
(PreBaseTip.lean) and `optimistic_select_held_prefix`. Before the deadline the selection has an
honest early ballot on `⟨C, PENDING⟩` (`select_block`), whose line carries the honest FG targets
(`block_lineTargets`): `C` stays viable while the frame holds `x`'s block
(`writeLineViable_of_lineTargets`), and finality passes `x` only on its line
(`writeFinalLine_of_lineTargets`). At or after the deadline `WriteDomain` is vacuous; the clip is
`deadlineClip_of_write`. -/
theorem writeInputs_of_select (hv : (epbsSystem ep V).Valid r)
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
    (hcut : resetCut r g < evtTime r a) :
    WriteDomain r v a p x ∧ DeadlineClip r v a p x ∧
      (evtTime r a < (Family.params (Reads.atCut r v a)).ts
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
        (Family.params (Reads.atCut r v a)).Δ → WriteFinalLine r v a p x) := by
  refine ⟨?_, deadlineClip_of_write hv he hc hon hU x, fun hdl => ?_⟩
  · by_cases hdl : evtTime r a < (Family.params (Reads.atCut r v a)).ts
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
        (Family.params (Reads.atCut r v a)).Δ
    swap
    · rw [writeDomain_iff]
      intro _ _ _ _ _ _ _ _ _ hlt
      exact absurd hlt hdl
    obtain ⟨ha, C, hxC, hCH, hCs, hCp, hVoted, hCb⟩ :=
      select_block hv hnc hF he hc hon hU hsel haz hcut hdl
    exact writeDomain_of_block hv hnc hD hF hK ha hon haz hH hxC hCH hCs hCp hVoted hCb
  · obtain ⟨ha, C, hxC, hCH, hCs, hCp, hVoted, hCb⟩ :=
      select_block hv hnc hF he hc hon hU hsel haz hcut hdl
    exact writeFinalLine_of_lineTargets hv hnc hD ha hon hH hxC hCH
      (block_lineTargets hv hnc hD hF hK ha haz hCs hVoted hCb hdl) hCp

end Consensus.EpbsGoldilocks

end
