module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredEarlyTimingLow
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkReady
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry

/-! # The early restored cast's frozen line, by the height of the origin's block

The `timing` input of `restored_cast_walk_domain_ready_of` for an early restored cast of slot
`s + 1` (caster `y`, event `i < ts (s + 1) + Δ`, entry `p`), when `P`'s block `Bx` is not viable
in the call store `st`: some viable `W ⪰ Bx` of `st` (above `P` when `P` is not PENDING) has its
line stamped before the freeze `ts s + 3Δ` or below a current-slot block (adversarial notes §80l).

* `restored_early_timing_low` (`h(Bx) + 3 ≤ hmax`): `y`'s own current-slot head is viable and,
  by the height bound off `Bx`'s line, above `Bx`; its entry at `h(Bx) + 1` is honestly named and
  gives `P`'s binding.
* `restored_early_timing_mid` (`h(Bx) + 3 > hmax`, so `h(Bx) = hmax − 2`): the honestly named entry
  `E` at `hmax − 1` above `Bx`, or an earlier-held entry there, was held by an honest node strictly
  before `ts s + 2Δ` or is current-slot; the first honest slot-`(s + 1)` event whose target, toFG
  source or anchor is above a late block cannot exist, since the honest walk leaves the viable
  `hmax − 2` region only to a current-slot child or a majority that the opponents lack.

Slot-`s` input (`scored`): every honest slot-`(s + 1)` cast's scored declaration splits its
participants into `H ⊆ participants` and fewer others; each `H`-signed held ballot is an honest
emission by `ts s + Δ` above `P`. Row input (`rowsAll`): every honest row of every honest call
store is comparable with `P` (the per-cut fast line). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **The named entry at `hmax − 1` above `Bx` is held early or current-slot** (middle regime).
The first honest slot-`(s + 1)` cast, lock, toFG source or anchor above a block that is neither
held by an honest node by `ts s + 2Δ` nor current-slot cannot exist: until then every honest
store has `hmax ≤` the named height `+ 1` and its justification at most `T'`, so the `hmax − 2`
region above `T'` is viable, and the walk leaves it only for a current-slot child or a majority
that the opponents lack (`scored`). -/
theorem named_entry_early_or_current
    {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Admissible ep r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (early : evtTime r i < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC) {P : Node}
    (rowsAll : ∀ x n p', HonestCut r x (n + 1) →
      ∀ Y ∈ (fgBeforeCall r x n p').tree, ∀ row ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (n + 1)) →
        CompatibleNodes r P ⟨row.T, .pending⟩)
    (scored : ∀ (w : HeadVote (Fintype.card V)) (k : Nat) (qw : Tally (Fintype.card V)),
      k ≤ i → qw ∈ Reads.talliesAt r (r.2.key w.signer) k → qw.emittedHead = some w →
      w.slot = s + 1 →
      ∃ H O : Finset (Fin (Fintype.card V)), O.card < H.card ∧ H ⊆ qw.heads.participants ∧
        qw.heads.participants ⊆ H ∪ O ∧
        ∀ c ∈ qw.heads.held, c.signer ∈ H → ∃ m, EmittedAt r c m ∧
          RunExtends r P c.target ∧ evtTime r m ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (floor : RunExtends r ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    {Bx : Beacon (Fintype.card V)}
    (hBx : Bx ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree) (hBxr : Bx.root = P.root)
    (hBxv : ¬ (fgBeforeCall r (r.2.key v.signer) i p).IsViable Bx)
    (hmid : (fgBeforeCall r (r.2.key v.signer) i p).hmax <
      ((fgBeforeCall r (r.2.key v.signer) i p).σ Bx.root).h + 3)
    {E : Beacon (Fintype.card V)} (hE : E ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    (hBxE : (fgBeforeCall r (r.2.key v.signer) i p).Anc Bx E)
    (hEv : (fgBeforeCall r (r.2.key v.signer) i p).IsViable E)
    (hEh : ((fgBeforeCall r (r.2.key v.signer) i p).σ E.root).h + 1 =
      (fgBeforeCall r (r.2.key v.signer) i p).hmax)
    (hETh : ((fgBeforeCall r (r.2.key v.signer) i p).σ E.root).Th = E.root)
    {Y : Beacon (Fintype.card V)} (hY : Y ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    {row : Goldilocks.FG.Att (Fintype.card V)} (hrow : row ∈ Y.fgPayload)
    (hon : r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1))) (hrT : row.T = E.root) :
    let sp := Family.params (Reads.atCut r (r.2.key v.signer) i)
    E.slot = sp.slot q.time ∨
      ∃ x k, k ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime k) ∧
        E ∈ (Reads.atCut r x k).node.fg.tree ∧ r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
  sorry

open Classical in
/-- **Middle regime** (`h(Bx) = hmax − 2`): a named entry at `hmax − 1` held early or
current-slot. -/
theorem restored_early_timing_mid
    {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Admissible ep r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (early : evtTime r i < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC) {P : Node}
    (rowsAll : ∀ x n p', HonestCut r x (n + 1) →
      ∀ Y ∈ (fgBeforeCall r x n p').tree, ∀ row ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (n + 1)) →
        CompatibleNodes r P ⟨row.T, .pending⟩)
    (scored : ∀ (w : HeadVote (Fintype.card V)) (k : Nat) (qw : Tally (Fintype.card V)),
      k ≤ i → qw ∈ Reads.talliesAt r (r.2.key w.signer) k → qw.emittedHead = some w →
      w.slot = s + 1 →
      ∃ H O : Finset (Fin (Fintype.card V)), O.card < H.card ∧ H ⊆ qw.heads.participants ∧
        qw.heads.participants ⊆ H ∪ O ∧
        ∀ c ∈ qw.heads.held, c.signer ∈ H → ∃ m, EmittedAt r c m ∧
          RunExtends r P c.target ∧ evtTime r m ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (floor : RunExtends r ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    {Bx : Beacon (Fintype.card V)}
    (hBx : Bx ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree) (hBxr : Bx.root = P.root)
    (hBxv : ¬ (fgBeforeCall r (r.2.key v.signer) i p).IsViable Bx)
    (hmid : (fgBeforeCall r (r.2.key v.signer) i p).hmax <
      ((fgBeforeCall r (r.2.key v.signer) i p).σ Bx.root).h + 3) :
    let st := fgBeforeCall r (r.2.key v.signer) i p
    let sp := Family.params (Reads.atCut r (r.2.key v.signer) i)
    ∃ W ∈ st.tree, st.Anc st.F W ∧ st.IsViable W ∧ st.Anc Bx W ∧
      (P.status ≠ .pending → RunExtends r P ⟨W.root, .pending⟩) ∧
      ∀ B ∈ st.tree, st.Anc B W →
        A.targetStamp ⟨B.root, .pending⟩ <
          Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot q.time ∧ st.Anc B C := by
  intro st sp
  have hv := clean.1
  obtain ⟨len, hy, -⟩ := honestHeadAt_iff.mp cast
  have hi : HonestCut r (r.2.key v.signer) (i + 1) := ⟨Nat.succ_le_of_lt len, hy⟩
  have hr := reachable_fgBeforeCall (r := r) (r.2.key v.signer) i p
  have hcoh := heldBlocks_coherent clean.1 clean.2
  have hHon : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv len hy
  have hHeld : st.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => honestBlocks_subset_held (hHon h)
  have hstcoh := (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1
  have hinj := honestBlocks_root_inj clean
  let tc := r.2.cutTime (i + 1)
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) tc}
  have hqF : Hᶜ.ncard < (Family.params (Reads.atCut r (r.2.key v.signer) i)).toParams.fg.q := by
    have hEq : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt tc) : Set V) := by
      ext k
      simp [H, EnvPoint.HonestAt]
    rw [hEq, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · have htrace := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
      exact outage_fg_faults_lt hout (htrace.cutTime_mono 0 (i + 1) (Nat.zero_le _) hi.1)
        (htrace.cutTime_le_horizon (i + 1) hi.1)
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hTargets : ∀ Y ∈ st.tree, ∀ row ∈ Y.fgPayload, row.val ∈ H → 0 < row.h →
      ∀ E ∈ st.tree, E.root = row.T → st.Anc E Bx ∨ st.Anc Bx E := by
    intro Y hY row hrow hrowH _ E hE hEr
    have hcmp := rootsComparable_of_nodesComparable clean.1 clean.2 ⟨Bx, hHon hBx, hBxr⟩
      ⟨E, hHon hE, hEr⟩ (nodesComparable_iff.mpr (rowsAll _ i p hi Y hY row hrow hrowH))
    rcases rootsComparable_iff.mp hcmp Bx (hHeld hBx) hBxr E (hHeld hE) hEr with h | h
    · exact Or.inr (storeAnc_of_held_anc hcoh hr hHeld h hE)
    · exact Or.inl (storeAnc_of_held_anc hcoh hr hHeld h hBx)
  -- the finalized block is below `Bx`
  have hFst : st.F ∈ st.tree := (Store.cache_invariants _ _ _ _ hr).1
  have hFBxH : Goldilocks.Anc (HonestBlocks r) st.F Bx := by
    obtain ⟨B1, -, hext⟩ := floor
    obtain ⟨C, hC, hCr, hFC⟩ :=
      anc_of_extends (Φ := ⟨HonestBlocks r, B1, ∅⟩) hinj (hHon hFst) hext
    obtain rfl : C = Bx := hinj hC (hHon hBx) (hCr.trans hBxr.symm)
    exact hFC
  have hFBx : st.Anc st.F Bx :=
    storeAnc_of_held_anc hcoh hr hHeld (Goldilocks.Anc.mono honestBlocks_subset_held hFBxH) hBx
  rcases viable_or_named_above hr hqF hBx hTargets with
    hv' | ⟨E, hE, hBxE, hEv, hEh, hET, Y, hY, a, ha, haH, haT⟩
  · exact (hBxv hv').elim
  have hFE := hFBx.trans hBxE
  refine ⟨E, hE, hFE, hEv, hBxE, fun _ => ?_, ?_⟩
  · -- `P`'s binding: the honest row naming `E` is comparable with `P`, and `E` is not below `Bx`
    rcases rowsAll _ i p hi Y hY a ha haH with h | h
    · rwa [haT] at h
    · exfalso
      rw [haT] at h
      obtain ⟨B1, -, hext⟩ := h
      obtain ⟨C, hC, hCr, hEC⟩ :=
        anc_of_extends (Φ := ⟨HonestBlocks r, B1, ∅⟩) hinj (hHon hE) hext
      have hCB : C = Bx := hinj hC (hHon hBx) (hCr.trans hBxr.symm)
      rw [hCB] at hEC
      have hEBx : st.Anc E Bx :=
        storeAnc_of_held_anc hcoh hr hHeld (Goldilocks.Anc.mono honestBlocks_subset_held hEC) hBx
      have hEq : E = Bx := Goldilocks.Anc.antisymm hstcoh hEBx hBxE
      exact hBxv (hEq ▸ hEv)
  · -- the line below `E`: held early, or `E` is current-slot
    rcases named_entry_early_or_current clean adm hout pre post hq hqv cast slot awake restore early
        rowsAll scored floor hKeep hBx hBxr hBxv hmid hE hBxE hEv hEh hET hY ha haH haT with
      hcur | ⟨x, k, hk, hx, hEk, hkt⟩
    · intro B _ hBE
      exact Or.inr ⟨E, hE, hFE, hcur, hBE⟩
    · intro B hB hBE
      exact Or.inl (restored_line_stamped_of_early_held clean post hq hqv cast slot restore hk hx
        hEk hkt (Goldilocks.Anc.mono hHon hFE) hKeep B hB hBE)

open Classical in
/-- **The early restored cast's `timing` input**: both regimes. -/
theorem restored_early_timing
    {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Admissible ep r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (early : evtTime r i < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC) {P : Node}
    (rowsAll : ∀ x n p', HonestCut r x (n + 1) →
      ∀ Y ∈ (fgBeforeCall r x n p').tree, ∀ row ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (n + 1)) →
        CompatibleNodes r P ⟨row.T, .pending⟩)
    (scored : ∀ (w : HeadVote (Fintype.card V)) (k : Nat) (qw : Tally (Fintype.card V)),
      k ≤ i → qw ∈ Reads.talliesAt r (r.2.key w.signer) k → qw.emittedHead = some w →
      w.slot = s + 1 →
      ∃ H O : Finset (Fin (Fintype.card V)), O.card < H.card ∧ H ⊆ qw.heads.participants ∧
        qw.heads.participants ⊆ H ∪ O ∧
        ∀ c ∈ qw.heads.held, c.signer ∈ H → ∃ m, EmittedAt r c m ∧
          RunExtends r P c.target ∧ evtTime r m ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (floor : RunExtends r ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    {Bx : Beacon (Fintype.card V)}
    (hBx : Bx ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree) (hBxr : Bx.root = P.root)
    (hBxv : ¬ (fgBeforeCall r (r.2.key v.signer) i p).IsViable Bx) :
    let st := fgBeforeCall r (r.2.key v.signer) i p
    let sp := Family.params (Reads.atCut r (r.2.key v.signer) i)
    ∃ W ∈ st.tree, st.Anc st.F W ∧ st.IsViable W ∧ st.Anc Bx W ∧
      (P.status ≠ .pending → RunExtends r P ⟨W.root, .pending⟩) ∧
      ∀ B ∈ st.tree, st.Anc B W →
        A.targetStamp ⟨B.root, .pending⟩ <
          Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot q.time ∧ st.Anc B C := by
  by_cases h : ((fgBeforeCall r (r.2.key v.signer) i p).σ Bx.root).h + 3 ≤
      (fgBeforeCall r (r.2.key v.signer) i p).hmax
  · exact restored_early_timing_low clean adm hout pre post hq hqv cast slot awake restore early
      rowsAll scored floor hKeep hBx hBxr hBxv h
  · exact restored_early_timing_mid clean adm hout pre post hq hqv cast slot awake restore early
      rowsAll scored floor hKeep hBx hBxr hBxv (Nat.lt_of_not_le h)

end Consensus.EpbsGoldilocks.Correct

end
