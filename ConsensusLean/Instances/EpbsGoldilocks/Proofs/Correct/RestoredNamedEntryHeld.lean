module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredEarlyTimingLow
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkReady
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredFirstLate
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache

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
store at a cut up to the cast's event `i` is comparable with `P` (the per-cut fast line); `rowsRun`
covers honest rows released strictly before `i`. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **Case (B) when `E` is old-slot and not held early** (the first-late-event argument)
(adversarial notes §80m). When `y`'s justification is below `hmax − 1`, the honestly named entry
`E` is current-slot, or some honestly named entry `Z ⪰ Bx` at `hmax − 1` (possibly `E`) was held
by an honest node by `ts s + 2Δ`, hence is in the call store. Otherwise the first honest
slot-`(s + 1)` cast, lock, toFG source or anchor above an old-slot block not held early would sit
in a store with `hmax ≤ hmax − 1` and justification at most `T'`, whose `hmax − 2` region is
viable; the walk leaves it only for a current-slot child or a majority (`scored`). -/
theorem early_named_entry_late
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
    (rowsAll : ∀ x n p', n ≤ i → HonestCut r x (n + 1) →
      ∀ Y ∈ (fgBeforeCall r x n p').tree, ∀ row ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (n + 1)) →
        CompatibleNodes r P ⟨row.T, .pending⟩)
    (scored : ∀ (w : HeadVote (Fintype.card V)) (k : Nat) (qw : Tally (Fintype.card V)),
      k ≤ i → qw ∈ Reads.talliesAt r (r.2.key w.signer) k → qw.emittedHead = some w →
      w.slot = s + 1 → r.2.point.HonestAt (r.2.key w.signer) (evtTime r k) →
      ∃ H O : Finset (Fin (Fintype.card V)), O.card < H.card ∧ H ⊆ qw.heads.participants ∧
        qw.heads.participants ⊆ H ∪ O ∧
        ∀ c ∈ qw.heads.held, c.signer ∈ H → ∃ m, EmittedAt r c m ∧
          RunExtends r P c.target ∧ evtTime r m ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (floor : RunExtends r ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P)
    {Bx : Beacon (Fintype.card V)}
    (hBx : Bx ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree) (hBxr : Bx.root = P.root)
    (hBxv : ¬ (fgBeforeCall r (r.2.key v.signer) i p).IsViable Bx)
    (rowsRun : ∀ (row : Goldilocks.FG.Att (Fintype.card V)) (j : Nat) (t : Time)
      (o : Wire.Object (Fintype.card V)), j < i → r.2.SendsAt (r.2.key row.val) j t →
      o ∈ r.2.releasesAt j → o.msg = .data (.fg row) →
      r.2.point.HonestAt (r.2.key row.val) (evtTime r j) → CompatibleNodes r P ⟨row.T, .pending⟩)
    (hjB : (fgBeforeCall r (r.2.key v.signer) i p).hj + 1 <
      (fgBeforeCall r (r.2.key v.signer) i p).hmax)
    (hmid : (fgBeforeCall r (r.2.key v.signer) i p).hmax <
      ((fgBeforeCall r (r.2.key v.signer) i p).σ Bx.root).h + 3)
    {E : Beacon (Fintype.card V)} (hE : E ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    (hBxE : (fgBeforeCall r (r.2.key v.signer) i p).Anc Bx E)
    (hEv : (fgBeforeCall r (r.2.key v.signer) i p).IsViable E)
    {Y : Beacon (Fintype.card V)} (hY : Y ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    {row : Goldilocks.FG.Att (Fintype.card V)} (hrow : row ∈ Y.fgPayload)
    (hon : r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1))) (hrT : row.T = E.root)
    (hEold : E.slot ≠ (Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time)
    (hElate : ¬ ∃ x k, k ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime k) ∧
      E ∈ (Reads.atCut r x k).node.fg.tree ∧ r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    let st := fgBeforeCall r (r.2.key v.signer) i p
    let sp := Family.params (Reads.atCut r (r.2.key v.signer) i)
    ∃ Z ∈ st.tree, st.Anc Bx Z ∧ (st.σ Z.root).h + 1 = st.hmax ∧
      RunExtends r P ⟨Z.root, .pending⟩ ∧
      (Z.slot = sp.slot q.time ∨
        ∃ x k, k ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime k) ∧
          Z ∈ (Reads.atCut r x k).node.fg.tree ∧
          r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) := by
  intro st sp
  by_contra hnone
  obtain ⟨m, hmi, hl⟩ := late_cast_seed clean adm hout pre post hq hqv cast slot awake restore
    early rowsAll scored floor hBx hBxr hBxv rowsRun hjB hmid hE hBxE hEv hY hrow hon hrT hEold
    (by rwa [earlyHeld_iff])
  have hex : ∃ m, LateCast r s Bx m := ⟨m, hl⟩
  exact late_cast_absurd clean adm hout pre post hq hqv cast slot awake restore early rowsAll
    scored floor hBx hBxr hBxv rowsRun hjB hmid
    (fun ⟨Z, hZ, h1, h2, h3, h4⟩ => hnone ⟨Z, hZ, h1, h2, h3, h4.imp_right earlyHeld_iff.mp⟩)
    ((Nat.find_min' hex hl).trans_lt hmi)
    (Nat.find_spec hex) (fun m' h => Nat.find_min hex h)

open Classical in
/-- **Case (B): some honestly named entry at `hmax − 1` above `Bx` is current-slot or held early**
(adversarial notes §80m). When `y`'s justification is below `hmax − 1`, the honestly named entry
`E` is current-slot, or some honestly named entry `Z ⪰ Bx` at `hmax − 1` (possibly `E`) was held
by an honest node by `ts s + 2Δ`, hence is in the call store. Otherwise the first honest
slot-`(s + 1)` cast, lock, toFG source or anchor above an old-slot block not held early would sit
in a store with `hmax ≤ hmax − 1` and justification at most `T'`, whose `hmax − 2` region is
viable; the walk leaves it only for a current-slot child or a majority (`scored`). -/
theorem early_named_entry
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
    (rowsAll : ∀ x n p', n ≤ i → HonestCut r x (n + 1) →
      ∀ Y ∈ (fgBeforeCall r x n p').tree, ∀ row ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (n + 1)) →
        CompatibleNodes r P ⟨row.T, .pending⟩)
    (scored : ∀ (w : HeadVote (Fintype.card V)) (k : Nat) (qw : Tally (Fintype.card V)),
      k ≤ i → qw ∈ Reads.talliesAt r (r.2.key w.signer) k → qw.emittedHead = some w →
      w.slot = s + 1 → r.2.point.HonestAt (r.2.key w.signer) (evtTime r k) →
      ∃ H O : Finset (Fin (Fintype.card V)), O.card < H.card ∧ H ⊆ qw.heads.participants ∧
        qw.heads.participants ⊆ H ∪ O ∧
        ∀ c ∈ qw.heads.held, c.signer ∈ H → ∃ m, EmittedAt r c m ∧
          RunExtends r P c.target ∧ evtTime r m ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (floor : RunExtends r ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P)
    {A : State (Fintype.card V)}
    (_hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    {Bx : Beacon (Fintype.card V)}
    (hBx : Bx ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree) (hBxr : Bx.root = P.root)
    (hBxv : ¬ (fgBeforeCall r (r.2.key v.signer) i p).IsViable Bx)
    (rowsRun : ∀ (row : Goldilocks.FG.Att (Fintype.card V)) (j : Nat) (t : Time)
      (o : Wire.Object (Fintype.card V)), j < i → r.2.SendsAt (r.2.key row.val) j t →
      o ∈ r.2.releasesAt j → o.msg = .data (.fg row) →
      r.2.point.HonestAt (r.2.key row.val) (evtTime r j) → CompatibleNodes r P ⟨row.T, .pending⟩)
    (hjB : (fgBeforeCall r (r.2.key v.signer) i p).hj + 1 <
      (fgBeforeCall r (r.2.key v.signer) i p).hmax)
    (hmid : (fgBeforeCall r (r.2.key v.signer) i p).hmax <
      ((fgBeforeCall r (r.2.key v.signer) i p).σ Bx.root).h + 3)
    {E : Beacon (Fintype.card V)} (hE : E ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    (hBxE : (fgBeforeCall r (r.2.key v.signer) i p).Anc Bx E)
    (hEv : (fgBeforeCall r (r.2.key v.signer) i p).IsViable E)
    (hEh : ((fgBeforeCall r (r.2.key v.signer) i p).σ E.root).h + 1 =
      (fgBeforeCall r (r.2.key v.signer) i p).hmax)
    (_hETh : ((fgBeforeCall r (r.2.key v.signer) i p).σ E.root).Th = E.root)
    (hEbind : RunExtends r P ⟨E.root, .pending⟩)
    {Y : Beacon (Fintype.card V)} (hY : Y ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    {row : Goldilocks.FG.Att (Fintype.card V)} (hrow : row ∈ Y.fgPayload)
    (hon : r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1))) (hrT : row.T = E.root) :
    let st := fgBeforeCall r (r.2.key v.signer) i p
    let sp := Family.params (Reads.atCut r (r.2.key v.signer) i)
    ∃ Z ∈ st.tree, st.Anc Bx Z ∧ (st.σ Z.root).h + 1 = st.hmax ∧
      RunExtends r P ⟨Z.root, .pending⟩ ∧
      (Z.slot = sp.slot q.time ∨
        ∃ x k, k ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime k) ∧
          Z ∈ (Reads.atCut r x k).node.fg.tree ∧
          r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) := by
  intro st sp
  by_cases hcur : E.slot = sp.slot q.time
  · exact ⟨E, hE, hBxE, hEh, hEbind, Or.inl hcur⟩
  by_cases hearly : ∃ x k, k ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime k) ∧
      E ∈ (Reads.atCut r x k).node.fg.tree ∧ r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC
  · exact ⟨E, hE, hBxE, hEh, hEbind, Or.inr hearly⟩
  exact early_named_entry_late clean adm hout pre post hq hqv cast slot awake restore early rowsAll
    scored floor hBx hBxr hBxv rowsRun hjB hmid hE hBxE hEv hY hrow hon hrT hcur hearly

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
    (rowsAll : ∀ x n p', n ≤ i → HonestCut r x (n + 1) →
      ∀ Y ∈ (fgBeforeCall r x n p').tree, ∀ row ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (n + 1)) →
        CompatibleNodes r P ⟨row.T, .pending⟩)
    (scored : ∀ (w : HeadVote (Fintype.card V)) (k : Nat) (qw : Tally (Fintype.card V)),
      k ≤ i → qw ∈ Reads.talliesAt r (r.2.key w.signer) k → qw.emittedHead = some w →
      w.slot = s + 1 → r.2.point.HonestAt (r.2.key w.signer) (evtTime r k) →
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
    (rowsRun : ∀ (row : Goldilocks.FG.Att (Fintype.card V)) (j : Nat) (t : Time)
      (o : Wire.Object (Fintype.card V)), j < i → r.2.SendsAt (r.2.key row.val) j t →
      o ∈ r.2.releasesAt j → o.msg = .data (.fg row) →
      r.2.point.HonestAt (r.2.key row.val) (evtTime r j) → CompatibleNodes r P ⟨row.T, .pending⟩)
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
  have hΔ := r.1.ΔAC_pos
  obtain ⟨len, hy, -⟩ := honestHeadAt_iff.mp cast
  have hi : HonestCut r (r.2.key v.signer) (i + 1) := ⟨Nat.succ_le_of_lt len, hy⟩
  have hr : st.Reachable _ := reachable_fgBeforeCall (r := r) (r.2.key v.signer) i p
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
      ⟨E, hHon hE, hEr⟩ (nodesComparable_iff.mpr (rowsAll _ i p le_rfl hi Y hY row hrow hrowH))
    rcases rootsComparable_iff.mp hcmp Bx (hHeld hBx) hBxr E (hHeld hE) hEr with h | h
    · exact Or.inr (storeAnc_of_held_anc hcoh hr hHeld h hE)
    · exact Or.inl (storeAnc_of_held_anc hcoh hr hHeld h hBx)
  -- the finalized block is below `Bx`
  have hFst : st.F ∈ st.tree := (Store.cache_invariants _ _ _ _ hr).1
  have hFBxH : Goldilocks.Anc (HonestBlocks r) st.F Bx := by
    obtain ⟨B1, -, hext⟩ := floor
    obtain ⟨C, hC, hCr, hFC⟩ :=
      anc_of_extends (Φ := ⟨HonestBlocks r, B1, ∅⟩) hinj (hHon hFst) hext
    have hCB : C = Bx := hinj hC (hHon hBx) (hCr.trans hBxr.symm)
    exact hCB ▸ hFC
  have hFBx : st.Anc st.F Bx :=
    storeAnc_of_held_anc hcoh hr hHeld (Goldilocks.Anc.mono honestBlocks_subset_held hFBxH) hBx
  -- `P`'s binding from an honest row of the call store naming a block above `Bx`'s height
  have bind : ∀ Z ∈ st.tree, (st.σ Bx.root).h < (st.σ Z.root).h →
      (∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, a.val ∈ H ∧ a.T = Z.root) →
      RunExtends r P ⟨Z.root, .pending⟩ := by
    rintro Z hZ hlt ⟨Y, hY, a, ha, haH, haT⟩
    rcases rowsAll _ i p le_rfl hi Y hY a ha haH with h | h
    · rwa [haT] at h
    · exfalso
      rw [haT] at h
      obtain ⟨B1, -, hext⟩ := h
      obtain ⟨C, hC, hCr, hZC⟩ :=
        anc_of_extends (Φ := ⟨HonestBlocks r, B1, ∅⟩) hinj (hHon hZ) hext
      have hCB : C = Bx := hinj hC (hHon hBx) (hCr.trans hBxr.symm)
      rw [hCB] at hZC
      have hZBx : st.Anc Z Bx :=
        storeAnc_of_held_anc hcoh hr hHeld (Goldilocks.Anc.mono honestBlocks_subset_held hZC) hBx
      exact (Nat.not_le.mpr hlt) (Healing.h_le_of_store_anc hr hZBx)
  -- a current-slot block's line is below a current-slot block
  have lineCur : ∀ W ∈ st.tree, st.Anc st.F W → W.slot = sp.slot q.time →
      ∀ B ∈ st.tree, st.Anc B W →
        A.targetStamp ⟨B.root, .pending⟩ <
          Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot q.time ∧ st.Anc B C :=
    fun W hW hFW hWs _ _ hBW => Or.inr ⟨W, hW, hFW, hWs, hBW⟩
  -- the honestly named entry above `Bx`
  rcases viable_or_named_above hr hqF hBx hTargets with
    hv' | ⟨E, hE, hBxE, hEv, hEh, hET, Y, hY, a, ha, haH, haT⟩
  · exact (hBxv hv').elim
  -- `Bx` is strictly below the entry `E`, so two heights below the top
  have hBxEh : (st.σ Bx.root).h < (st.σ E.root).h := by
    rcases Nat.lt_or_ge (st.σ Bx.root).h (st.σ E.root).h with h | h
    · exact h
    exfalso
    have heq : (st.σ E.root).h = (st.σ Bx.root).h :=
      le_antisymm h (Healing.h_le_of_store_anc hr hBxE)
    obtain ⟨Z, hZ, hZBx, hZh, hZT⟩ := Goldilocks.Store.entry_at_height _ _ hr hBx
      (h := (st.σ Bx.root).h) (by
        have hg := (Goldilocks.Store.accepted_tree _ _ _ st hr).2.2.2 Bx hBx
        have h1 := Healing.h_le_of_store_anc hr hg
        change (st.σ (Family.params (Reads.atCut r (r.2.key v.signer) i)).toParams.genesisRoot).h
          ≤ _ at h1
        rw [Goldilocks.Store.Reachable.σ_genesis hr] at h1
        exact h1) le_rfl
    have hT1 : (st.σ E.root).Th = (st.σ Z.root).Th :=
      Healing.Th_eq_of_anc hr (hZBx.trans hBxE) (by omega)
    have hZE : Z = E := hstcoh.1 hZ hE (by rw [← hZT, ← hT1, hET])
    have hEB : E = Bx := Goldilocks.Anc.antisymm hstcoh (hZE ▸ hZBx) hBxE
    exact hBxv (hEB ▸ hEv)
  have hdeep : (st.σ Bx.root).h + 2 ≤ st.hmax := by omega
  obtain ⟨W, hW, hFW, hWv, hWs⟩ := early_cast_viable_current_slot clean hout hq hqv cast slot
    early (rowsAll _ i p le_rfl hi) floor hBx hBxr hdeep
  replace hWv : st.IsViable W := hWv
  -- the justification, when it sits at the height below the top
  obtain ⟨-, hJt, -, ⟨K, hK, hKJ, hKj⟩, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hr
  have tight : st.hj + 1 = st.hmax → (st.σ st.J.root).h + 1 = st.hmax ∧
      ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, a.val ∈ H ∧ 0 < a.h ∧ a.T = st.J.root := by
    intro hj
    obtain ⟨J', hJ', hJr, -, hcase⟩ := Goldilocks.Store.J_entry_hj _ _ hr hK
    have hJJ : J' = st.J := hstcoh.1 hJ' hJt (hJr.trans hKJ)
    subst hJJ
    rcases hcase with ⟨-, h0⟩ | ⟨hJh, -⟩
    · omega
    obtain ⟨Y, hY, a, ha, haH, ha0, haT⟩ := J_honest_att hr hqF (H := 0) (by omega)
    exact ⟨by omega, Y, hY, a, ha, haH, ha0, haT⟩
  by_cases hA : st.Anc Bx W ∧ (st.hmax ≤ (st.σ W.root).h ∨
      (st.hj + 1 = st.hmax ∧ st.Anc st.J W))
  · -- (A) `y`'s head is above `Bx` and above an honestly named entry
    obtain ⟨hBxW, hcase⟩ := hA
    refine ⟨W, hW, hFW, hWv, hBxW, fun _ => ?_, lineCur W hW hFW hWs⟩
    have hWH := hHon hW
    rcases hcase with hWh | ⟨hj, hJW⟩
    · obtain ⟨Z, hZ, hZW, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
        entry_att_of_lt hr hqF hW (st.hmax - 1) (by omega) (by omega)
      obtain ⟨Z', hZ', hZ'W, hZ'h, hZ'T⟩ :=
        Goldilocks.Store.entry_at_height _ _ hr hW (h := st.hmax - 1) (by omega) (by omega)
      have hTh : (st.σ Z.root).Th = Z'.root := by
        rcases Goldilocks.Anc.total hstcoh hZW hZ'W with h | h
        · exact (Healing.Th_eq_of_anc hr h (by omega)).symm.trans hZ'T
        · exact (Healing.Th_eq_of_anc hr h (by omega)).trans hZ'T
      have hb := bind Z' hZ' (by omega) ⟨Y, hY, a, ha, haH, haT.trans hTh⟩
      exact hb.trans (runExtends_pending_of_anc (honestChildBinds hv clean.2) (hHon hZ')
        (Goldilocks.Anc.mono hHon hZ'W) .pending)
    · obtain ⟨hJh, Y, hY, a, ha, haH, -, haT⟩ := tight hj
      have hb := bind st.J hJt (by omega) ⟨Y, hY, a, ha, haH, haT⟩
      exact hb.trans (runExtends_pending_of_anc (honestChildBinds hv clean.2) (hHon hJt)
        (Goldilocks.Anc.mono hHon hJW) .pending)
  -- (B) otherwise the justification is below the height below the top
  have hjm := ProtocolBlocks.hj_lt_hmax_of_reachable hr
  have hjB : st.hj + 1 < st.hmax := by
    by_contra hj
    have hj' : st.hj + 1 = st.hmax := by omega
    rcases hWv with hWh | ⟨hWh, hjl | hJW⟩
    · -- a block at the top is above `Bx`, so `(A)` held
      by_cases hBxW : st.Anc Bx W
      · exact hA ⟨hBxW, Or.inl hWh⟩
      · obtain ⟨Z, hZ, hZW, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
          entry_att_of_lt hr hqF hW ((st.σ Bx.root).h + 1) (by omega) (by omega)
        obtain ⟨Z', hZ', hZ'W, hZ'h, hZ'T⟩ := Goldilocks.Store.entry_at_height _ _ hr hW
          (h := (st.σ Bx.root).h + 1) (by omega) (by omega)
        have hTh : (st.σ Z.root).Th = Z'.root := by
          rcases Goldilocks.Anc.total hstcoh hZW hZ'W with h | h
          · exact (Healing.Th_eq_of_anc hr h (by omega)).symm.trans hZ'T
          · exact (Healing.Th_eq_of_anc hr h (by omega)).trans hZ'T
        rcases hTargets Y hY a ha haH (by omega) Z' hZ' (haT.trans hTh).symm with h | h
        · have := Healing.h_le_of_store_anc hr h
          omega
        · exact hBxW (h.trans hZ'W)
    · omega
    · -- the justification at the height below the top is above `Bx`, hence so is `W`
      obtain ⟨hJh, Y, hY, a, ha, haH, ha0, haT⟩ := tight hj'
      rcases hTargets Y hY a ha haH ha0 st.J hJt haT.symm with h | h
      · have := Healing.h_le_of_store_anc hr h
        omega
      · exact hA ⟨h.trans hJW, Or.inr ⟨hj', hJW⟩⟩
  obtain ⟨Z, hZ, hBxZ, hZh, hbind, hZcase⟩ := early_named_entry clean adm hout pre post hq hqv
    cast slot awake restore early rowsAll scored floor hKeep hBx hBxr hBxv rowsRun hjB hmid hE hBxE
    hEv hEh hET (bind E hE hBxEh ⟨Y, hY, a, ha, haH, haT⟩) hY ha haH haT
  have hFZ := hFBx.trans hBxZ
  refine ⟨Z, hZ, hFZ, Or.inr ⟨hZh, Or.inl hjB⟩, hBxZ, fun _ => hbind, ?_⟩
  rcases hZcase with hcur | ⟨x, k, hk, hx, hZk, hkt⟩
  · exact lineCur Z hZ hFZ hcur
  · intro B hB hBZ
    exact Or.inl (restored_line_stamped_of_early_held clean post hq hqv cast slot restore hk hx
      hZk hkt (Goldilocks.Anc.mono hHon hFZ) hKeep B hB hBZ)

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
    (rowsAll : ∀ x n p', n ≤ i → HonestCut r x (n + 1) →
      ∀ Y ∈ (fgBeforeCall r x n p').tree, ∀ row ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (n + 1)) →
        CompatibleNodes r P ⟨row.T, .pending⟩)
    (scored : ∀ (w : HeadVote (Fintype.card V)) (k : Nat) (qw : Tally (Fintype.card V)),
      k ≤ i → qw ∈ Reads.talliesAt r (r.2.key w.signer) k → qw.emittedHead = some w →
      w.slot = s + 1 → r.2.point.HonestAt (r.2.key w.signer) (evtTime r k) →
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
    (rowsRun : ∀ (row : Goldilocks.FG.Att (Fintype.card V)) (j : Nat) (t : Time)
      (o : Wire.Object (Fintype.card V)), j < i → r.2.SendsAt (r.2.key row.val) j t →
      o ∈ r.2.releasesAt j → o.msg = .data (.fg row) →
      r.2.point.HonestAt (r.2.key row.val) (evtTime r j) → CompatibleNodes r P ⟨row.T, .pending⟩) :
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
      rowsAll (fun w k qw h1 h2 h3 h4 h5 _ => scored w k qw h1 h2 h3 h4 h5) floor hKeep hBx hBxr
      hBxv h
  · exact restored_early_timing_mid clean adm hout pre post hq hqv cast slot awake restore early
      rowsAll scored floor hKeep hBx hBxr hBxv rowsRun (Nat.lt_of_not_le h)

end Consensus.EpbsGoldilocks.Correct

end
