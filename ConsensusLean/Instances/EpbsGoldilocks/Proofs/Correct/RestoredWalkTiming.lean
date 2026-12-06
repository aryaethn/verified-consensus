module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Named entries at a restored cast: stamped or below a current-slot block

The `timing` input of `restored_cast_walk_domain_ready_of`, in the voter-set form of the
adversarial notes (§80b): at a restored cast of slot `s + 1` (caster `y`, event `i`, entry `p`),
every block of the call store below an entry `E` named by an honest row is stamped in the walk
input before `freeze (s + 1) = ts s + 3Δ`, or is below a current-slot block of the call store
above the finalized block (`restored_cast_named_line_before_freeze`).

The route splits in three:
* `restored_row_entry_supporter`: the row's toFG source is below a live fast lock, whose quorum
  has an honest supporter `b` with `E ⪯ b.target`, emitted no later than the row's release;
* `restored_named_line_of_older_supporter` (`b.slot ≤ s`): `b`'s caster held its target block by
  `ts s + Δ`, and post-stop service relays it to `y` before the freeze;
* `restored_named_line_of_current_supporter` (`b.slot = s + 1`): the row was signed at
  `ts (s + 1)`, and the supporters' current-slot block above `E` reaches `y` before its cast. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **The supporter behind an honest row of a call store.** An honest row of `y`'s call store
was released by its signer at an event `j ≤ i`; its entry `E` is below the target of an
honest HEAD `b` (a supporter of the live fast lock above the row's toFG source), emitted at an
event `k ≤ j`. -/
theorem restored_row_entry_supporter {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) {y : V} {i p : Nat}
    (hi : HonestCut r y (i + 1)) {Y : Beacon (Fintype.card V)}
    (hY : Y ∈ (fgBeforeCall r y i p).tree) {row : Goldilocks.FG.Att (Fintype.card V)}
    (hrow : row ∈ Y.fgPayload) (hon : r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1)))
    {E : Beacon (Fintype.card V)} (hE : E ∈ (fgBeforeCall r y i p).tree) (hEr : E.root = row.T) :
    ∃ j t o b k, j ≤ i ∧ r.2.SendsAt (r.2.key row.val) j t ∧ o ∈ r.2.releasesAt j ∧
      o.msg = .data (.fg row) ∧ EmittedAt r b k ∧ k ≤ j ∧
      RunExtends r ⟨E.root, .pending⟩ b.target := by
  sorry

open Classical in
/-- **An entry below an older honest HEAD is stamped before the freeze** (`b.slot ≤ s`). The
caster of `b` held its target block by `ts s + Δ`; post-stop service relays it to `y` at a cut
before `ts s + 3Δ`, with `E`'s whole line. -/
theorem restored_named_line_of_older_supporter {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {b₁ : Time} (post : PostStopService r b₁) {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) {E : Beacon (Fintype.card V)}
    (hE : E ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    (hFE : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r (r.2.key v.signer) i p).F E)
    {b : HeadVote (Fintype.card V)} {k : Nat} (hb : EmittedAt r b k) (hbs : b.slot ≤ s)
    (hEb : RunExtends r ⟨E.root, .pending⟩ b.target) {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let y := r.2.key v.signer
    let st := fgBeforeCall r y i p
    let sp := Family.params (Reads.atCut r y i)
    ∀ B ∈ st.tree, st.Anc B E →
      A.targetStamp ⟨B.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) := by
  sorry

open Classical in
/-- **An entry below a current-slot honest HEAD is below a current-slot block of the call
store** (`b.slot = s + 1`), or stamped before the freeze. A row released no earlier than a
slot-`s + 1` cast and held by `y` before its cast was signed at `ts (s + 1)`, so the supporters'
early casts target a current-slot block above `E`, which reaches `y` before its cast. -/
theorem restored_named_line_of_current_supporter {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {b₁ : Time} (post : PostStopService r b₁) {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) {E : Beacon (Fintype.card V)}
    (hE : E ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    (hFE : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r (r.2.key v.signer) i p).F E)
    {Y : Beacon (Fintype.card V)} (hY : Y ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    {row : Goldilocks.FG.Att (Fintype.card V)} (hrow : row ∈ Y.fgPayload)
    (hon : r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1))) (hEr : E.root = row.T)
    {j : Nat} {t : Time} {o : Wire.Object (Fintype.card V)} (hji : j ≤ i)
    (hs : r.2.SendsAt (r.2.key row.val) j t) (ho : o ∈ r.2.releasesAt j)
    (hm : o.msg = .data (.fg row))
    {b : HeadVote (Fintype.card V)} {k : Nat} (hb : EmittedAt r b k) (hkj : k ≤ j)
    (hbs : b.slot = s + 1) (hEb : RunExtends r ⟨E.root, .pending⟩ b.target)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let y := r.2.key v.signer
    let st := fgBeforeCall r y i p
    let sp := Family.params (Reads.atCut r y i)
    ∀ B ∈ st.tree, st.Anc B E →
      A.targetStamp ⟨B.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
      ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot q.time ∧ st.Anc B C := by
  sorry

open Classical in
/-- **The named line at a restored cast** (the `timing` input of
`restored_cast_walk_domain_ready_of`). -/
theorem restored_cast_named_line_before_freeze {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) {P : Node}
    (floor : RunExtends r ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let y := r.2.key v.signer
    let st := fgBeforeCall r y i p
    let sp := Family.params (Reads.atCut r y i)
    ∀ Bx ∈ st.tree, Bx.root = P.root → ¬ st.IsViable Bx →
      ∀ E ∈ st.tree, st.Anc Bx E → st.IsViable E →
      (st.σ E.root).h + 1 = st.hmax → (st.σ E.root).Th = E.root →
      (∃ Y ∈ st.tree, ∃ row ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1)) ∧ row.T = E.root) →
      ∀ B ∈ st.tree, st.Anc B E →
        A.targetStamp ⟨B.root, .pending⟩ <
          Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot q.time ∧ st.Anc B C := by
  intro y st sp Bx hBx hBxr _ E hE hBxE _ _ _ ⟨Y, hY, row, hrow, hon, hrT⟩ B hB hBE
  have hv := clean.1
  obtain ⟨len, hy, -⟩ := honestHeadAt_iff.mp cast
  have hi : HonestCut r y (i + 1) := ⟨Nat.succ_le_of_lt len, hy⟩
  have hst : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv len hy
  have hinj := honestBlocks_root_inj clean
  -- the finalized block is below `P`'s block, hence below `E`
  have hFst : st.F ∈ st.tree :=
    (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y i p)).1
  obtain ⟨B1, -, hext⟩ := floor
  obtain ⟨C, hC, hCr, hFC⟩ :=
    anc_of_extends (Φ := ⟨HonestBlocks r, B1, ∅⟩) hinj (hst hFst) hext
  obtain rfl : C = Bx := hinj hC (hst hBx) (hCr.trans hBxr.symm)
  have hFE : Goldilocks.Anc (HonestBlocks r) st.F E := hFC.trans (Goldilocks.Anc.mono hst hBxE)
  obtain ⟨j, t, o, b, k, hji, hs, ho, hm, hb, hkj, hEb⟩ :=
    restored_row_entry_supporter clean hout hi hY hrow hon hE hrT.symm
  -- the supporter's slot is at most the cast's
  have hbs : b.slot ≤ s + 1 := by
    have h1 := (emittedAt_time hv hb).1
    have h2 := (emittedAt_time hv (emittedAt_of_honestHeadAt hv cast)).2
    have hki : k ≤ i := hkj.trans hji
    have h3 : r.2.cutTime (k + 1) ≤ r.2.cutTime (i + 1) := cutTime_le hv (by omega) len
    rw [slot] at h2
    have hΔ := r.1.ΔAC_pos
    by_contra hn
    have hle : ((s + 2 : Nat) : Int) ≤ b.slot := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * r.1.ΔAC by positivity)
    push_cast at hm h2
    linarith
  rcases Nat.lt_or_eq_of_le hbs with hlt | heq
  · exact Or.inl (restored_named_line_of_older_supporter clean post hq hqv cast slot awake
      restore hE hFE hb (by omega) hEb hKeep B hB hBE)
  · exact restored_named_line_of_current_supporter clean post hq hqv cast slot awake restore hE
      hFE hY hrow hon hrT.symm hji hs ho hm hb hkj heq hEb hKeep B hB hBE

end Consensus.EpbsGoldilocks.Correct

end
