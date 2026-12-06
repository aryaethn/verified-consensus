module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredEarlyTimingLow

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
  sorry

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
