module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry

/-! # Opening protection on the healed path

The two protection premises of `healed_read_of_healedQ` (Outcome/ReadCoverage.lean): at the
opening's regular deadline `d = ts(B.slot) + 6Δ` every ready reader's refined prefix protects
the opening `x = ⟨B, PENDING⟩` (`batch`), and every later event of a ready reader up to `z`
keeps it protected (`keep`). The batch half is `protectedPrefixAt_batch`
(Healthy/ReadProtection.lean) at the reader's actual regular call; its two run-level inputs are
the opening's HEAD unanimity (`OpeningHeadUnanimous`) and the batch call's lock origins and line
viability (`OpeningBatchInput`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: the opening batch call's evidence** (the `input` of `protectedPrefixAt_batch`
for reader `y`): either the floor at the deadline's end cut already covers the opening, or at the
reader's regular call at `d` every pre-call lock has an indexed origin, each origin satisfies the
comparison rules with the opening (`BatchOriginRules`), and the opening's line is viable in the
end-cut frame. -/
def OpeningBatchInput (r : (epbsSystem ep V).Run) (g z : Time) (B : Beacon (Fintype.card V))
    (y : V) : Prop :=
  let s := B.slot
  let x : Node := ⟨B.root, .pending⟩
  let t := slotStart r s + 6 * r.1.ΔAC
  let k := ((epbsSystem ep V).trace r).endCut t
  let L := Reads.atCut r y k
  let Ψ := Goldilocks.Node.frame L.node
  RunExtends r x ⟨Ψ.F.root, .pending⟩ ∨
  (∀ j e ℓ, r.2.events[j]? = some (.tick y t) →
    e.acPre = {(Reads.atCut r y j).node.ac with
      input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} →
    ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node →
    evtTime r j = t → (eventLog r y j)[0]? = some e →
    e.cut = .ac ℓ → ℓ.call = .tick →
    (∀ l ∈ (Reads.atCut r y j).node.ac.locks,
      ∃ w, EventWithin r j w ∧ RunExtends r l.target w) ∧
    (∀ l ∈ (Reads.atCut r y j).node.ac.locks, ∀ w, EventWithin r j w →
      RunExtends r l.target w → BatchOriginRules r g z j s x w) ∧
    (B ∈ Ψ.tree ∧ ∀ C ∈ L.node.fg.tree, Ψ.Anc Ψ.F C → Ψ.Anc C B →
      C ∈ Ψ.viableTree L.node.fg.tree))

theorem openingBatchInput_iff {g z : Time} {B : Beacon (Fintype.card V)} {y : V} :
    OpeningBatchInput r g z B y ↔
    let s := B.slot
    let x : Node := ⟨B.root, .pending⟩
    let t := slotStart r s + 6 * r.1.ΔAC
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let Ψ := Goldilocks.Node.frame L.node
    RunExtends r x ⟨Ψ.F.root, .pending⟩ ∨
    (∀ j e ℓ, r.2.events[j]? = some (.tick y t) →
      e.acPre = {(Reads.atCut r y j).node.ac with
        input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} →
      ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node →
      evtTime r j = t → (eventLog r y j)[0]? = some e →
      e.cut = .ac ℓ → ℓ.call = .tick →
      (∀ l ∈ (Reads.atCut r y j).node.ac.locks,
        ∃ w, EventWithin r j w ∧ RunExtends r l.target w) ∧
      (∀ l ∈ (Reads.atCut r y j).node.ac.locks, ∀ w, EventWithin r j w →
        RunExtends r l.target w → BatchOriginRules r g z j s x w) ∧
      (B ∈ Ψ.tree ∧ ∀ C ∈ L.node.fg.tree, Ψ.Anc Ψ.F C → Ψ.Anc C B →
        C ∈ Ψ.viableTree L.node.fg.tree)) := Iff.rfl

/-- **The batch half of opening protection** on the healed path: at the opening's regular
deadline `d`, a reader ready at `d` protects the opening at `d`'s end cut
(`protectedPrefixAt_batch`), given the opening's HEAD unanimity through `z` and the batch call's
evidence. The service, GST margin and horizon come from the drained run. -/
theorem healed_opening_batch (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z)
    (unanimous : OpeningHeadUnanimous r B z)
    (input : ∀ y, ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC) →
      OpeningBatchInput r g z B y) :
    let d := slotStart r B.slot + 6 * r.1.ΔAC
    let x : Node := ⟨B.root, .pending⟩
    let tr := (epbsSystem ep V).trace r
    ∀ y, ReadyRead ep r y d → ProtectedPrefixAt r y (tr.endCut d) x := by
  intro d x tr y ready
  have htime := proposed_evtTime hB.1
  have hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot := by simpa only [htime] using margin
  have hdz : slotStart r B.slot + 6 * r.1.ΔAC ≤ z := by simpa only [htime] using deadline
  have hs0 : 0 < B.slot := by
    by_contra h
    have h0 : B.slot = 0 := by omega
    have hg' : max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (B.slot : Int) := hg
    rw [h0] at hg'
    simp only [Nat.cast_zero, mul_zero] at hg'
    linarith only [hg', le_max_right g 0, r.1.ΔAC_pos]
  have hP : B ∈ HonestBlocks r := honestProposal_mem_honestBlocks hclean.1 hclean.2 hB hs0
  exact protectedPrefixAt_batch hclean.1 hclean.2 hD.2.2.1 hg ready
    (openingBatchInput_iff.mp (input y ready)) hD.2.2.2.1.1 hdz hD.2.2.2.2.2 hB.1 hP
    ((openingHeadUnanimous_iff r B z).mp unanimous)

/-! ### The opening's carry to later honest HEADs

`keep` needs every honest HEAD after the opening slot to extend the opening. The HEADs of the
next two slots are cast before the first confirmation strictly after `d` (the regular call at
`d + 4Δ = ts(B.slot + 2) + 2Δ`), so their direction is shown directly from the opening's
unanimity (`opening_heads_next`, `opening_heads_second`); every later HEAD is carried from
that confirmation (`carriedOn_confLock_drained` with base `d`). -/

/-- **The opening slot's successor HEADs extend the opening.** Every honest HEAD of slot
`B.slot + 1` (cast at `ts(B.slot + 1) + Δ = d − Δ`) emitted by `z` extends `⟨B, PENDING⟩`. -/
theorem opening_heads_next (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) (unanimous : OpeningHeadUnanimous r B z) :
    ∀ b j, EmittedAt r b j → b.slot = B.slot + 1 → r.2.cutTime (j + 1) ≤ z →
      RunExtends r ⟨B.root, .pending⟩ b.target := by
  sorry

/-- **The second slot's HEADs extend the opening.** Every honest HEAD of slot `B.slot + 2`
(cast at `ts(B.slot + 2) + Δ = d + 3Δ`, before the regular call at `d + 4Δ`) emitted by `z`
extends `⟨B, PENDING⟩`. -/
theorem opening_heads_second (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) (unanimous : OpeningHeadUnanimous r B z) :
    ∀ b j, EmittedAt r b j → b.slot = B.slot + 2 → r.2.cutTime (j + 1) ≤ z →
      RunExtends r ⟨B.root, .pending⟩ b.target := by
  sorry

end Consensus.EpbsGoldilocks

end
