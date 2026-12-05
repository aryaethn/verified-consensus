module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordCovers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarryPrior
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSources
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.FinalitySlot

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

open Goldilocks Goldilocks.AC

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

/-- **A regular confirmation above an honest majority's common ancestor.** If a strict majority
`H` of the seats are signers whose only held vote is resolved and extends the candidate `b`,
the regular confirmation exists and extends `b`. -/
theorem getConfirmation_extends_of_votes {n : Nat} {Φ : Frame n} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {s : Nat} {b : Node}
    {D : Declaration n Node} (hb : Confirmation.Candidate Φ s b)
    (seats H : Finset (Fin n)) (hHs : H ⊆ seats) (hFault : 2 * (seats \ H).card < seats.card)
    (hPart : D.participants ⊆ seats)
    (hVotes : ∀ k ∈ H, ∃ a ∈ D.held, a.signer = k ∧ a ∈ D.support ∧ Extends Φ b a.target ∧
      ∀ a' ∈ D.held, a'.signer = k → a' = a) :
    ∃ w, Confirmation.getConfirmation Φ s D = some w ∧ Extends Φ b w := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  have hown {k} (hk : k ∈ H) : ∃ a ∈ D.held, a.signer = k ∧ a ∈ D.support ∧
      Extends Φ b a.target ∧ D.held.filter (fun v => v.signer = k) = {a} := by
    obtain ⟨a, ha, hka, hs, hb, hu⟩ := hVotes k hk
    refine ⟨a, ha, hka, hs, hb, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu v h.1 h.2, fun h => h ▸ ⟨ha, hka⟩⟩
  have hHp : H ⊆ D.participants := by
    intro k hk
    obtain ⟨a, ha, rfl, -⟩ := hVotes k hk
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hsd := Finset.card_sdiff_add_card_inter seats H
  rw [Finset.inter_eq_right.mpr hHs] at hsd
  have hpS := Finset.card_le_card hPart
  have hscore : H.card ≤ D.score (Extends Φ b) := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨a, ha, rfl, hs, hab, he⟩ := hown hk
    refine Finset.mem_filter.mpr ⟨hHp hk, ?_⟩
    rw [he]
    simp only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton,
      exists_eq_left]
    exact ⟨hs, hab⟩
  let p := fun x => Confirmation.Candidate Φ s x ∧ D.participants.card < 2 * D.score (Extends Φ x)
  have hbp : p b := ⟨hb, by omega⟩
  have hroots : ∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root := by
    rintro y ⟨⟨B, hB, -, hr, -⟩, -⟩
    exact ⟨B, hB, hr⟩
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree hbp hroots
  have hmp := (Confirmation.deepest_spec hm).1
  -- the majorities for `m` and `b` share an honest signer
  have hcomp : Extends Φ b m ∨ Extends Φ m b := by
    obtain ⟨-, hmaj⟩ := hmp
    let Sm := D.participants.filter fun i =>
      let own := D.held.filter fun v => v.signer = i
      if 1 < own.card then false = true
      else ∃ v ∈ own, v ∈ D.support ∧ Extends Φ m v.target
    have hSm : D.score (Extends Φ m) = Sm.card := rfl
    have hu := Finset.card_union_add_card_inter Sm H
    have hun : (Sm ∪ H).card ≤ D.participants.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hHp)
    obtain ⟨k, hk⟩ : (Sm ∩ H).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hkS, hkH⟩ := Finset.mem_inter.mp hk
    obtain ⟨a, -, rfl, -, hab, he⟩ := hown hkH
    have hk' := (Finset.mem_filter.mp hkS).2
    simp only [he, Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton,
      exists_eq_left] at hk'
    exact extends_total hRoot hab hk'.2
  exact ⟨m, hm, Confirmation.extends_deepest hTree hRoot hm hbp hcomp⟩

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
  intro b j hb hbs hjz
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hh : HealthyRun r g := ⟨hclean, ⟨avail, hAdm⟩, hD.2.2.1⟩
  have htime := proposed_evtTime hB.1
  rw [htime] at margin deadline
  have hs := proposed_slot_pos hB.1
  have hBH := honestProposal_mem_honestBlocks hv hclean.2 hB hs
  have hminus : slotStart r (B.slot - 1) = slotStart r B.slot - 4 * r.1.ΔAC := by
    have hc : ((B.slot - 1 : Nat) : Int) = (B.slot : Int) - 1 := by omega
    simp only [slotStart, hc, mul_sub, mul_one]
  have hg : g ≤ slotStart r (B.slot - 1) := by linarith only [hminus, margin, le_max_left g 0]
  have hg₀ : max g 0 ≤ slotStart r B.slot := by linarith only [margin, hΔ]
  have hf : slotStart r B.slot + 3 * r.1.ΔAC ≤ z := by linarith only [deadline, hΔ]
  have h5 : slotStart r B.slot + 5 * r.1.ΔAC ≤ z := by linarith only [deadline, hΔ]
  have hcasts c k (hc : EmittedAt r c k) (hcs : c.slot = B.slot) :
      c.target = ⟨B.root, .pending⟩ :=
    final_anchor_casts_of_logged_casts hv (by linarith only [hf, hΔ])
      ((openingHeadUnanimous_iff r B z).mp unanimous) hc hcs
  let _ : Nonempty V := ⟨r.2.key B.proposer⟩
  have hF := committeeHonestHalf_of_healthy_gst hv hh.2.2
    (g_le_floor g _ (by linarith only [hΔ]))
  have hFs := committeeHonestHalf_of_healthy_gst hv hh.2.2 (σ := B.slot)
    ((le_max_left g 0).trans hg₀)
  have hK := jointCarryStep_of_rowSources hv hclean.2 (g := g)
    (fun _ _ _ hdr _ => castRowSources_of_drained hv hclean.2 hdr)
  obtain ⟨c, k, hk, hcs, hct, hkt, hvoted⟩ := final_anchor_seed_cast hh hD hBH hs hg hg₀ hf hcasts
  have hkz : evtTime r k ≤ z := by linarith only [hkt, hf, hΔ]
  have hNext := nextSlotBallot_above_of_pending_casts hv hclean.2 hD hF hK
    (fun c k hc _ _ hcs => hcasts c k hc hcs) hBH hs hg hf hk hkz hcs.ge hcs
    (congrArg Node.root hct) h5 hvoted hFs
  have IH : NextLineBefore r B j := nextLineBefore_iff.mpr fun c k _ => hNext c k
  obtain ⟨q, hq, hem, hqh⟩ := emittedAt_iff.mp hb
  obtain ⟨e, he, het⟩ := cast_event r hv hq hem
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcutT : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, he] using het
  have hvh : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime (j + 1)) := hcutT ▸ hqh
  obtain ⟨-, hqt, -, hhi⟩ := head_cast_sends hv hq hem
  have hjt : evtTime r j < 4 * r.1.ΔAC * (B.slot + 2 : Nat) := by
    rw [hbs] at hhi
    push_cast at hhi ⊢
    linarith
  have hlines := linesStep_of_line hv hclean.2 hD hF hK hBH hvoted
    (fun _ _ hc => emittedAt_seated hv hc) hjl hjt
    ((cutTime_le hv (Nat.le_succ j) hjl).trans hjz) IH
  have hvj : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime j) := fun hbad =>
    hvh (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hjl) hbad)
  obtain ⟨q₀, hq₀, he₀, hh₀⟩ := emittedAt_iff.mp hk
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq₀ he₀
  have hTB : T = B := (heldBlocks_coherent hv hclean.2).1
    (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hT⟩) (honestBlocks_subset_held hBH)
    (hTr.trans (congrArg Node.root hct))
  subst T
  have hx : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (k + 1)) := by
    obtain ⟨e₀, hev₀, het₀⟩ := cast_event r hv hq₀ he₀
    have : r.2.cutTime (k + 1) = q₀.time := by simpa only [Model.Run.cutTime, hev₀] using het₀
    exact this ▸ hh₀
  have hbh := hHigh_of_drained hv hclean.2 hD hF hK hk hkz hcs.ge hBH (congrArg Node.root hct) hT
  have hslotj : ∀ C ∈ (Reads.atCut r (r.2.key b.signer) j).node.fg.tree, C.slot ≤ B.slot + 1 :=
    fun C hC => hbs ▸ castCut_slot_le hv hq hem C (Family.fg_blocks_mono hv _ (Nat.le_succ j) hC)
  have hA := attSourcedByLock_high hv hclean.2 (resetCut_le_horizon hD)
    (highSourceFloor_of hv hclean.2 hD hF)
  have hFb := finalized_anc_candidate_run hv hclean.2 hD hA (emittedAt_lt_length hv hk) hx hT hbh
    hjl.le hvj hlines hslotj
  have hvE : r.2.point.HonestAt (r.2.key b.signer) (evtTime r j) := hqt ▸ hqh
  have hjz' : evtTime r j ≤ z := by rw [hqt, ← hcutT]; exact hjz
  have hg4 : g ≤ slotStart r B.slot := (le_max_left g 0).trans hg₀
  have hbHeld := nextCast_holds_candidate hv hclean.2 hD hBH hg4 hk hcs (congrArg Node.root hct)
    hvE hjz' hq hem hbs hFb
  have hRun : ∃ A : State (Fintype.card V),
      WalkInput (Family.params (Reads.atCut r (r.2.key b.signer) j)) q false A ∧
      ∀ l ∈ A.locks, (Family.params (Reads.atCut r (r.2.key b.signer) j)).slot q.time - 1 ≤
          l.slot → (∃ C ∈ q.frame.tree, C.root = l.target.root) →
        NodesComparable r ⟨B.root, .pending⟩ l.target := by
    obtain ⟨A, hOwn, -, -, hsl, -, -, -, hWI, -, -, -, -, -, -, -, -, -, -, hlocks, -⟩ :=
      walkInput_of_head_cast_locks_own hv hq hem hvh
    refine ⟨A, hWI, fun l hl hls _ => ?_⟩
    have hst := hsl.symm.trans hbs
    refine castLocks_comparable hv hclean.2 hFs hjl hvh hq hem hbs (emitted_signer_key hv hq hem) IH
      (fun q' hq' hk hlo => ?_) hlocks hOwn l hl (by omega)
    have hq'l := optimistic_slot_le_cast hv hq hem hq' hk
    refine (committeeHonestHalf_iff.mp hFs) q'.slot hlo ?_
    have hle : ((q'.slot : Nat) : Int) ≤ ((B.slot + 1 : Nat) : Int) := by
      exact_mod_cast (by omega : q'.slot ≤ B.slot + 1)
    have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
    change 4 * r.1.ΔAC * (B.slot : Int) + 5 * r.1.ΔAC ≤ z at h5
    push_cast at this
    linarith only [this, h5, hΔ, hD.2.2.2.2.2]
  exact nextCast_above hv hclean.2 hD hF hK hBH hs hg hf hk hkz hcs.ge (congrArg Node.root hct)
    (fun c k hc _ _ hcs => by rw [hcasts c k hc hcs]) hjl hvh hq hem hbs hbHeld hlines
    (fun c k hc hcs _ => by rw [hcasts c k hc hcs])
    (fun hbF => nextCast_ready hv hclean.2 hD hBH hg4 hk hcs (congrArg Node.root hct) hvE hjz'
      hq hem hbs hFb hbHeld fun st hf hlo hhi => by
        obtain ⟨st₀, hr₀, -, hf₀, hlo₀, -, hFF₀, hanc₀, -⟩ := Family.castStore_in_cut hq hem
        have hb₀ : st₀.Anc st₀.F B := hanc₀ _ (Goldilocks.Store.cache_invariants _ _ _ st₀ hr₀).1
          _ (hlo₀ hbHeld) (hFF₀.trans hbF)
        have hbq : eraseBlock B ∈ q.frame.tree := by rw [hf₀]; exact ⟨B, ⟨hlo₀ hbHeld, hb₀⟩, rfl⟩
        rw [hf] at hbq
        obtain ⟨X, ⟨hX, hFX⟩, hXe⟩ := hbq
        have hinj := (Goldilocks.Store.accepted_tree _ _ _ _
          (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key b.signer) (j + 1))).1).2.1.1
        obtain rfl : X = B := hinj (hhi hX) (hhi (hlo hbHeld)) (root_of_erase hXe)
        exact hFX) hRun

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

/-- **Named input: a reader's floor at the next regular deadline is below the opening.** At a
cut at time `T = ts(B.slot + 1) + 6Δ = ts(B.slot + 2) + 2Δ` (the regular call confirming the
slot after the opening's, within `z`), a reader ready at `T` has its finalized block below `B`
(or at it). The opening carry uses it so that this call's tally counts the honest HEADs
extending the opening (`regular_read_supports_honest_cast`). -/
def OpeningFloorBelow (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) (z : Time) :
    Prop :=
  ∀ y j, j ≤ r.2.events.length → r.2.cutTime j = slotStart r (B.slot + 1) + 6 * r.1.ΔAC →
    r.2.cutTime j ≤ z → ReadyRead ep r y (r.2.cutTime j) →
    Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B

theorem openingFloorBelow_iff {B : Beacon (Fintype.card V)} {z : Time} :
    OpeningFloorBelow r B z ↔
    ∀ y j, j ≤ r.2.events.length → r.2.cutTime j = slotStart r (B.slot + 1) + 6 * r.1.ΔAC →
      r.2.cutTime j ≤ z → ReadyRead ep r y (r.2.cutTime j) →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B := Iff.rfl

/-- At the next regular call, directional second-slot HEADs suffice to bound the reader's floor.
All counted ballots before that cut are in the opening, its first two successors, or an earlier
slot handled by joint carry. A strict descendant of the opening cannot yet have finalized. -/
theorem openingFloorBelow_of_second {g aR z : Time} {i : Nat}
    (hclean : CleanRun r) {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) (unanimous : OpeningHeadUnanimous r B z)
    (second : ∀ b j, EmittedAt r b j → b.slot = B.slot + 2 → r.2.cutTime (j + 1) ≤ z →
      RunExtends r ⟨B.root, .pending⟩ b.target) : OpeningFloorBelow r B z := by
  refine openingFloorBelow_iff.mpr fun y j hj ht hjz ready => ?_
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hh : HealthyRun r g := ⟨hclean, ⟨avail, hAdm⟩, hD.2.2.1⟩
  have htime := proposed_evtTime hB.1
  have hg₀ : max g 0 ≤ slotStart r B.slot := by linarith only [margin, htime, hΔ]
  have hs := proposed_slot_pos hB.1
  have hBH := honestProposal_mem_honestBlocks hv hclean.2 hB hs
  have hminus : slotStart r (B.slot - 1) = slotStart r B.slot - 4 * r.1.ΔAC := by
    have hc : ((B.slot - 1 : Nat) : Int) = (B.slot : Int) - 1 := by omega
    simp only [slotStart, hc, mul_sub, mul_one]
  have hg : g ≤ slotStart r (B.slot - 1) :=
    by linarith only [margin, htime, hminus, le_max_left g 0]
  have hf : slotStart r B.slot + 3 * r.1.ΔAC ≤ z :=
    by linarith only [htime, deadline, hΔ]
  have hcasts c k (hc : EmittedAt r c k) (hcs : c.slot = B.slot) :
      c.target = ⟨B.root, .pending⟩ :=
    final_anchor_casts_of_logged_casts hv (by linarith only [hf, hΔ])
      ((openingHeadUnanimous_iff r B z).mp unanimous) hc hcs
  let _ : Nonempty V := ⟨y⟩
  have hF := committeeHonestHalf_of_healthy_gst hv hh.2.2
    (g_le_floor g _ (by linarith only [hΔ]))
  have hK := jointCarryStep_of_rowSources hv hclean.2 (g := g)
    (fun _ _ _ hdr _ => castRowSources_of_drained hv hclean.2 hdr)
  obtain ⟨c, k, hk, hcs, hct, hkt, hvoted⟩ := final_anchor_seed_cast hh hD hBH hs hg hg₀ hf hcasts
  have hkz : evtTime r k ≤ z := by linarith only [hkt, hf, hΔ]
  obtain ⟨q, hq, he, hHon⟩ := emittedAt_iff.mp hk
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq he
  have coh := heldBlocks_coherent hv hclean.2
  have hTB : T = B := coh.1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hT⟩)
    (honestBlocks_subset_held hBH) (hTr.trans (congrArg Node.root hct))
  subst T
  have hx : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (k + 1)) := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq he
    have : r.2.cutTime (k + 1) = q.time := by simpa only [Model.Run.cutTime, hev] using het
    exact this ▸ hHon
  have hHigh := hHigh_of_drained hv hclean.2 hD hF hK hk hkz hcs.ge hBH (congrArg Node.root hct) hT
  have hBefore : r.2.cutTime j < slotStart r (B.slot + 3) := by
    simp only [slotStart, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, mul_add, mul_one] at ht ⊢
    linarith only [ht, hΔ]
  have hEvents k (hk : k < j) : evtTime r k < slotStart r (B.slot + 3) :=
    (cutTime_le hv (show k + 1 ≤ j by omega) hj).trans_lt hBefore
  have hlines l n (hn : n ≤ j)
      (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n) :
      RootsComparable r l.target.root B.root := by
    refine rootsComparable_high hv hclean.2 hD hBH hF hK hvoted hl (hn.trans hj)
      ((cutTime_le hv hn hj).trans hjz) fun b j' hb _ hj'n hbs X hX hXr => ?_
    have hj' : j' < j := hj'n.trans_le hn
    have hhi : b.slot ≤ B.slot + 2 := emittedAt_slot_le hv hb (hEvents j' hj')
    have hbz := (cutTime_le hv (show j' + 1 ≤ j by omega) hj).trans hjz
    have hbB : RunExtends r ⟨B.root, .pending⟩ b.target := by
      rcases (by omega : b.slot = B.slot ∨ b.slot = B.slot + 1 ∨ b.slot = B.slot + 2) with h | h | h
      · rw [hcasts b j' hb h]; exact ⟨B, hBH, .refl⟩
      · exact opening_heads_next hclean hB margin deadline hD hAdm unanimous b j' hb h hbz
      · exact second b j' hb h hbz
    obtain ⟨W, -, hW⟩ := hbB
    have hinj := coh.1.mono (honestBlocks_subset_held (r := r))
    obtain ⟨X', hX', hX'r, hBX'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, W, ∅⟩) hinj hBH hW
    exact Or.inr (hinj hX' hX (hX'r.trans hXr.symm) ▸ hBX')
  have hA := attSourcedByLock_high hv hclean.2 (resetCut_le_horizon hD)
    (highSourceFloor_of hv hclean.2 hD hF)
  have hy : r.2.point.HonestAt y (r.2.cutTime j) := ready.2.2.1
  rcases voterFinalized_comparable hv hclean.2 hD hA (emittedAt_lt_length hv hk) hx hT hHigh
      hj hy hlines with habove | hbelow
  · obtain ⟨hr, hbd, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)
    have hFm := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
    have hstore := store_anc_of_held_anc coh (habove.mono honestBlocks_subset_held) hFm
    rcases AC.slot_lt_of_store_anc hbd hstore with heq | hlt
    · rw [← heq]; exact .refl
    have hslot := (AC.lockSlot_iff.mp (Family.lockSlot_atCut r hv y hj (B.slot + 2)
      fun k hk e he _ _ => by rw [← Family.evtTime_of he]; exact hEvents k hk)).1
    rcases store_F_slot hr with hgen | ⟨Y, hY, hFY⟩
    · have htrees := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2
      have heq := htrees.1.1 hFm htrees.2.1 hgen
      rw [heq] at hlt
      exact (Nat.not_lt_zero _ hlt).elim
    · have := hslot Y hY
      omega
  · exact hbelow

private theorem two_card_sdiff_lt {α : Type} [DecidableEq α] {P H : Finset α} (h : H ⊆ P)
    (hc : P.card < 2 * H.card) : 2 * (P \ H).card < P.card := by
  have := Finset.card_sdiff_add_card_inter P H
  rw [Finset.inter_eq_right.mpr h] at this
  omega

private theorem root_of_support {n s : Nat} {A : State n} {Φ : Frame n}
    {a : HeadVote n} {cut : Goldilocks.AC.ETime} (ha : a ∈ (A.headView Φ s cut).support) :
    ∃ B ∈ Φ.tree, B.root = a.target.root := by
  classical
  unfold State.headView Pool.read at ha
  have ht := (Finset.mem_filter.mp ha).2
  unfold State.headStamp at ht
  split at ht
  · rename_i h
    obtain ⟨B, hB, hr, _, _⟩ := h
    exact ⟨B, hB, hr⟩
  · exact (not_top_lt ht).elim

private theorem anc_of_runExtends_op (hclean : CleanRun r) {X : Beacon (Fintype.card V)}
    (hX : X ∈ HonestBlocks r) {x y : Node} (hxr : X.root = x.root) (h : RunExtends r x y) :
    ∃ Y ∈ HonestBlocks r, Y.root = y.root ∧ Goldilocks.Anc (HonestBlocks r) X Y := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hclean.1 hclean.2).1.mono honestBlocks_subset_held
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp h
  have hxe : x = ⟨X.root, x.status⟩ := by
    cases x; simp only [Node.mk.injEq, and_true]; exact hxr.symm
  rw [hxe] at hE
  exact anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hX hE

private theorem resetCut_le_of_isReset {g a : Time} (h : IsReset r g a) : resetCut r g ≤ a := by
  obtain ⟨y, i, att, hy, signed, height, time⟩ := h.1
  by_contra! hle
  have ht := time ▸ hle.le
  rw [max_eq_left ht] at hy
  have hh := signed_height_le_at_resetCut hy signed ht
  omega

/-- A node honest at the horizon is ready at a drained slot's regular deadline. -/
private theorem readyRead_regular_of_drained {g aR z : Time} {u s : Nat}
    (hD : DrainedAt ep r g aR u z) (hus : u ≤ s) {y : V}
    (hy : r.2.point.HonestAt y r.2.horizon)
    (hTH : slotStart r s + 6 * r.1.ΔAC ≤ r.2.horizon) :
    ReadyRead ep r y (slotStart r s + 6 * r.1.ΔAC) := by
  have hΔ := r.1.ΔAC_pos
  have hcatch := batch_catchStart_of_drain (resetCut_le_of_isReset hD.2.2.2.1.2.1)
    (hD.2.2.2.2.1.trans hus)
  have h0 : (0 : Time) ≤ slotStart r s + 6 * r.1.ΔAC := by
    have : (0 : Time) ≤ slotStart r s :=
      mul_nonneg (mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg s)
    linarith only [this, hΔ]
  have hon : ∀ t, t ≤ r.2.horizon → r.2.point.HonestAt y t :=
    fun t ht hf => hy (r.2.point.faultyAt_mono ht hf)
  exact ⟨h0, hTH, hon _ hTH, fun t ht htT => hD.2.2.1.2.1.2 y t (hcatch.trans ht)
    (htT.trans hTH) (hon t (htT.trans hTH))⟩

/-- Some seat of a slot inside the healthy window is honest at the horizon. -/
private theorem exists_horizon_honest {g : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hv : (epbsSystem ep V).Valid r) [Nonempty V] {s : Nat}
    (hg : max g 0 ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) (hz : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon) :
    ∃ y : V, r.2.point.HonestAt y r.2.horizon := by
  classical
  have hcard := hv.selValid (.c1 s)
  change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at hcard
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hcard]; exact lt_min ep.headSeats_pos Fintype.card_pos)
  have hmaj := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hH hg hz) hne
  by_contra hn
  push Not at hn
  have hf : ((r.2.sel (.c1 s)).filter
      fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) = r.2.sel (.c1 s) :=
    Finset.filter_true_of_mem fun k _ => hn (r.2.key k)
  rw [hf] at hmaj
  omega

/-- **The seed of the opening carry: a regular confirmation above the opening at
`T = ts(B.slot + 1) + 6Δ`.** A reader ready at `T` (within `z`) confirms, at its regular call
of slot `B.slot + 1`, a node above `⟨B, PENDING⟩`: the honest seats of slot `B.slot + 1` are a
majority of the tally's participants (`honestReadMajority_of_drained`; their targets are above
the reader's floor by `OpeningFloorBelow` and `opening_heads_next`), each holding one supported
vote above the opening, so the confirmation extends it (`getConfirmation_extends_of_votes`). -/
theorem opening_seed_confirmation (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) (unanimous : OpeningHeadUnanimous r B z)
    (floor : OpeningFloorBelow r B z) {y : V}
    (ready : ReadyRead ep r y (slotStart r (B.slot + 1) + 6 * r.1.ΔAC))
    (hTz : slotStart r (B.slot + 1) + 6 * r.1.ΔAC ≤ z) :
    ∃ e p w, ConfirmedEventAt r y e p w (B.slot + 1) ∧
      evtTime r e = slotStart r (B.slot + 1) + 6 * r.1.ΔAC ∧
      r.2.point.HonestAt y (evtTime r e) ∧ RunExtends r ⟨B.root, .pending⟩ w := by
  classical
  have hv := hclean.1
  have hnc := hclean.2
  have hΔ := r.1.ΔAC_pos
  have healthy := hD.2.2.1
  have htime := proposed_evtTime hB.1
  have hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot := by simpa only [htime] using margin
  have hs := proposed_slot_pos hB.1
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hs
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hnext := opening_heads_next hclean hB margin deadline hD hAdm unanimous
  set s := B.slot + 1 with hsdef
  have hS : slotStart r s = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [hsdef, slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  -- the reader's regular call at `T`
  obtain ⟨j, e, ℓ, hj, -, -, -, -, hev, -, -, -, -⟩ := batch_regularCall_at_endCut hv ready
  obtain ⟨hslot, hphase⟩ := batch_regularPhase (r := r) y j s
  have hg' : max g 0 ≤ slotStart r s := by rw [hS]; linarith only [hg, hΔ]
  have joined := batch_joined_of_healthy hv healthy hg' ready hev
  have tally := regularTally_mem_talliesAt hv hev joined hslot hphase
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hjT : r.2.cutTime (j + 1) = slotStart r s + 6 * r.1.ΔAC := hj
  have hyj1 : r.2.point.HonestAt y (r.2.cutTime (j + 1)) := hjT ▸ ready.2.2.1
  have hcj1 : HonestCut r y (j + 1) := ⟨Nat.succ_le_of_lt hjl, hyj1⟩
  have hcj : HonestCut r y j := honestCut_of_le hv (Nat.le_succ j) hcj1
  have hFB1 : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F B :=
    openingFloorBelow_iff.mp floor y (j + 1) hcj1.1 hjT (hjT ▸ hTz) (hjT ▸ ready)
  -- every slot-`s` ballot extends the opening, so its target is above the reader's floor
  have hext : ∀ a j', EmittedAt r a j' → a.slot = s →
      RunExtends r ⟨B.root, .pending⟩ a.target := fun a j' ha has => by
    have h := (emittedAt_time hv ha).2
    rw [has] at h
    refine hnext a j' ha has (h.trans ?_)
    change 4 * r.1.ΔAC * (s : Int) + r.1.ΔAC ≤ z
    change slotStart r s + 6 * r.1.ΔAC ≤ z at hTz
    change 4 * r.1.ΔAC * (s : Int) + 6 * r.1.ΔAC ≤ z at hTz
    linarith only [hTz, hΔ]
  have hAbove : ∀ a j', EmittedAt r a j' → a.slot = s → ∀ D ∈ HonestBlocks r,
      D.root = a.target.root → Goldilocks.Anc (HonestBlocks r) B D := by
    intro a j' ha has D hD hDr
    obtain ⟨D', hD', hD'r, hBD'⟩ := anc_of_runExtends_op hclean hBH rfl (hext a j' ha has)
    obtain rfl : D' = D := hinj hD' hD (hD'r.trans hDr.symm)
    exact hBD'
  have hgprev : g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) := by
    rw [show s - 1 = B.slot by omega]
    change g ≤ slotStart r B.slot
    linarith only [hg, le_max_left g 0, hΔ]
  have hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z := by
    change slotStart r s + 6 * r.1.ΔAC ≤ z at hTz
    change 4 * r.1.ΔAC * (s : Int) + 6 * r.1.ΔAC ≤ z at hTz
    linarith only [hTz, hΔ]
  obtain ⟨H, hHP, hHc, hHv⟩ := honestReadMajority_iff.mp (honestReadMajority_of_drained hv hnc hD)
    y j _ s hjl hyj1 tally rfl rfl (by omega) hgprev hdz
    (fun a j' ha has D hD hDr => hFB1.trans (hAbove a j' ha has D hD hDr))
    (fun a j' ha _ D hD hDr =>
      honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) a j' ha D hD hDr)
  -- the tally's frame: the erased frame of the reader's store before the call
  set st := (Reads.atCut r y j).node.fg with hst
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  have hsub : st.tree ⊆ HonestBlocks r := store_subset_honestBlocks hv hcj.1 hcj.2
  obtain ⟨finite, root, -, -, -⟩ := Family.frame_wellFormed_atCut r y j
  -- some honest vote's target is in the frame; hence so is the opening
  obtain ⟨k₀, hk₀⟩ : H.Nonempty := Finset.card_pos.mp (by
    have := Finset.card_le_card hHP; omega)
  obtain ⟨a₀, -, -, has₀, hsup₀, -, j₀, -, ha₀⟩ := hHv k₀ hk₀
  obtain ⟨_, ⟨D₀, ⟨hD₀, hFD₀⟩, rfl⟩, hD₀r⟩ := root_of_support hsup₀
  have hBD₀ := hAbove a₀ j₀ ha₀ has₀ D₀ (hsub hD₀) hD₀r
  have hBst : st.Anc B D₀ :=
    store_anc_of_held_anc hcoh (Goldilocks.Anc.mono honestBlocks_subset_held hBD₀) hD₀
  have hBmem : B ∈ st.tree := Family.anc_stored hv y le_rfl hD₀ hBst
  have hFF : Goldilocks.Anc (HonestBlocks r) st.F (Reads.atCut r y (j + 1)).node.fg.F :=
    Goldilocks.Anc.mono (store_subset_honestBlocks hv hcj1.1 hcj1.2)
      (Family.F_anc_le hv y (Nat.le_succ j))
  have hFB : st.Anc st.F B :=
    store_anc_of_held_anc hcoh (Goldilocks.Anc.mono honestBlocks_subset_held (hFF.trans hFB1)) hBmem
  have hxΦ : ∃ X ∈ (eraseFrame st.toFrame).tree, X.root = (⟨B.root, .pending⟩ : Node).root :=
    ⟨eraseBlock B, ⟨B, ⟨hBmem, hFB⟩, rfl⟩, rfl⟩
  have hcand : Confirmation.Candidate (eraseFrame st.toFrame) s ⟨B.root, .pending⟩ :=
    ⟨eraseBlock B, ⟨B, ⟨hBmem, hFB⟩, rfl⟩, anc_erase (Goldilocks.Anc.restrict .refl hFB), rfl,
      Or.inl rfl⟩
  -- the honest majority's votes extend the opening in the frame
  obtain ⟨w, hw, hxw⟩ := getConfirmation_extends_of_votes finite root hcand _ H hHP
    (two_card_sdiff_lt hHP hHc) le_rfl
    (fun k hk => by
      obtain ⟨a, ha, hak, has, hsup, hu, j', -, haj⟩ := hHv k hk
      refine ⟨a, ha, hak, hsup, ?_, hu⟩
      exact frame_extends_of_runExtends hinj hr hsub hxΦ (root_of_support hsup)
        (hext a j' haj has))
  obtain ⟨p, e', he', hq'⟩ := (mem_talliesAt_iff hv).mp tally
  obtain ⟨ℓ', hc'⟩ := tallyDelta_ac he' hq'
  refine ⟨j, p, w, confirmedEventAt_iff.mpr
    ⟨e', he', ℓ', hc', Or.inl ⟨_, by rwa [← tallyDelta_eq], rfl, rfl, hw⟩⟩,
    hj, hj ▸ ready.2.2.1, ?_⟩
  exact runExtends_of_honestCut hv hcj (extends_of_erase (fun _ h => h) hxw)

/-- **The opening is carried to every later honest HEAD.** Every honest HEAD of a slot after
the opening's, emitted by `z`, extends `⟨B, PENDING⟩`. The next two slots are
`opening_heads_next` and `opening_heads_second`; later slots are carried
(`carriedOn_confLock_drained`, base `d`) from a regular confirmation at `d + 4Δ` of the
next slot's HEADs, which extends the opening by `getConfirmation_extends_of_votes`. -/
theorem opening_carried (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) (unanimous : OpeningHeadUnanimous r B z) :
    ∀ b j, EmittedAt r b j → B.slot < b.slot → r.2.cutTime (j + 1) ≤ z →
      RunExtends r ⟨B.root, .pending⟩ b.target := by
  intro b j hb hlt hjz
  have hv := hclean.1
  have hnc := hclean.2
  have hΔ := r.1.ΔAC_pos
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  have htime := proposed_evtTime hB.1
  have hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot := by simpa only [htime] using margin
  have hzH : z ≤ r.2.horizon := hD.2.2.2.2.2
  rcases (show b.slot = B.slot + 1 ∨ b.slot = B.slot + 2 ∨ B.slot + 3 ≤ b.slot by omega) with
    h1 | h2 | h3
  · exact opening_heads_next hclean hB margin deadline hD hAdm unanimous b j hb h1 hjz
  · exact opening_heads_second hclean hB margin deadline hD hAdm unanimous b j hb h2 hjz
  -- a later slot: carried from the seed confirmation at `ts(B.slot + 1) + 6Δ`
  have hbt := (emittedAt_time hv hb).1
  have hS3 : slotStart r (B.slot + 1) + 6 * r.1.ΔAC < 4 * r.1.ΔAC * (b.slot : Int) := by
    have hc : ((B.slot + 3 : Nat) : Int) ≤ b.slot := by exact_mod_cast h3
    have := mul_le_mul_of_nonneg_left hc (show (0 : Int) ≤ 4 * r.1.ΔAC by linarith only [hΔ])
    change 4 * r.1.ΔAC * ((B.slot + 1 : Nat) : Int) + 6 * r.1.ΔAC < _
    push_cast at this ⊢
    linarith only [this, hΔ]
  have hTz : slotStart r (B.slot + 1) + 6 * r.1.ΔAC ≤ z := by linarith only [hS3, hbt, hjz]
  obtain ⟨y, hy⟩ := exists_horizon_honest hD.2.2.1 hv (s := B.slot)
    (by change max g 0 ≤ 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC
        change max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (B.slot : Int) at hg
        linarith only [hg, hΔ])
    (by have h1 : slotStart r (B.slot + 1) = 4 * r.1.ΔAC * (B.slot : Int) + 4 * r.1.ΔAC := by
          simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        linarith only [h1, hTz, hzH, hΔ])
  have ready := readyRead_regular_of_drained hD (Nat.le_succ B.slot) hy (hTz.trans hzH)
  obtain ⟨e, p, w, hconf, het, hon, hxw⟩ :=
    opening_seed_confirmation hclean hB margin deadline hD hAdm unanimous
      (openingFloorBelow_of_second hclean hB margin deadline hD hAdm unanimous
        (opening_heads_second hclean hB margin deadline hD hAdm unanimous)) ready hTz
  have hb' : max g 0 + 10 * r.1.ΔAC ≤ slotStart r B.slot + 6 * r.1.ΔAC := by linarith only [hg]
  have hbu : 4 * r.1.ΔAC * B.slot ≤ slotStart r B.slot + 6 * r.1.ΔAC :=
    le_add_of_nonneg_right (by linarith only [hΔ])
  have carried := carriedOn_confLock_drained hv hnc hD hAdm hb' hbu
  have hde : slotStart r B.slot + 6 * r.1.ΔAC < evtTime r e := by
    rw [het]
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith only [hΔ]
  obtain ⟨-, hlater, -⟩ := carriedOn_iff.mp carried y e p w (B.slot + 1) hconf hde (het ▸ hTz) hon
    trivial
  exact runExtends_trans hxw (hlater b j hb (by omega) hjz)

/-! ### `keep`: the records written after the opening -/

/-- **Every confirmation after the opening's deadline is comparable with the opening.** A
confirmation of slot `m` at an honest event strictly after `d` (and by `z`) is below a counted
ballot of slot `m` (`carriedOn_confLock_drained`, base `d`): of a later slot it extends the
opening (`opening_carried`), of the opening slot it is the opening (`OpeningHeadUnanimous`);
an older slot's confirmation is below every opening-slot ballot, hence below the opening. -/
theorem opening_confirmations_comparable (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) (unanimous : OpeningHeadUnanimous r B z) :
    ∀ v e p x m, ConfirmedEventAt r v e p x m → slotStart r B.slot + 6 * r.1.ΔAC < evtTime r e →
      evtTime r e ≤ z → r.2.point.HonestAt v (evtTime r e) →
      CompatibleNodes r ⟨B.root, .pending⟩ x := by
  have hv := hclean.1
  have hnc := hclean.2
  have hΔ := r.1.ΔAC_pos
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  have htime := proposed_evtTime hB.1
  have hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot := by simpa only [htime] using margin
  have hdz : slotStart r B.slot + 6 * r.1.ΔAC ≤ z := by simpa only [htime] using deadline
  have hzH : z ≤ r.2.horizon := hD.2.2.2.2.2
  have healthy := hD.2.2.1
  have hb : max g 0 + 10 * r.1.ΔAC ≤ slotStart r B.slot + 6 * r.1.ΔAC := by linarith only [hg]
  have hbu : 4 * r.1.ΔAC * B.slot ≤ slotStart r B.slot + 6 * r.1.ΔAC :=
    le_add_of_nonneg_right (by linarith only [hΔ])
  have carried := carriedOn_confLock_drained hv hnc hD hAdm hb hbu
  have hcarry := opening_carried hclean hB margin deadline hD hAdm unanimous
  intro v e p x m hconf hde hez hvh
  obtain ⟨⟨c, j, hc, hcs, hcj, hxc⟩, hlater, -⟩ :=
    carriedOn_iff.mp carried v e p x m hconf hde hez hvh trivial
  have hjz : evtTime r j ≤ z := hcj.trans hez
  rcases lt_trichotomy m B.slot with hlt | heq | hgt
  · -- an honest seat of the opening slot casts the opening
    have hs : 1 ≤ B.slot := by
      by_contra h
      have h0 : B.slot = 0 := by omega
      have hg' : max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (B.slot : Int) := hg
      rw [h0] at hg'
      simp only [Nat.cast_zero, mul_zero] at hg'
      linarith only [hg', le_max_right g 0, hΔ]
    have hprev : g ≤ slotStart r (B.slot - 1) := by
      have hslot : ((B.slot - 1 : Nat) : Time) = (B.slot : Time) - 1 := by
        rw [Int.ofNat_sub hs, Int.ofNat_one]
      change g ≤ 4 * r.1.ΔAC * ((B.slot - 1 : Nat) : Time)
      rw [hslot, mul_sub, mul_one]
      change max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (B.slot : Time) at hg
      linarith only [hg, le_max_left g (0 : Time)]
    have hcard := hv.selValid (.c1 B.slot)
    change (r.2.sel (.c1 B.slot)).card = min ep.headSeats (Fintype.card V) at hcard
    have hne : (r.2.sel (.c1 B.slot)).Nonempty := Finset.card_pos.mp (by
      rw [hcard]; exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨r.2.key B.proposer⟩))
    have hmaj := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy healthy (s := B.slot)
      (by change max g 0 ≤ 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC
          change max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (B.slot : Int) at hg
          linarith only [hg, hΔ])
      (by change 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC ≤ r.2.horizon
          change 4 * r.1.ΔAC * (B.slot : Int) + 6 * r.1.ΔAC ≤ z at hdz
          linarith only [hdz, hzH, hΔ])) hne
    obtain ⟨k, hk, hkh⟩ : ∃ k ∈ r.2.sel (.c1 B.slot),
        r.2.point.HonestAt (r.2.key k) r.2.horizon := by
      classical
      by_contra hn
      push Not at hn
      have hf : ((r.2.sel (.c1 B.slot)).filter
          fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) = r.2.sel (.c1 B.slot) :=
        Finset.filter_true_of_mem hn
      rw [hf] at hmaj
      omega
    obtain ⟨ja, ha⟩ := openingCasts_of_unanimous hv healthy hzH hs hprev
      (by linarith only [hdz, hΔ]) ((openingHeadUnanimous_iff r B z).mp unanimous) k hk hkh
    have hat := (emittedAt_time hv ha).2
    have hjaz : r.2.cutTime (ja + 1) ≤ z := by
      change r.2.cutTime (ja + 1) ≤ 4 * r.1.ΔAC * (B.slot : Int) + r.1.ΔAC at hat
      change 4 * r.1.ΔAC * (B.slot : Int) + 6 * r.1.ΔAC ≤ z at hdz
      linarith only [hat, hdz, hΔ]
    exact Or.inr (hlater ⟨k, B.slot, ⟨B.root, .pending⟩⟩ ja ha hlt hjaz)
  · have ht := emitted_opening_target hv unanimous hc (hcs.trans heq) hjz
    exact Or.inr (ht ▸ hxc)
  · exact nodesComparable_iff.mp
      (nodesComparable_of_common hv hnc (hcarry c j hc (hcs ▸ hgt) hjz) hxc)

/-! ### The opening in later confirmed reads, through the raw head -/

/-- **A node below the record or floor stays below the confirmed read** (the argument of
`confirmed_forward_of_comparable_writes` for an arbitrary node `x`): if `x` is below the record
or the floor at cut `j`, every confirmation of the reader in `[j, k)` is comparable with `x`, and
`x` is below the floor or the raw head at `k`, then `x` is below the confirmed read at `k`. -/
theorem node_forward_of_comparable_writes (hclean : CleanRun r) {y : V} {j k : Nat}
    (hjk : j ≤ k) (hk : HonestCut r y k) {x : Node}
    (hs : RunExtends r x (Reads.atCut r y j).node.ac.latestConfirmed ∨
      RunExtends r x ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (hcmp : ∀ i, j ≤ i → i < k → ∀ p w, ConfirmedEvent r y i p w → NodesComparable r x w)
    (head : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      RunExtends r x ⟨Φ.F.root, .pending⟩ ∨ Extends Φ x (headReadAtCut r y k)) :
    RunExtends r x (confirmedReadAtCut r y k) := by
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  let F : Node := ⟨Φ.F.root, .pending⟩
  have hsub : Φ.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks hclean.1 hk.1 hk.2 h.1
  have hF : Φ.F ∈ Φ.tree :=
    ⟨(blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2, .refl⟩
  have lift {a b : Node} (h : Extends Φ a b) : RunExtends r a b :=
    ⟨Φ.F, hsub hF, extends_mono hsub h⟩
  have floor (h : RunExtends r x F) : RunExtends r x (confirmedReadAtCut r y k) :=
    source_extends_confirmed_of_honestCut hclean.1 hk (Or.inl h)
  rcases head with h | hhead
  · exact floor h
  rcases recordOrF_mono_of_compat hclean.1 hclean.2 hjk hk hs hcmp with hrec | hfin
  · have hheadPath : Extends Φ (AC.anchor (Family.params L) L.node.ac Φ L.time)
        (headReadAtCut r y k) := outputHead_extends_anchor hF
    obtain ⟨A, hA, hAr⟩ := AC.anchor_root (sp := Family.params L) (A := L.node.ac) (t := L.time) hF
    have hb := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).2.1
    have hFh : Extends Φ F (headReadAtCut r y k) :=
      (anchored_of_bound (Φ := Φ) (fun C hC => Goldilocks.Anc.restrict .refl hC.2)
        (boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hb C hC.1 P hP.1)
        ⟨A, hA, hAr⟩).trans hheadPath
    rcases recordCover_frame hclean.1 hclean.2 hk (Or.inr hrec)
        (nodesComparable_of_common hclean.1 hclean.2 (lift hhead) (lift hFh))
        (record_held_atCut hclean.1 y k) with h | ⟨hxF, hxrec⟩
    · exact floor h
    classical
    have held := Family.frame_header_retained r y k
    let retained := (L.node.ac.blocks.map Prod.fst).toFinset
    have finite : Φ.tree.Finite := (Finset.finite_toSet retained).subset
      (fun C hC => List.mem_toFinset.mpr (held C hC))
    have root : Set.InjOn (fun C => C.root) Φ.tree := fun C hC D hD h =>
      (Family.retained_headers r y k).2 C (held C hC) D (held D hD) h
    let good := fun n => Extends Φ F n ∧ Extends Φ n L.node.ac.latestConfirmed ∧
      Extends Φ n (headReadAtCut r y k)
    have hx : good x := ⟨hxF, hxrec, hhead⟩
    obtain ⟨m, hm⟩ := Confirmation.deepest_exists finite hx
      (fun _ h => root_of_extends ⟨Φ.F, hF, rfl⟩ h.1)
    have heq : confirmedReadAtCut r y k = m := by
      change (Confirmation.deepest Φ good).getD F = m
      rw [hm]; rfl
    rw [heq]
    exact lift (Confirmation.extends_deepest finite root hm hx
      (extends_total root hhead (Confirmation.deepest_spec hm).1.2.2))
  · exact floor hfin

/-- **The opening is in every later confirmed read** (the third conjunct of
`healed_read_of_healedQ`): a reader ready at `t` with `evtTime i + 6Δ ≤ t ≤ z` confirms above
`⟨B, PENDING⟩`. The reader is ready at `d` (`readyRead_batch_of_drained`), where the opening is
below its record or floor (`healed_opening_batch`); every later confirmation is comparable with
the opening (`opening_confirmations_comparable`); and `head` covers the opening at the read cut
(the shared head-cover input). -/
theorem healed_opening_read (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) (unanimous : OpeningHeadUnanimous r B z)
    (input : ∀ y, ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC) →
      OpeningBatchInput r g z B y)
    (head : ∀ y t, slotStart r B.slot + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
      let k := ((epbsSystem ep V).trace r).endCut t
      let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
      RunExtends r ⟨B.root, .pending⟩ ⟨Φ.F.root, .pending⟩ ∨
        Extends Φ ⟨B.root, .pending⟩ (headReadAtCut r y k)) :
    ∀ y t, evtTime r i + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
      RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y t) := by
  intro y t ht htz ready
  have hv := hclean.1
  have htime := proposed_evtTime hB.1
  have hdt : slotStart r B.slot + 6 * r.1.ΔAC ≤ t := by simpa only [htime] using ht
  let d := slotStart r B.slot + 6 * r.1.ΔAC
  let tr := (epbsSystem ep V).trace r
  have readyD := readyRead_batch_of_drained hD hdt ready
  have prot := healed_opening_batch hclean hB margin deadline hD unanimous input y readyD
  obtain ⟨-, hkr⟩ := ready.readyCut_endCut hv
  obtain ⟨-, hjr⟩ := readyD.readyCut_endCut hv
  have hk : HonestCut r y (tr.endCut t) := ⟨hkr.1, hkr.2.1⟩
  have hj : HonestCut r y (tr.endCut d) := ⟨hjr.1, hjr.2.1⟩
  have hjk : tr.endCut d ≤ tr.endCut t := read_endCut_le hdt
  have hs : RunExtends r ⟨B.root, .pending⟩
        (Reads.atCut r y (tr.endCut d)).node.ac.latestConfirmed ∨ RunExtends r ⟨B.root, .pending⟩
        ⟨(Reads.atCut r y (tr.endCut d)).node.fg.F.root, .pending⟩ := by
    have hread := prot.runExtends_read_of_honest hv hj
    obtain ⟨-, atFloor | belowRecord⟩ := confirmedReadAtCut_record_or_floor r y (tr.endCut d)
    · exact Or.inr (atFloor ▸ hread)
    · exact Or.inl (runExtends_trans hread (runExtends_of_honestCut hv hj belowRecord))
  have hcmp : ∀ e, tr.endCut d ≤ e → e < tr.endCut t → ∀ p w, ConfirmedEvent r y e p w →
      NodesComparable r ⟨B.root, .pending⟩ w := by
    intro e hde het p w hw
    obtain ⟨m, hm⟩ := hw.at
    have hel : e < r.2.events.length := het.trans_le hk.1
    have hdlt : d < evtTime r e := by
      by_contra hn
      exact absurd (event_lt_endCut hel (not_lt.mp hn)) (not_lt.mpr hde)
    have het' : evtTime r e ≤ t := by
      have h1 := cutTime_le hv (show e + 1 ≤ tr.endCut t by omega) hk.1
      exact h1.trans (le_of_eq (ready.readyCut_endCut hv).1)
    have hon : r.2.point.HonestAt y (evtTime r e) := fun hf =>
      hk.2 (r.2.point.faultyAt_mono (het'.trans (ready.readyCut_endCut hv).1.symm.le) hf)
    exact nodesComparable_iff.mpr (opening_confirmations_comparable hclean hB margin deadline
      hD hAdm unanimous y e p w m hm hdlt (het'.trans htz) hon)
  exact node_forward_of_comparable_writes hclean hjk hk hs hcmp (head y t hdt htz ready)

end Consensus.EpbsGoldilocks

end
