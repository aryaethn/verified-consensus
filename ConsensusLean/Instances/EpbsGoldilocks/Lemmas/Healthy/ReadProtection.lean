module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposalReadLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FinalWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastFrameAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HonestCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.AfterReset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SelectionTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.CutBase
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.State
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.ChainRows
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality

-- Keep the final-window assembly beside the native reader relay it invokes.
set_option linter.style.longFile 2400

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

open FGProjection.RunCuts in
/-- Replay an erased batch path in a later raw frame that still holds its start. The
wire header can differ in payment evidence; root uniqueness identifies its raw source. -/
private theorem batchFrame_transport (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {j k : Nat} {x w : Node}
    (hjk : j ≤ k) (hk : k ≤ r.2.events.length)
    (h : Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y j).node)) x w)
    (hx : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x w := by
  let Ψ := Goldilocks.Node.frame (Reads.atCut r y k).node
  have root := (heldBlocks_coherent hv hnc).1
  suffices tr : Extends Ψ x w ∧ ∃ W ∈ Ψ.tree, W.root = w.root from tr.1
  induction h with
  | refl => exact ⟨.refl, hx⟩
  | tail _ he ih =>
    obtain ⟨path, C, hC, hCr⟩ := ih
    obtain ⟨_, ⟨D, hD, rfl⟩, hDr, he⟩ := he
    have eq := root (mem_heldBlocks.mpr ⟨y, j, hD.1⟩) (mem_heldBlocks.mpr ⟨y, k, hC.1⟩)
      (hDr.trans hCr.symm)
    subst D
    rcases he with he | ⟨hp, _, ⟨E, hE, rfl⟩, hEr, hbind⟩
    · exact ⟨path.tail ⟨C, hC, hCr, Or.inl he⟩, C, hC, he.2.1.symm⟩
    · have hEt := store_tree_mono_le hjk hk hE.1
      have hEw : E ∈ Ψ.tree := ⟨hEt, hC.2.tail ⟨hC.1, hEt, hbind.1⟩⟩
      exact ⟨path.tail ⟨C, hC, hCr, Or.inr ⟨hp, E, hEw, hEr, hbind⟩⟩, E, hEw, hEr⟩

/-- A prefix is protected either by a finalized floor that covers it in the run
(even after pruning), or by the record and live anchor in the current frame.
Keep the status of the protected node, including when it comes from an earlier read. -/
def ProtectedPrefixAt (r : (epbsSystem ep V).Run) (y : V) (k : Nat) (x : Node) : Prop :=
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  let floor : Node := ⟨Φ.F.root, .pending⟩
  RunExtends r x floor ∨
    (Extends Φ floor x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
      Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time))

theorem protectedPrefixAt_iff {y : V} {k : Nat} {x : Node} : ProtectedPrefixAt r y k x ↔
    RunExtends r x ⟨(Goldilocks.Node.frame (Reads.atCut r y k).node).F.root, .pending⟩ ∨
      (Extends (Goldilocks.Node.frame (Reads.atCut r y k).node)
          ⟨(Goldilocks.Node.frame (Reads.atCut r y k).node).F.root, .pending⟩ x ∧
        Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x
          (Reads.atCut r y k).node.ac.latestConfirmed ∧
        Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x
          (AC.anchor (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
            (Goldilocks.Node.frame (Reads.atCut r y k).node) (Reads.atCut r y k).time)) :=
  Iff.rfl

/-- The exact read is either the finalized floor or a node below the current
record. Even when the record is absent from the frame, the read extends the floor. -/
theorem confirmedReadAtCut_record_or_floor (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let floor : Node := ⟨Φ.F.root, .pending⟩
    let tip := confirmedReadAtCut r y k
    Extends Φ floor tip ∧ (tip = floor ∨ Extends Φ tip L.node.ac.latestConfirmed) := by
  classical
  dsimp only [confirmedReadAtCut, AC.refinedTip, Confirmation.deepest]
  split
  · rename_i hgood
    exact ⟨hgood.choose_spec.1.1, Or.inr hgood.choose_spec.1.2.1⟩
  · exact ⟨.refl, Or.inl rfl⟩

/-- Read protection implies ancestry of the exact refined output. The floor
arm uses run ancestry because the protected node need not still be local. -/
theorem ProtectedPrefixAt.runExtends_read {y : V} {k : Nat} {x : Node}
    (h : ProtectedPrefixAt r y k x)
    (floorPresent : let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node; Φ.F ∈ Φ.tree)
    (lift : ∀ {a b : Node}, Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) a b →
      RunExtends r a b) : RunExtends r x (confirmedReadAtCut r y k) := by
  classical
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  rcases h with ⟨B, hB, hfloor⟩ | ⟨hFx, hRec, hAnchor⟩
  · obtain ⟨_, _, htip⟩ := lift (confirmedReadAtCut_record_or_floor r y k).1
    exact ⟨B, hB, hfloor.trans htip⟩
  · have held := Family.frame_header_retained r y k
    let seen := (L.node.ac.blocks.map Prod.fst).toFinset
    have hfinite : Φ.tree.Finite :=
      (Finset.finite_toSet seen).subset (fun C hC => List.mem_toFinset.mpr (held C hC))
    have unique := (Family.retained_headers r y k).2
    have hroot : Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) Φ.tree :=
      fun C hC D hD he => unique C (held C hC) D (held D hD) he
    exact lift (extends_refinedTip_of_record_and_anchor hfinite hroot floorPresent hFx hRec hAnchor)

open Family in
/-- At an honest cut the whole frame embeds in the honest block universe. -/
theorem ProtectedPrefixAt.runExtends_read_of_honest (hv : (epbsSystem ep V).Valid r)
    {y : V} {k : Nat} {x : Node} (hon : HonestCut r y k) (p : ProtectedPrefixAt r y k x) :
    RunExtends r x (confirmedReadAtCut r y k) := by
  let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
  have hF : Φ.F ∈ Φ.tree :=
    ⟨(blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2, .refl⟩
  have sub : Φ.tree ⊆ HonestBlocks r := fun _ h => store_subset_honestBlocks hv hon.1 hon.2 h.1
  exact p.runExtends_read hF (fun h => ⟨Φ.F, sub hF, extends_mono sub h⟩)

/-- A stored unexpired lock protects each domain prefix below its target.
The native lock chain makes its live target comparable with the other live locks. -/
private theorem anchor_extends_of_lock {y : V} {k : Nat} {x : Node} {l : Lock}
    (h : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      let sp := Family.params L
      AC.domain sp L.node.ac Φ Φ.tree x ∧ l ∈ L.node.ac.locks ∧ sp.slot L.time ≤ l.expiry ∧
      Extends Φ x l.target ∧ (∃ B ∈ Φ.tree, B.root = l.target.root)) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time) := by
  classical
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  obtain ⟨hdom, hmem, hexp, hxl, hr⟩ := h
  have held := Family.frame_header_retained r y k
  let seen := (L.node.ac.blocks.map Prod.fst).toFinset
  have hfinite : Φ.tree.Finite :=
    (Finset.finite_toSet seen).subset (fun C hC => List.mem_toFinset.mpr (held C hC))
  have unique := (Family.retained_headers r y k).2
  have hroot : Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) Φ.tree :=
    fun C hC D hD he => unique C (held C hC) D (held D hD) he
  have chain : AC.LockChain Φ L.node.ac := by
    let sp := Family.params L
    have hc := (AC.locksComparable_iff (sp := sp)).mp
      ((AC.lockChain_iff (sp := sp)).mp (Family.frame_wellFormed_atCut r y k).2.2.2.2)
    apply (AC.lockChain_iff (sp := sp)).mpr
    apply (AC.locksComparable_iff (sp := sp)).mpr
    intro l₁ h₁ l₂ h₂ r₁ r₂
    have erased {z : Node} : (∃ B ∈ Φ.tree, B.root = z.root) →
        ∃ B ∈ (eraseFrame Φ).tree, B.root = z.root := by
      rintro ⟨B, hB, hBr⟩
      exact ⟨eraseBlock B, ⟨B, hB, rfl⟩, hBr⟩
    exact (hc l₁ h₁ l₂ h₂ (erased r₁) (erased r₂)).imp
      (extends_of_erase fun _ h => h) (extends_of_erase fun _ h => h)
  obtain ⟨a, ha, _, _, _, hxa⟩ := AC.exists_live hfinite hroot hmem hexp hr hdom hxl
  exact hxa.trans (AC.live_le_anchor hfinite hroot (AC.live_comparable_of_chain hroot chain) ha)

/-- When the floor has not covered the prefix, a stored unexpired lock over it
supplies the anchor part of protection. -/
theorem protectedPrefixAt_of_lock {y : V} {k : Nat} {x : Node} {l : Lock}
    (h : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      let sp := Family.params L
      Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
      AC.domain sp L.node.ac Φ Φ.tree x ∧ l ∈ L.node.ac.locks ∧ sp.slot L.time ≤ l.expiry ∧
      Extends Φ x l.target ∧ (∃ B ∈ Φ.tree, B.root = l.target.root)) :
    ProtectedPrefixAt r y k x :=
  Or.inr ⟨h.1, h.2.1, anchor_extends_of_lock (l := l) h.2.2⟩

private theorem emittedAt_target_of_unanimous (hv : (epbsSystem ep V).Valid r)
    {z : Time} {s j : Nat} {x : Node} {a : HeadVote (Fintype.card V)}
    (he : EmittedAt r a j) (hslot : a.slot = s) (ht : evtTime r j ≤ z)
    (unanimous : ∀ v i e ℓ em b, r.2.point.HonestAt v (evtTime r i) →
      e ∈ eventLog r v i → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head b →
      b.slot = s → evtTime r i ≤ z → b.target = x) : a.target = x := by
  obtain ⟨q, hq, hhead, hhon⟩ := emittedAt_iff.mp he
  obtain ⟨⟨e, he', ℓ, hcut, em, hem, hmsg⟩, -⟩ := Family.mem_talliesAt hv hq hhead
  obtain ⟨ev, hev, hqtime⟩ := cast_event r hv hq hhead
  have hclock : evtTime r j = q.time := by simpa [evtTime, Model.Run.cutTime, hev] using hqtime
  exact unanimous _ _ _ _ _ _ (hclock.symm ▸ hhon) he' hcut hem hmsg hslot ht

/-- Turn unanimity of the actual honest casts into one opening ballot per honest seat. -/
theorem openingCasts_of_unanimous (hv : (epbsSystem ep V).Valid r)
    {g z : Time} {B : Beacon (Fintype.card V)}
    (healthy : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hzH : z ≤ r.2.horizon) (hs : 1 ≤ B.slot) (hg : g ≤ slotStart r (B.slot - 1))
    (hz : slotStart r B.slot + 3 * r.1.ΔAC ≤ z)
    (unanimous : ∀ x j e ℓ em a, r.2.point.HonestAt x (evtTime r j) →
      e ∈ eventLog r x j → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head a →
      a.slot = B.slot → evtTime r j ≤ z → a.target = ⟨B.root, .pending⟩) :
    ∀ k ∈ r.2.sel (.c1 B.slot), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ j, EmittedAt r ⟨k, B.slot, ⟨B.root, .pending⟩⟩ j := by
  intro k hk hh
  obtain ⟨a, j, he, hkey, hslot⟩ := honest_seat_casts hv hzH healthy.2.1.2 B.slot hs hg hz k hk hh
  have htime := (emittedAt_time hv he).2
  rw [hslot] at htime
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  change 4 * r.1.ΔAC * (B.slot : Time) + 3 * r.1.ΔAC ≤ z at hz
  have hsent : r.2.cutTime (j + 1) ≤ z := by linarith only [htime, hz, hΔ]
  have htarget := emittedAt_target_of_unanimous hv he hslot hsent unanimous
  have ha : a = ⟨k, B.slot, ⟨B.root, .pending⟩⟩ := by cases a; simp_all
  exact ⟨j, ha ▸ he⟩

/-- Pool credentials and strictly early PENDING entries give the regular input its
threshold without assuming a tally or abstract supporter uniqueness. -/
theorem regularInput_supporters (hv : (epbsSystem ep V).Valid r) {s : Nat} {y : V} {j : Nat}
    {A : State (Fintype.card V)} {Φ : Frame (Fintype.card V)} {B : Beacon (Fintype.card V)}
    (hB : B ∈ Φ.tree) (hs : B.slot = s) (fault : HeadFaultBound ep r s 2 r.2.horizon)
    (backed : ∀ a u, (a, u) ∈ A.heads → ∃ o ∈ r.2.Observed,
      o.msg = .data (.ac (.head a)) ∧ Wire.authentic o (.head a))
    (early : let sp := Family.params (Reads.atCut r y j)
      let cut := sp.ts s + 2 * sp.Δ
      (∃ u < cut, (B, u) ∈ A.blocks) ∧
      ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
        ∃ u < cut, (⟨k, s, ⟨B.root, .pending⟩⟩, u) ∈ A.heads) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ seats H : Finset (Fin (Fintype.card V)), H ⊆ seats ∧ seats.card = sp.committeeSize ∧
      2 * (seats \ H).card < seats.card ∧ (A.headView Φ s ⊤).participants ⊆ seats ∧
      ∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
        a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support ∧
        a.target = ⟨B.root, .pending⟩ ∧ ∀ b ∈ (A.headView Φ s ⊤).held, b.signer = k → b = a := by
  classical
  let sp := Family.params (Reads.atCut r y j)
  let seats := r.2.sel (.c1 s)
  let H := seats.filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  have hf : (seats \ H).map r.2.key.toEmbedding = seats.map r.2.key.toEmbedding ∩
      r.2.point.faultyAt r.2.horizon := by
    ext v
    obtain ⟨k, rfl⟩ := r.2.key.surjective v
    have hH : k ∈ H ↔ k ∈ seats ∧ r.2.point.HonestAt (r.2.key k) r.2.horizon :=
      Finset.mem_filter
    by_cases hk : k ∈ seats <;> simp [hH, EnvPoint.HonestAt, hk]
  have hcount := hv.selValid (.c1 s)
  change seats.card = min ep.headSeats (Fintype.card V) at hcount
  have hrelease (a : HeadVote (Fintype.card V)) (u : Time) (ha : (a, u) ∈ A.heads)
      (hon : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon) :
      ∃ i t o, r.2.SendsAt (r.2.key a.signer) i t ∧ o ∈ r.2.releasesAt i ∧
        o.msg = .data (.ac (.head a)) := by
    obtain ⟨o, ⟨w, i, hi, _, hview⟩, hm, hauth⟩ := backed a u ha
    have ht := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon i hi
    have hsign : r.2.signerOf o = some (r.2.key a.signer) := by
      have h : o.auth = .signed a.signer (.c1 a.slot) := hauth
      simp [Model.Run.signerOf, Model.Obj.signer?, h]
    obtain ⟨l, _, t, hsend, ho⟩ := r.2.signed_seen_released hv hi
      (r.2.viewIdx_closure hview) (fun h => hon (r.2.point.faultyAt_mono ht h)) hsign
    exact ⟨l, t, o, hsend, ho, hm⟩
  refine ⟨seats, H, Finset.filter_subset _ _, hcount.trans (min_comm _ _), ?_, ?_, ?_⟩
  · change 2 * (seats.map r.2.key.toEmbedding ∩ r.2.point.faultyAt r.2.horizon).card <
      (seats.map r.2.key.toEmbedding).card at fault
    rw [← hf, Finset.card_map, Finset.card_map] at fault
    exact fault
  · apply participants_subset_seats hv
    intro a ha
    obtain ⟨u, hu, has⟩ := AC.mem_headView_held (sp := sp) ha
    exact ⟨has, backed a u hu⟩
  · intro k hk
    obtain ⟨hks, hon⟩ := Finset.mem_filter.mp hk
    obtain ⟨⟨v, hvc, hblock⟩, vote⟩ := early
    obtain ⟨u, huc, hu⟩ := vote k hks hon
    let a : HeadVote (Fintype.card V) := ⟨k, s, ⟨B.root, .pending⟩⟩
    refine ⟨a, ?_, rfl, ?_, rfl, ?_⟩
    · unfold State.headView Pool.read
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
      exact ⟨(a, u), ⟨hu, decide_eq_true ⟨rfl, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top u)⟩⟩, rfl⟩
    · exact honest_votes_in_early_view rfl ⟨u, huc, hu⟩
        ⟨B, hB, rfl, hs.le, fun _ => rfl⟩ ⟨B, v, hblock, rfl, hvc⟩ (by intro h; cases h)
    · intro b hb hbk
      obtain ⟨v, hpool, hbs⟩ := AC.mem_headView_held (sp := sp) hb
      obtain ⟨i, t, o, hi, ho, hm⟩ := hrelease b v hpool (hbk.symm ▸ hon)
      obtain ⟨i', t', o', hi', ho', hm'⟩ := hrelease a u hu hon
      rw [hbk] at hi
      exact Family.released_heads_unique r hv hi hi' ho ho' hm hm' hbs

open Family Classical in
/-- The actual regular tally counts a strict majority of all seats for the opening when every
horizon-honest seat casts for it and the reader's floor is still below the opening. -/
private theorem openingTally_supporters (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {y : V} {i s : Nat} {q : Tally (Fintype.card V)} {B : Beacon (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .regular) (hs : q.slot = s)
    (hy : r.2.point.HonestAt y (r.2.cutTime (i + 1)))
    (hg : g ≤ 4 * r.1.ΔAC * s) (hz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z)
    (hFB : ∀ D ∈ HonestBlocks r, D.root = B.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (i + 1)).node.fg.F D)
    (hshape : ∀ D ∈ HonestBlocks r, D.root = B.root → D.slot = s)
    (cast : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ j, EmittedAt r ⟨k, s, ⟨B.root, .pending⟩⟩ j)
    (fault : SeatHonestMajority r s) :
    let seats := r.2.sel (.c1 s)
    ∃ H ⊆ seats, seats.card = (params (Reads.atCut r y i)).committeeSize ∧
      2 * (seats \ H).card < seats.card ∧ q.heads.participants ⊆ seats ∧
      (∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
        a.target = ⟨B.root, .pending⟩ ∧ ∀ b ∈ q.heads.held, b.signer = k → b = a) ∧
      ∀ k ∈ H, ∃ j, EmittedAt r ⟨k, s, ⟨B.root, .pending⟩⟩ j := by
  intro seats
  let H := seats.filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  obtain ⟨hi, -, -, -, A, hreg, -, hpool, -, -⟩ := regular_event hv y hq hk
  have size := hv.selValid (.c1 s)
  change seats.card = min ep.headSeats (Fintype.card V) at size
  have hne : seats.Nonempty := Finset.card_pos.mp (by
    rw [size]; exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  have hf := (seatHonestMajority_iff.mp fault) hne
  have hdiff : seats \ H = seats.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    ext k
    simp only [H, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  refine ⟨H, Finset.filter_subset _ _, size.trans (min_comm _ _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · intro k hk
    obtain ⟨hseat, hhon⟩ := Finset.mem_filter.mp hk
    exact cast k hseat hhon
  · rw [hdiff]; exact hf
  · intro k hpart
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpart
    obtain ⟨u, hu, hbslot⟩ := (AC.regTally_iff.mp hreg).2.2.2.2.1 b hb
    change b.signer ∈ r.2.sel (.c1 s)
    have seated := Compat.seated_iff.mp (Compat.seated_atCut hv y (i + 1))
    exact hbslot.trans hs ▸ seated.2 _ (hpool _ hu)
  intro k hH
  obtain ⟨hseat, hhon⟩ := Finset.mem_filter.mp hH
  let a : HeadVote (Fintype.card V) := ⟨k, s, ⟨B.root, .pending⟩⟩
  obtain ⟨j, he⟩ := cast k hseat hhon
  obtain ⟨p, hp, hem, hph⟩ := emittedAt_iff.mp he
  have hcut : r.2.cutTime (i + 1) ≤ r.2.horizon := by
    change evtTime r i ≤ _
    rw [evtTime_of (List.getElem?_eq_getElem hi)]
    exact (hv.in_horizon _ (List.getElem_mem hi)).2
  have uniq : ∀ b ∈ q.heads.held, b.signer = k → b = a := by
    intro b hb hkey
    obtain ⟨u, hu, hbslot⟩ := (AC.regTally_iff.mp hreg).2.2.2.2.1 b hb
    obtain ⟨l, -, hel⟩ := pool_ballot_emitted hv (i := i + 1) hi (hpool _ hu) (by
      rw [hkey]
      exact fun hf => hhon (r.2.point.faultyAt_mono hcut hf))
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b a l j hel he hkey (hbslot.trans hs)
  rcases regular_read_supports_honest_cast hv hnc hnet hp hem hph rfl hg hq hk hs hy hz hFB
    (fun D hD hr => ⟨(hshape D hD hr).le, fun _ => rfl⟩) with
      ⟨hheld, hsup⟩ | ⟨b, hb, c, hc, hne, -, -, hbk, hck, -, -⟩
  · exact ⟨a, hheld, rfl, hsup, rfl, uniq⟩
  · exact (hne ((uniq b hb hbk).trans (uniq c hc hck).symm)).elim

open Family Classical in
/-- **The regular tally counts a given honest majority for the opening** (as the private
`openingTally_supporters`, for any set `H` of seats, each honest through the horizon and having
cast for `⟨B, PENDING⟩`, in place of every horizon-honest seat casting): each member of `H` has a
unique early supporting HEAD for `⟨B, PENDING⟩` in the tally. -/
theorem openingTally_supporters_of_majority (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {y : V} {i s : Nat} {q : Tally (Fintype.card V)} {B : Beacon (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .regular) (hs : q.slot = s)
    (hy : r.2.point.HonestAt y (r.2.cutTime (i + 1)))
    (hg : g ≤ 4 * r.1.ΔAC * s) (hz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z)
    (hFB : ∀ D ∈ HonestBlocks r, D.root = B.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (i + 1)).node.fg.F D)
    (hshape : ∀ D ∈ HonestBlocks r, D.root = B.root → D.slot = s)
    {H : Finset (Fin (Fintype.card V))} (hH : ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
      ∃ j, EmittedAt r ⟨k, s, ⟨B.root, .pending⟩⟩ j) :
    let seats := r.2.sel (.c1 s)
    seats.card = (params (Reads.atCut r y i)).committeeSize ∧
      q.heads.participants ⊆ seats ∧
      ∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
        a.target = ⟨B.root, .pending⟩ ∧ ∀ b ∈ q.heads.held, b.signer = k → b = a := by
  intro seats
  obtain ⟨hi, -, -, -, A, hreg, -, hpool, -, -⟩ := regular_event hv y hq hk
  have size := hv.selValid (.c1 s)
  change seats.card = min ep.headSeats (Fintype.card V) at size
  refine ⟨size.trans (min_comm _ _), ?_, ?_⟩
  · intro k hpart
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpart
    obtain ⟨u, hu, hbslot⟩ := (AC.regTally_iff.mp hreg).2.2.2.2.1 b hb
    change b.signer ∈ r.2.sel (.c1 s)
    have seated := Compat.seated_iff.mp (Compat.seated_atCut hv y (i + 1))
    exact hbslot.trans hs ▸ seated.2 _ (hpool _ hu)
  intro k hkH
  obtain ⟨hhon, j, he⟩ := hH k hkH
  let a : HeadVote (Fintype.card V) := ⟨k, s, ⟨B.root, .pending⟩⟩
  obtain ⟨p, hp, hem, hph⟩ := emittedAt_iff.mp he
  have hcut : r.2.cutTime (i + 1) ≤ r.2.horizon := by
    change evtTime r i ≤ _
    rw [evtTime_of (List.getElem?_eq_getElem hi)]
    exact (hv.in_horizon _ (List.getElem_mem hi)).2
  have uniq : ∀ b ∈ q.heads.held, b.signer = k → b = a := by
    intro b hb hkey
    obtain ⟨u, hu, hbslot⟩ := (AC.regTally_iff.mp hreg).2.2.2.2.1 b hb
    obtain ⟨l, -, hel⟩ := pool_ballot_emitted hv (i := i + 1) hi (hpool _ hu) (by
      rw [hkey]
      exact fun hf => hhon (r.2.point.faultyAt_mono hcut hf))
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b a l j hel he hkey (hbslot.trans hs)
  rcases regular_read_supports_honest_cast hv hnc hnet hp hem hph rfl hg hq hk hs hy hz hFB
    (fun D hD hr => ⟨(hshape D hD hr).le, fun _ => rfl⟩) with
      ⟨hheld, hsup⟩ | ⟨b, hb, c, hc, hne, -, -, hbk, hck, -, -⟩
  · exact ⟨a, hheld, rfl, hsup, rfl, uniq⟩
  · exact (hne ((uniq b hb hbk).trans (uniq c hc hck).symm)).elim

private theorem regular_confirms_of_majority {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {s : Nat} {t : Time} {b : Node} (finite : Φ.tree.Finite)
    (root : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (candidate : Confirmation.Candidate Φ s b) (hgen : b.root ≠ sp.genesisRoot)
    {seats H : Finset (Fin sp.n)} (sub : H ⊆ seats) (size : seats.card = sp.committeeSize)
    (majority : 2 * (seats \ H).card < seats.card)
    (part : (A.headView Φ s ⊤).participants ⊆ seats)
    (support : ∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
      a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support ∧
      a.target = b ∧ ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a) :
    Confirmation.getConfirmation Φ s {A.headView Φ s ⊤ with support :=
      (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support} = some b ∧
    ((Extends Φ b (AC.anchor sp A Φ t) ∨ Extends Φ (AC.anchor sp A Φ t) b) →
      Extends Φ b (AC.regular sp A Φ t s).latestConfirmed ∧
        (⟨b, s, true, AC.fastExpiry sp A Φ t s⟩ : Lock) ∈ (AC.regular sp A Φ t s).locks) := by
  classical
  let D : Declaration sp.n Node := {A.headView Φ s ⊤ with
    support := (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support}
  have hcard := Finset.card_sdiff_add_card_inter seats H
  rw [Finset.inter_eq_right.mpr sub] at hcard
  have hpart : H ⊆ D.participants := fun k hk => by
    obtain ⟨a, ha, rfl, -⟩ := support k hk
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hseats : D.participants.card ≤ seats.card := Finset.card_le_card part
  have hscore : H.card ≤ D.score (Extends Φ b) :=
    (AC.score_bounds (D := D) seats H part support).1 (.refl : Extends Φ b b)
  have roots : ∀ {p : Node → Prop}, (∀ x, p x → Confirmation.Candidate Φ s x) →
      ∀ x, p x → ∃ B ∈ Φ.tree, B.root = x.root := by
    intro p hp x hx
    obtain ⟨B, hB, -, hr, -⟩ := hp x hx
    exact ⟨B, hB, hr⟩
  let p := fun x => Confirmation.Candidate Φ s x ∧ D.participants.card < 2 * D.score (Extends Φ x)
  have hp : p b := ⟨candidate, by omega⟩
  have hc : Confirmation.getConfirmation Φ s D = some b := by
    apply Confirmation.deepest_eq_of_top finite root hp _ (roots fun _ h => h.1)
    intro x hx
    by_contra hn
    have hscore' : D.score (Extends Φ x) ≤ (D.participants \ H).card :=
      (AC.score_bounds D.participants H (Finset.Subset.refl _) support).2 hn
    have hcard' := Finset.card_sdiff_add_card_inter D.participants H
    rw [Finset.inter_eq_right.mpr hpart] at hcard'
    have h := hx.2
    omega
  refine ⟨hc, fun anchor => ?_⟩
  have veto : ¬ AC.veto sp A Φ t b := fun h => anchor.elim h.1 h.2
  unfold AC.regular
  dsimp only
  rw [hc]
  dsimp only
  simp only [veto, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · unfold AC.record
    split
    · assumption
    · exact .refl
  · apply List.mem_append_left
    apply List.mem_append_left
    rw [Confirmation.deepest_eq_of_top finite root
      ⟨⟨candidate, fun h => hgen (congrArg Node.root h), .refl, veto⟩, by
      rw [← size]; change seats.card ≤ 2 * D.score (Extends Φ b); omega⟩
      (fun x hx => hx.1.2.2.1) (roots fun _ hx => hx.1.1)]
    exact List.mem_singleton_self _

/-- **A regular confirmation of a node with an honest-majority early support** confirms it and,
when it is comparable with the anchor, records it and installs its fast lock of the slot. -/
theorem regularLock_of_majority {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {s : Nat} {t : Time} {b : Node} (finite : Φ.tree.Finite)
    (root : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (candidate : Confirmation.Candidate Φ s b) (hgen : b.root ≠ sp.genesisRoot)
    {seats H : Finset (Fin sp.n)} (sub : H ⊆ seats) (size : seats.card = sp.committeeSize)
    (majority : 2 * (seats \ H).card < seats.card)
    (part : (A.headView Φ s ⊤).participants ⊆ seats)
    (support : ∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
      a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support ∧
      a.target = b ∧ ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a) :
    Confirmation.getConfirmation Φ s {A.headView Φ s ⊤ with support :=
      (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support} = some b ∧
    ((Extends Φ b (AC.anchor sp A Φ t) ∨ Extends Φ (AC.anchor sp A Φ t) b) →
      Extends Φ b (AC.regular sp A Φ t s).latestConfirmed ∧
        (⟨b, s, true, AC.fastExpiry sp A Φ t s⟩ : Lock) ∈ (AC.regular sp A Φ t s).locks) :=
  regular_confirms_of_majority finite root candidate hgen sub size majority part support

private theorem batch_root_of_support {n s : Nat} {A : State n} {Φ : Frame n}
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

/-- Restrict a refined run path to an honest cut whose frame holds both endpoints.
Only blocks between the endpoints must be recovered from the native store. -/
private theorem runPath_in_erasedFrame (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {j : Nat} (hon : HonestCut r y j)
    {x w : Node} {B C : Beacon (Fintype.card V)}
    (hB : B ∈ (Goldilocks.Node.frame (Reads.atCut r y j).node).tree)
    (hC : C ∈ (Goldilocks.Node.frame (Reads.atCut r y j).node).tree)
    (hx : B.root = x.root) (hw : C.root = w.root) (path : RunExtends r x w) :
    Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y j).node)) x w := by
  obtain ⟨F, _, path⟩ := path
  have coh := FGProjection.RunCuts.held_coherent r hv hnc (S := HonestBlocks r)
    honestBlocks_subset_held
  have sub := store_subset_honestBlocks hv hon.1 hon.2
  have localPath : Extends (Goldilocks.Node.frame (Reads.atCut r y j).node) x w := by
    apply extends_transport_between (h := path)
    intro D hD s hxD hDw
    have hxx : x = ⟨B.root, x.status⟩ := by cases x; simp [hx]
    rw [hxx] at hxD
    obtain ⟨E, hE, hEr, hBE⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) coh.1 (sub hB.1) hxD
    rw [coh.1 hE hD hEr] at hBE
    obtain ⟨Z, hZ, hZr, hDZ⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) coh.1 hD hDw
    rw [coh.1 hZ (sub hC.1) (hZr.trans hw.symm)] at hDZ
    have hDC := store_anc_of_honest_anc coh sub hDZ hC.1
    have hDt : D ∈ (Reads.atCut r y j).node.fg.tree := by
      by_cases h : D = C
      · exact h ▸ hC.1
      · exact (hDC.mem h).1
    exact ⟨hDt, hB.2.trans (store_anc_of_honest_anc coh sub hBE hDt)⟩
  clear hw path
  induction localPath with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨A, hA, hr, h | ⟨hp, D, hD, hDr, hb⟩⟩ := step
    · exact ih.tail ⟨eraseBlock A, ⟨A, hA, rfl⟩, hr, Or.inl h⟩
    · exact ih.tail ⟨eraseBlock A, ⟨A, hA, rfl⟩, hr,
        Or.inr ⟨hp, eraseBlock D, ⟨D, hD, rfl⟩, hDr, hb⟩⟩

/-- Separate indexed confirmation evidence before the opening slot, in that slot,
and after it. Optimism is indexed by the event clock, not the selected node's
slot. A next-slot optimistic writer can precede this regular tick, but only
strictly before its deadline, even when its event index is earlier. -/
private theorem batch_optimistic_origin_age (hv : (epbsSystem ep V).Valid r)
    {v : V} {i j s : Nat} (hij : i < j) (hj : j < r.2.events.length)
    (ht : evtTime r j = slotStart r s + 6 * r.1.ΔAC)
    {x : Node} {Φ : Frame (Fintype.card V)} {join : Prop} {veto : Node → Prop}
    {D : Declaration (Fintype.card V) Node}
    (sel : Confirmation.optimisticSelect (Family.params (Reads.atCut r v i))
      Φ (evtTime r i) join veto D = some x) :
    let m := (Family.params (Reads.atCut r v i)).slot (evtTime r i)
    m < s ∨ m = s ∨ (m = s + 1 ∧ evtTime r i < evtTime r j) := by
  intro m
  let sp := Family.params (Reads.atCut r v i)
  have ti : 0 ≤ evtTime r i := by
    have hi := hij.trans hj
    have valid : r.2.ExecutionValid := hv
    simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hi]
    exact (valid.in_horizon _ (List.getElem_mem hi)).1
  have time := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    (i + 1) (j + 1) (by omega) hj
  have hslot : sp.slot (evtTime r j) = s + 1 :=
    ht ▸ (batch_regularPhase (r := r) v i s).1
  have phase : evtTime r j = sp.ts (↑(s + 1 : Nat)) + 2 * sp.Δ := by
    obtain ⟨hs, h⟩ := batch_regularPhase (r := r) v i s
    rw [hs] at h
    exact ht.trans h
  have hm := ProtocolBlocks.slot_mono sp ti (show evtTime r i ≤ evtTime r j from time)
  change m ≤ sp.slot (evtTime r j) at hm
  rw [hslot] at hm
  rcases lt_trichotomy m s with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · have hs : m = s + 1 := by omega
    refine Or.inr (Or.inr ⟨hs, ?_⟩)
    classical
    unfold Confirmation.optimisticSelect at sel
    dsimp only at sel
    split at sel
    · rename_i guard
      rw [phase, ← hs]
      exact guard.2.2
    · cases sel

/-- A regular writer before the opening's deadline read the opening batch or an
earlier one. Unlike optimism, the regular phase reads the previous slot. -/
private theorem batch_regular_origin_age (hv : (epbsSystem ep V).Valid r)
    {v : V} {i j s : Nat} (hij : i < j) (hj : j < r.2.events.length)
    (ht : evtTime r j = slotStart r s + 6 * r.1.ΔAC)
    {e : LogEntry (Family.params (Reads.atCut r v i))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v i)))}
    (replay : ∃ self, (epbsAC (Family.params (Reads.atCut r v i))).step self e.acPre
      ℓ.frame (evtTime r i) ℓ.call = (e.acPost, ℓ.emits))
    {q : Tally (Fintype.card V)}
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (kind : q.kind = .regular) : q.slot < s ∨ q.slot = s := by
  obtain ⟨self, step⟩ := replay
  by_cases restart : ℓ.call = .restart
  · rw [restart] at step
    have same : e.acPost.tallies = e.acPre.tallies := (congrArg (fun u => u.1.tallies) step).symm
    rw [same, Nat.sub_self, List.take_zero] at hq
    cases hq
  obtain ⟨qs, hqs, source⟩ := AC.regular_step e.acPre ℓ.frame (evtTime r i) self ℓ.call restart
  rw [congrArg Prod.fst step] at hqs
  rw [hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hq
  obtain ⟨_, clock, hreg⟩ := source q hq kind
  let sp := Family.params (Reads.atCut r v i)
  have hphase := (AC.regTally_iff.mp hreg).1
  have time : evtTime r i ≤ evtTime r j :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (i + 1) (j + 1) (by omega) hj
  have coeff : 0 < 4 * sp.Δ := Int.mul_pos (by decide) sp.toParams.hΔ
  have mul : 4 * sp.Δ * (q.slot : Int) ≤ 4 * sp.Δ * (s : Int) := by
    rw [ht, ← clock, hphase] at time
    change 4 * sp.Δ * ((q.slot + 1 : Nat) : Int) + 2 * sp.Δ ≤
      4 * sp.Δ * (s : Int) + 6 * sp.Δ at time
    push_cast at time
    linarith only [time]
  exact lt_or_eq_of_le (Int.ofNat_le.mp (le_of_mul_le_mul_left mul coeff))

open Classical in
/-- From the tally of a successful optimistic call, extract an actual emitted supporter
whose target extends the selected node. The committee bound is for that tally's slot. -/
private theorem batch_optimistic_supporter (hv : (epbsSystem ep V).Valid r)
    {v : V} {i : Nat} (hi : i < r.2.events.length) (hon : r.2.point.HonestAt v (evtTime r i))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v i) (kind : q.kind = .optimistic)
    (fault : SeatHonestMajority r q.slot) {w : Node}
    (count : 3 * (Family.params (Reads.atCut r v i)).committeeSize ≤
      4 * (Confirmation.actual q.frame { q.heads with held := q.heads.support } w).card) :
    ∃ k a, EmittedAt r a k ∧ evtTime r k ≤ evtTime r i ∧ a.slot = q.slot ∧
      RunExtends r w a.target := by
  let seats := r.2.sel (.c1 q.slot)
  let bad := seats.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon
  let counted := Confirmation.actual q.frame { q.heads with held := q.heads.support } w
  have size := hv.selValid (.c1 q.slot)
  change seats.card = min ep.headSeats (Fintype.card V) at size
  have hne : seats.Nonempty := Finset.card_pos.mp (by
    rw [size]; exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨v⟩))
  have pool := (AC.optTally_iff.mp (Family.optimistic_event hv v hq kind)).2.2
  have subset : counted ⊆ seats := by
    intro key hk
    obtain ⟨a, ha, rfl, _, _⟩ := Compat.mem_actual hk
    obtain ⟨u, hu, hs⟩ := pool a ha
    change a.signer ∈ r.2.sel (.c1 q.slot)
    exact hs ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv v (i + 1))).2 _ hu
  have half : seats.card ≤ 2 * counted.card := by
    have hs : seats.card = (Family.params (Reads.atCut r v i)).committeeSize :=
      size.trans (min_comm _ _)
    change 3 * (Family.params (Reads.atCut r v i)).committeeSize ≤ 4 * counted.card at count
    rw [← hs] at count
    omega
  have margin : 2 * (seats ∩ bad).card < seats.card := by
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    exact seatHonestMajority_iff.mp fault hne
  obtain ⟨key, hk, good⟩ := Compat.half_quorum_honest subset half margin
  have honest : r.2.point.HonestAt (r.2.key key) r.2.horizon :=
    fun hf => good (Finset.mem_filter.mpr ⟨subset hk, fun hh => hh hf⟩)
  obtain ⟨a, ha, rfl, path, _⟩ := Compat.mem_actual hk
  obtain ⟨u, hu, hs⟩ := pool a ha
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have time := laws.cutTime_le_horizon (i + 1) (Nat.succ_le_of_lt hi)
  obtain ⟨k, hki, hem⟩ := pool_ballot_emitted hv (by omega) hu
    (fun hf => honest (r.2.point.faultyAt_mono time hf))
  exact ⟨k, a, hem, laws.cutTime_mono (k + 1) (i + 1) (by omega) hi, hs,
    runExtends_of_tally hv hi hon hq path⟩

/-- The slot comes from the particular successful call, not from the beacon's
proposal slot or the age of a subsequently retained lock. -/
def ConfirmationAtSlot (r : (epbsSystem ep V).Run) (v : V) (i p m : Nat) (w : Node) : Prop :=
  ∃ e, (eventLog r v i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
    ((∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
      q.kind = .regular ∧ q.slot = m ∧
        Confirmation.getConfirmation q.frame q.slot q.heads = some w) ∨
      let sp := Family.params (Reads.atCut r v i)
      let t := evtTime r i
      let Φ := eraseFrame ℓ.frame
      sp.slot t = m ∧ ∃ U, OptimisticInput e ℓ t U ∧ Confirmation.optimisticSelect sp Φ t
        (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some w)

/-- Compare an older indexed confirmation with the opening through an actual opening cast.
High PENDING sources need only beacon carry; high FULL/EMPTY sources also need status carry.
Low sources are handled by refined carry through the reset seed. -/
private theorem opening_comparable_of_older_confirmation (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g : Time}
    {w x : Node} {a : HeadVote (Fintype.card V)}
    (target : a.target = x)
    (beaconCarry : HighAt r (resetHeight r g) w.root → BallotAbove r w.root a)
    (statusCarry : HighAt r (resetHeight r g) w.root →
      w.status ≠ .pending → BallotAbove r w.root a → RunExtends r w a.target)
    (lowCarry : ¬ HighAt r (resetHeight r g) w.root →
      ∃ seed, RunExtends r w seed ∧ RunExtends r seed x) : CompatibleNodes r x w := by
  classical
  by_cases high : HighAt r (resetHeight r g) w.root
  · have above := beaconCarry high
    have carried : RunExtends r w a.target := by
      by_cases pending : w.status = .pending
      · obtain ⟨R, hR, hRr, T, _, hTr, line⟩ := ballotAbove_iff.mp above
        have path := runExtends_pending_of_anc (honestChildBinds hv hnc) hR line a.target.status
        rw [hRr, hTr, ← pending] at path
        exact path
      · exact statusCarry high pending above
    exact Or.inr (target ▸ carried)
  · obtain ⟨_, lo, above⟩ := lowCarry high
    exact Or.inr (runExtends_trans lo above)

/-- Evidence at the actual next-slot cast: either the finalized floor covers
the opening, or the walk has majority support, domain, and samples for it. -/
def OpeningCastCover (r : (epbsSystem ep V).Run) (s k : Nat) (x : Node)
    (a : HeadVote (Fintype.card V)) : Prop :=
    ∀ (q : Tally (Fintype.card V)),
      q ∈ Reads.talliesAt r (r.2.key a.signer) k → q.emittedHead = some a →
      let sp := Family.params (Reads.atCut r (r.2.key a.signer) k)
      RunExtends r x ⟨q.frame.F.root, .pending⟩ ∨
        ∀ A, WalkInput sp q false A →
          ∃ b ∈ q.frame.tree, x = ⟨b.root, .pending⟩ ∧ b.slot ≤ s ∧
            ∃ (seats H : Finset (Fin sp.n)), H ⊆ seats ∧ 3 * (seats \ H).card < seats.card ∧
              (AC.views sp A q.frame q.time false).participants ⊆ seats ∧
              (∀ m ∈ H, ∃ c ∈ (AC.views sp A q.frame q.time false).held, c.signer = m ∧
                c ∈ (AC.views sp A q.frame q.time false).support ∧ c.target = x ∧
                ∀ c' ∈ (AC.views sp A q.frame q.time false).held, c'.signer = m → c' = c) ∧
              (∀ v d, (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
                some (v, d) → (Extends q.frame x v ∨ Extends q.frame v x) ∧
                  ∀ w, Extends q.frame ⟨q.frame.F.root, .pending⟩ w → Extends q.frame w x → d w) ∧
              ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ x →
                ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
                  (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id

/-- Transfer the opening through the actual HEAD counted by the adjacent optimistic read. -/
theorem opening_extends_adjacent_cast (hv : (epbsSystem ep V).Valid r)
    {s k : Nat} {x : Node} {a : HeadVote (Fintype.card V)} (cast : EmittedAt r a k)
    (slot : a.slot = s + 1) (cover : OpeningCastCover r s k x a) : RunExtends r x a.target := by
  obtain ⟨q, hq, head, honest⟩ := emittedAt_iff.mp cast
  obtain ⟨A, -, clock, -, -, inj, walk, -, -, -, -, ⟨self, e, he, msg⟩, -⟩ :=
    walkInput_of_head_cast r hv hq head
  have frame := deadline_cast_frame_ok hv hq head
  have floor := frame.rooted.1
  have rooted (w : Node) (hw : ∃ B ∈ q.frame.tree, B.root = w.root) :
      Extends q.frame ⟨q.frame.F.root, .pending⟩ w := castFrame_anchored hv hq head hw
  have hi := emittedAt_lt_length hv cast
  have cut : r.2.cutTime (k + 1) = q.time := by
    obtain ⟨ev, hev, ht⟩ := cast_event r hv hq head
    exact (Family.evtTime_of hev).trans ht
  have lift {u v : Node} (path : Extends q.frame u v) : RunExtends r u v :=
    runExtends_of_tally hv hi (cut.symm ▸ honest) hq path
  rcases cover q hq head with below | step
  · exact runExtends_trans below (lift (rooted _ (tryHead_target_root A q.frame q.time
      self floor e he a msg)))
  · obtain ⟨b, hb, rfl, hbs, seats, H, sub, faults, part, votes, walk', ready⟩ :=
      step A walk
    exact lift (AC.tryHead_target_extends frame.finite inj floor hb (by rw [← clock, slot]; omega)
      (rooted _ ⟨b, hb, rfl⟩) seats H sub (by omega) part votes walk' rooted ready self e he a msg)

/-- Inputs for comparing an opening with a particular indexed lock origin.
AC replay and membership of call-local tallies come from the log itself. -/
structure BatchOriginRules (r : (epbsSystem ep V).Run)
    (g z : Time) (j s : Nat) (x w : Node) : Prop where
  older : ∀ v i p m, i < j → r.2.point.HonestAt v (evtTime r i) →
    ConfirmationAtSlot r v i p m w → m < s →
    ∀ k a, EmittedAt r a k → a.slot = s → evtTime r k ≤ z → a.target = x →
    (HighAt r (resetHeight r g) w.root → BallotAbove r w.root a) ∧
    (HighAt r (resetHeight r g) w.root → w.status ≠ .pending →
      BallotAbove r w.root a → RunExtends r w a.target) ∧
    (¬ HighAt r (resetHeight r g) w.root →
      ∃ seed, RunExtends r w seed ∧ RunExtends r seed x)
  optimistic : ∀ v (i p : Nat), i < j → r.2.point.HonestAt v (evtTime r i) →
      ∀ (e : LogEntry (Family.params (Reads.atCut r v i))), (eventLog r v i)[p]? = some e →
      ∀ ℓ, e.cut = .ac ℓ →
      let sp := Family.params (Reads.atCut r v i)
      let t := evtTime r i
      let Φ := eraseFrame ℓ.frame
      let m := sp.slot t
      ∀ U, OptimisticInput e ℓ t U → Confirmation.optimisticSelect sp Φ t
        (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ m ⊤) = some w →
        m = s + 1 → ∀ k a, EmittedAt r a k → a.slot = m → evtTime r k < evtTime r j →
          OpeningCastCover r s k x a

/-- **Opening-comparison inputs for an indexed lock origin, in consumer form.** `older`: an older
origin confirmation `w` is comparable with the opening, given an honest opening cast; `heads`: at an
optimistic origin of slot `s + 1`, every honest slot-`s + 1` cast before the batch extends the
opening. `BatchOriginRules.toHeads` derives them from `BatchOriginRules`. -/
structure BatchOriginRulesHeads (r : (epbsSystem ep V).Run)
    (g z : Time) (j s : Nat) (x w : Node) : Prop where
  older : ∀ v i p m, i < j → r.2.point.HonestAt v (evtTime r i) →
    ConfirmationAtSlot r v i p m w → m < s →
    ∀ k a, EmittedAt r a k → a.slot = s → evtTime r k ≤ z → a.target = x →
    CompatibleNodes r x w
  heads : ∀ v (i p : Nat), i < j → r.2.point.HonestAt v (evtTime r i) →
      ∀ (e : LogEntry (Family.params (Reads.atCut r v i))), (eventLog r v i)[p]? = some e →
      ∀ ℓ, e.cut = .ac ℓ →
      let sp := Family.params (Reads.atCut r v i)
      let t := evtTime r i
      let Φ := eraseFrame ℓ.frame
      let m := sp.slot t
      ∀ U, OptimisticInput e ℓ t U → Confirmation.optimisticSelect sp Φ t
        (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ m ⊤) = some w →
        m = s + 1 → ∀ k a, EmittedAt r a k → a.slot = m → evtTime r k < evtTime r j →
          RunExtends r x a.target

/-- The comparison rules give their consumer form: the older carries make the origin comparable
with the opening (`opening_comparable_of_older_confirmation`), and the adjacent cast cover makes
the cast extend it (`opening_extends_adjacent_cast`). -/
theorem BatchOriginRules.toHeads (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} {j s : Nat} {x w : Node}
    (rules : BatchOriginRules r g z j s x w) : BatchOriginRulesHeads r g z j s x w := by
  refine ⟨fun v i p m hij hon origin age k a cast slot time target => ?_, ?_⟩
  · obtain ⟨beacon, status, low⟩ :=
      rules.older v i p m hij hon origin age k a cast slot time target
    exact opening_comparable_of_older_confirmation (g := g) hv hnc target beacon status low
  · intro v i p hij hon e he ℓ hℓ sp t Φ m U input select h k a emitted slot time
    exact opening_extends_adjacent_cast hv emitted (slot.trans h)
      (rules.optimistic v i p hij hon e he ℓ hℓ U input select h k a emitted slot time)

private theorem BatchOriginRulesHeads.comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {j s : Nat} {x w : Node}
    {q₀ : Tally (Fintype.card V)} (read : RegularRead r y j q₀ s x)
    (ht : evtTime r j = slotStart r s + 6 * r.1.ΔAC) (hw : EventWithin r j w)
    {g z : Time} (net : NetService r g z) (hg : g ≤ slotStart r s)
    (freeze : slotStart r s + 3 * r.1.ΔAC ≤ z) (hz : evtTime r j ≤ z)
    (fault : ∀ m, s ≤ m → m ≤ s + 1 → SeatHonestMajority r m)
    (unanimous : ∀ v i e ℓ em a, r.2.point.HonestAt v (evtTime r i) →
      e ∈ eventLog r v i → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head a →
      a.slot = s → evtTime r i ≤ z → a.target = x)
    {k₀ : Nat} {a₀ : HeadVote (Fintype.card V)} (cast : EmittedAt r a₀ k₀)
    (castSlot : a₀.slot = s) (castTime : evtTime r k₀ ≤ z) (castTarget : a₀.target = x)
    (rules : BatchOriginRulesHeads r g z j s x w) : CompatibleNodes r x w := by
  have hj := (regularRead_iff.mp read).1
  obtain ⟨v, i, p, hij, honest, e, he, ℓ, hℓ, h⟩ := hw
  have older (m : Nat) (origin : ConfirmationAtSlot r v i p m w) (age : m < s) :
      CompatibleNodes r x w := by
    exact rules.older v i p m hij honest origin age k₀ a₀ cast castSlot castTime castTarget
  rcases h with h | h
  · obtain ⟨q, hq, kind, select⟩ := h
    have hRead := (mem_talliesAt_iff hv).mpr ⟨p, e, he, by rwa [tallyDelta_eq]⟩
    rcases batch_regular_origin_age hv hij hj ht
      (eventLog_ac_step r hv (List.mem_of_getElem? he) hℓ) hq kind with old | same
    · exact older q.slot ⟨e, he, ℓ, hℓ, Or.inl ⟨q, hq, kind, rfl, select⟩⟩ old
    · have other : RegularRead r v i q s w := regularRead_iff.mpr
        ⟨hij.trans hj, honest, hRead, kind, same, same ▸ select⟩
      exact nodesComparable_iff.mp (regularReads_comparable_of_relayed hv hnc
        (regularRelayed_of_netService hv net) read other hg freeze)
  · obtain ⟨U, input, select⟩ := h
    let sp := Family.params (Reads.atCut r v i)
    let t := evtTime r i
    let m := sp.slot t
    let Φ := eraseFrame ℓ.frame
    let q : Tally sp.n := ⟨.optimistic, Φ, t, m, U.headView Φ m ⊤, none, none, none⟩
    have hq : q ∈ Reads.talliesAt r v i := (mem_talliesAt_iff hv).mpr
      ⟨p, e, he, by rw [tallyDelta_eq]; exact selection_tally_at_call hv he hℓ input select⟩
    have supporter (hf : SeatHonestMajority r m) :
        ∃ k a, EmittedAt r a k ∧ evtTime r k ≤ evtTime r i ∧ a.slot = m ∧
          RunExtends r w a.target := by
      have count := Confirmation.actual_quorum_of_optimisticSelect (a := w) select .refl
      exact batch_optimistic_supporter hv (hij.trans hj) honest hq rfl hf count
    rcases batch_optimistic_origin_age hv hij hj ht select with h | h | ⟨h, before⟩
    · exact older m ⟨e, he, ℓ, hℓ, Or.inr ⟨rfl, U, input, select⟩⟩ h
    · obtain ⟨k, a, emitted, sent, slot, below⟩ :=
        supporter (by dsimp only [m]; rw [h]; exact fault s le_rfl (Nat.le_succ s))
      have time : evtTime r i ≤ evtTime r j :=
        ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
          (i + 1) (j + 1) (by omega) hj
      have target := emittedAt_target_of_unanimous hv emitted (slot.trans h)
        (sent.trans (time.trans hz)) unanimous
      exact Or.inr (target ▸ below)
    · obtain ⟨k, a, emitted, sent, slot, below⟩ :=
        supporter (by dsimp only [m]; rw [h]; exact fault (s + 1) (Nat.le_succ s) le_rfl)
      exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc
        (rules.heads v i p hij honest e he ℓ hℓ U input select h k a emitted slot
          (sent.trans_lt before)) below)

/-- Compare the opening with the actual regular-call anchor by following a live lock back
to the stored lock and then to its indexed confirmation. The floor needs no origin. -/
private theorem batchAnchor_comparable_of_origins (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {j : Nat} {t : Time} {x : Node}
    (hon : HonestCut r y j) (floor : RunExtends r ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ x)
    {A : State (Fintype.card V)} (origins : ∀ l ∈ A.locks,
      (Family.params (Reads.atCut r y j)).slot t ≤ l.expiry → CompatibleNodes r x l.target) :
    let L := Reads.atCut r y j
    CompatibleNodes r x (AC.anchor (Family.params L) A
      (eraseFrame (Goldilocks.Node.frame L.node)) t) := by
  intro L
  rcases AC.anchor_cases (sp := Family.params L) (A := A)
      (Φ := eraseFrame (Goldilocks.Node.frame L.node)) (t := t) with ha | ⟨l, hl, ha⟩
  · rw [ha]; exact Or.inr floor
  rw [← ha]
  obtain ⟨l₀, h₀, hexp, _, _, _, _, _, hbelow⟩ := AC.mem_live hl
  have hr := runExtends_of_honestCut hv hon (extends_of_erase (fun _ h => h) hbelow)
  rcases origins l₀ h₀ hexp with hxl | hlx
  · exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc hxl hr)
  · exact Or.inr (runExtends_trans hr hlx)

/-- Initialize protection from the regular batch of an opening, with each live lock either given
an origin with the rules in consumer form (`BatchOriginRulesHeads`) or directly comparable with the
opening (only the lock's target matters to the anchor). The votes and old locks are checked in the
logged frame; the fresh lock is made live in the read frame. An already advanced floor requires
neither local witness. -/
theorem protectedPrefixAt_batch_targets {g : Time} {y : V} {i : Nat} {B : Beacon (Fintype.card V)}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    (healthy : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot)
    (ready : ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC))
    {z : Time}
    (input : let s := B.slot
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
          (Family.params (Reads.atCut r y j)).slot t ≤ l.expiry →
          (∃ w, EventWithin r j w ∧ RunExtends r l.target w ∧
            BatchOriginRulesHeads r g z j s x w) ∨ CompatibleNodes r x l.target) ∧
        (B ∈ Ψ.tree ∧ ∀ C ∈ L.node.fg.tree, Ψ.Anc Ψ.F C → Ψ.Anc C B →
          C ∈ Ψ.viableTree L.node.fg.tree)))
    (net : NetService r g z) (deadline : slotStart r B.slot + 6 * r.1.ΔAC ≤ z)
    (hzH : z ≤ r.2.horizon) (proposed : Proposed ep r i B) (opening : B ∈ HonestBlocks r)
    (unanimous : ∀ x j e ℓ em a, r.2.point.HonestAt x (evtTime r j) →
      e ∈ eventLog r x j → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head a →
      a.slot = B.slot → evtTime r j ≤ z → a.target = ⟨B.root, .pending⟩) :
    ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut
      (slotStart r B.slot + 6 * r.1.ΔAC)) ⟨B.root, .pending⟩ := by
  let s := B.slot
  let t := slotStart r s + 6 * r.1.ΔAC
  let k := ((epbsSystem ep V).trace r).endCut t
  let L := Reads.atCut r y k
  rcases input with floor | evidence
  · exact Or.inl floor
  obtain ⟨j, e, ℓ, hj, he, _, hc, htick, hev, hpre, hframe, ht, fields⟩ :=
    batch_regularCall_at_endCut hv ready
  let sp := Family.params (Reads.atCut r y j)
  have hjk : j < k := event_lt_endCut (List.getElem?_eq_some_iff.mp hev).1 hj.le
  have hk : k ≤ r.2.events.length := Nat.findGreatest_le _
  have hon := (ready.readyCut_endCut hv).2.2.1
  let Δ := r.1.ΔAC
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hg' : max g 0 ≤ slotStart r s := by linarith only [hg, hΔ]
  have joined := batch_joined_of_healthy hv healthy hg' ready hev
  obtain ⟨origins, hB, lineViable⟩ := evidence j e ℓ hev hpre hframe hj he hc htick
  let Ψ := Goldilocks.Node.frame L.node
  have viable : B ∈ Ψ.viableTree Ψ.tree := by
    obtain ⟨_, hFB, W, _, hW, hBW⟩ :=
      lineViable B hB.1 (Goldilocks.Anc.restrict .refl hB.2) .refl
    exact ⟨hB, hFB, W, ⟨hW.1, hW.2.1⟩, hW, hBW⟩
  have endFloor := viable.2.1.mono fun _ h => store_subset_honestBlocks hv hk hon h.1
  have hFB := ((Family.F_anc_le hv y (show j + 1 ≤ k by omega)).mono
    (store_subset_honestBlocks hv hk hon)).trans endFloor
  have hgz : g ≤ slotStart r s := (le_max_left g 0).trans hg'
  have hfz : slotStart r s + 3 * Δ ≤ z := by linarith only [deadline, hΔ]
  have hs : 1 ≤ s := by
    by_contra! h
    have hzero : s = 0 := by omega
    change max g 0 + 4 * Δ ≤ slotStart r s at hg
    rw [hzero] at hg
    simp only [slotStart, Nat.cast_zero, mul_zero] at hg
    linarith only [hg, hΔ, le_max_right g (0 : Time)]
  have hprev : g ≤ slotStart r (s - 1) := by
    have hslot : ((s - 1 : Nat) : Time) = (s : Time) - 1 := by
      rw [Int.ofNat_sub hs, Int.ofNat_one]
    change g ≤ 4 * Δ * ((s - 1 : Nat) : Time)
    rw [hslot, mul_sub, mul_one]
    change max g 0 + 4 * Δ ≤ 4 * Δ * (s : Time) at hg
    linarith only [hg, le_max_left g (0 : Time)]
  have cast := openingCasts_of_unanimous hv healthy hzH hs hprev hfz unanimous
  have hkH : r.2.cutTime (j + 1) = t := hj
  have hobs : slotStart r s + Δ ≤ r.2.horizon := by linarith only [ready.2.1, hΔ]
  have hseat := seatHonestMajority_of_healthy healthy (s := s)
    (hg'.trans (le_add_of_nonneg_right hΔ.le)) hobs
  have nextObs : 4 * Δ * ((s + 1 : Nat) : Time) + Δ ≤ r.2.horizon := by
    have hT : 4 * Δ * (s : Time) + 6 * Δ ≤ r.2.horizon := ready.2.1
    push_cast
    linarith only [hT, hΔ]
  have nextGST : max g 0 ≤ 4 * Δ * ((s + 1 : Nat) : Time) + Δ := by
    change max g 0 ≤ 4 * Δ * (s : Time) at hg'
    push_cast
    linarith only [hg', hΔ]
  have seats : ∀ m, s ≤ m → m ≤ s + 1 → SeatHonestMajority r m := by
    intro m hlo hhi
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact hseat
    · obtain rfl : m = s + 1 := by omega
      exact seatHonestMajority_of_healthy healthy nextGST nextObs
  obtain ⟨hslot, hphase⟩ := batch_regularPhase (r := r) y j s
  have tally := regularTally_mem_talliesAt hv hev joined hslot hphase
  have sameOpening D (hD : D ∈ HonestBlocks r) (hr : D.root = B.root) : D = B :=
    (heldBlocks_coherent hv hnc).1
      (honestBlocks_subset_held hD) (honestBlocks_subset_held opening) hr
  obtain ⟨H, subset, size, faults, participants, supporters, casts⟩ := openingTally_supporters
    (s := s) hv hnc net tally rfl rfl (hkH ▸ ready.2.2.1) hgz hfz
      (fun D hD hr => (sameOpening D hD hr).symm ▸ hFB)
      (fun D hD hr => congrArg (fun C => C.slot) (sameOpening D hD hr))
      cast hseat
  have hH : H.Nonempty := Finset.card_pos.mp (by
    have hcard := Finset.card_sdiff_of_subset subset
    omega)
  obtain ⟨m, hm⟩ := hH
  obtain ⟨c, emitted⟩ := casts m hm
  have sent : evtTime r c ≤ z := by
    have time := (emittedAt_time hv emitted).2
    change evtTime r c ≤ slotStart r s + Δ at time
    linarith only [time, hfz, hΔ]
  obtain ⟨a, _, _, hsup, har, _⟩ := supporters m hm
  obtain ⟨D, ⟨C, hC, rfl⟩, hr⟩ := batch_root_of_support hsup
  rw [har] at hr
  have hCeq := (heldBlocks_coherent hv hnc).1
    (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, j, hC.1⟩)
    (honestBlocks_subset_held opening) hr
  subst C
  let Φ := eraseFrame (Goldilocks.Node.frame (Reads.atCut r y j).node)
  have candidate : Confirmation.Candidate Φ s ⟨B.root, .pending⟩ :=
    ⟨eraseBlock B, ⟨B, hC, rfl⟩, anc_erase (Goldilocks.Anc.restrict .refl hC.2), rfl, Or.inl rfl⟩
  have hgen : B.root ≠ sp.genesisRoot := by
    obtain ⟨o, _, item, _, _, hp⟩ := proposed.2
    rw [hp]
    change Wire.taggedRoot ep.genesisRoot (r.2.hash item) ≠ ep.genesisRoot
    unfold Wire.taggedRoot
    split <;> omega
  have held : ∃ C ∈ Ψ.tree, C.root = B.root := ⟨B, viable.1, rfl⟩
  have above : Extends Ψ ⟨Ψ.F.root, .pending⟩ ⟨B.root, .pending⟩ := by
    have hb := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).2.1
    apply anchored_of_bound _ _ held
    · intro C hC
      exact Goldilocks.Anc.restrict .refl hC.2
    · exact boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hb C hC.1 P hP.1
  have joinedPre : AC.joined sp (eraseState e.acPre) t := by
    rw [hpre]
    exact joined
  obtain ⟨locks, record⟩ := fields joinedPre
  obtain ⟨finite, root, floorMem, anchored, _⟩ := Family.frame_wellFormed_atCut r y j
  rw [hframe] at locks record
  have htime := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    j (j + 1) (Nat.le_succ j) (List.getElem?_eq_some_iff.mp hev).1
  have hjhon : HonestCut r y j := ⟨hjk.le.trans hk, fun hf =>
    ready.2.2.1 (r.2.point.faultyAt_mono (htime.trans hj.le) hf)⟩
  have selected := regular_confirms_of_majority (A := eraseState e.acPre) (sp := sp)
    (t := t) finite root candidate hgen subset size faults
      (by rw [hpre]; exact participants) (by rw [hpre]; exact supporters)
  have ⟨_, read⟩ : ∃ q, RegularRead r y j q s ⟨B.root, .pending⟩ := by
    refine ⟨_, regularRead_iff.mpr
      ⟨(List.getElem?_eq_some_iff.mp hev).1, hkH ▸ ready.2.2.1, tally, rfl, rfl, ?_⟩⟩
    have result := selected.1
    rw [hpre] at result
    exact result
  have preFloor := anchored ⟨B.root, .pending⟩ ⟨eraseBlock B, ⟨B, hC, rfl⟩, rfl⟩
  have anchor := batchAnchor_comparable_of_origins (t := t) hv hnc hjhon
    (runExtends_of_honestCut hv hjhon (extends_of_erase (fun _ h => h) preFloor))
    (A := eraseState e.acPre) (fun l hl hexp => by
      rcases origins l (by rw [hpre] at hl; exact hl) hexp with ⟨w, hw, hLw, rules⟩ | hcmp
      · have hcmp := BatchOriginRulesHeads.comparable hv hnc read hj hw net hgz hfz
          (hj.trans_le deadline) seats unanimous emitted rfl sent rfl rules
        rcases hcmp with hxw | hwx
        · exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc hxw hLw)
        · exact Or.inr (runExtends_trans hLw hwx)
      · exact hcmp)
  obtain ⟨_, ⟨D, hD, rfl⟩, hDr⟩ :=
    AC.anchor_root (A := eraseState e.acPre) (t := t) floorMem
  have hcomp := anchor.imp (runPath_in_erasedFrame hv hnc hjhon hC hD rfl hDr)
    (runPath_in_erasedFrame hv hnc hjhon hD hC hDr rfl)
  obtain ⟨written, lock⟩ := selected.2 hcomp
  have hr := batchFrame_transport hv hnc hjk.le hk written held
  have hslot := (batch_regularPhase (r := r) y k s).1
  have hexp := AC.slot_le_fastExpiry (sp := sp) (A := eraseState e.acPre)
    (Φ := eraseFrame (Goldilocks.Node.frame (Reads.atCut r y j).node)) (t := t) (s := s) (by
      rw [(batch_regularPhase (r := r) y j s).1]; omega)
  refine protectedPrefixAt_of_lock ⟨above, record.symm ▸ hr, ⟨B, viable, rfl, Or.inl rfl⟩,
    locks.symm ▸ lock, ?_, .refl, held⟩
  change (Family.params L).slot L.time ≤ _
  rw [ht, hslot]
  exact (batch_regularPhase (r := r) y j s).1 ▸ hexp

/-- Initialize protection from the regular batch of an opening, with the origin rules in
consumer form (`BatchOriginRulesHeads`; `protectedPrefixAt_batch_targets`). -/
theorem protectedPrefixAt_batch_heads {g : Time} {y : V} {i : Nat} {B : Beacon (Fintype.card V)}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    (healthy : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot)
    (ready : ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC))
    {z : Time}
    (input : let s := B.slot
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
          (Family.params (Reads.atCut r y j)).slot t ≤ l.expiry →
          ∃ w, EventWithin r j w ∧ RunExtends r l.target w ∧
            BatchOriginRulesHeads r g z j s x w) ∧
        (B ∈ Ψ.tree ∧ ∀ C ∈ L.node.fg.tree, Ψ.Anc Ψ.F C → Ψ.Anc C B →
          C ∈ Ψ.viableTree L.node.fg.tree)))
    (net : NetService r g z) (deadline : slotStart r B.slot + 6 * r.1.ΔAC ≤ z)
    (hzH : z ≤ r.2.horizon) (proposed : Proposed ep r i B) (opening : B ∈ HonestBlocks r)
    (unanimous : ∀ x j e ℓ em a, r.2.point.HonestAt x (evtTime r j) →
      e ∈ eventLog r x j → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head a →
      a.slot = B.slot → evtTime r j ≤ z → a.target = ⟨B.root, .pending⟩) :
    ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut
      (slotStart r B.slot + 6 * r.1.ΔAC)) ⟨B.root, .pending⟩ :=
  protectedPrefixAt_batch_targets hv hnc healthy hg ready
    (input.imp id fun h j e ℓ h1 h2 h3 h4 h5 h6 h7 =>
      ⟨fun l hl hexp => Or.inl ((h j e ℓ h1 h2 h3 h4 h5 h6 h7).1 l hl hexp),
        (h j e ℓ h1 h2 h3 h4 h5 h6 h7).2⟩)
    net deadline hzH proposed opening unanimous

/-- Initialize protection from the regular batch of an opening
(`protectedPrefixAt_batch_heads` through `BatchOriginRules.toHeads`). -/
theorem protectedPrefixAt_batch {g : Time} {y : V} {i : Nat} {B : Beacon (Fintype.card V)}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    (healthy : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot)
    (ready : ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC))
    {z : Time}
    (input : let s := B.slot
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
          C ∈ Ψ.viableTree L.node.fg.tree)))
    (net : NetService r g z) (deadline : slotStart r B.slot + 6 * r.1.ΔAC ≤ z)
    (hzH : z ≤ r.2.horizon) (proposed : Proposed ep r i B) (opening : B ∈ HonestBlocks r)
    (unanimous : ∀ x j e ℓ em a, r.2.point.HonestAt x (evtTime r j) →
      e ∈ eventLog r x j → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head a →
      a.slot = B.slot → evtTime r j ≤ z → a.target = ⟨B.root, .pending⟩) :
    ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut
      (slotStart r B.slot + 6 * r.1.ΔAC)) ⟨B.root, .pending⟩ :=
  protectedPrefixAt_batch_heads hv hnc healthy hg ready
    (input.imp_right fun ev j e ℓ hev hpre hframe hj he hc htick =>
      let ⟨origins, compare, viable⟩ := ev j e ℓ hev hpre hframe hj he hc htick
      ⟨fun l hl _ => let ⟨w, hw, hLw⟩ := origins l hl
        ⟨w, hw, hLw, (compare l hl w hw hLw).toHeads hv hnc⟩, viable⟩)
    net deadline hzH proposed opening unanimous

open Family in
/-- Compatibility consumes comparability of actual sources, not comparability
with the opening. The floor is itself a source when there is no usable record. -/
theorem confirmedReads_compatible_of_sources {d z : Time} {Q : Node → Prop}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    (covers : ∀ v i, ReadyCut r v i → d < r.2.cutTime i → r.2.cutTime i ≤ z →
      let L := Reads.atCut r v i
      let Φ := Goldilocks.Node.frame L.node
      let F : Node := ⟨Φ.F.root, .pending⟩
      Q F ∧ (∀ {x : Node}, Extends Φ x L.node.ac.latestConfirmed →
        ∃ a, Q a ∧ RunExtends r x a))
    (compare : ∀ {a b : Node}, Q a → Q b → CompatibleNodes r a b)
    {y w : V} {j k : Nat} (yj : ReadyCut r y j) (wk : ReadyCut r w k)
    (hj : d < r.2.cutTime j) (hk : d < r.2.cutTime k)
    (hjz : r.2.cutTime j ≤ z) (hkz : r.2.cutTime k ≤ z) :
    CompatibleNodes r (confirmedReadAtCut r y j)
        (confirmedReadAtCut r w k) := by
  have cover (v : V) (i : Nat) (ready : ReadyCut r v i)
      (later : d < r.2.cutTime i) (before : r.2.cutTime i ≤ z) :
      ∃ a, Q a ∧ RunExtends r (confirmedReadAtCut r v i) a := by
    obtain ⟨hF, hRecord⟩ := covers v i ready later before
    rcases (confirmedReadAtCut_record_or_floor r v i).2 with h | h
    · have mem := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v i)).2.2.2
      exact ⟨_, hF, ⟨_, store_subset_honestBlocks hv ready.1 ready.2.1 mem, h ▸ .refl⟩⟩
    · exact hRecord h
  obtain ⟨a, ha, hya⟩ := cover y j yj hj hjz
  obtain ⟨b, hb, hwb⟩ := cover w k wk hk hkz
  rcases compare ha hb with hab | hba
  · exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc (runExtends_trans hya hab) hwb)
  · exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc hya (runExtends_trans hwb hba))

/-- Source coverage is needed only for a finalized floor, the genesis record,
or the record of an actual indexed confirmation by the reader. Its slot is
the regular tally's slot or the optimistic call's slot, and its writer is
honest at the write, even if the corresponding lock is no longer live. -/
theorem confirmedReads_compatible_of_recordWriters {d z : Time} {Q : Node → Prop}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    (floor : ∀ v i, ReadyCut r v i → d < r.2.cutTime i → r.2.cutTime i ≤ z →
      Q ⟨(Reads.atCut r v i).node.fg.F.root, .pending⟩)
    (genesis : Q ⟨ep.genesisRoot, .pending⟩)
    (write : ∀ v i, ReadyCut r v i → d < r.2.cutTime i → r.2.cutTime i ≤ z →
      ∀ j < i, r.2.point.HonestAt v (evtTime r j) → evtTime r j ≤ z →
        ∀ p m, ConfirmationAtSlot r v j p m (Reads.atCut r v i).node.ac.latestConfirmed →
        Q (Reads.atCut r v i).node.ac.latestConfirmed)
    (compare : ∀ {a b : Node}, Q a → Q b → CompatibleNodes r a b)
    {y w : V} {j k : Nat} (yj : ReadyCut r y j) (wk : ReadyCut r w k)
    (hj : d < r.2.cutTime j) (hk : d < r.2.cutTime k)
    (hjz : r.2.cutTime j ≤ z) (hkz : r.2.cutTime k ≤ z) :
    CompatibleNodes r (confirmedReadAtCut r y j) (confirmedReadAtCut r w k) := by
  refine confirmedReads_compatible_of_sources hv hnc ?_ compare yj wk hj hk hjz hkz
  intro v i ready after before
  refine ⟨floor v i ready after before, fun {_} path =>
    ⟨(Reads.atCut r v i).node.ac.latestConfirmed, ?_, runExtends_of_honestCut hv
      ⟨ready.1, ready.2.1⟩ path⟩⟩
  rcases Compat.latestConfirmed_writer r hv v i with eq | ⟨a, hai, p, e, he, ℓ, hc, hw⟩
  · exact eq.symm ▸ genesis
  · have time : evtTime r a ≤ r.2.cutTime i :=
      ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
        (a + 1) i hai ready.1
    have hon : r.2.point.HonestAt v (evtTime r a) :=
      fun bad => ready.2.1 (r.2.faultyAt_mono time bad)
    have origin := (Compat.recordWrite_iff.mp hw).2
    rcases origin with ⟨U, hU, selected, _⟩ | ⟨q, hq, kind, _, selected, _, _⟩
    · exact write v i ready after before a hai hon (time.trans before) p _
        ⟨e, he, ℓ, hc, Or.inr ⟨rfl, U, hU, selected⟩⟩
    · exact write v i ready after before a hai hon (time.trans before) p _
        ⟨e, he, ℓ, hc, Or.inl ⟨q, hq, kind, rfl, selected⟩⟩

/-- Carry a fixed refined prefix through an interval. An advanced floor covers it
without needing the old record locally. Otherwise the record must survive
reframing or the last write, and the live anchor must still cover the prefix. -/
theorem ProtectedPrefixAt.interval {y : V} {i j : Nat} {x : Node} (hij : i ≤ j)
    (initial : ProtectedPrefixAt r y i x)
    (advance : ∀ k, i ≤ k → k < j → ProtectedPrefixAt r y k x →
      let L := Reads.atCut r y k
      let U := Reads.atCut r y (k + 1)
      let Φ := Goldilocks.Node.frame L.node
      let Ψ := Goldilocks.Node.frame U.node
      let F : Node := ⟨Φ.F.root, .pending⟩
      let G : Node := ⟨Ψ.F.root, .pending⟩
      RunExtends r F G ∧ (RunExtends r x G ∨
        (Extends Ψ G x ∧ Extends Ψ x (AC.anchor (Family.params U) U.node.ac Ψ U.time) ∧
          (Extends Φ x L.node.ac.latestConfirmed → Extends Ψ x U.node.ac.latestConfirmed)))) :
    ProtectedPrefixAt r y j x := by
  have trans {a b c : Node} (hab : RunExtends r a b) (hbc : RunExtends r b c) :
      RunExtends r a c := by
    obtain ⟨B, hB, he⟩ := hab
    obtain ⟨_, _, he'⟩ := hbc
    exact ⟨B, hB, he.trans he'⟩
  suffices keep : ∀ k, i ≤ k → k ≤ j → ProtectedPrefixAt r y k x from keep j hij le_rfl
  intro k hik
  induction k, hik using Nat.le_induction with
  | base => exact fun _ => initial
  | succ k hik ih =>
    intro hkj
    have prior := ih (Nat.le_of_succ_le hkj)
    obtain ⟨hFG, hG | ⟨hG, hA, hR⟩⟩ := advance k hik hkj prior
    · exact Or.inl hG
    · rcases prior with hF | ⟨_, hRec, _⟩
      · exact Or.inl (trans hF hFG)
      · exact Or.inr ⟨hG, hR hRec, hA⟩

/-- Post-event evidence for carrying a prefix: either the floor covers it, or
the live anchor and any actual last write both cover it. Only a protected live
prefix at a reader's own event needs this evidence. -/
def PrefixWriteCoverage (r : (epbsSystem ep V).Run) (y : V) (k : Nat) (x : Node) : Prop :=
  let L := Reads.atCut r y k
  let U := Reads.atCut r y (k + 1)
  let Ψ := Goldilocks.Node.frame U.node
  (∃ ev, r.2.events[k]? = some ev ∧ ev.node = y) →
  ProtectedPrefixAt r y k x →
  ¬ RunExtends r x ⟨L.node.fg.F.root, .pending⟩ →
  RunExtends r x ⟨Ψ.F.root, .pending⟩ ∨
    (Extends Ψ x (AC.anchor (Family.params U) U.node.ac Ψ U.time) ∧
      (∀ (p : Nat) (e : LogEntry (Family.params L))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params L))),
        (eventLog r y k)[p]? = some e → e.cut = .ac ℓ →
        Compat.RecordWrite e ℓ (evtTime r k) U.node.ac.latestConfirmed →
        Extends Ψ x U.node.ac.latestConfirmed))

/-- A surviving lock proves the post-event anchor obligation independently of
whether the event wrote the record. The covering lock may be new or retained. -/
theorem PrefixWriteCoverage.of_lock {y : V} {k : Nat} {x : Node}
    (step : let L := Reads.atCut r y k
      let U := Reads.atCut r y (k + 1)
      let Ψ := Goldilocks.Node.frame U.node
      let sp := Family.params U
      (∃ ev, r.2.events[k]? = some ev ∧ ev.node = y) →
      ProtectedPrefixAt r y k x → ¬ RunExtends r x ⟨L.node.fg.F.root, .pending⟩ →
      RunExtends r x ⟨Ψ.F.root, .pending⟩ ∨
        (AC.domain sp U.node.ac Ψ Ψ.tree x ∧
          (∃ l ∈ U.node.ac.locks, sp.slot U.time ≤ l.expiry ∧ Extends Ψ x l.target ∧
            ∃ B ∈ Ψ.tree, B.root = l.target.root) ∧
          (∀ (p : Nat) (e : LogEntry (Family.params L))
            (ℓ : Goldilocks.ACLabel (epbsAC (Family.params L))),
            (eventLog r y k)[p]? = some e → e.cut = .ac ℓ →
            Compat.RecordWrite e ℓ (evtTime r k) U.node.ac.latestConfirmed →
            Extends Ψ x U.node.ac.latestConfirmed))) :
    PrefixWriteCoverage r y k x := by
  intro actor prior above
  rcases step actor prior above with floor | ⟨dom, ⟨l, held, expiry, line, root⟩, write⟩
  · exact Or.inl floor
  · exact Or.inr ⟨anchor_extends_of_lock (l := l) ⟨dom, held, expiry, line, root⟩, write⟩

/-- Transport a prefix through local record writes. If the record is unchanged, replay the
old refined path in the new frame as long as that frame still holds the prefix. -/
theorem ProtectedPrefixAt.interval_of_lastWrite (hv : (epbsSystem ep V).Valid r)
    {y : V} {i j : Nat} {x : Node} (hij : i ≤ j) (hj : j ≤ r.2.events.length)
    (honest : r.2.point.HonestAt y (r.2.cutTime j))
    (initial : ProtectedPrefixAt r y i x)
    (advance : ∀ k, i ≤ k → k < j → PrefixWriteCoverage r y k x) :
    ProtectedPrefixAt r y j x := by
  classical
  refine ProtectedPrefixAt.interval hij initial ?_
  intro k hik hkj prior
  have hs : k + 1 ≤ j := hkj
  have hlen := hs.trans hj
  have htime := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono _ _ hs hj
  have hon : HonestCut r y (k + 1) := ⟨hlen, fun hf => honest (r.2.point.faultyAt_mono htime hf)⟩
  have hf := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y (k + 1))).2.2.2
  have hb := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (k + 1))).2.1
  have floor := runExtends_of_floor_advance hv hon hb hf (Family.F_anc_succ hv y k)
  by_cases actor : ¬ ∃ ev, r.2.events[k]? = some ev ∧ ev.node = y
  · have same := (Family.atCut_succ_other (r := r) y (fun ev he h => actor ⟨ev, he, h⟩)).1
    refine ⟨floor, ?_⟩
    rw [same]
    rcases prior with hF | ⟨hG, _, hA⟩
    · exact Or.inl hF
    · exact Or.inr ⟨hG, hA, id⟩
  by_cases oldFloor : RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩
  · exact ⟨floor, Or.inl (runExtends_trans oldFloor floor)⟩
  rcases advance k hik hkj (not_not.mp actor) prior oldFloor with h | ⟨hanchor, write⟩
  · exact ⟨floor, Or.inl h⟩
  let U := Reads.atCut r y (k + 1)
  let Ψ := Goldilocks.Node.frame U.node
  have hx : ∃ X ∈ Ψ.tree, X.root = x.root := by
    by_cases h : x = AC.anchor (Family.params U) U.node.ac Ψ U.time
    · rw [h]
      rcases AC.anchor_cases (sp := Family.params U) (A := U.node.ac) (Φ := Ψ) (t := U.time) with
        ha | ⟨l, hl, ha⟩
      · exact ⟨Ψ.F, ⟨hf, .refl⟩, (congrArg Node.root ha).symm⟩
      · rw [← ha]
        exact AC.live_root hl
    · rcases hanchor.cases_head with eq | ⟨X, ⟨B, hB, hBr, _⟩, _⟩
      · exact (h eq).elim
      · exact ⟨B, hB, hBr⟩
  have hbelow : let Ψ := Goldilocks.Node.frame (Reads.atCut r y (k + 1)).node
      Extends Ψ ⟨Ψ.F.root, .pending⟩ x := by
    intro Ψ
    apply anchored_of_bound _ _ hx
    · intro C hC
      exact Goldilocks.Anc.restrict .refl hC.2
    · exact boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hb C hC.1 P hP.1
  refine ⟨floor, Or.inr ⟨hbelow, hanchor, fun h => ?_⟩⟩
  rcases Compat.lastWrite_atCut r hv y k with same | ⟨p, e, he, ℓ, hcut, hw⟩
  · rw [same]
    refine (extends_transport ?_ ?_ hx h).1
    · intro B hB C hC hr
      have hBt := store_tree_mono_le (Nat.le_succ k) (hkj.trans_le hj) hB.1
      change (Reads.atCut r y (k + 1)).node.fg.blocks B.root = some B at hBt
      have hCt := hC.1
      change (Reads.atCut r y (k + 1)).node.fg.blocks C.root = some C at hCt
      exact Option.some.inj (hBt.symm.trans (hr.symm ▸ hCt))
    · intro B hB C hC hp
      have hc := store_tree_mono_le (Nat.le_succ k) (hkj.trans_le hj) hC.1
      exact ⟨hc, hB.2.tail ⟨hB.1, hc, hp⟩⟩
  · exact write p e ℓ he hcut hw

open Family in
/-- Initialize protection for the actual refined read. Only a non-floor read
needs evidence that the live anchor is above it. -/
theorem protectedPrefixAt_read {y : V} {j : Nat} (hv : (epbsSystem ep V).Valid r)
    (hon : HonestCut r y j)
    (anchor : let L := Reads.atCut r y j
      let Φ := Goldilocks.Node.frame L.node
      let x := confirmedReadAtCut r y j
      x ≠ ⟨Φ.F.root, .pending⟩ → Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time)) :
    ProtectedPrefixAt r y j (confirmedReadAtCut r y j) := by
  let Φ := Goldilocks.Node.frame (Reads.atCut r y j).node
  have hF := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y j)).2.2.2
  obtain ⟨above, floor | record⟩ := confirmedReadAtCut_record_or_floor r y j
  · exact Or.inl ⟨Φ.F, store_subset_honestBlocks hv hon.1 hon.2 hF, floor ▸ .refl⟩
  · by_cases eq : confirmedReadAtCut r y j = ⟨Φ.F.root, .pending⟩
    · exact Or.inl ⟨Φ.F, store_subset_honestBlocks hv hon.1 hon.2 hF, eq ▸ .refl⟩
    · exact Or.inr ⟨above, record, anchor eq⟩

open Model in
/-- The strict post-deadline read condition orders cuts even in a batch of
equal-time events at the deadline. -/
theorem batch_endCut_le_of_later {d : Time} {j : Nat}
    (hv : (epbsSystem ep V).Valid r) (later : d < r.2.cutTime j) :
    ((epbsSystem ep V).trace r).endCut d ≤ j := by
  let k := ((epbsSystem ep V).trace r).endCut d
  change k ≤ j
  by_contra! order
  have hk : k ≤ r.2.events.length := Nat.findGreatest_le _
  have timed : r.2.cutTime k ≤ d := by
    have pos : 0 < k := (Nat.zero_le j).trans_lt order
    obtain ⟨i, _, hi, ht⟩ := Nat.findGreatest_pos.mp
      (show 0 < Nat.findGreatest (fun i => r.2.cutTime i ≤ d) r.2.events.length from pos)
    exact Nat.findGreatest_spec (P := fun i => r.2.cutTime i ≤ d) hi ht
  have mono := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  exact (not_le_of_gt later) ((mono j k order.le hk).trans timed)

open Family in
/-- A floor read uses only monotone finality. For a non-floor read, comparable
logged confirmations preserve its record cover, independently of intermediate
live anchors. Only the ending read needs live anchor coverage. -/
theorem confirmedReads_mono_of_lastWrite {y : V} {j k : Nat}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    (order : j ≤ k) (ready : ReadyCut r y k)
    (writes : ∀ i, j ≤ i → i < k → ∀ p x, ConfirmedEvent r y i p x →
      CompatibleNodes r (confirmedReadAtCut r y j) x)
    (floor : CompatibleNodes r (confirmedReadAtCut r y j)
      ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩)
    (anchor : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      let x := confirmedReadAtCut r y j
      x ≠ ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ →
      ¬ RunExtends r x ⟨Φ.F.root, .pending⟩ →
      Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time)) :
    RunExtends r (confirmedReadAtCut r y j) (confirmedReadAtCut r y k) := by
  have hon : HonestCut r y k := ⟨ready.1, ready.2.1⟩
  have earlier := honestCut_of_le hv order hon
  apply ProtectedPrefixAt.runExtends_read_of_honest hv hon
  obtain ⟨above, atFloor | belowRecord⟩ := confirmedReadAtCut_record_or_floor r y j
  · exact Or.inl (atFloor ▸ finalized_pending_runExtends hv hnc order hon)
  by_cases atFloor : confirmedReadAtCut r y j = ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩
  · exact Or.inl (atFloor ▸ finalized_pending_runExtends hv hnc order hon)
  by_cases crossed : RunExtends r (confirmedReadAtCut r y j)
      ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩
  · exact Or.inl crossed
  let Φ := Goldilocks.Node.frame (Reads.atCut r y j).node
  have mem : Φ.F ∈ Φ.tree :=
    ⟨(blockCorrespondence_iff.mp (blockCorrespondence_atCut r y j)).2.2.2, .refl⟩
  obtain ⟨B, hB, hroot⟩ := root_of_extends ⟨Φ.F, mem, rfl⟩ (above.trans belowRecord)
  have seed := recordCover_iff.mpr ⟨runExtends_of_honestCut hv earlier belowRecord, B, hB.1, hroot⟩
  rcases recordCover_run_compat hv hnc order hon (Or.inr seed)
    (fun i hi hik p x hx => nodesComparable_iff.mpr (writes i hi hik p x hx)) with h | h
  · exact Or.inl h
  obtain ⟨path, held⟩ := recordCover_iff.mp h
  rcases recordCover_frame hv hnc hon (Or.inr path) (nodesComparable_iff.mpr floor) held
    with h | ⟨hF, hR⟩
  · exact Or.inl h
  · exact Or.inr ⟨hF, hR, anchor atFloor crossed⟩

/-- Full participation makes an honest later reader ready at an earlier represented
deadline, provided the earlier catch-up window is itself after GST. -/
theorem readyRead_earlier_of_healthy {g d t : Time} {y : V}
    (healthy : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hd : 0 ≤ d) (hdt : d ≤ t) (ready : ReadyRead ep r y t)
    (catchStart : max g 0 ≤ max 0 (d - (epbsSystem ep V).cDur (epbsContract ep) r - 1)) :
    ReadyRead ep r y d := by
  refine ⟨hd, hdt.trans ready.2.1, ?_, ?_⟩
  · exact fun hf => ready.2.2.1 (r.2.point.faultyAt_mono hdt hf)
  · intro u hu hud
    exact healthy.2.1.2 y u (catchStart.trans hu) (hud.trans (hdt.trans ready.2.1))
      (fun hf => ready.2.2.1 (r.2.point.faultyAt_mono (hud.trans hdt) hf))

/-- A drained slot leaves enough time after the reset snapshot for the full
catch-up window at its regular confirmation deadline. -/
theorem batch_catchStart_of_drain {g a : Time} {s : Nat} (ha : resetCut r g ≤ a)
    (hs : drainTime ep r a ≤ s) :
    max g 0 ≤ max 0 (slotStart r s + 6 * r.1.ΔAC -
      (epbsSystem ep V).cDur (epbsContract ep) r - 1) := by
  let Δ := r.1.ΔAC
  let L : Time := 4 * Δ
  let G := max g 0
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hL : 0 < L := Int.mul_pos (by decide) hΔ
  have hG : 0 ≤ G := le_max_right g 0
  have hq : 0 ≤ G / L := Int.ediv_nonneg hG hL.le
  have hsnap : L * (G / L + 3) ≤ a := by
    change L * (((G / L).toNat + 3 : Nat) : Time) ≤ a at ha
    push_cast at ha
    rwa [Int.toNat_of_nonneg hq] at ha
  have hdiv : G / L + 3 ≤ a / L := by
    apply (Int.le_ediv_iff_mul_le hL).2
    rwa [mul_comm]
  have hcast : G / L + 3 + 9 ≤ (s : Time) := by
    have hk : (2 : Time) ≤ (ep.k : Time) := by exact_mod_cast ep.two_le_k
    change (a / L).toNat + 2 * ep.k + 5 ≤ s at hs
    have hs' : ((a / L).toNat : Time) + 2 * (ep.k : Time) + 5 ≤ (s : Time) := by
      exact_mod_cast hs
    have hnon : 0 ≤ a / L := le_trans (by linarith only [hq]) hdiv
    rw [Int.toNat_of_nonneg hnon] at hs'
    linarith only [hk, hdiv, hs']
  have hm := mul_le_mul_of_nonneg_left hcast hL.le
  have hmod := Int.emod_lt_of_pos G hL
  have hrem := Int.emod_add_mul_ediv G L
  apply le_max_of_le_right
  change G ≤ L * (s : Time) + 6 * Δ - 19 * Δ - 1
  rw [mul_add, mul_add] at hm
  change G % L < 4 * Δ at hmod
  change G % L + L * (G / L) = G at hrem
  change L * (G / L) + (4 * Δ) * 3 + (4 * Δ) * 9 ≤ L * (s : Time) at hm
  have hΔ1 : (1 : Time) ≤ Δ := hΔ
  linarith only [hm, hmod, hrem, hΔ1]

/-- A reset signature above the snapshot's maximum signed height is later than the snapshot. -/
private theorem IsReset.after_snapshot {g a : Time} (h : IsReset r g a) : resetCut r g < a := by
  obtain ⟨y, i, att, hy, signed, height, time⟩ := h.1
  by_contra! hle
  have ht := time ▸ hle
  rw [max_eq_left ht] at hy
  have hh := signed_height_le_at_resetCut hy signed ht
  omega

/-- Put the later query's reader at the opening's actual regular deadline. -/
theorem readyRead_batch_of_drained {g a z t : Time} {s : Nat} {y : V}
    (drained : DrainedAt ep r g a s z)
    (hdt : slotStart r s + 6 * r.1.ΔAC ≤ t) (ready : ReadyRead ep r y t) :
    ReadyRead ep r y (slotStart r s + 6 * r.1.ΔAC) := by
  have hslot : 0 ≤ slotStart r s :=
    mul_nonneg (mul_nonneg (by decide) r.1.ΔAC_pos.le) (Int.natCast_nonneg s)
  have hd := add_nonneg hslot (mul_nonneg (by decide) r.1.ΔAC_pos.le : (0 : Time) ≤ 6 * r.1.ΔAC)
  exact readyRead_earlier_of_healthy drained.2.2.1 hd hdt ready
    (batch_catchStart_of_drain drained.2.2.2.1.2.1.after_snapshot.le drained.2.2.2.2.1)

/-- End-of-time cuts preserve the order of query times, including equal deadlines. -/
theorem read_endCut_le {d t : Time} (h : d ≤ t) :
    ((epbsSystem ep V).trace r).endCut d ≤ ((epbsSystem ep V).trace r).endCut t := by
  unfold Trace.endCut
  exact Nat.findGreatest_mono_left (fun _ hs => hs.trans h) _

/-- Transport opening protection from the exact batch deadline to a later time
read. The step supplier must preserve the refined prefix, not merely its root. -/
theorem ProtectedPrefixAt.read_later {y : V} {d t : Time} {x : Node} (hdt : d ≤ t)
    (hv : (epbsSystem ep V).Valid r) (ready : ReadyRead ep r y t)
    (initial : ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut d) x)
    (keep : let tr := (epbsSystem ep V).trace r
      tr.endCut d ≤ tr.endCut t →
      ProtectedPrefixAt r y (tr.endCut d) x → ProtectedPrefixAt r y (tr.endCut t) x) :
    RunExtends r x (confirmedRead r y t) := by
  obtain ⟨_, hk, hon, _⟩ := ready.readyCut_endCut hv
  exact runExtends_read_of_honest hv ⟨hk, hon⟩ (keep (read_endCut_le hdt) initial)

/-- Proposal inclusion separates the actual regular deadline from persistence
after it. The opening supplier applies to the ready reader at that deadline,
not to a hypothetical batch in the later reader's frame. -/
theorem proposal_read_of_protection {g a z t : Time} {y : V} {i : Nat}
    {B : Beacon (Fintype.card V)} (hv : (epbsSystem ep V).Valid r) (proposed : Proposed ep r i B)
    (drained : DrainedAt ep r g a B.slot z)
    (ht : evtTime r i + 6 * r.1.ΔAC ≤ t) (ready : ReadyRead ep r y t)
    (atDeadline : let d := slotStart r B.slot + 6 * r.1.ΔAC
      ReadyRead ep r y d →
      ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut d) ⟨B.root, .pending⟩)
    (keep : let tr := (epbsSystem ep V).trace r
      let d := slotStart r B.slot + 6 * r.1.ΔAC
      tr.endCut d ≤ tr.endCut t →
      ProtectedPrefixAt r y (tr.endCut d) ⟨B.root, .pending⟩ →
      ProtectedPrefixAt r y (tr.endCut t) ⟨B.root, .pending⟩) :
    RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y t) := by
  rw [proposed.evtTime_eq_slotStart] at ht
  exact ProtectedPrefixAt.read_later ht hv ready
    (atDeadline (readyRead_batch_of_drained drained ht ready)) keep

/-- Proposal inclusion through the reader's actual logged writes. The batch
supplier establishes the opening at the deadline; the post-batch supplier is
needed only for the precise floor/anchor and indexed record-write obligations. -/
theorem proposal_read_of_lastWrite {g a z t : Time} {y : V} {i : Nat}
    {B : Beacon (Fintype.card V)} (hv : (epbsSystem ep V).Valid r) (proposed : Proposed ep r i B)
    (drained : DrainedAt ep r g a B.slot z)
    (ht : evtTime r i + 6 * r.1.ΔAC ≤ t) (ready : ReadyRead ep r y t)
    (batch : let d := slotStart r B.slot + 6 * r.1.ΔAC
      ReadyRead ep r y d →
      ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut d) ⟨B.root, .pending⟩)
    (keep : let tr := (epbsSystem ep V).trace r
      let d := slotStart r B.slot + 6 * r.1.ΔAC
      ∀ k, tr.endCut d ≤ k → k < tr.endCut t →
        PrefixWriteCoverage r y k ⟨B.root, .pending⟩) :
    RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y t) := by
  obtain ⟨_, length, honest, _⟩ := ready.readyCut_endCut hv
  exact proposal_read_of_protection hv proposed drained ht ready batch
    (fun order initial =>
      ProtectedPrefixAt.interval_of_lastWrite hv order length honest initial keep)

open Goldilocks in
private theorem projected_cache_grows {P : Goldilocks.Params} {ACP : Type} {genesis : ACP}
    {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}
    (run : FGLocalRun genesis H U tr) {y : Fin P.n} (hy : y ∈ H) {a b : Nat} (hab : a ≤ b) :
    Anc U (tr.store y a).F (tr.store y b).F := by
  induction hab with
  | refl => exact .refl
  | @step k _ ih =>
    apply ih.trans
    apply Anc.mono (run.tree_subset y hy (k + 1))
    change (tr.state y (k + 1)).1.Anc (tr.state y k).1.F (tr.state y (k + 1)).1.F
    rw [Trace.state.eq_2]
    split_ifs with hcall
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hcall.2
      have hstep := run.exec k ℓ hℓ (hcall.1 ▸ hy)
      rw [hcall.1] at hstep
      cases ℓ with
      | block C acc =>
        rcases hstep with ⟨-, hac, -⟩ | ⟨-, -, he⟩
        · exact (Store.finalized_monotone _ _ _).1 _ _ hac
        · rw [he]
          exact .refl
      | attestation a =>
        rw [hstep, (Store.finalized_monotone _ _ _).2 a]
        exact .refl
      | attest src signed =>
        rw [hstep.1]
        exact .refl
    · exact .refl

open Goldilocks in
/-- Transfer replay coverage from the fourth anchor's holder to a reader's live FG cache.
Only the branch with a lagging reader needs the fourth anchor's accepting call. -/
theorem final_window_reader_cache {P : Goldilocks.Params} {ACP : Type} {genesis : ACP}
    {H : Time → Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}
    (run : Growing.FGLocalRun genesis H U tr) {x y : Fin P.n} {i j : Nat} {s t : Time}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : x ∈ H s) (hy : y ∈ H t)
    (hi : ∀ k < i, tr.time k ≤ s) (hj : ∀ k < j, tr.time k ≤ t)
    (faults : (H (max s t))ᶜ.ncard < 2 * P.fg.q - P.n)
    {A B F : NodeBlock P ACP} (held : B ∈ (tr.store x i).tree)
    (replay : (tr.store x i).blocks ((tr.store x i).σ B.root).F = some F)
    (covered : (tr.store x i).Anc A F)
    (relay : Anc U (tr.store y j).F B → ∃ k < j, tr.AcceptAt y k B) :
    (tr.store y j).Anc A (tr.store y j).F := by
  let rt := run.upTo ht
  have readStore {k : Nat} (hk : k ≤ j) : FGTrace.store (tr.upTo t) y k = tr.store y k :=
    congrArg Prod.fst (Trace.upTo_state tr y (fun l hl => hj l (hl.trans_le hk)))
  have grow {k : Nat} (hk : k ≤ j) : Anc U (tr.store y k).F (tr.store y j).F := by
    rw [← readStore hk, ← readStore le_rfl]
    exact projected_cache_grows rt hy hk
  have reach : (tr.store x i).Reachable genesis := by
    simpa only [FGTrace.store, Trace.upTo_state tr x hi] using
      Store.store_reachable (run.upTo hs) hx i
  have hFr := reach.blocks_root replay
  have hFt : F ∈ (tr.store x i).tree := by
    change (tr.store x i).blocks F.root = some F
    rwa [hFr]
  have sub := run.tree_subset x i s hs hi hx
  have readBack (h : Anc U A (tr.store y j).F) : (tr.store y j).Anc A (tr.store y j).F := by
    rw [← readStore le_rfl] at h ⊢
    exact Store.anc_of_U rt hy h (Store.cache_invariants _ _ _ _ (Store.store_reachable rt hy j)).1
  rcases run.replay_finalized_safety_upTo_at hs hi hx ht hj hy faults held hFt hFr with h | h
  · exact readBack ((covered.mono sub).trans h)
  have hFB : (tr.store x i).Anc F B := by
    obtain ⟨_, ⟨F', hF', hF'r, hF'B⟩, _⟩ := Store.entry_state_of_source _ _ _ _ reach _ held
    exact (run.coherent.1 (sub hF') (sub hFt) (hF'r.trans hFr.symm)) ▸ hF'B
  obtain ⟨k, hk, ha⟩ := relay (h.trans (hFB.mono sub))
  have hk' : k + 1 ≤ j := hk
  have hac : FGTrace.AcceptAt (tr.upTo t) y k B := (Trace.upTo_callAt tr).mpr ⟨hj k hk, ha⟩
  have hpostB : B ∈ (FGTrace.store (tr.upTo t) y (k + 1)).tree := by
    rw [(Store.tree_grows _ _ _ _ (Store.store_reachable rt hy k)).1 _ _
      (Store.accept_onBlock rt hy hac)]
    exact Set.mem_insert _ _
  have hpostB' := readStore hk' ▸ hpostB
  have hpostTime l (hl : l < k + 1) := hj l (hl.trans_le hk')
  have hAnc := Store.Growing.anc_transfer run hs ht hx hy hi hpostTime hFB hpostB'
  have hσ := Store.Growing.σ_eq_of_held run hs ht hx hy hi hpostTime held hpostB'
  have hpostF : F ∈ (tr.store y (k + 1)).tree := by
    by_cases hEq : F = B
    · exact hEq ▸ hpostB'
    · exact (Anc.mem hAnc hEq).1
  have hf : (H t)ᶜ.ncard < 2 * P.fg.q - P.n :=
    lt_of_le_of_lt
      (Set.ncard_le_ncard (Set.compl_subset_compl.mpr (run.antitone (le_max_right s t)))) faults
  have hcache := ProtocolBlocks.accepted_replay_finalized_cached rt hf hy hac
    ((readStore hk').symm ▸ hpostF)
    (by rw [readStore hk', ← hσ]; exact hFr)
    (by rw [readStore hk.le]; exact (grow hk.le).trans h)
  rw [readStore hk'] at hcache
  exact readBack ((covered.mono sub).trans (hcache.trans (grow hk')))

/-- Coverage by the reader's finalized cache gives membership in the actual
finalized output, including the status decoded from the retained headers. -/
theorem finalized_onChain_of_storeAnc {y : V} {T : Time} {B : Beacon (Fintype.card V)}
    (h : let st := (localAt ep r y T).node.fg; st.Anc B st.F) :
    ∃ status, OnChain ep r .finalized y T (eraseBlock B) status := by
  let k := ((epbsSystem ep V).trace r).endCut T
  let L := Reads.atCut r y k
  let st := L.node.fg
  let Φ : Frame (Fintype.card V) := ⟨st.tree, st.F, ∅⟩
  have corr := blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)
  have hB : B ∈ st.tree := by
    by_cases he : B = st.F
    · rw [he]; exact corr.2.2.2
    · exact (Goldilocks.Anc.mem h he).1
  have bound := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).2.1
  obtain ⟨status, _, hm⟩ := mem_refinedPath_of_extends (Φ := eraseFrame Φ)
    (fun C hC => by
      obtain ⟨D, hD, rfl⟩ := hC
      obtain ⟨u, hu⟩ := corr.1 D hD
      exact List.mem_map.mpr ⟨(eraseBlock D, u), hu, rfl⟩)
    (Family.retained_headers r y k).2 ⟨B, hB, rfl⟩
    (extends_pending_of_anc_sub (fun _ hz => hz) (boundTree_erase bound) (anc_erase (Φ := Φ) h))
  exact ⟨status, hm⟩

open Goldilocks Model FGProjection.RunCuts in
private theorem projected_time_before {hn : 0 < (pubOf r.1).n} {e k : Nat}
    (hk : k < offs r.2 hn e) (he : e ≤ r.2.events.length) {t : Time}
    (ht : ∀ l < e, evtTime r l ≤ t) : (runTrace r.2 hn).projFG.time k ≤ t := by
  have hcut : k < (cuts r.2 hn).length := by
    rw [cuts_length]
    exact hk.trans_le (offs_mono r.2 hn he)
  let c := (cuts r.2 hn)[k]
  have hc : (cuts r.2 hn)[k]? = some c := List.getElem?_eq_getElem hcut
  obtain ⟨_, _, hp, _⟩ := cuts_inv r.2 hn hc
  have hce : c.1 < e := by
    by_contra! hle
    have := offs_mono r.2 hn hle
    omega
  change (runTrace r.2 hn).time k ≤ t
  rw [time_of hc, evTime_of (List.getElem?_eq_getElem (hce.trans_le he))]
  simpa only [evtTime, Run.cutTime, List.getElem?_eq_getElem (hce.trans_le he)] using ht c.1 hce

open Goldilocks Model FGProjection.RunCuts in
private theorem projected_store {hn : 0 < (pubOf r.1).n} {e : Nat}
    (he : e ≤ r.2.events.length) (y : V) :
    (runTrace r.2 hn).projFG.store (r.2.ownKey y) (offs r.2 hn e) =
      (Reads.atCut r y e).node.fg := by
  have h := congrArg Prod.fst (state_offs r.2 hn he (r.2.ownKey y))
  change _ = (r.2.stateBefore e (r.2.key (r.2.key.symm y))).st.node.fg at h
  rwa [Equiv.apply_symm_apply] at h

open Goldilocks Model FGProjection.RunCuts in
/-- From the fourth anchor's native acceptance to finalized output at the reader's end cut.
Relay is needed only if the reader's finalized floor is below the fourth anchor. -/
theorem final_window_onChain_of_replay (hn : 0 < (pubOf r.1).n) (hv : (epbsSystem ep V).Valid r)
    (run : Growing.FGLocalRun (epbsAC (sp ep r.1 hn)).genesisPayload (honestAt r.2)
      ((runTrace r.2 hn).HonestBlocksAt (honestAt r.2)) (runTrace r.2 hn).projFG)
    {g z T : Time} {x y : V} {i j : Nat} {A B F : Beacon (Fintype.card V)}
    (net : NetService r g z) (source : AcceptAt r x i B)
    (hx : r.2.point.HonestAt x (evtTime r i)) (hg : g ≤ evtTime r i)
    (call : IsCall r y j) (hz : evtTime r j ≤ z) (hT : evtTime r j ≤ T)
    (ht : evtTime r j = evtTime r i + r.1.ΔAC)
    (normalized : ∀ k ≤ j, deadline r y k (max (evtTime r i) g) r.1.ΔAC = evtTime r j)
    (ready : ReadyRead ep r y T)
    (faults : ((honestAt r.2 (max (evtTime r i) T))ᶜ : Set (Fin (Fintype.card V))).ncard <
      2 * (sp ep r.1 hn).toParams.fg.q - Fintype.card V)
    (nonGenesis : B.root ≠ ep.genesisRoot)
    (replay : let st := (Reads.atCut r x (i + 1)).node.fg
      st.blocks (st.σ B.root).F = some F ∧ st.Anc A F) :
    ∃ status, OnChain ep r .finalized y T (eraseBlock A) status := by
  let e := ((epbsSystem ep V).trace r).endCut T
  have he : e ≤ r.2.events.length := Nat.findGreatest_le _
  have hje : j < e := event_lt_endCut call.1 hT
  have hi : i + 1 ≤ r.2.events.length := source.1
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have before {k m : Nat} (hkm : k < m) (hm : m ≤ r.2.events.length) :
      evtTime r k ≤ r.2.cutTime m := laws.cutTime_mono (k + 1) m hkm hm
  have ey : r.2.cutTime e = T := (ready.readyCut_endCut hv).1
  have hs : 0 ≤ evtTime r i := laws.cutTime_mono 0 (i + 1) (Nat.zero_le _) hi
  have honest (v : V) {t : Time} (h : r.2.point.HonestAt v t) : r.2.ownKey v ∈ honestAt r.2 t := by
    apply (mem_honestAt r.2).mpr
    change r.2.key (r.2.key.symm v) ∉ r.2.faultyAt t
    rwa [Equiv.apply_symm_apply]
  have readHonest : r.2.point.HonestAt y (evtTime r j) :=
    fun bad => ready.2.2.1 (r.2.faultyAt_mono hT bad)
  have hsrc := projected_store (hn := hn) hi x
  have hread := projected_store (hn := hn) he y
  have hcall := projected_store (hn := hn) (hje.le.trans he) y
  have srcObs k (hk : k < offs r.2 hn (i + 1)) : (runTrace r.2 hn).projFG.time k ≤ evtTime r i :=
    projected_time_before hk hi (fun _ hl => before hl hi)
  have readObs k (hk : k < offs r.2 hn e) : (runTrace r.2 hn).projFG.time k ≤ T :=
    projected_time_before hk he (fun _ hl => ey ▸ before hl he)
  have held := accepted_mem_post source
  apply finalized_onChain_of_storeAnc
  change (Reads.atCut r y e).node.fg.Anc A (Reads.atCut r y e).node.fg.F
  rw [← hread]
  apply final_window_reader_cache run hs ready.1 (honest x hx) (honest y ready.2.2.1)
    srcObs readObs faults (hsrc ▸ held) (hsrc ▸ replay.1) (hsrc ▸ replay.2)
  intro floor
  have hrw (m : Nat) (hm : offs r.2 hn m ≤ offs r.2 hn e) :
      FGTrace.store ((runTrace r.2 hn).projFG.upTo T) (r.2.ownKey y) (offs r.2 hn m) =
      (runTrace r.2 hn).projFG.store (r.2.ownKey y) (offs r.2 hn m) :=
    congrArg Prod.fst (Trace.upTo_state _ _ (fun l hl => readObs l (hl.trans_le hm)))
  have hj' := offs_mono r.2 hn hje.le
  have floorGrow := projected_cache_grows (run.upTo ready.1) (honest y ready.2.2.1) hj'
  rw [hrw j hj', hrw e le_rfl] at floorGrow
  have sourceStore : FGTrace.store ((runTrace r.2 hn).projFG.upTo (evtTime r i))
      (r.2.ownKey x) (offs r.2 hn (i + 1)) = (Reads.atCut r x (i + 1)).node.fg :=
    (congrArg Prod.fst (Trace.upTo_state _ _ srcObs)).trans hsrc
  have anc := Store.anc_of_U (run.upTo hs) (honest x hx)
    (floorGrow.trans floor) (sourceStore ▸ held)
  have sub : (Reads.atCut r x (i + 1)).node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => ⟨x, i + 1, evtTime r i, hi, hs, fun _ hl => before hl hi, hx, h⟩
  have floorNative : Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B :=
    hcall ▸ (sourceStore ▸ anc).mono sub
  obtain ⟨k, hk, ha, _⟩ := finalRelay_at_deadline net hx source hg readHonest call hz ht
    normalized floorNative
  have hke := offs_mono r.2 hn (show k + 1 ≤ e from hk.trans_le hje.le)
  have post := (hrw (k + 1) hke).trans (projected_store (ha.1) y)
  rcases Store.tree_accepted (run.upTo ready.1) (honest y ready.2.2.1)
    (post ▸ accepted_mem_post ha) with hgen | ⟨l, hl, hal⟩
  · exact (nonGenesis (congrArg Block.root hgen)).elim
  · exact ⟨l, hl.trans_le hke, (Trace.upTo_callAt _).mp hal |>.2⟩

open Goldilocks Model FGProjection.RunCuts in
/-- The first of four held anchors appears in the native finalized output once the
fourth anchor has its three height advances and can relay to the reader. -/
theorem final_window_onChain (hn : 0 < (pubOf r.1).n) (hv : (epbsSystem ep V).Valid r)
    (run : Growing.FGLocalRun (epbsAC (sp ep r.1 hn)).genesisPayload (honestAt r.2)
      ((runTrace r.2 hn).HonestBlocksAt (honestAt r.2)) (runTrace r.2 hn).projFG)
    {g z T : Time} {x y : V} {i j s : Nat} (P : Fin 4 → Beacon (Fintype.card V))
    (net : NetService r g z) (source : AcceptAt r x i (P 3))
    (hx : r.2.point.HonestAt x (evtTime r i)) (hg : g ≤ evtTime r i)
    (call : IsCall r y j) (hz : evtTime r j ≤ z) (hT : evtTime r j ≤ T)
    (ht : evtTime r j = evtTime r i + r.1.ΔAC)
    (restarts : ∀ k ≤ j, RestartAt r y k → evtTime r k ≤ evtTime r i)
    (ready : ReadyRead ep r y T)
    (faults : ((honestAt r.2 (max (evtTime r i) T))ᶜ : Set (Fin (Fintype.card V))).ncard <
      2 * (sp ep r.1 hn).toParams.fg.q - Fintype.card V)
    (nonGenesis : (P 3).root ≠ ep.genesisRoot) (hspan : 3 * ep.fgSlots ≤ ep.timeout)
    (hslot : ∀ k, (P k).slot = s + (k : Nat) * ep.fgSlots)
    (ancestry : (Reads.atCut r x (i + 1)).node.fg.Anc (P 0) (P 3))
    (height : let st := (Reads.atCut r x (i + 1)).node.fg
      ∀ k : Fin 3, (st.σ (P k.castSucc).root).h < (st.σ (P k.succ).root).h) :
    ∃ status, OnChain ep r .finalized y T (eraseBlock (P 0)) status := by
  obtain ⟨F, hF⟩ :=
    final_window_replay_covers P hspan hslot (accepted_mem_post source) ancestry height
  have normalized k (hk : k ≤ j) :
      deadline r y k (max (evtTime r i) g) r.1.ΔAC = evtTime r j := by
    rw [ht, max_eq_left hg]
    apply le_antisymm
    · simpa only [max_self] using Family.deadline_le (r := r) (y := y) (k := k)
        (τ := evtTime r i) (δ := r.1.ΔAC) (fun l hl => restarts l (hl.trans hk))
    · unfold deadline
      cases lastRestart r y k with
      | none => exact le_rfl
      | some t => exact add_le_add_left (le_max_left _ _) _
  exact final_window_onChain_of_replay hn hv run net source hx hg call hz hT ht normalized
    ready faults nonGenesis (F := F) hF

open Goldilocks Model FGProjection.RunCuts in
/-- Full participation supplies the relay call at the fourth anchor's one-delay deadline,
and rules out a restart that would postpone processing past that call. -/
theorem final_window_onChain_of_healthy (hn : 0 < (pubOf r.1).n) {g T : Time}
    (healthy : HealthyRun r g) (svc : RegimeService ep V)
    (run : Growing.FGLocalRun (epbsAC (sp ep r.1 hn)).genesisPayload (honestAt r.2)
      ((runTrace r.2 hn).HonestBlocksAt (honestAt r.2)) (runTrace r.2 hn).projFG)
    {x y : V} {i s : Nat} (P : Fin 4 → Beacon (Fintype.card V))
    (source : AcceptAt r x i (P 3)) (hx : r.2.point.HonestAt x (evtTime r i))
    (hg : max g 0 ≤ evtTime r i)
    (hT : evtTime r i + r.1.ΔAC ≤ T)
    (catchStart : max g 0 ≤ max 0 (evtTime r i + r.1.ΔAC -
      (epbsSystem ep V).cDur (epbsContract ep) r - 1))
    (ready : ReadyRead ep r y T)
    (nonGenesis : (P 3).root ≠ ep.genesisRoot) (hspan : 3 * ep.fgSlots ≤ ep.timeout)
    (hslot : ∀ k, (P k).slot = s + (k : Nat) * ep.fgSlots)
    (ancestry : (Reads.atCut r x (i + 1)).node.fg.Anc (P 0) (P 3))
    (height : let st := (Reads.atCut r x (i + 1)).node.fg
      ∀ k : Fin 3, (st.σ (P k.castSucc).root).h < (st.σ (P k.succ).root).h) :
    ∃ status, OnChain ep r .finalized y T (eraseBlock (P 0)) status := by
  have hv := healthy.1.1
  have hd : 0 ≤ evtTime r i + r.1.ΔAC :=
    add_nonneg ((le_max_right g 0).trans hg) r.1.ΔAC_pos.le
  have readyDeadline := readyRead_earlier_of_healthy healthy.2.2 hd hT ready catchStart
  obtain ⟨j, call, ht⟩ := readyDeadline.exists_call_at hv
  have hji := ht.trans_le hT
  have net := svc.healthy r g healthy.1.1 healthy.1.2 healthy.2.1 healthy.2.2
  have restarts k (_ : k ≤ j) (h : RestartAt r y k) : evtTime r k ≤ evtTime r i := by
    obtain ⟨u, hu⟩ := Family.restart_event hv h
    have hbound := restart_event_le_gst_of_healthy hv healthy.2.2 (List.mem_of_getElem? hu)
    rw [Family.evtTime_of hu]
    exact hbound.trans hg
  have hobs : max (evtTime r i) T ≤ r.2.horizon :=
    max_le ((le_add_of_nonneg_right r.1.ΔAC_pos.le).trans (hT.trans ready.2.1)) ready.2.1
  have eq : (honestAt r.2 (max (evtTime r i) T))ᶜ =
      r.2.key ⁻¹' (↑(r.2.point.faultyAt (max (evtTime r i) T)) : Set V) := by
    ext k
    simp only [Set.mem_compl_iff, mem_honestAt, Set.mem_preimage, Finset.mem_coe, not_not]
    rfl
  have hf : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    have h := healthy.2.2.2.1.1
    change (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V at h
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [h])
  have faults : (honestAt r.2 (max (evtTime r i) T))ᶜ.ncard <
      2 * (sp ep r.1 hn).toParams.fg.q - Fintype.card V := by
    rw [eq, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · have hcard := Finset.card_le_card (r.2.point.faultyAt_mono hobs)
      change (r.2.point.faultyAt _).card < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
      change 3 * (r.2.point.faultyAt r.2.horizon).card < Fintype.card V at hf
      omega
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  exact final_window_onChain hn hv run P net source hx ((le_max_left g 0).trans hg) call
    (hji.trans ready.2.1) hji ht restarts ready faults nonGenesis hspan hslot ancestry height

open Goldilocks in
/-- Use the actual accepted child to find its parent in the later store. Coherence
identifies that parent with the end of the earlier anchor's honest line. -/
private theorem accepted_anchor_step (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {x y : V} {i j : Nat}
    {B C P : Beacon (Fintype.card V)} (first : AcceptAt r x i B) (second : AcceptAt r y j C)
    (hx : r.2.point.HonestAt x (evtTime r i)) (hy : r.2.point.HonestAt y (evtTime r j))
    (parent : C.parent = some P.root) (line : Anc (HonestBlocks r) B P)
    (rises : let st := (Reads.atCut r y (j + 1)).node.fg
      let gp := (Family.params (Reads.atCut r y (j + 1))).toParams.fg
      (st.σ B.root).h < (st.σ P.root).h ∨
        (st.σ P.root).ThSlot + gp.δt ≤ C.slot ∧
          ∃ S : Finset (Fin (Fintype.card V)), gp.q ≤ S.card ∧
            ∀ v ∈ S, ∃ a : FG.Att (Fintype.card V), a.val = v ∧ a.h = (st.σ P.root).h ∧
              a.T = (st.σ P.root).Th ∧ (a ∈ C.fgPayload ∨ st.OnChain P a)) :
    Anc (HonestBlocks r) B C ∧
      ((Reads.atCut r x (i + 1)).node.fg.σ B.root).h <
        ((Reads.atCut r y (j + 1)).node.fg.σ C.root).h := by
  let st := (Reads.atCut r y (j + 1)).node.fg
  have hr := reachable_atCut (r := r) y (j + 1)
  have hC := accepted_mem_post second
  have hB := accepted_mem_post first
  have sx := store_subset_honestBlocks hv (Nat.succ_le_of_lt first.1) hx
  have sy := store_subset_honestBlocks hv (Nat.succ_le_of_lt second.1) hy
  have coh := (heldBlocks_coherent hv hnc).mono honestBlocks_subset_held
  have honestParent : P ∈ HonestBlocks r := by
    cases line with
    | refl => exact sx hB
    | tail _ step => exact step.2.1
  obtain ⟨Q, hQ, hroot⟩ := Store.parent_held hr hC parent
  have hP : P ∈ st.tree := coh.1 (sy hQ) honestParent hroot ▸ hQ
  have bp := store_anc_of_honest_anc coh sy line hP
  have bc : st.Anc B C := bp.tail ⟨hP, hC, parent⟩
  have hBy : B ∈ st.tree := by
    rcases bp.cases_head with eq | ⟨_, step, _⟩
    · exact eq.symm ▸ hP
    · exact step.1
  refine ⟨bc.mono sy, ?_⟩
  rw [ProtocolBlocks.σ_eq_of_mem (reachable_atCut x (i + 1)) hr coh.1 sx sy hB hBy]
  rcases rises with high | ⟨age, S, quorum, rows⟩
  · exact high.trans_le (Healing.h_le_of_store_anc hr (.single ⟨hP, hC, parent⟩))
  · have cross := ProtocolBlocks.cross_of_rows hr hC hP parent S quorum rows age
    have prior := Healing.h_le_of_store_anc hr bp
    omega

/-- At gap two the later proposal reads the pre-event FG store. Its predecessor
committee has an honest majority, and its honest seats have already cast by `z`.
This does not say which line those casts follow. -/
theorem final_gap_two_predecessor {g a z : Time} {u j : Nat}
    {C D : Beacon (Fintype.card V)} (healthy : HealthyRun r g) (drained : DrainedAt ep r g a u z)
    (hu : u ≤ C.slot) (gap : D.slot = C.slot + 2) (hz : slotStart r D.slot ≤ z) :
    let s := C.slot + 1
    let y := r.2.key D.proposer
    (proposalRead ep r j y (slotStart r D.slot)).node.fg = (Reads.atCut r y j).node.fg ∧
      CommitteeHonestHalf r s ∧
      ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
        ∃ b i, EmittedAt r b i ∧ b.signer = k ∧ b.slot = s := by
  intro s y
  have : Nonempty V := ⟨y⟩
  have hΔ := r.1.ΔAC_pos
  have mono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.mul_nonneg (by decide) hΔ.le)
  have hg : g ≤ slotStart r C.slot := (gst_le_of_drained drained).trans
    (mono ((Nat.sub_le _ _).trans hu))
  have hdeadline : slotStart r s + 3 * r.1.ΔAC ≤ z := by
    have hstart : slotStart r D.slot = slotStart r s + 4 * r.1.ΔAC := by
      have hslot : D.slot = s + 1 := gap
      rw [hslot, slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one, slotStart]
    linarith only [hz, hstart, hΔ]
  refine ⟨?_, committeeHonestHalf_of_healthy_gst healthy.1.1 healthy.2.2
    (hg.trans (mono (Nat.le_succ _))), ?_⟩
  · rw [gap]
    exact proposalRead_fg_eq_atCut r y j s
  · exact honest_seat_casts healthy.1.1 drained.2.2.2.2.2 healthy.2.2.2.1.2 s
      (Nat.succ_pos _) (by simpa only [slotStart, s, Nat.add_sub_cancel] using hg) hdeadline

open Goldilocks Family FGProjection.RunCuts in
/-- A high carrier with a directional predecessor cast needs only the lines of the
high FG sources before the proposal. The same lines compare its finalized floor
and give viability above that floor, without a cast of the new proposal. -/
theorem final_seed_viable_or_below_floor_of_lines {g a z : Time} {u j p s : Nat}
    (healthy : HealthyRun r g) (drained : DrainedAt ep r g a u z)
    {C D : Beacon (Fintype.card V)} (held : C ∈ HonestBlocks r)
    (high : HighAt r (resetHeight r g) C.root) (proposed : HonestProposal r j D)
    (hs : D.slot = s + 1) (hg : g ≤ slotStart r s) (hz : slotStart r D.slot ≤ z)
    {b : HeadVote (Fintype.card V)} {i : Nat} (cast : EmittedAt r b i) (hsb : b.slot = s)
    (direction : RunExtends r ⟨C.root, .pending⟩ b.target)
    (lines : ∀ l n, n ≤ j →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      RootsComparable r l.target.root C.root)
    {e : LogEntry (params (Reads.atCut r (r.2.key D.proposer) j))}
    (he : (eventLog r (r.2.key D.proposer) j)[p]? = some e) :
    let y := r.2.key D.proposer
    let Φ := Node.frame (proposalRead ep r j y (slotStart r D.slot)).node
    Anc (HonestBlocks r) C (fgBeforeCall r y j p).F ∨ C ∈ Φ.viableTree Φ.tree := by
  intro y Φ
  have : Nonempty V := ⟨y⟩
  obtain ⟨hv, hnc⟩ := healthy.1
  have half := committeeHonestHalf_of_healthy_gst hv healthy.2.2
    (g_le_floor g (4 * r.1.ΔAC) (Int.mul_pos (by decide) r.1.ΔAC_pos))
  have sources := attSourcedByLock_high hv hnc (resetCut_le_horizon drained)
    (highSourceFloor_of hv hnc drained half)
  have coh := heldBlocks_coherent hv hnc
  obtain ⟨x, k, hk, hx, X, hX, hXr, hXh⟩ := highAt_iff.mp high
  have hXC : X = C := coh.1 (mem_heldBlocks.mpr ⟨x, k, hX⟩) (honestBlocks_subset_held held) hXr
  subst X
  have hj := (List.getElem?_eq_some_iff.mp proposed.1.1).1
  have htime := proposed_evtTime proposed.1
  have hy : r.2.point.HonestAt y (r.2.cutTime j) := fun hf =>
    proposed.2 (r.2.point.faultyAt_mono ((cutTime_le hv (Nat.le_succ j) hj).trans
      (htime.symm ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le)) hf)
  have hfg : (proposalRead ep r j y (slotStart r D.slot)).node.fg =
      (Reads.atCut r y j).node.fg := by
    rw [hs]
    exact proposalRead_fg_eq_atCut r y j s
  have floor := voterFinalized_comparable hv hnc drained sources hk hx hX hXh hj.le hy lines
  rcases opening_seed_viable_of_predecessor_cast ⟨hv, hnc⟩ drained held hX hXh proposed hs hg hz
      (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1) cast hsb direction hfg floor
      (fun hC hF hH => fg_line_viable_step hv drained held j hj.le
        (honestTargetsOnLineBefore_of_lines coh sources lines) y hy C hC hF .refl hH) with h | h
  · exact Or.inl (seed_below_accepting_floor hv proposed he h)
  · exact Or.inr h

open Goldilocks Family in
/-- A recent proposer lock has the predecessor label. Its honest optimistic
supporter gives a common descendant with the earlier anchor by next-slot carry. -/
theorem final_recent_lock_comparable_of_next_ballots {j s : Nat}
    (clean : CleanRun r) {C D : Beacon (Fintype.card V)} (proposed : HonestProposal r j D)
    (hs : D.slot = s + 1) (half : CommitteeHonestHalf r s)
    (next : ∀ b i, EmittedAt r b i → r.2.point.HonestAt (r.2.key b.signer) r.2.horizon →
      b.signer ∈ r.2.sel (.c1 s) → b.slot = s → RunExtends r ⟨C.root, .pending⟩ b.target) :
    let t := slotStart r D.slot
    let y := r.2.key D.proposer
    let L := proposalRead ep r j y t
    let Φ := eraseFrame (Node.frame L.node)
    let A := eraseState L.node.ac
    C ∈ (Node.frame L.node).tree → ∀ l ∈ AC.live (params L) A Φ t, s ≤ l.slot →
      Extends Φ ⟨C.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨C.root, .pending⟩ := by
  intro t y L Φ A held
  have hv := clean.1
  have ht : t = slotStart r (s + 1) := congrArg (slotStart r) hs
  have he : r.2.events[j]? = some (.tick y t) := proposed.1.1
  have hj := (List.getElem?_eq_some_iff.mp he).1
  have htime := proposed_evtTime proposed.1
  have hy : r.2.point.HonestAt y (r.2.cutTime j) := fun hf =>
    proposed.2 (r.2.point.faultyAt_mono ((cutTime_le hv (Nat.le_succ j) hj).trans
      (htime.symm ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le)) hf)
  have hfg : L.node.fg = (Reads.atCut r y j).node.fg := by
    change (proposalRead ep r j y t).node.fg = _
    rw [ht]
    exact proposalRead_fg_eq_atCut r y j s
  have hsub : L.node.fg.tree ⊆ HonestBlocks r := hfg ▸ store_subset_honestBlocks hv hj.le hy
  have hreach : L.node.fg.Reachable (epbsAC (params L)).genesisPayload := by
    rw [hfg]
    exact (AC.nodeChain_iff.mp (nodeChain_atCut r y j)).1
  have hslot : (params L).slot t = s + 1 := ht ▸ slot_slotStart L s
  have hpred : (params L).slot t - 1 = s := by omega
  have hlocks : A.locks = (Reads.atCut r y j).node.ac.locks := locks_proposalRead r hv ht he
  have bound := (AC.lockSlot_iff.mp (lockSlot_proposalRead r hv ht he).1).2
  have recent := live_lock_comparable_of_counted_seed clean hreach hsub held (t := t)
  rw [hpred] at recent
  apply recent
  intro m hm hRecent
  have label : m.slot = s := Nat.le_antisymm (bound m hm).1 hRecent
  obtain ⟨v, i, q, x, hw, _⟩ := lock_writer_atCut hv hj.le hy (hlocks ▸ hm)
  obtain ⟨hi, hil, hvh, hq, hqs, _, hconf, hmx⟩ := writtenBy_iff.mp hw
  have hit : evtTime r i ≤ t := by
    change r.2.cutTime (i + 1) ≤ slotStart r D.slot
    rw [← htime]
    exact cutTime_le hv (Nat.succ_le_succ hi.le) (Nat.succ_le_of_lt hj)
  have kind : q.kind = .optimistic := by
    rcases Compat.confirms_iff.mp hconf with ⟨hk, _⟩ | ⟨hk, _⟩
    · obtain ⟨_, _, _, hqt, _, hreg, _⟩ := regular_event hv v hq hk
      have hclock : q.time = slotStart r (q.slot + 1) + 2 * r.1.ΔAC :=
        (AC.regTally_iff.mp hreg).1
      rw [hqs, label, ← ht] at hclock
      linarith only [hclock, hqt, hit, r.1.ΔAC_pos]
    · exact hk
  obtain ⟨count, support⟩ := optimistic_quorum kind hconf
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have htz : t ≤ r.2.horizon := by
    change slotStart r D.slot ≤ r.2.horizon
    rw [← htime]
    exact laws.cutTime_le_horizon (j + 1) (Nat.succ_le_of_lt hj)
  have hst : slotStart r q.slot ≤ t := by
    rw [hqs, label, ht]
    exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.le_succ s))
      (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)
  have hhalf := committeeHonestHalf_iff.mp half q.slot (by omega) (hst.trans htz)
  obtain ⟨b, i', _, hb, hbs, hxb, _, honest⟩ := optimistic_supporter_emitted hv hil hvh hq kind
    (laws.cutTime_le_horizon (i + 1) (Nat.succ_le_of_lt hil)) hhalf count support
  have bs := hbs.trans (hqs.trans label)
  exact ⟨b, runExtends_trans hmx hxb, next b i' hb honest (bs ▸ emittedAt_seated hv hb) bs⟩

open Goldilocks Family in
/-- The predecessor votes suffice for gap-two parent transfer, once the
earlier anchor is viable at the proposal read or covered by the accepting floor. -/
theorem final_gap_two_parent_of_next_ballots {g a z : Time} {u j p : Nat}
    (healthy : HealthyRun r g) (drained : DrainedAt ep r g a u z)
    {C D : Beacon (Fintype.card V)} (proposed : HonestProposal r j D)
    (hu : u ≤ C.slot) (gap : D.slot = C.slot + 2) (hz : slotStart r D.slot ≤ z)
    (next : ∀ b i, EmittedAt r b i → r.2.point.HonestAt (r.2.key b.signer) r.2.horizon →
      b.signer ∈ r.2.sel (.c1 (C.slot + 1)) → b.slot = C.slot + 1 →
      RunExtends r ⟨C.root, .pending⟩ b.target)
    {e : LogEntry (params (Reads.atCut r (r.2.key D.proposer) j))}
    (he : (eventLog r (r.2.key D.proposer) j)[p]? = some e) (hc : e.cut = .fg (.block D true)) :
    let y := r.2.key D.proposer
    let L := proposalRead ep r j y (slotStart r D.slot)
    let pre := fgBeforeCall r y j p
    let raw := Node.frame L.node
    (Anc (HonestBlocks r) C pre.F ∨ C ∈ raw.viableTree raw.tree) →
    ∃ P ∈ HonestBlocks r, D.parent = some P.root ∧ Anc (HonestBlocks r) C P ∧ P ∈ pre.tree := by
  intro y L pre raw hcase
  classical
  let s := C.slot + 1
  have hs : D.slot = s + 1 := gap
  have hv := healthy.1.1
  have hg : g ≤ slotStart r s := (gst_le_of_drained drained).trans
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega))
      (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le))
  apply held_parent_of_drained_accept_of_slotStart healthy.1 drained proposed hs hg hz he hc
  rcases hcase with hfloor | viable
  · exact Or.inl hfloor
  have hcall := isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1
  have hsy : slotStart r s ≤ r.2.horizon :=
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (show s ≤ D.slot by omega))
      (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)).trans (hz.trans drained.2.2.2.2.2)
  obtain ⟨hfg, half, emits⟩ := final_gap_two_predecessor (j := j) healthy drained hu gap hz
  have bad := committeeHonestHalf_iff.mp half s le_rfl hsy
  let seats := r.2.sel (.c1 s)
  let honest := fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  let H := seats.filter honest
  have size := hv.selValid (.c1 s)
  change seats.card = min ep.headSeats (Fintype.card V) at size
  have hcard := Finset.card_filter_add_card_filter_not (s := seats) honest
  have majority : seats.card < 2 * H.card := by
    change 2 * (seats.filter fun k => ¬ honest k).card < min (Fintype.card V) ep.headSeats at bad
    rw [Nat.min_comm, ← size] at bad
    change seats.card < 2 * (seats.filter honest).card
    omega
  have casts : ∀ k ∈ H, honest k ∧ ∃ b i, b.signer = k ∧ b.slot = s ∧ EmittedAt r b i ∧
      RunExtends r ⟨C.root, .pending⟩ b.target := by
    intro k hk
    obtain ⟨hseat, hh⟩ := Finset.mem_filter.mp hk
    obtain ⟨b, i, hb, hkey, bs⟩ := emits k hseat hh
    exact ⟨hh, b, i, hkey, bs, hb, next b i hb
      (hkey.symm ▸ hh) (hkey.symm ▸ hseat) bs⟩
  have votes := proposal_votes_of_emitted_casts healthy.1 drained proposed hs hg hz hcall H
    hfg viable casts
  let Φ := eraseFrame raw
  have hΦ : Φ = eraseFrame (Node.frame (Reads.atCut r y j).node) := by
    change eraseFrame L.node.fg.toFrame = _
    rw [hfg]
    rfl
  obtain ⟨_, hR, _, hF, _⟩ := frame_wellFormed_atCut r y j
  have hroots : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree := by
    rw [hΦ]; exact hR
  have floor : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨C.root, .pending⟩ := by
    rw [hΦ]
    exact hF _ ⟨eraseBlock C, hΦ ▸ ⟨C, viable.1, rfl⟩, rfl⟩
  have hmajority : (params L).committeeSize ≤ 2 * H.card := by
    change min (Fintype.card V) ep.headSeats ≤ 2 * H.card
    rw [Nat.min_comm, ← size]
    exact majority.le
  have hslot : (params L).slot (slotStart r D.slot) = s + 1 :=
    congrArg (slotStart r) hs ▸ slot_slotStart L s
  have held : C ∈ raw.tree := viable.1
  have recent := final_recent_lock_comparable_of_next_ballots healthy.1 proposed hs half
    next held
  refine Or.inr ⟨hfg, C, viable, .refl, by omega, ?_, H, Finset.filter_subset _ _, majority, casts⟩
  refine proposer_anchor_of_directional_votes hroots floor H hmajority (fun k hk => ?_) ?_
  · obtain ⟨b, held, key, support, path, _⟩ := votes k hk
    exact ⟨b, support, held, key, path⟩
  · intro l hl hls
    change (params L).slot (slotStart r D.slot) - 1 ≤ l.slot at hls
    rw [hslot, Nat.add_sub_cancel] at hls
    exact recent l hl hls

open Goldilocks in
/-- A high lock protecting the earlier anchor before the next slot must count an
honest vote for that anchor itself, in its opening slot, with PENDING status. -/
theorem final_opening_vote_of_early_lock {g : Time} {n : Nat}
    (healthy : HealthyRun r g) {l : Lock}
    (lock : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) {C : Beacon (Fintype.card V)} (held : C ∈ HonestBlocks r)
    (hCL : RunExtends r ⟨C.root, .pending⟩ l.target)
    (early : r.2.cutTime n < slotStart r (C.slot + 1)) :
    l.slot = C.slot ∧ ∃ b j, j < n ∧ EmittedAt r b j ∧ b.slot = C.slot ∧
      b.target = ⟨C.root, .pending⟩ ∧ r.2.point.HonestAt (r.2.key b.signer) r.2.horizon := by
  have : Nonempty V := ⟨r.2.key C.proposer⟩
  obtain ⟨hv, hnc⟩ := healthy.1
  have half := committeeHonestHalf_of_healthy_gst hv healthy.2.2
    (g_le_floor g (4 * r.1.ΔAC) (Int.mul_pos (by decide) r.1.ΔAC_pos))
  obtain ⟨_, b, j, hj, hb, hs, hLb, honest, _⟩ :=
    refinedCountedBefore_of_run_horizon hv half l n (highLock_iff.mp lock).1
  have coh := (heldBlocks_coherent hv hnc).mono honestBlocks_subset_held
  obtain ⟨F, _, path⟩ := runExtends_iff.mp (runExtends_trans hCL hLb)
  obtain ⟨B, hB, hBr, hCB⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) coh.1 held path
  have shape := honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) b j hb B hB hBr
  have lower := (hCB.slot_le coh).1.trans shape.1
  have hlabel := (emittedAt_time hv hb).1.trans (cutTime_le hv (Nat.succ_le_of_lt hj) hn)
  rw [hs] at hlabel
  have upper : l.slot < C.slot + 1 := by
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h)
      (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le))) (hlabel.trans_lt early)
  have label : l.slot = C.slot := by omega
  have voteSlot := hs.trans label
  have same : C = B := by
    by_contra h
    have strict := (hCB.slot_le coh).2 h
    have ble := shape.1
    omega
  have pending := shape.2 (same ▸ voteSlot.symm)
  refine ⟨label, b, j, hj, hb, voteSlot, ?_, honest⟩
  have root : b.target.root = C.root := hBr.symm.trans (congrArg (·.root) same.symm)
  cases h : b.target
  simpa only [h, Node.mk.injEq] using And.intro root pending

open Goldilocks FGProjection.RunCuts in
/-- A high FG row released strictly before the predecessor slot gives a directional
prefix for that slot's honest HEADs. The row need not name the honest proposal itself;
its target must be on or above the prefix in the signer's held chain. -/
theorem final_predecessor_carry_of_high_row {g a z : Time} {u s i : Nat} {w : V} {t : Time}
    (healthy : HealthyRun r g) (drained : DrainedAt ep r g a u z)
    {o : Wire.Object (Fintype.card V)} (send : r.2.SendsAt w i t) (release : o ∈ r.2.releasesAt i)
    (honest : r.2.point.HonestAt w r.2.horizon) {row : FG.Att (Fintype.card V)}
    (msg : o.msg = .data (.fg row)) (high : resetHeight r g < row.h)
    (early : r.2.cutTime (i + 1) < slotStart r s) (deadline : slotStart r s + r.1.ΔAC ≤ z)
    {B : Beacon (Fintype.card V)} (held : B ∈ HonestBlocks r)
    (below : ∀ T ∈ HeldBlocks r, T.root = row.T → Anc (HeldBlocks r) B T) :
    ∀ b j, EmittedAt r b j → b.slot = s → RunExtends r ⟨B.root, .pending⟩ b.target := by
  have : Nonempty V := ⟨w⟩
  obtain ⟨hv, hnc⟩ := healthy.1
  have half := committeeHonestHalf_of_healthy_gst hv healthy.2.2
    (g_le_floor g (4 * r.1.ΔAC) (Int.mul_pos (by decide) r.1.ΔAC_pos))
  have sources := attSourcedByLock_high hv hnc (resetCut_le_horizon drained)
    (highSourceFloor_of hv hnc drained half)
  obtain ⟨l, hl, T, hT, hTr, L, hL, hLr, hTL⟩ :=
    attSourcedByLock_iff.mp sources i w t o send release honest row msg high
  obtain ⟨⟨L', hL', hR⟩, b₀, j₀, hj₀, hb₀, hs₀, _, _, _⟩ :=
    refinedCountedBefore_of_run_horizon hv half l (i + 1) (highLock_iff.mp hl).1
  have hi : i + 1 ≤ r.2.events.length := by
    rcases send with he | ⟨_, he⟩ <;> exact Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp he).1
  have hlabel := (emittedAt_time hv hb₀).1.trans (cutTime_le hv (Nat.succ_le_of_lt hj₀) hi)
  rw [hs₀] at hlabel
  have age : l.slot < s := by
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h)
      (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le))) (hlabel.trans_lt early)
  have hz : r.2.cutTime (i + 1) ≤ z :=
    early.le.trans ((le_add_of_nonneg_right r.1.ΔAC_pos.le).trans deadline)
  have hcoh := heldBlocks_coherent hv hnc
  have same := hcoh.1 (honestBlocks_subset_held hL') hL (hR.trans hLr.symm)
  obtain ⟨v, k, τ, hk, hτ, hcut, hh, hLk⟩ := same ▸ hL'
  have path : Anc (HonestBlocks r) B L :=
    (store_anc_of_held_anc hcoh ((below T hT hTr).trans hTL) hLk).mono
      (fun _ h => ⟨v, k, τ, hk, hτ, hcut, hh, h⟩)
  intro b j hb hs
  have castTime := (emittedAt_time hv hb).2
  rw [hs] at castTime
  have above := highCarry_at hv hnc drained half (by omega) le_rfl
    l (i + 1) hl hi hz b j hb (castTime.trans deadline) (hs ▸ age)
  have carry : RunExtends r ⟨l.target.root, .pending⟩ b.target :=
    runExtends_of_ballotAbove hv hnc above (fun h => (h rfl).elim)
  have toLock := runExtends_pending_of_anc (honestChildBinds hv hnc) held path .pending
  exact runExtends_trans (hLr ▸ toLock) carry

open Goldilocks Model FGProjection.RunCuts in
/-- Own acceptance is recovered at each selected proposal. The parent and progress
supplier sees the indexed accepting calls: slot spacing alone gives no height rise. -/
theorem final_window_of_anchor_parents (hn : 0 < (pubOf r.1).n) {g T : Time} {X : ℕ+}
    (healthy : HealthyRun r g) (svc : RegimeService ep V)
    (run : Growing.FGLocalRun (epbsAC (sp ep r.1 hn)).genesisPayload (honestAt r.2)
      ((runTrace r.2 hn).HonestBlocksAt (honestAt r.2)) (runTrace r.2 hn).projFG)
    {s : Nat} (hs : 0 < s) (hspan : 3 * ep.fgSlots ≤ ep.timeout)
    (pastHeal : (epbsSystem ep V).heal (epbsContract ep) .final X g r < slotStart r s)
    (duties : ∀ j ∈ [0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots],
      Blocks.HonestReadyIn r.2.point r.2.key (fun u => r.2.sel (.proposer u))
        (s + j) ((epbsSystem ep V).cDur (epbsContract ep) r) (slotStart r (s + j)) r.1.ΔAC)
    (hT : slotStart r (s + 3 * ep.fgSlots) + r.1.ΔAC ≤ T) (horizon : T ≤ r.2.horizon)
    (parents : ∀ (I : Fin 4 → Nat) (P : Fin 4 → Beacon (Fintype.card V)),
      (∀ j, HonestProposal r (I j) (P j)) →
      (∀ j : Fin 4, (P j).slot = s + (j : Nat) * ep.fgSlots) →
      (∀ j, let y := r.2.key (P j).proposer
        ∃ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y (I j))))
          (o : Wire.Object (Fintype.card V)), (eventLog r y (I j))[p]? = some e ∧
            e.origin = .own (some (.propose (P j).slot)) o true ∧ e.cut = .fg (.block (P j) true)) →
      ∀ j : Fin 3,
        let B := P j.castSucc
        let C := P j.succ
        let L := Reads.atCut r (r.2.key C.proposer) (I j.succ + 1)
        let st := L.node.fg
        let gp := (Family.params L).toParams.fg
        ∃ Q : Beacon (Fintype.card V), C.parent = some Q.root ∧ Anc (HonestBlocks r) B Q ∧
          ((st.σ B.root).h < (st.σ Q.root).h ∨
            (st.σ Q.root).ThSlot + gp.δt ≤ C.slot ∧
              ∃ S : Finset (Fin (Fintype.card V)), gp.q ≤ S.card ∧
                ∀ v ∈ S, ∃ a : FG.Att (Fintype.card V), a.val = v ∧ a.h = (st.σ Q.root).h ∧
                  a.T = (st.σ Q.root).Th ∧ (a ∈ C.fgPayload ∨ st.OnChain Q a))) :
    ∃ i B, Proposed ep r i B ∧ B.slot = s ∧ B.root ≠ ep.genesisRoot ∧
      ReadyRead ep r (r.2.key B.proposer) (slotStart r s) ∧
      ∀ y, ReadyRead ep r y T → ∃ status, OnChain ep r .finalized y T (eraseBlock B) status := by
  obtain ⟨I, P, proposals⟩ := final_window_proposals healthy.1.1 hs (hT.trans horizon) duties
  have slots (j : Fin 4) := (proposals j).2.1
  have own (j : Fin 4) := proposal_own_accept healthy.1.1 healthy.1.2
    (proposals j).1 (by rw [slots j]; omega)
  have accepted (j : Fin 4) := (own j).1
  have lines := parents I P (fun j => (proposals j).1) slots (fun j => (own j).2)
  have honest (j : Fin 4) : r.2.point.HonestAt (r.2.key (P j).proposer) (evtTime r (I j)) := by
    rw [(proposals j).1.1.evtTime_eq_slotStart]
    exact fun bad => (proposals j).1.2
      (r.2.point.faultyAt_mono (le_add_of_nonneg_right r.1.ΔAC_pos.le) bad)
  have step (j : Fin 3) : Anc (HonestBlocks r) (P j.castSucc) (P j.succ) ∧
      ((Reads.atCut r (r.2.key (P j.castSucc).proposer) (I j.castSucc + 1)).node.fg.σ
        (P j.castSucc).root).h <
      ((Reads.atCut r (r.2.key (P j.succ).proposer) (I j.succ + 1)).node.fg.σ
        (P j.succ).root).h := by
    obtain ⟨_, parent, line, rows⟩ := lines j
    exact accepted_anchor_step healthy.1.1 healthy.1.2
      (accepted j.castSucc) (accepted j.succ) (honest j.castSucc) (honest j.succ) parent line rows
  have bound j := store_subset_honestBlocks healthy.1.1
    (Nat.succ_le_of_lt (accepted j).1) (honest j)
  have coherent := (heldBlocks_coherent healthy.1.1 healthy.1.2).mono honestBlocks_subset_held
  obtain ⟨ancestry, height⟩ := final_anchor_steps_at_last I P accepted coherent.1 bound
    (fun _ h => store_anc_of_honest_anc coherent (bound 3) h (accepted_mem_post (accepted 3)))
    (fun j => (step j).1) (fun j => (step j).2)
  have time3 : evtTime r (I 3) = slotStart r (s + 3 * ep.fgSlots) :=
    (proposals 3).1.1.evtTime_eq_slotStart.trans (congrArg (slotStart r) (slots 3))
  have hmono : slotStart r s ≤ evtTime r (I 3) := by
    rw [time3]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right s (3 * ep.fgSlots))
      (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)
  have hfit := final_reset_horizon_fit (r := r) X g hspan
  have reserve : 0 ≤ (resetCoeff ep X : Time) + (12 * (ep.fgSlots : Time) - 2) := by
    have h : (2 : Time) ≤ ep.fgSlots := by exact_mod_cast ep.two_le_fgSlots
    exact add_nonneg (Int.natCast_nonneg _) (by linarith only [h])
  have readyFirst : (epbsSystem ep V).ready (epbsContract ep) g r ≤ evtTime r (I 3) :=
    (le_add_of_nonneg_right (mul_nonneg reserve r.1.ΔAC_pos.le)).trans
      (hfit.trans (pastHeal.le.trans hmono))
  change max g 0 + (epbsSystem ep V).cDur (epbsContract ep) r + 1 ≤ evtTime r (I 3) at readyFirst
  have hc : 0 ≤ (epbsSystem ep V).cDur (epbsContract ep) r :=
    mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le
  have catchStart : max g 0 ≤ max 0 (evtTime r (I 3) + r.1.ΔAC -
      (epbsSystem ep V).cDur (epbsContract ep) r - 1) :=
    (show max g 0 ≤ _ by linarith only [readyFirst, r.1.ΔAC_pos]).trans (le_max_right _ _)
  refine ⟨I 0, P 0, (proposals 0).1.1, by simpa using slots 0, (proposals 0).2.2.1, ?_, ?_⟩
  · simpa using (proposals 0).2.2.2
  · intro y ready
    exact final_window_onChain_of_healthy hn healthy svc run P (accepted 3) (honest 3)
      (by linarith only [readyFirst, hc])
      (time3.symm ▸ hT) catchStart ready (proposals 3).2.2.1 hspan slots ancestry height

end Consensus.EpbsGoldilocks
end
