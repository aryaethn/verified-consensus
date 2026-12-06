module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadExtension
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainInput
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadHeadWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWildcardCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # `ReadHeadCover` on the Sleepy path

A reader ready at cuts `i ≤ k`: its earlier confirmed read `x` lies below its record `c` at `i`,
written by its own selection `(j₀, q)` of some slot `s`. When the floor at `k` does not cover
`x` and `k` reads after the slot-1 update, `k` reads in some update window `m`
(`readWindow_of_readyCut`), and the selection is before `k`, so `s ≤ m + 2`, and a regular
selection has `s ≤ m`.
* `s ≤ m`: every slot-`(m+1)` honest ballot is above `c` (`headExtends`, a premise), so the
  majority replay covers `x` (`headRead_extends_of_update_window`).
* `s ∈ {m+1, m+2}` (same-slot optimistic records): the record's own lock covers `x`
  (`headRead_extends_of_lock`), or, once the lock was clipped, a wildcard cover of the
  score view (`SameSlotCoverAt`).
Named inputs: the walk domain at `k` (`ReadDomainAt`), the read's root in the read frame with
older resolved splits (`ReadFrameAt`), the lock or the score-view wildcard cover at `k`
(`SameSlotCoverAt`), and reads before the slot-1 update (`EarlyReadCover`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Named input: the earlier read is rooted in the read frame, and every resolved split at or
below it is older than the read clock's slot.** -/
def ReadFrameAt (r : (epbsSystem ep V).Run) : Prop :=
  ∀ y i k, i ≤ k → ReadyCut r y i → ReadyCut r y k →
    ∀ j₀ q s, j₀ < i →
      SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
    let x := confirmedReadAtCut r y i
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    ¬ RunExtends r x ⟨Φ.F.root, .pending⟩ →
      (∃ X ∈ Φ.tree, X.root = x.root) ∧
        ∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ ⟨C.root, st⟩ x →
          C.slot < (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time

theorem readFrameAt_iff {r : (epbsSystem ep V).Run} : ReadFrameAt r ↔
    ∀ y i k, i ≤ k → ReadyCut r y i → ReadyCut r y k →
      ∀ j₀ q s, j₀ < i →
        SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
      let x := confirmedReadAtCut r y i
      let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
      ¬ RunExtends r x ⟨Φ.F.root, .pending⟩ →
        (∃ X ∈ Φ.tree, X.root = x.root) ∧
          ∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ ⟨C.root, st⟩ x →
            C.slot < (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time :=
  Iff.rfl

/-- **Named input: a same-slot record is covered at the read cut by its own lock, or by the
score view's wildcard cover.** For an optimistic selection (`s` is the selection's slot). The
record's lock is still held unexpired above `x` (the lock route,
`written_lock_retained` with `ReadDomainAlong`), or, after the lock was clipped (a selection
before the reader's own payload sample), the read's score view has a wildcard cover above `x`
(`ReadWildcardCover`, the status-vote route). -/
def SameSlotCoverAt (r : (epbsSystem ep V).Run) : Prop :=
  ∀ y i k, i ≤ k → ReadyCut r y i → ReadyCut r y k →
    ∀ j₀ q s, j₀ < i →
      SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
      s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) →
    let x := confirmedReadAtCut r y i
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    (Family.params L).slot L.time ≤ s + 1 → ¬ RunExtends r x ⟨Φ.F.root, .pending⟩ →
      (∃ l₀ : Lock, l₀ ∈ L.node.ac.locks ∧ (Family.params L).slot L.time ≤ l₀.expiry ∧
        (∃ C ∈ Φ.tree, C.root = l₀.target.root) ∧ Extends Φ x l₀.target) ∨
      ReadWildcardCover r y k x

theorem sameSlotCoverAt_iff {r : (epbsSystem ep V).Run} : SameSlotCoverAt r ↔
    ∀ y i k, i ≤ k → ReadyCut r y i → ReadyCut r y k →
      ∀ j₀ q s, j₀ < i →
        SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
        s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) →
      let x := confirmedReadAtCut r y i
      let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      (Family.params L).slot L.time ≤ s + 1 → ¬ RunExtends r x ⟨Φ.F.root, .pending⟩ →
        (∃ l₀ : Lock, l₀ ∈ L.node.ac.locks ∧ (Family.params L).slot L.time ≤ l₀.expiry ∧
          (∃ C ∈ Φ.tree, C.root = l₀.target.root) ∧ Extends Φ x l₀.target) ∨
        ReadWildcardCover r y k x := Iff.rfl

/-- **Named input: `ReadHeadCover` for read cuts before the slot-1 update `t_2 + 2Δ`.** -/
def EarlyReadCover (r : (epbsSystem ep V).Run) : Prop :=
  ∀ y i k, i ≤ k → ReadyCut r y i → ReadyCut r y k → r.2.cutTime k < 10 * r.1.ΔAC →
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let x := confirmedReadAtCut r y i
    RunExtends r x ⟨Φ.F.root, .pending⟩ ∨ Extends Φ x (headReadAtCut r y k)

theorem earlyReadCover_iff {r : (epbsSystem ep V).Run} : EarlyReadCover r ↔
    ∀ y i k, i ≤ k → ReadyCut r y i → ReadyCut r y k → r.2.cutTime k < 10 * r.1.ΔAC →
      let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      let x := confirmedReadAtCut r y i
      RunExtends r x ⟨Φ.F.root, .pending⟩ ∨ Extends Φ x (headReadAtCut r y k) := Iff.rfl

/-- A logged entry belongs to an event of its node. -/
private theorem eventLog_node {r : (epbsSystem ep V).Run} {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (h : (eventLog r y j)[p]? = some e) :
    ∃ ev, r.2.events[j]? = some ev ∧ ev.node = y := by
  unfold eventLog at h
  cases hev : r.2.events[j]? with
  | none => simp only [hev] at h; simp at h
  | some ev =>
    refine ⟨ev, rfl, ?_⟩
    cases ev with
    | tick v t =>
      simp only [hev] at h
      split_ifs at h with hyv
      · exact hyv.symm
      · simp at h
    | deliver v o t =>
      simp only [hev] at h
      split_ifs at h with hyv
      · exact hyv.symm
      · simp at h
    | restart v t =>
      simp only [hev] at h
      split_ifs at h with hyv
      · exact hyv.symm
      · simp at h

open Classical in
/-- **`ReadHeadCover` on the Sleepy path**, from event safety and `headExtends` (premises, to
avoid an import cycle) and the named inputs. -/
theorem readHeadCover_of_inputs {r : (epbsSystem ep V).Run} (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    (hext : ∀ y i p s x, r.2.point.HonestAt y (evtTime r i) → SlottedConfirmation r y i p s x →
      ∀ w (j q : Nat) (e : LogEntry (Family.params (Reads.atCut r w j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w j))))
        (a : HeadVote (Fintype.card V)), r.2.point.HonestAt w (evtTime r j) →
        (eventLog r w j)[q]? = some e → e.cut = .ac ℓ → (∃ em ∈ ℓ.emits, em.msg = .head a) →
        s < a.slot → RunExtends r x a.target)
    (hAt : ReadDomainAt r) (hFrame : ReadFrameAt r) (hSame : SameSlotCoverAt r)
    (hEarly : EarlyReadCover r) : ReadHeadCover r := by
  rw [readHeadCover_iff]
  intro y i k hik hi hk
  have hclean := hrun.1
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hci : HonestCut r y i := ⟨hi.1, hi.2.1⟩
  have hck : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  -- the floor at `k`
  by_cases hF : RunExtends r (confirmedReadAtCut r y i)
      ⟨(Goldilocks.Node.frame (Reads.atCut r y k).node).F.root, .pending⟩
  · exact Or.inl hF
  refine Or.inr ?_
  have hFk : ¬ RunExtends r (confirmedReadAtCut r y i)
      ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ := hF
  by_cases hE : r.2.cutTime k < 10 * r.1.ΔAC
  · rcases earlyReadCover_iff.mp hEarly y i k hik hi hk hE with h | h
    · exact absurd h hF
    · exact h
  -- the floor at `i` is excluded
  have noFloor (h : RunExtends r (confirmedReadAtCut r y i)
      ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩) : False :=
    hFk (floor_coverage_mono hclean hik hck h)
  have hFiHB := store_subset_honestBlocks hv hci.1 hci.2
    ((blockCorrespondence_iff.mp (blockCorrespondence_atCut r y i)).2.2.2)
  obtain ⟨hfx, htip | hxc⟩ := confirmedReadAtCut_record_or_floor r y i
  · exact (noFloor (htip ▸ ⟨_, hFiHB, .refl⟩)).elim
  have hxcR := runExtends_of_honestCut hv hci hxc
  -- the record's writer
  rcases Compat.latestConfirmed_writer r hv y i with hgen | ⟨j₀, hj₀, q, e, he, ℓ, hcut, hw⟩
  · -- a genesis record: the read is the floor
    exfalso
    have hF := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y i)).2.2.2
    have hf : (Goldilocks.Node.frame (Reads.atCut r y i).node).F ∈
        (Goldilocks.Node.frame (Reads.atCut r y i).node).tree := ⟨hF, .refl⟩
    obtain ⟨G, hG, hGr⟩ := root_of_extends ⟨_, hf, rfl⟩ (hfx.trans hxc)
    have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
    have hstore := Goldilocks.Store.accepted_tree _ _ _ _ hreach
    have heq : G = (Family.params (Reads.atCut r y i)).toParams.genesisBlock
        (epbsAC (Family.params (Reads.atCut r y i))).genesisPayload := by
      apply hstore.2.1.1 hG.1 hstore.2.2.1
      exact hGr.trans (congrArg Node.root hgen)
    have hparent : G.parent = none := by rw [heq]; rfl
    have hFeq : (Reads.atCut r y i).node.fg.F = G := by
      rcases hG.2.cases_tail with h | ⟨P, _, hPG⟩
      · exact h.symm
      · exact absurd (hparent.symm.trans hPG.2.2) (by simp)
    have hgf : (⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ : Node) =
        (Reads.atCut r y i).node.ac.latestConfirmed := by
      rw [hFeq, hGr, hgen]
    exact noFloor (hgf ▸ hxcR)
  have main : ∀ s, SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
      Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) (confirmedReadAtCut r y i)
        (headReadAtCut r y k) := by
    intro s hS
    have hy0 : r.2.point.HonestAt y (evtTime r j₀) :=
      (honestCut_of_le hv (Nat.succ_le_of_lt hj₀) hci).2
    have hcE : EventWithin r k (Reads.atCut r y i).node.ac.latestConfirmed :=
      ⟨y, j₀, q, by omega, hy0, confirmedEvent_iff_exists_slot.mpr ⟨s, hS⟩⟩
    obtain ⟨m, g, hg, hgk, hRead, hum, hmu, hjoin, ht1, ht2, hbef⟩ :=
      readWindow_of_readyCut hv hk (not_lt.mp hE)
    obtain ⟨hxΦ, hsplit⟩ := readFrameAt_iff.mp hFrame y i k hik hi hk j₀ q s hj₀ hS hF
    have hterm := readDomainAt_iff.mp hAt y i k hik hi hk hF
    by_cases hsm : s ≤ m
    · -- the majority route
      obtain ⟨-, -, -, hanch⟩ := rawFrame_wellFormed r y k
      have hFg := runExtends_trans (finalized_pending_runExtends hv hclean.2 hgk.le hck)
        (runExtends_of_honestCut hv hck (hanch _ hxΦ))
      refine headRead_extends_of_update_window hrun hsvc hfr hsafe hg hRead hum hmu hjoin hgk
        hk.1 le_rfl hcE hxcR hFg hxΦ hsplit ?_ ⟨ht1, ht2⟩
        hterm
      intro a j ha has
      obtain ⟨q', hq', hqa, hqh⟩ := emittedAt_iff.mp ha
      obtain ⟨e', he', ℓ', hc', em, hem, hm⟩ := (Family.mem_talliesAt hv hq' hqa).1
      obtain ⟨p', hp'⟩ := List.mem_iff_getElem?.mp he'
      have htq := (head_cast_sends hv hq' hqa).2.1
      exact runExtends_trans hxcR (hext y j₀ q s _ hy0 hS _ j p' e' ℓ' a (htq ▸ hqh) hp' hc'
        ⟨em, hem, hm⟩ (by omega))
    · -- the lock route: the read clock is at most slot `m + 2 ≤ s + 1`
      have hsl : (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time ≤ s + 1 := by
        by_contra hn
        have h0 : (0 : Time) ≤ (Reads.atCut r y k).time :=
          le_trans (by unfold updateTime; positivity) ht1
        have hts := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y k)) h0
          ((m + 3 : Nat) : Int)).mpr (by omega)
        change 4 * r.1.ΔAC * ((m + 3 : Nat) : Int) ≤ _ at hts
        unfold updateTime at ht2
        push_cast at hts
        linarith
      -- the record is an optimistic selection of its own slot: a regular one of slot `s ≥ m+1`
      -- happens at `updateTime s`, after every event of the reader before `k`
      have hopt : s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀) := by
        obtain ⟨hs0, hs1 | hs1⟩ := slottedConfirmation_time hv hS
        · have h0 : (0 : Time) ≤ evtTime r j₀ := le_trans (by positivity) hs0
          have hge := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j₀)) h0
            (s : Int)).mp hs0
          have hlt : ¬ ((s : Int) + 1 ≤ (Family.params (Reads.atCut r y j₀)).slot
              (evtTime r j₀)) := fun h => by
            have := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j₀)) h0
              ((s : Int) + 1)).mpr h
            change 4 * r.1.ΔAC * ((s : Int) + 1) ≤ _ at this
            linarith
          omega
        · exfalso
          obtain ⟨ev, hev, hn⟩ := eventLog_node he
          have := hbef j₀ (by omega) ev hev hn
          rw [← Family.evtTime_of hev, hs1] at this
          unfold updateTime at this
          push_cast at this
          have : (s : Int) < m + 1 := by nlinarith
          omega
      rcases sameSlotCoverAt_iff.mp hSame y i k hik hi hk j₀ q s hj₀ hS hopt hsl hF with
        ⟨l₀, hl₀, hexp, hroot, hxl⟩ | hmaj
      · exact headRead_extends_of_lock hrun hsvc hfr hsafe hck hcE hxcR hxΦ
          ⟨hl₀, hexp, hroot, hxl⟩ hterm
      -- the status-vote route: the exact replay on the score view's wildcard cover
      obtain ⟨-, hR, -, -⟩ := rawFrame_wellFormed r y k
      have hdom := walkSpan_domain hrun hfr hsafe hck hcE hxcR
        (AC.anchor (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
          (Goldilocks.Node.frame (Reads.atCut r y k).node) (Reads.atCut r y k).time) hterm
      refine headReadAtCut_extends_of_wildcardCover ⟨anchor_comparable_atCut_raw r hrun hsvc hfr
        hsafe hck le_rfl hk.1 hxΦ hcE hxcR (Reads.atCut r y k).time, hdom,
        fun C hC st hst hac hcx => ?_, hmaj⟩
      refine ⟨hsplit C hC st hst hcx, fun _ hfull => ?_⟩
      subst hfull
      obtain ⟨B, hB, hBr, hcase⟩ := hdom _ hac hcx
      rcases hcase with hp | ⟨hready, -⟩
      · simp at hp
      obtain ⟨P, hP, hPB, -⟩ := hready rfl
      obtain rfl : B = C := hR (Goldilocks.Frame.viableTree_subset hB) hC hBr
      exact ⟨P, hP, hPB⟩
  rcases (Compat.recordWrite_iff.mp hw).2 with ⟨U, hU, hsel, -⟩ | ⟨q', hq', hkind, -, hsel, -⟩
  · exact main _ (slottedConfirmation_iff.mpr ⟨e, he, ℓ, hcut, Or.inr ⟨rfl, U, hU, hsel⟩⟩)
  · exact main _ (SlottedConfirmation.of_regular he hcut hq' hkind rfl hsel)

/-- **Directional read extension on the Sleepy path** (the `extension` field of
`SleepyInvariant`), from event safety and `headExtends` (premises) and the named inputs of
`readHeadCover_of_inputs`. -/
theorem sleepy_read_extension_of_inputs {r : (epbsSystem ep V).Run} (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    (hext : ∀ y i p s x, r.2.point.HonestAt y (evtTime r i) → SlottedConfirmation r y i p s x →
      ∀ w (j q : Nat) (e : LogEntry (Family.params (Reads.atCut r w j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w j))))
        (a : HeadVote (Fintype.card V)), r.2.point.HonestAt w (evtTime r j) →
        (eventLog r w j)[q]? = some e → e.cut = .ac ℓ → (∃ em ∈ ℓ.emits, em.msg = .head a) →
        s < a.slot → RunExtends r x a.target)
    (hAt : ReadDomainAt r) (hFrame : ReadFrameAt r) (hSame : SameSlotCoverAt r)
    (hEarly : EarlyReadCover r) :
    ∀ y i j, i ≤ j → ReadyCut r y i → ReadyCut r y j →
      RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j) :=
  read_extension_of_headCover hrun.1 hsafe
    (readHeadCover_of_inputs hrun hsvc hfr hsafe hext hAt hFrame hSame hEarly)

/-- **Directional read extension on the Sleepy path, with the walk domain discharged**
(`readDomainAt_of_sleepy`). The remaining named inputs are `ReadFrameAt`, `SameSlotCoverAt`
and `EarlyReadCover`. -/
theorem sleepy_read_extension {r : (epbsSystem ep V).Run} (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    (hext : ∀ y i p s x, r.2.point.HonestAt y (evtTime r i) → SlottedConfirmation r y i p s x →
      ∀ w (j q : Nat) (e : LogEntry (Family.params (Reads.atCut r w j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w j))))
        (a : HeadVote (Fintype.card V)), r.2.point.HonestAt w (evtTime r j) →
        (eventLog r w j)[q]? = some e → e.cut = .ac ℓ → (∃ em ∈ ℓ.emits, em.msg = .head a) →
        s < a.slot → RunExtends r x a.target)
    (hFrame : ReadFrameAt r) (hSame : SameSlotCoverAt r) (hEarly : EarlyReadCover r) :
    ∀ y i j, i ≤ j → ReadyCut r y i → ReadyCut r y j →
      RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j) :=
  sleepy_read_extension_of_inputs hrun hsvc hfr hsafe hext
    (readDomainAt_of_sleepy hrun hfr hsafe) hFrame hSame hEarly

end Consensus.EpbsGoldilocks

end
