module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderFloors
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCarrier

/-! Standalone proof targets for the remaining outage reader work. These are
propositions, not assumed facts, and are not inputs to the frozen theorem. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- Compare the actual finalized floors at the gate and the read cut. The
same proof also serves intervening cuts. `fast` is the producer line through
the read cut, not the bounded line at the end of the arming window. -/
def OutageReaderFloors (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t},
    CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
    b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
    let k := ((epbsSystem ep V).trace r).endCut t
    let a := confirmedRead r x T
    OutageLiveFastCompatible r a k → ∀ i ≤ k,
      CompatibleNodes r a ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩

theorem outageReaderFloors : OutageReaderFloors ep V :=
  fun r _ _ _ _ _ _ _ clean adm hout pre post hx ht hy =>
    outage_reader_floors r clean adm hout pre post hx ht hy

/-- Later writes, including later entries of the gate event. The restored
regular comparator and temporal dispatch of historical/optimistic writes are
not replaced by a comparator for arbitrary historical raw results. -/
def OutageReaderLater (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t} {s j : Nat},
    CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
    b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
    b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC →
    r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)) →
    let k := ((epbsSystem ep V).trace r).endCut t
    j < k → ∀ i p u, j ≤ i → i < k → (i = j → 0 < p) → ConfirmedEvent r y i p u →
      NodesComparable r (confirmedRead r x T) u

/-- The raw reader head, not its stored confirmation record. The consumer
already has this frame-local floor premise when it still needs head coverage. -/
def OutageReaderHead (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t},
    CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
    b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
    let k := ((epbsSystem ep V).trace r).endCut t
    let a := confirmedRead r x T
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    Extends Φ ⟨Φ.F.root, .pending⟩ a → Extends Φ a (headReadAtCut r y k)

/-- The voting deadline of the declaration scored by the raw head. Use the
stored read-cut clock, not the timestamp at which the read was requested. -/
noncomputable def outageReaderHeadDeadline (r : (epbsSystem ep V).Run) (y : V) (k : Nat) : Time :=
  let L := Reads.atCut r y k
  let sp := Family.params L
  let s := sp.slot L.time
  let scoreSlot := if sp.ts s + 2 * sp.Δ ≤ L.time then s else s - 1
  sp.ts scoreSlot + sp.Δ

theorem outageReaderHeadDeadline_eq (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    outageReaderHeadDeadline r y k = (let L := Reads.atCut r y k
      let sp := Family.params L
      let s := sp.slot L.time
      let scoreSlot : Nat := if sp.ts s + 2 * sp.Δ ≤ L.time then s else s - 1
      sp.ts scoreSlot + sp.Δ) := by rfl

/-- Slot-indexed ancestry for restored slots. An actual `EmittedAt`
supplies joinedness at the emitting walk (`walkInput_of_head_cast`). The first
slot instead needs arming-window awake coverage through its own cast. -/
def OutagePostWindowCarry (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x},
    CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
    let hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
    let sp := clock ep (Model.pubOf r.1) hn
    let j₁ := outageRestoredLabel sp b₁
    ∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
      (j₁ < v.slot ∨ v.slot = j₁ ∧ r.2.point.AwakeOnClosed (r.2.key v.signer)
        (outageWinStart sp b₀ r.2.horizon) (evtTime r i)) →
      RunExtends r (confirmedRead r x T) v.target

theorem outagePostWindowCarry_iff : OutagePostWindowCarry ep V ↔
    ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x},
      CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
      ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
      let hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
      let sp := clock ep (Model.pubOf r.1) hn
      let j₁ := outageRestoredLabel sp b₁
      ∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
        (j₁ < v.slot ∨ v.slot = j₁ ∧ r.2.point.AwakeOnClosed (r.2.key v.signer)
          (outageWinStart sp b₀ r.2.horizon) (evtTime r i)) →
        RunExtends r (confirmedRead r x T) v.target := by
  rfl

/-- The in-window raw-head consumer uses the declaration's deadline, not the
read time, to select the case. That deadline can still score a successor of
the first restored slot, so this consumer also needs the slot-indexed carry. -/
def OutageReaderHeadInWindow (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  OutagePostWindowCarry ep V →
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t},
    CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
    b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
    let k := ((epbsSystem ep V).trace r).endCut t
    let a := confirmedRead r x T
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    let sp := Family.params (Reads.atCut r y k)
    outageReaderHeadDeadline r y k ≤ outageWinEnd sp b₁ r.2.horizon →
    Extends Φ ⟨Φ.F.root, .pending⟩ a → Extends Φ a (headReadAtCut r y k)

theorem outageReaderHeadInWindow_iff : OutageReaderHeadInWindow ep V ↔
    (OutagePostWindowCarry ep V →
      ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t},
        CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
        ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
        b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
        let k := ((epbsSystem ep V).trace r).endCut t
        let a := confirmedRead r x T
        let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
        let sp := Family.params (Reads.atCut r y k)
        outageReaderHeadDeadline r y k ≤ outageWinEnd sp b₁ r.2.horizon →
        Extends Φ ⟨Φ.F.root, .pending⟩ a → Extends Φ a (headReadAtCut r y k)) := by rfl

/-- The late raw-head consumer takes the post-window carry as an input. -/
def OutageReaderHeadLate (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  OutagePostWindowCarry ep V →
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t},
    CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
    b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
    let k := ((epbsSystem ep V).trace r).endCut t
    let a := confirmedRead r x T
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    let sp := Family.params (Reads.atCut r y k)
    outageWinEnd sp b₁ r.2.horizon < outageReaderHeadDeadline r y k →
    Extends Φ ⟨Φ.F.root, .pending⟩ a → Extends Φ a (headReadAtCut r y k)

theorem outageReaderHeadLate_iff : OutageReaderHeadLate ep V ↔
    (OutagePostWindowCarry ep V →
      ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t},
        CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
        ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
        b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
        let k := ((epbsSystem ep V).trace r).endCut t
        let a := confirmedRead r x T
        let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
        let sp := Family.params (Reads.atCut r y k)
        outageWinEnd sp b₁ r.2.horizon < outageReaderHeadDeadline r y k →
        Extends Φ ⟨Φ.F.root, .pending⟩ a → Extends Φ a (headReadAtCut r y k)) := by rfl

theorem outageReaderHead_of_inWindow_of_late (early : OutageReaderHeadInWindow ep V)
    (late : OutageReaderHeadLate ep V) (carry : OutagePostWindowCarry ep V) :
    OutageReaderHead ep V := by
  intro r avail T b₀ b₁ x y t clean adm hout pre post hx ht hy k a Φ hfloor
  let sp := Family.params (Reads.atCut r y k)
  rcases le_or_gt (outageReaderHeadDeadline r y k) (outageWinEnd sp b₁ r.2.horizon) with h | h
  · exact early carry r clean adm hout pre post hx ht hy h hfloor
  · exact late carry r clean adm hout pre post hx ht hy h hfloor

/-- The first restored vote window is the exceptional predecessor case: its
preceding timeout need not be restored. Bridge from the fixed-window producer,
not from a post-stop service bound that requires a restored predecessor. -/
def OutageFirstRestoredCast (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x} (hn : 0 < (Model.pubOf r.1).n),
    CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → PrefixKernel r b₀ → ReadyRead ep r x T →
    let sp := clock ep (Model.pubOf r.1) hn
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let a := confirmedRead r x T
    ∀ (v : HeadVote (Fintype.card V)) (i : Nat) (d : Time), EmittedAt r v i →
      v.slot = outageRestoredLabel sp b₁ → evtTime r i ≤ d → d ≤ r.2.horizon →
      max 0 (d - η) ≤ outageWinStart sp b₀ r.2.horizon →
      max 0 (d - η) ≤ sp.ts v.slot → r.2.key v.signer ∈ (r.2.point.retain d).readyAt c d →
      OutageHolderLine (r := r) hn T b₀ b₁ a i → OutageLiveFastCompatible r a i →
      RunExtends r a v.target

theorem outageFirstRestoredCast_iff : OutageFirstRestoredCast ep V ↔
    ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x} (hn : 0 < (Model.pubOf r.1).n),
      CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
      ACServiceBefore r b₀ → PostStopService r b₁ → PrefixKernel r b₀ → ReadyRead ep r x T →
      let sp := clock ep (Model.pubOf r.1) hn
      let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
      let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
      let a := confirmedRead r x T
      ∀ (v : HeadVote (Fintype.card V)) (i : Nat) (d : Time), EmittedAt r v i →
        v.slot = outageRestoredLabel sp b₁ → evtTime r i ≤ d → d ≤ r.2.horizon →
        max 0 (d - η) ≤ outageWinStart sp b₀ r.2.horizon →
        max 0 (d - η) ≤ sp.ts v.slot → r.2.key v.signer ∈ (r.2.point.retain d).readyAt c d →
        OutageHolderLine (r := r) hn T b₀ b₁ a i → OutageLiveFastCompatible r a i →
        RunExtends r a v.target := by
  rfl

/-- Counts at or before the first restored regular gate still look back to
the start of the arming window. The gate must be in the run's horizon. -/
theorem first_restored_cast_arming_lookback {r : (epbsSystem ep V).Run} {T b₀ b₁ d : Time}
    (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (horizon : 0 ≤ r.2.horizon) :
    let sp := clock ep (Model.pubOf r.1) hn
    let g : Time := 4 * r.1.ΔAC * outageRestoredLabel sp b₁ + 6 * r.1.ΔAC
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    d ≤ g → d ≤ r.2.horizon → max 0 (d - η) ≤ outageWinStart sp b₀ r.2.horizon := by
  intro sp g η hgate hd
  have hwin : d ≤ outageWinEnd sp b₁ r.2.horizon := by
    rw [outageWinEnd_eq]
    exact le_min (hgate.trans (outage_restored_gate_le_winEnd hout hn)) hd
  exact (max_le_max_left 0 (sub_le_sub_right hwin η)).trans
    (outage_window_start_le hout hn horizon)

/-- Exact-call domain transfer from a previously emitted carrier. A proof must
provide FULL payload readiness and a viable head or status-binding child for
a terminal non-PENDING status. `ServedBy` alone does not provide either. The
predecessor must be strictly earlier, so this cannot use the cast it proves. -/
def OutageRestoredCallDomain (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ y i p j} {a : Node}
    {u v : HeadVote (Fintype.card V)},
    CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ → PostStopService r b₁ →
    HonestHeadAt r y i p v → EmittedAt r u j → j < i → v.slot = u.slot + 1 →
    b₁ ≤ 4 * r.1.ΔAC * u.slot + r.1.ΔAC →
    r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * u.slot) (evtTime r i) →
    RunExtends r a u.target → OutageLiveFastCompatible r a i →
    ∀ (e : LogEntry (Family.params (Reads.atCut r y i)))
      (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))),
      (eventLog r y i)[p]? = some e → e.cut = .ac ℓ →
      let Φ := eraseFrame ℓ.frame
      Extends Φ ⟨Φ.F.root, .pending⟩ a →
      AC.domain (Family.params (Reads.atCut r y i)) (eraseState e.acPre) Φ Φ.tree a

/-- Discharge the exact-call domain obligation using the replayed frame and
the preceding restored HEAD. -/
theorem outageRestoredCallDomain : OutageRestoredCallDomain ep V := by
  intro r avail T b₀ b₁ y i p j a u v clean adm hout post cast prior _ slot restore awake path
    locks e ℓ he hc
  exact restored_domain_at_call clean adm hout post cast prior slot restore awake path locks he hc

/-- Assemble the reader facts from the lines at the actual cuts. The gate uses
the strict prefix at `j`; the finalized-floor proof also needs the line at the
read cut. The gate's output is not an input to either line. -/
theorem outageReaderCover_of_cut_lines (carry : OutagePostWindowCarry ep V)
    (lines : ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x},
      CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
      ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
      let hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
      let a := confirmedRead r x T
      ∀ n ≤ r.2.events.length,
        OutageHolderLine (r := r) hn T b₀ b₁ a n ∧ OutageLiveFastCompatible r a n)
    (gate : ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t} {s j : Nat}
      {e : LogEntry (Family.params (Reads.atCut r y j))}
      {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))},
      CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
      ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
      b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
      b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC → 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ t →
      j < ((epbsSystem ep V).trace r).endCut t →
      r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)) →
      (eventLog r y j)[0]? = some e → e.cut = .ac ℓ → ℓ.call = .tick →
      ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node →
      let hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
      let a := confirmedRead r x T
      let sp := Family.params (Reads.atCut r y j)
      let A := eraseState e.acPre
      let Φ := eraseFrame ℓ.frame
      CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ →
      OutageHolderLine (r := r) hn T b₀ b₁ a j → OutageLiveFastCompatible r a j →
      OutagePostWindowCarry ep V →
      (RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
        ∃ x', Confirmation.getConfirmation Φ s { A.headView Φ s ⊤ with
          support := (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support } = some x' ∧
          Extends Φ a x') ∧
      (Extends Φ ⟨Φ.F.root, .pending⟩ a →
        Extends Φ a (AC.anchor sp A Φ (evtTime r j)) ∨
          Extends Φ (AC.anchor sp A Φ (evtTime r j)) a))
    (later : OutageReaderLater ep V) (head : OutageReaderHead ep V) : OutageReaderCover ep V := by
  apply outageReaderCover_iff.mpr
  intro r avail T b₀ b₁ hv hnc adm hout pre post x hx t ht y hy s j e ℓ
    hrestore hgt hjk hev he hc hcall hframe a k sp A Φ Ψ
  have clean : CleanRun r := ⟨hv, hnc⟩
  have hk : k ≤ r.2.events.length := Nat.findGreatest_le _
  have runLines := lines r clean adm hout pre post hx
  obtain ⟨holderAtGate, fastAtGate⟩ := runLines j (hjk.le.trans hk)
  have floor := outageReaderFloors r clean adm hout pre post hx ht hy (runLines k hk).2
  obtain ⟨cover, anchor⟩ := gate r clean adm hout pre post hx ht hy hrestore hgt hjk
    hev he hc hcall hframe (floor j hjk.le) holderAtGate fastAtGate carry
  exact ⟨cover, anchor, later r clean adm hout pre post hx ht hy hrestore hev hjk,
    nodesComparable_iff.mpr (floor k le_rfl), head r clean adm hout pre post hx ht hy⟩

end Consensus.EpbsGoldilocks.Correct

end
