module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.PrefixSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordCovers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # The outage read point: the reader side

`OutageReadPoint` from the proved `outagePrefixSupply` and the reader-side facts at the restored
gate. A post-recovery reader at `t ≥ b₁ + 9Δ` is awake through its latest regular gate
`g = ts(s) + 6Δ` of a restored slot (`outage_reader_window`), and that gate's tick is logged
(`regular_gate_logged`). The source read `a` is genesis-rooted, or carried by the pre-stop
prefix (`outage_prefix_vote_line`). At the gate the finalized tip covers `a`, or the regular
result extends `a` and the record then does too (`restored_gate_record_extends`); comparable
later confirmations, a comparable finalized tip and the reader's head cover transport the record
to the read (`recordTransport_compat`, `read_extends_of_cover`). The gate cover, anchor
comparability, later confirmations, finalized tip and head cover are the reader-side input
`OutageReaderCover`. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC Consensus.ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Named input: the reader-side facts at the restored gate.** For a source read `a` at `T`
and a post-recovery reader `y` at `t ≥ b₁ + 9Δ`, at the reader's regular gate
`g = ts(s) + 6Δ` of a restored slot `s` (logged tick `j` with first entry `e`, label `ℓ`) and
the read cut `k`:
* `cover`: the gate's finalized tip covers `a`, or the regular result extends `a`
  (`restored_gate_cover_or_result_of_holder_casts` from the restored-slot holder HEADs);
* `anchor`: above the gate floor, `a` is comparable with the gate call's anchor;
* `later`: every confirmation of `y` in `[j, k)` after the gate's first entry is comparable with
  `a`;
* `finalized`: the finalized tip at `k` is comparable with `a`;
* `head`: above the floor at `k`, the reader's raw head at `k` extends `a`. -/
def OutageReaderCover (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) avail T b₀ b₁,
    (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r → Relayed r avail →
    OutagePolicy r T b₀ b₁ → ACServiceBefore r b₀ → PostStopService r b₁ →
    ∀ x, ReadyRead ep r x T → ∀ t, b₁ + 9 * r.1.ΔAC ≤ t → ∀ y, ReadyRead ep r y t →
    ∀ (s j : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
      (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
    b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC → 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ t →
    j < ((epbsSystem ep V).trace r).endCut t →
    r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)) →
    (eventLog r y j)[0]? = some e → e.cut = .ac ℓ → ℓ.call = .tick →
    ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node →
    let a := confirmedRead r x T
    let k := ((epbsSystem ep V).trace r).endCut t
    let sp := Family.params (Reads.atCut r y j)
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    let Ψ := Goldilocks.Node.frame (Reads.atCut r y k).node
    (RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∃ x', Confirmation.getConfirmation Φ s { A.headView Φ s ⊤ with
        support := (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support } = some x' ∧
        Extends Φ a x') ∧
    (Extends Φ ⟨Φ.F.root, .pending⟩ a →
      Extends Φ a (AC.anchor sp A Φ (evtTime r j)) ∨
        Extends Φ (AC.anchor sp A Φ (evtTime r j)) a) ∧
    (∀ k' p w, j ≤ k' → k' < k → (k' = j → 0 < p) → ConfirmedEvent r y k' p w →
      NodesComparable r a w) ∧
    NodesComparable r a ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ ∧
    (Extends Ψ ⟨Ψ.F.root, .pending⟩ a → Extends Ψ a (headReadAtCut r y k))

theorem outageReaderCover_iff : OutageReaderCover ep V ↔
    ∀ (r : (epbsSystem ep V).Run) avail T b₀ b₁,
      (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r → Relayed r avail →
      OutagePolicy r T b₀ b₁ → ACServiceBefore r b₀ → PostStopService r b₁ →
      ∀ x, ReadyRead ep r x T → ∀ t, b₁ + 9 * r.1.ΔAC ≤ t → ∀ y, ReadyRead ep r y t →
      ∀ (s j : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
      b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC → 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ t →
      j < ((epbsSystem ep V).trace r).endCut t →
      r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)) →
      (eventLog r y j)[0]? = some e → e.cut = .ac ℓ → ℓ.call = .tick →
      ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node →
      let a := confirmedRead r x T
      let k := ((epbsSystem ep V).trace r).endCut t
      let sp := Family.params (Reads.atCut r y j)
      let A := eraseState e.acPre
      let Φ := eraseFrame ℓ.frame
      let Ψ := Goldilocks.Node.frame (Reads.atCut r y k).node
      (RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
        ∃ x', Confirmation.getConfirmation Φ s { A.headView Φ s ⊤ with
          support := (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support } = some x' ∧
          Extends Φ a x') ∧
      (Extends Φ ⟨Φ.F.root, .pending⟩ a →
        Extends Φ a (AC.anchor sp A Φ (evtTime r j)) ∨
          Extends Φ (AC.anchor sp A Φ (evtTime r j)) a) ∧
      (∀ k' p w, j ≤ k' → k' < k → (k' = j → 0 < p) → ConfirmedEvent r y k' p w →
        NodesComparable r a w) ∧
      NodesComparable r a ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ ∧
      (Extends Ψ ⟨Ψ.F.root, .pending⟩ a → Extends Ψ a (headReadAtCut r y k)) := by rfl

open Classical in
/-- A selected holder counted at the restored regular gate supplies an actual HEAD by the
slot timeout. The gate's look-back reaches the preceding slot, so a holder cannot miss
the cast through a restart. No claim about the target's ancestry is needed here. -/
theorem restored_gate_holder_cast {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {s : Nat} (hs : 1 ≤ s) {k : Fin (Fintype.card V)} (hk : k ∈ r.2.sel (.c1 s)) :
    let Δ := r.1.ΔAC
    let d := 4 * Δ * s + 6 * Δ
    let η := (12 * (ep.k : Time) + 7) * Δ
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    d ≤ r.2.horizon → r.2.key k ∈ (r.2.point.retain d).readyAt c d →
    ∃ (i : Nat) (v : HeadVote (Fintype.card V)),
      v.signer = k ∧ v.slot = s ∧ EmittedAt r v i ∧ evtTime r i ≤ 4 * Δ * s + Δ := by
  intro Δ d η c hd hready
  let u := 4 * Δ * s + Δ
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hud : u ≤ d := by dsimp only [u, d]; linarith
  obtain ⟨hon, awake⟩ := (Finset.mem_filter.mp hready).2
  have hu : r.2.point.HonestAt (r.2.key k) u :=
    fun hf => hon (r.2.point.faultyAt_mono hud hf)
  have hs' : ((s - 1 : Nat) : Time) = (s : Time) - 1 := by
    exact_mod_cast (Int.natCast_sub hs : ((s - 1 : Nat) : Int) = (s : Int) - 1)
  have hband : max 0 (d - c - 1) ≤ 4 * Δ * (s - 1 : Nat) := by
    have hc : η - 1 ≤ c := le_max_right _ _
    have hep : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    have hη : 10 * Δ ≤ η := by
      dsimp only [η]
      nlinarith [mul_nonneg (sub_nonneg.mpr hep) hΔ.le]
    apply max_le (by positivity)
    rw [hs']
    dsimp only [d]
    linarith
  have haw : r.2.point.AwakeOnClosed (r.2.key k) (4 * Δ * (s - 1 : Nat)) u :=
    fun t ht htu => awake t (hband.trans ht) (htu.trans hud)
  obtain ⟨j, _, _, hj, -⟩ := outage_holder_timeout_logged hv hs (hud.trans hd) hu haw
  have hrestart := restart_le_of_awake_tick hv hj haw
  rw [hs'] at hrestart
  have hseat : r.2.ownKey (r.2.key k) ∈ r.2.sel (.c1 s) := by simpa [Model.Run.ownKey] using hk
  obtain ⟨v, i, _, hem, hvk, hvs⟩ := seat_casts_by_deadline hv hj hseat hrestart hu
  obtain ⟨q, hq, hvq, _⟩ := emittedAt_iff.mp hem
  have ht := (head_cast_sends hv hq hvq).2.2.2
  exact ⟨i, v, by simpa [Model.Run.ownKey] using hvk, hvs, hem, hvs ▸ ht⟩

private theorem honest_endCut' {r : (epbsSystem ep V).Run} {v : V} {t : Time}
    (h : ReadyRead ep r v t) : HonestCut r v (((epbsSystem ep V).trace r).endCut t) := by
  change Nat.findGreatest (fun i => r.2.cutTime i ≤ t) r.2.events.length ≤ r.2.events.length ∧ _
  refine ⟨Nat.findGreatest_le _, fun hf => h.2.2.1 (r.2.faultyAt_mono ?_ hf)⟩
  exact Nat.findGreatest_spec (P := fun i => r.2.cutTime i ≤ t) (Nat.zero_le _)
    (by simpa only [Model.Run.cutTime] using h.1)

/-- The source of a frame path has its root in the frame. -/
private theorem root_of_extends_source {n : Nat} {Φ : Frame n} {a b : Node}
    (hb : ∃ B ∈ Φ.tree, B.root = b.root) (h : Extends Φ a b) : ∃ B ∈ Φ.tree, B.root = a.root := by
  rcases h.cases_head with rfl | ⟨w, ⟨C, hC, hCr, -⟩, -⟩
  · exact hb
  · exact ⟨C, hC, hCr⟩

/-- **The outage read point from the reader-side gate facts.** -/
theorem outageReadPoint_of_reader (reader : OutageReaderCover ep V) : OutageReadPoint ep V := by
  refine ⟨fun r avail T b₀ b₁ hv hnc adm hout pre post x hx t ht y hy => ?_⟩
  have clean : CleanRun r := ⟨hv, hnc⟩
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
  have hk := honest_endCut' hy
  set k := ((epbsSystem ep V).trace r).endCut t with hkdef
  rcases outage_prefix_vote_line outagePrefixSupply clean adm hout pre hn ht hy.2.1 hx with
    hg | hg | hcarry
  · change RunExtends r (confirmedRead r x T) (confirmedReadAtCut r y k)
    rw [hg]
    exact genesis_le_confirmed hv hk
  · exact hg.trans (genesis_le_confirmed hv hk)
  clear hcarry
  obtain ⟨s, hs₁, hs₂, -, hsH, haw⟩ := outage_reader_window hout hn ht hy
  have hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := by
    have h := (outage_restored_window hout hn).2.2.2
    have hle := (ts_le_iff (clock ep (Model.pubOf r.1) hn)).2
      (show (outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ : Int) ≤ s by
        exact_mod_cast hs₁)
    exact h.trans (add_le_add_left hle _)
  obtain ⟨j, e, ℓ, hjk, hjt, hev, he0, hc, hcall, -, -, -, -, -, -, hpost, hpreL, hpreR,
    hframe⟩ := regular_gate_logged hv s hs₂ hy.2.1 hy.2.2.1 haw
  obtain ⟨cover, anchor, later, fin, head⟩ := reader r avail T b₀ b₁ hv hnc adm hout pre post
    x hx t ht y hy s j e ℓ hrestore hs₂ hjk hev he0 hc hcall hframe
  set a := confirmedRead r x T with hadef
  change RunExtends r a (confirmedReadAtCut r y k)
  have hjk' : j ≤ k := hjk.le
  rcases cover with hF | ⟨x', hx', hax'⟩
  · -- the gate's finalized tip already covers the source
    exact read_extends_of_cover hv hk (readCoversAt_iff.mpr (Or.inl
      (hF.trans (finalized_pending_runExtends hv hnc hjk' hk))))
  -- the regular result extends the source; so does the gate's record
  obtain ⟨finite, root, -, anchored, -⟩ := Family.frame_wellFormed_atCut r y j
  have hroot : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = a.root := by
    rw [hframe]
    refine root_of_extends_source ?_ (hframe ▸ hax')
    obtain ⟨⟨B, hB, -, hBr, -⟩, -⟩ := (Confirmation.deepest_spec (hframe ▸ hx')).1
    exact ⟨B, hB, hBr⟩
  have hFa : Extends (eraseFrame ℓ.frame) ⟨(eraseFrame ℓ.frame).F.root, .pending⟩ a := by
    rw [hframe] at hroot ⊢
    exact anchored a hroot
  have hseed : Extends (eraseFrame ℓ.frame) a e.acPost.latestConfirmed := by
    rw [hpost]
    rw [hjt] at anchor
    apply AC.regular_record_extends_of_cover hx' hax' hFa (anchor hFa)
    change ∀ l ∈ e.acPre.locks, (∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = l.target.root) →
      Extends (eraseFrame ℓ.frame) a l.target →
        Extends (eraseFrame ℓ.frame) a e.acPre.latestConfirmed
    rw [hpreL, hpreR, hframe]
    exact recordCovers_atCut (r := r) (v := y) (k := j) (x := a)
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hawj : r.1.awake y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) = true :=
    haw _ (by
      change 4 * r.1.ΔAC * (s : Int) ≤ 4 * r.1.ΔAC * (s : Int) + 6 * r.1.ΔAC
      linarith only [r.1.ΔAC_pos]) hs₂
  rcases recordTransport_compat hv hnc hev hawj hsel he0 hc hframe hroot hseed hjk hk
    (fun p hp w hw => later j p w le_rfl hjk (fun _ => hp) hw)
    (fun k' hg hk' p w hw => later k' p w hg.le hk' (fun eq => (hg.ne eq.symm).elim) hw)
    fin with h | ⟨hFa', hrec⟩
  · exact read_extends_of_cover hv hk (readCoversAt_iff.mpr (Or.inl h))
  · exact read_extends_of_cover hv hk (readCoversAt_iff.mpr (Or.inr ⟨hFa', hrec, head hFa'⟩))

end Consensus.EpbsGoldilocks.Correct

end
