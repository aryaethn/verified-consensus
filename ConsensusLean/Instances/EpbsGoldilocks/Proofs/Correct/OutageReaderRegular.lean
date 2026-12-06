module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReadPoint
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- Every retained holder of a restored slot participates in the actual regular gate.
Turnout needs a held ballot, not a resolved target. -/
theorem restored_gate_holder_participants {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {b₁ : Time} (post : PostStopService r b₁)
    {y : V} {s j : Nat} (hs : 1 ≤ s)
    {use : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (haw : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
    (hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (huse : (eventLog r y j)[0]? = some use)
    (honest : r.2.point.HonestAt y (evtTime r j))
    (consumes : ∀ b : HeadVote (Fintype.card V), b.slot = s →
      Consumes use (evtTime r j) (.head b)) :
    let Δ := r.1.ΔAC
    let d := 4 * Δ * s + 6 * Δ
    let η := (12 * (ep.k : Time) + 7) * Δ
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let H := (r.2.sel (.c1 s)).filter (fun k => r.2.key k ∈ (r.2.point.retain d).readyAt c d)
    H ⊆ ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s ⊤).participants := by
  intro Δ d η c H k hk
  obtain ⟨hk, hready⟩ := Finset.mem_filter.mp hk
  have hj := (List.getElem?_eq_some_iff.mp he).1
  have hd : d ≤ r.2.horizon := (hv.in_horizon _ (List.mem_of_getElem? he)).2
  have hjd : evtTime r j = d := Family.evtTime_of he
  obtain ⟨i, b, hbk, hbs, hb, hi⟩ := restored_gate_holder_cast hv hs hk hd hready
  obtain ⟨q, hq, hqb, hhon⟩ := emittedAt_iff.mp hb
  obtain ⟨hsend, htime, _, _⟩ := head_cast_sends hv hq hqb
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have haw' : r.1.awake y d = true := haw d (by dsimp only [d]; linarith) le_rfl
  have hheads := (tick_first_payload_state hv he haw' huse).2.2.2
  have hcut : r.2.cutTime j ≤ d := hjd ▸
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      j (j + 1) (Nat.le_succ j) hj
  have hh : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime j) := by
    rw [hbk]
    exact fun hf => (Finset.mem_filter.mp hready).2.1 (r.2.point.faultyAt_mono hcut hf)
  have hdeadline := restored_regular_deadline hv he haw hrestore hi
  obtain ⟨u, _, hu⟩ := restored_head_stamp_at_first_call hv post (htime ▸ hhon) hsend hh
    huse honest hheads (consumes b hbs) (hdeadline.trans (by rw [hjd]; dsimp only [d]; linarith))
  refine Finset.mem_image.mpr ⟨b, ?_, hbk⟩
  change b ∈ ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s ⊤).held
  unfold State.headView Pool.read
  refine (@List.mem_dedup _ (@instDecidableEqBallot _ Node
    (fun a b => Classical.propDecidable (a = b))) _ _).mpr ?_
  exact List.mem_map.mpr ⟨(b, u), List.mem_filter.mpr ⟨hu,
    decide_eq_true ⟨hbs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top u)⟩⟩, rfl⟩

/-- A raw regular result, including one vetoed by the writer, is comparable with the
protected read when opponents account for at most half of the actual participants and every
resolved ballot outside the opponents extends the read. The result's own strict majority
supplies the common supporting ballot. -/
theorem outage_regular_result_compatible_of_holders {r : (epbsSystem ep V).Run}
    (clean : CleanRun r) {v : V} {j : Nat} {q : Tally (Fintype.card V)} {a x : Node}
    (hj : j < r.2.events.length) (hh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    (hq : q ∈ Reads.talliesAt r v j) (hk : q.kind = .regular)
    (hc : Compat.Confirms (Family.params (Reads.atCut r v j)) q x)
    {O : Finset (Fin (Fintype.card V))} (hcount : 2 * O.card ≤ q.heads.participants.card)
    (hcarry : ∀ b ∈ q.heads.held, b ∈ q.heads.support → b.signer ∉ O →
      RunExtends r a b.target) : CompatibleNodes r a x := by
  have hr := ((Compat.confirms_iff.mp hc).resolve_right (fun h => by rw [hk] at h; cases h.1)).2
  have hmaj : q.heads.participants.card < 2 * q.heads.score (Extends q.frame x) :=
    (Confirmation.deepest_spec hr).1.2
  obtain ⟨S, hS, _, hballot⟩ := Compat.exists_score_set (D := q.heads) (P := Extends q.frame x)
  have hex : ∃ k ∈ S, k ∉ O := by
    by_contra! h
    have hle : S.card ≤ O.card := Finset.card_le_card h
    omega
  obtain ⟨k, hkS, hkO⟩ := hex
  obtain ⟨b, hb, hbk, hbs, hxb, _⟩ := hballot k hkS
  exact run_extends_total clean (hcarry b hb hbs (hbk ▸ hkO))
    (runExtends_of_tally clean.1 hj hh hq hxb)

end Consensus.EpbsGoldilocks.Correct

end
