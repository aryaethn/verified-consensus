module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderHistoricalSlow
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderRegularGate
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- Every retained holder of a restored slot participates in the actual regular gate.
Turnout needs a held ballot, not a resolved target. -/
private theorem restored_gate_holder_stamped {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {b₁ : Time} (post : PostStopService r b₁)
    {y : V} {s j : Nat} (hs : 1 ≤ s)
    {use : LogEntry (Family.params (Reads.atCut r y j))}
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
    ∀ k ∈ H, ∃ b u, (b, u) ∈ (Reads.atCut r y j).node.ac.heads ∧ b.slot = s ∧ b.signer = k := by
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
  exact ⟨b, u, hheads ▸ hu, hbs, hbk⟩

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
  obtain ⟨b, u, hu, hbs, hbk⟩ := restored_gate_holder_stamped hv post hs he haw hrestore
    huse honest consumes k hk
  have haw' : r.1.awake y d = true := haw d (by dsimp only [d]; linarith [r.1.ΔAC_pos]) le_rfl
  have hheads := (tick_first_payload_state hv he haw' huse).2.2.2
  refine Finset.mem_image.mpr ⟨b, ?_, hbk⟩
  change b ∈ ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s ⊤).held
  unfold State.headView Pool.read
  refine (@List.mem_dedup _ (@instDecidableEqBallot _ Node
    (fun a b => Classical.propDecidable (a = b))) _ _).mpr ?_
  exact List.mem_map.mpr ⟨(b, u), List.mem_filter.mpr ⟨hheads.symm ▸ hu,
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

open Classical in
/-- A logged regular writer is comparable with the source when the retained seats
turn out and their actual casts carry the source at the writer's deadline. -/
theorem outage_regular_writer_of_turnout {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a x : Node}
    (hh : r.2.point.HonestAt y (evtTime r j))
    (hq : q ∈ Reads.talliesAt r y j) (hk : q.kind = .regular)
    (hc : Compat.Confirms (Family.params (Reads.atCut r y j)) q x) :
    let d := evtTime r j
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain d).readyAt c d
    ((r.2.sel (.c1 q.slot)).filter (fun k => r.2.key k ∈ R)) ⊆ q.heads.participants →
    (∀ b i, EmittedAt r b i → b.slot = q.slot → evtTime r i ≤ d →
      r.2.key b.signer ∈ R → RunExtends r a b.target) → CompatibleNodes r a x := by
  intro d η c R turnout cast
  have hv := clean.1
  obtain ⟨hj, _, _, _, A, reg, _, post, _, _⟩ := Family.regular_event hv y hq hk
  have ht := (tally_frame_retained r.2 hv y j hj q hq).1
  have hphase := (AC.regTally_iff.mp reg).1
  change q.time = 4 * r.1.ΔAC * (q.slot + 1 : Nat) + 2 * r.1.ΔAC at hphase
  push_cast at hphase
  rw [mul_add, mul_one] at hphase
  have hd : d = 4 * r.1.ΔAC * q.slot + 6 * r.1.ΔAC := by
    change q.time = d at ht
    rw [← ht]
    linarith only [hphase]
  have hhor : d ≤ r.2.horizon := by
    rw [show d = r.2.events[j].time from Family.evtTime_of (List.getElem?_eq_getElem hj)]
    exact (hv.in_horizon _ (List.getElem_mem hj)).2
  have hstart : max 0 (d - η) ≤ 4 * r.1.ΔAC * q.slot := by
    apply max_le (mul_nonneg (by linarith [r.1.ΔAC_pos]) (Int.natCast_nonneg _))
    rw [hd]
    dsimp only [η]
    have hΔ := r.1.ΔAC_pos
    have hn : (0 : Time) ≤ ep.k := by positivity
    nlinarith only [mul_nonneg hn hΔ.le, hΔ]
  let K := r.2.sel (.c1 q.slot)
  let H := K.filter fun k => r.2.key k ∈ R
  let B := K.filter fun k => r.2.key k ∈
    ((r.2.point.retain d).awakeIn (max 0 (d - η)) d \ R) ∪ r.2.point.faultyAt d
  have hcard := hv.selValid (.c1 q.slot)
  change K.card = min ep.headSeats (Fintype.card V) at hcard
  have hne : K.Nonempty := Finset.card_pos.mp
    (hcard ▸ lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  have hlt : B.card < H.card := (outage_vote_signer_counts hout q.slot d hhor hne
    ⟨hstart.trans (le_add_of_nonneg_right r.1.ΔAC_pos.le), by rw [hd]; linarith [r.1.ΔAC_pos]⟩).1
  have hdis : Disjoint H B := by
    refine Finset.disjoint_left.mpr fun k kh kb => ?_
    have kr := (Finset.mem_filter.mp kh).2
    rcases Finset.mem_union.mp (Finset.mem_filter.mp kb).2 with ho | hf
    · exact (Finset.mem_sdiff.mp ho).2 kr
    · exact (Finset.mem_filter.mp kr).2.1 (by simpa only [EnvPoint.retain] using hf)
  let O := B ∩ q.heads.participants
  have ho : O.card ≤ B.card := Finset.card_le_card Finset.inter_subset_left
  have hparts := Finset.card_le_card (Finset.union_subset turnout
    (show O ⊆ q.heads.participants from Finset.inter_subset_right))
  have hdisO : Disjoint H O := hdis.mono_right Finset.inter_subset_left
  rw [Finset.card_union_of_disjoint hdisO] at hparts
  have backed b (hb : b ∈ q.heads.held) :
      b.slot = q.slot ∧ (Reads.atCut r y (j + 1)).node.ac.heads.counts b := by
    obtain ⟨u, hu, hs⟩ := (AC.regTally_iff.mp reg).2.2.2.2.1 b hb
    exact ⟨hs, Or.inl (List.mem_map.mpr ⟨(b, u), post _ hu, rfl⟩)⟩
  obtain ⟨parts, emits⟩ := outage_declaration_signers hv (Nat.succ_le_of_lt hj) backed hstart le_rfl
  refine outage_regular_result_compatible_of_holders clean hj hh hq hk hc (O := O) (by omega) ?_
  intro b hb _ hO
  have hp := Finset.mem_image_of_mem (fun v : HeadVote (Fintype.card V) => v.signer) hb
  have hB : b.signer ∉ B := fun hB => hO (Finset.mem_inter.mpr ⟨hB, hp⟩)
  have hr := (Finset.mem_filter.mp ((Finset.mem_union.mp (parts hp)).resolve_right hB)).2
  obtain ⟨i, hi, he⟩ := emits b hb hB
  exact cast b i he (backed b hb).1
    (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (i + 1) (j + 1) (Nat.succ_le_of_lt hi) hj) hr

open Classical in
/-- At an actual restored regular gate, replay transfers stamped holder ballots
from the pre-cut pool to the tally's held set, independently of support resolution. -/
theorem restored_regular_writer_of_casts {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a x : Node}
    (hs : 1 ≤ q.slot) (hh : r.2.point.HonestAt y (evtTime r j))
    (hq : q ∈ Reads.talliesAt r y j) (hk : q.kind = .regular)
    (hc : Compat.Confirms (Family.params (Reads.atCut r y j)) q x)
    (hrestore : b₁ ≤ 4 * r.1.ΔAC * q.slot + r.1.ΔAC) :
    let d := evtTime r j
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    (∀ b i, EmittedAt r b i → b.slot = q.slot → evtTime r i ≤ d →
      r.2.key b.signer ∈ (r.2.point.retain d).readyAt c d → RunExtends r a b.target) →
    CompatibleNodes r a x := by
  intro d η c cast
  apply outage_regular_writer_of_turnout clean hout hh hq hk hc _ cast
  intro k hkH
  have hv := clean.1
  obtain ⟨he, haw, use, huse, consumes⟩ := restored_regular_tally_gate hv hh hq hk
  obtain ⟨_, _, _, _, _, reg, pre, _, _, _⟩ := Family.regular_event hv y hq hk
  rw [Family.evtTime_of he] at hkH
  obtain ⟨b, u, hu, hb, hbk⟩ := restored_gate_holder_stamped hv post hs he haw hrestore
    huse hh consumes k hkH
  exact Finset.mem_image.mpr ⟨b, (AC.regTally_iff.mp reg).2.2.1 b u (pre _ hu) hb, hbk⟩

open Classical in
/-- A regular fast lock has a supporting holder even without holder turnout.
Compare the written target, not the raw regular result. -/
theorem outage_regular_fast_lock_compatible {r : (epbsSystem ep V).Run} {T b₀ b₁ z : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (hz : z ≤ r.2.horizon)
    {l : Lock} {n i : Nat} {y : V} {q : Tally (Fintype.card V)} {a x : Node}
    (written : WrittenBy r l n y i q x) (fast : FastWriter r l y i q)
    (hk : q.kind = .regular) (hf : l.fast = true) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    max 0 (z - η) ≤ 4 * r.1.ΔAC * q.slot →
    4 * r.1.ΔAC * q.slot + r.1.ΔAC ≤ z → evtTime r i ≤ z →
    (∀ b j, j < i → EmittedAt r b j → b.slot = q.slot →
      r.2.key b.signer ∈ (r.2.point.retain z).readyAt c z → RunExtends r a b.target) →
    CompatibleNodes r a l.target := by
  intro η c hstart hvote htime cast
  obtain ⟨b, _, j, hj, hs, hready, he, hl⟩ :=
    outage_regular_fast_writer_cast clean.1 hout hz written fast hk hf hstart hvote htime
  exact run_extends_total clean (cast b j hj he hs hready) hl

open Classical ProtocolBlocks in
/-- Compare the stored historical lock, using the serviced prefix for a slow lock
and the retained cast of its actual writer for a fast lock. -/
theorem outage_historical_target_compatible {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} (clean : CleanRun r) (adm : Relayed r avail)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) {σ : Nat} {a P : Node} {y : V}
    (kernel : PrefixKernel r b₀) (origin : OriginBy r b₀ σ P) (below : RunExtends r a P) :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := outageWinStart sp b₀ r.2.horizon
    let z := outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    sp.ts σ ≤ T → y ∈ (r.2.point.retain z).readyAt c z →
    ∀ n (l : Lock), n ≤ r.2.events.length → r.2.cutTime n ≤ z →
      l ∈ (Reads.atCut r y n).node.ac.locks →
      T < sp.ts l.slot → w ≤ sp.ts l.slot → sp.ts l.slot + sp.Δ < b₁ →
      CompatibleNodes r a ⟨(Reads.atCut r y n).node.fg.F.root, .pending⟩ →
      max 0 (z - η) ≤ sp.ts l.slot → sp.ts l.slot + sp.Δ ≤ z →
      OutageHolderLine (r := r) hn T b₀ b₁ a n →
      CompatibleNodes r a l.target := by
  intro sp w z η c hσ hy n l hlen hcut hl hT hw hb hfloor hlook hvote line
  cases hf : l.fast
  · exact outage_historical_slow_target_compatible clean adm hout hn pre kernel origin below
      hσ hy n l hlen hcut hl hf hT hw hb hfloor
  have hv := clean.1
  have hhon := (outage_holder_window hout hn hv.horizon_nonneg hy).2 _ hcut
  obtain ⟨v, i, q, x, written, _, fast⟩ := lock_writer_atCut_fast hv hlen hhon hl
  obtain ⟨hin, hi, _, _, hslot, _, hconf, _⟩ := writtenBy_iff.mp written
  have hz : z ≤ r.2.horizon := outageWinEnd_le_horizon sp b₁ r.2.horizon
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have ht : evtTime r i ≤ z :=
    (laws.cutTime_mono (i + 1) n (Nat.succ_le_of_lt hin) hlen).trans hcut
  have hstart : max 0 (z - η) ≤ 4 * r.1.ΔAC * q.slot := hslot.symm ▸ hlook
  have hv : 4 * r.1.ΔAC * q.slot + r.1.ΔAC ≤ z := hslot.symm ▸ hvote
  have cast {j : Nat} {b : HeadVote (Fintype.card V)} (hj : j ≤ i) (he : EmittedAt r b j)
      (hs : b.slot = q.slot) (hr : r.2.key b.signer ∈ (r.2.point.retain z).readyAt c z) :
      RunExtends r a b.target :=
    line.cast_extends (hj.trans_lt hin) he hr ((hs.trans hslot).symm ▸ hT)
      ((hs.trans hslot).symm ▸ hw) ((laws.cutTime_mono (j + 1) (i + 1)
        (Nat.succ_le_succ hj) (Nat.succ_le_of_lt hi)).trans ht)
  rcases Compat.confirms_iff.mp hconf with ⟨hk, _⟩ | ⟨hk, _⟩
  · exact outage_regular_fast_lock_compatible clean hout hz written fast hk hf hstart hv ht
      (fun _ _ hj he hs hr => cast hj.le he hs hr)
  · obtain ⟨b, _, j, hj, hs, hr, he, hbelow⟩ :=
      outage_optimistic_writer_cast clean.1 hout hz written hk hstart hv ht
    exact run_extends_total clean (cast hj he hs hr) hbelow

end Consensus.EpbsGoldilocks.Correct

end
