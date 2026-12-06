module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderRegularGate
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Prefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Slow lock supporters at honest cuts

Every slow lock of an honest cut has a target below an honest HEAD emitted at a strictly
earlier event. A slow lock written at slot `s'` is below each regular result of its window
`(s' - k, s']` (`slowLock_window_atCut`), and those results come from `k` consecutive slots.
A slot `j` is good when `ts j + 2Δ ≤ b₀` (pre-stop service delivers its honest ballots before
`ts j + 2Δ`) or `j ≥ j₁` (post-stop service does). At a good slot the ready holders are among
the regular tally's participants, so its strict-majority result has a supporter outside the
outage-charged seats (`outage_vote_signer_counts` at the tally), an honest early slot-`j`
HEAD above the result. Bad slot starts lie in `(b₀ - 2Δ, b₁ - Δ)`, so at most `k - 1` of the
window's slots are bad. Slot `j₁ - 1` is not good: its ballots are cast before `b₁`. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- **A ready holder's ballot of a good slot is in the regular gate's pool.** At the regular gate
`ts s + 6Δ` of slot `s ≥ 1`, each seat ready then cast by `ts s + Δ`; its ballot reaches the
tallier by `ts s + 2Δ`, through pre-stop service when `ts s + 2Δ ≤ b₀` and post-stop service when
`b₁ ≤ ts s + Δ`. -/
private theorem good_gate_holder_stamped {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {b₀ b₁ : Time} (pre : ACServiceBefore r b₀)
    (post : PostStopService r b₁) {y : V} {s j : Nat} (hs : 1 ≤ s)
    {use : LogEntry (Family.params (Reads.atCut r y j))}
    (he : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (haw : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
    (good : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ b₀ ∨ b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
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
  rcases good with hpre | hrestore
  · -- pre-stop: the recipient deadline of the cast is at most `ts s + 2Δ ≤ b₀`
    have hdl := restored_regular_deadline hv he haw hi hi
    rw [max_self] at hdl
    obtain ⟨ℓ, hℓ, -⟩ := consumes b hbs
    have h0 : (0 : Time) ≤ evtTime r i := by
      have := (emittedAt_time hv hb).1
      have h4 : (0 : Time) ≤ 4 * Δ * b.slot := by positivity
      change (0 : Time) ≤ r.2.cutTime (i + 1)
      linarith
    obtain ⟨use', hu', k', _, _, hk', _, _, _, hretain⟩ :=
      pre.message _ i (.head b) (htime ▸ hhon) hsend h0 y j 0 use ℓ honest huse hℓ
        (hdl.trans hpre) (hdl.trans (by rw [hjd]; dsimp only [d]; linarith))
    obtain rfl : use' = use := Option.some.inj (hu'.symm.trans huse)
    have hret := hretain (consumes b hbs)
    change Pool.counts (use'.acPre.heads.filter fun e =>
      e.2 < deadline r y k' (evtTime r i) r.1.ΔAC) b at hret
    rw [hheads] at hret
    obtain ⟨u, -, hmem⟩ := stamped_head_atCut_of_honest hv hj.le hh hret
    exact ⟨b, u, hmem, hbs, hbk⟩
  · have hdeadline := restored_regular_deadline hv he haw hrestore hi
    obtain ⟨u, _, hu⟩ := restored_head_stamp_at_first_call hv post (htime ▸ hhon) hsend hh
      huse honest hheads (consumes b hbs) (hdeadline.trans (by rw [hjd]; dsimp only [d]; linarith))
    exact ⟨b, u, hheads ▸ hu, hbs, hbk⟩

open Classical in
/-- **A regular result has an honest supporter when the ready holders turn out.** The ready
holders outnumber the outage-charged seats (`outage_vote_signer_counts` at the gate), so the
result's strict majority has a supporter outside them: a ready holder's own emitted ballot. -/
private theorem regular_supporter_of_turnout {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {x : Node}
    (hh : r.2.point.HonestAt y (evtTime r j))
    (hq : q ∈ Reads.talliesAt r y j) (hk : q.kind = .regular)
    (hc : Compat.Confirms (Family.params (Reads.atCut r y j)) q x) :
    let d := evtTime r j
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain d).readyAt c d
    ((r.2.sel (.c1 q.slot)).filter (fun k => r.2.key k ∈ R)) ⊆ q.heads.participants →
    ∃ (b : HeadVote (Fintype.card V)) (m : Nat), m ≤ j ∧ EmittedAt r b m ∧
      RunExtends r x b.target := by
  intro d η c R turnout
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
  obtain ⟨-, emits⟩ := outage_declaration_signers hv (Nat.succ_le_of_lt hj) backed hstart le_rfl
  have hr := ((Compat.confirms_iff.mp hc).resolve_right (fun h => by rw [hk] at h; cases h.1)).2
  have hmaj : q.heads.participants.card < 2 * q.heads.score (Extends q.frame x) :=
    (Confirmation.deepest_spec hr).1.2
  obtain ⟨S, hS, _, hballot⟩ := Compat.exists_score_set (D := q.heads) (P := Extends q.frame x)
  have hex : ∃ k ∈ S, k ∉ O := by
    by_contra! h
    have hle : S.card ≤ O.card := Finset.card_le_card h
    omega
  obtain ⟨k, hkS, hkO⟩ := hex
  obtain ⟨b, hb, hbk, -, hxb, _⟩ := hballot k hkS
  have hp := Finset.mem_image_of_mem (fun v : HeadVote (Fintype.card V) => v.signer) hb
  have hB : b.signer ∉ B := fun hB => hkO (hbk ▸ Finset.mem_inter.mpr ⟨hB, hp⟩)
  obtain ⟨m, hm, he⟩ := emits b hb hB
  exact ⟨b, m, Nat.le_of_lt_succ hm, he, runExtends_of_tally hv hj hh hq hxb⟩

/-- **A slow lock is of a positive slot.** A slow lock written at slot `s'` needs a saved row of
every slot of `(s' - k, s')`, and rows of negative slots are never saved, so `s' + 1 ≥ k ≥ 2`. -/
private theorem slowLock_slot_pos {r : (epbsSystem ep V).Run} (clean : CleanRun r) :
    ∀ (y : V) (i : Nat), HonestCut r y i →
      ∀ l ∈ (Reads.atCut r y i).node.ac.locks, l.fast = false → 1 ≤ l.slot := by
  sorry

/-- **A slow lock of an honest cut is below an earlier honest HEAD.** -/
theorem restored_slow_lock_supporter {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (_adm : Admissible ep r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁) :
    ∀ (y : V) (i : Nat), HonestCut r y i →
      ∀ l ∈ (Reads.atCut r y i).node.ac.locks, l.fast = false →
      ∃ (b : HeadVote (Fintype.card V)) (m : Nat), m < i ∧ EmittedAt r b m ∧
        RunExtends r l.target b.target := by
  intro y i hi l hl hf
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hT, hlag, -, hbudget⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at hbudget
  have hk2 := ep.two_le_k
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by omega)] at hlag hbudget
  have hT0 : (0 : Time) ≤ T := hT
  -- a good slot of the window `(l.slot - k, l.slot]`
  obtain ⟨s, hs1, hlo, hhi, good⟩ : ∃ s : Nat, 1 ≤ s ∧ (l.slot : Int) - ep.k < s ∧ s ≤ l.slot ∧
      (4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ b₀ ∨ b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) := by
    have hl1 : 1 ≤ l.slot := slowLock_slot_pos clean y i hi l hl hf
    have hkc : (2 : Time) ≤ ep.k := by exact_mod_cast hk2
    by_cases hsmall : l.slot ≤ ep.k
    · refine ⟨1, le_rfl, by omega, hl1, Or.inl ?_⟩
      push_cast
      nlinarith
    · have hs₀c : ((l.slot + 1 - ep.k : Nat) : Time) = l.slot + 1 - ep.k := by
        push_cast [Nat.cast_sub (show ep.k ≤ l.slot + 1 by omega)]
        ring
      by_cases hp : 4 * r.1.ΔAC * (l.slot + 1 - ep.k : Nat) + 2 * r.1.ΔAC ≤ b₀
      · exact ⟨l.slot + 1 - ep.k, by omega, by omega, by omega, Or.inl hp⟩
      · refine ⟨l.slot, hl1, by omega, le_rfl, Or.inr ?_⟩
        rw [hs₀c] at hp
        push Not at hp
        nlinarith
  obtain ⟨q, hqL, x, hk, hqs, hx, hloc⟩ := slowLock_window_atCut r y i hl hf hlo hhi
  obtain ⟨j, hji, hq⟩ := exists_talliesAt_of_mem (r := r) y i q hqL
  have hyj : r.2.point.HonestAt y (evtTime r j) := fun hf' => hi.2 (r.2.faultyAt_mono
    (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono (j + 1) i
      (by omega) hi.1) hf')
  have hc : Compat.Confirms (Family.params (Reads.atCut r y j)) q x :=
    Compat.confirms_iff.mpr (Or.inl ⟨hk, hqs ▸ hx⟩)
  -- the ready holders turn out at the gate
  obtain ⟨b, m, hmj, hb, hxb⟩ := regular_supporter_of_turnout clean hout hyj hq hk hc
      (fun k hkH => by
    obtain ⟨he, haw, use, huse, consumes⟩ := restored_regular_tally_gate hv hyj hq hk
    obtain ⟨_, _, _, _, _, reg, pre', _, _, _⟩ := Family.regular_event hv y hq hk
    rw [Family.evtTime_of he] at hkH
    obtain ⟨b, u, hu, hb, hbk⟩ := good_gate_holder_stamped hv pre post (hqs ▸ hs1) he haw
      (hqs ▸ good) huse hyj consumes k hkH
    exact Finset.mem_image.mpr ⟨b, (AC.regTally_iff.mp reg).2.2.1 b u (pre' _ hu) hb, hbk⟩)
  have hsub := store_subset_honestBlocks hv hi.1 hi.2
  have hF := hsub (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1).1
  exact ⟨b, m, by omega, hb, runExtends_trans (runExtends_of_local hsub hF hloc) hxb⟩

end Consensus.EpbsGoldilocks.Correct

end
