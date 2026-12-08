module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastBeacon
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReselectCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.PrefixSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Settlement
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.EarlierFullReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageInteriorSlow
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutagePreTallyLocks
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderObligations
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderRegular
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderTiming
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReadPoint
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

/-! # The slot-`s` votes in every honest slot-`(s + 1)` cast view

The `scored` input of `restored_early_timing`: at a restored slot `s` (`b₁ ≤ ts s + Δ`), every
honest slot-`(s + 1)` HEAD cast's recorded scored declaration splits its participants into `H`
(the slot-`s` seats ready at the cast's time) and fewer others, with `H` among the participants,
and each `H`-signed held ballot an honest slot-`s` emission by `ts s + Δ` above `P`. The holders
cast by `ts s + Δ` (`restored_cast_prev_holder`), post-stop service relays the ballots to the
joined caster before the freeze, and the outage counts give `|O| < |H|`
(`outage_vote_signer_counts`, at the cast's time); `carry` is needed only for those holders, ready
at the recipient cast's time. Every honest slot-`(s + 1)` cast is covered,
emitting or not before `y`'s; only emitting casts are needed, since locks, toFG sources and
anchors above a block descend from honest HEAD targets. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

section RestoredCastCopies

variable {r : (epbsSystem ep V).Run}

/-! Private copies of three cast helpers of `OutagePostWindow`, which imports the timing chain
built on this module. -/

open Classical in
private theorem restored_cast_prev_retained' (hv : (epbsSystem ep V).Valid r) {b₁ : Time}
    (post : PostStopService r b₁) {y x : V} {i p j : Nat} {v a : HeadVote (Fintype.card V)}
    (cast : HonestHeadAt r y i p v) (slot : v.slot = a.slot + 1)
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * a.slot) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * a.slot + r.1.ΔAC)
    (honest : r.2.point.HonestAt x (evtTime r j)) (sent : SendOrAdmitAt r x j (.head a))
    (timeout : evtTime r j ≤ 4 * r.1.ΔAC * a.slot + r.1.ΔAC)
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    (he : (eventLog r y i)[p]? = some e) (huse : Consumes e (evtTime r i) (.head a)) :
    RetainedBefore e.acPre (.head a) (4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC) := by
  obtain ⟨use, huse', k, _, _, hki, _, _, _, keep⟩ :=
    restored_cast_prev_served hv post cast slot awake restore honest sent timeout
  obtain rfl := Option.some.inj (huse'.symm.trans he)
  have hki' : k ≤ i := hki.elim Nat.le_of_lt (fun h => h.1.le)
  obtain ⟨q, hq, hvq, _⟩ := tally_of_honestHeadAt hv cast
  have hr := head_cast_restarts hv hq hvq
  rw [slot, Nat.add_sub_cancel] at hr
  have hd := Family.deadline_le (τ := max (evtTime r j) b₁) (δ := r.1.ΔAC)
    (fun l hl hR => hr l (hl.trans hki') hR)
  have hm : max (max (evtTime r j) b₁) (4 * r.1.ΔAC * a.slot) ≤
      4 * r.1.ΔAC * a.slot + r.1.ΔAC :=
    max_le (max_le timeout restore) (le_add_of_nonneg_right r.1.ΔAC_pos.le)
  have hf : deadline r y k (max (evtTime r j) b₁) r.1.ΔAC <
      4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := by linarith [r.1.ΔAC_pos]
  have hh := keep huse
  change Pool.counts (use.acPre.heads.filter fun z => decide
    (z.2 < deadline r y k (max (evtTime r j) b₁) r.1.ΔAC)) a at hh
  change Pool.counts (use.acPre.heads.filter fun z => decide
    (z.2 < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)) a
  exact AC.counts_mono hh fun z hz =>
    let hm := List.mem_filter.mp hz
    List.mem_filter.mpr ⟨hm.1, decide_eq_true ((of_decide_eq_true hm.2).trans hf)⟩

open Classical in
private theorem restored_cast_prev_holder' (hv : (epbsSystem ep V).Valid r)
    {v : HeadVote (Fintype.card V)} {i s : Nat} (cast : EmittedAt r v i)
    (slot : v.slot = s + 1) (hs : 1 ≤ s) {k : Fin (Fintype.card V)}
    (hk : k ∈ r.2.sel (.c1 s)) :
    let d := evtTime r i
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    r.2.key k ∈ (r.2.point.retain d).readyAt c d →
    ∃ j a, j < i ∧ a.signer = k ∧ a.slot = s ∧ EmittedAt r a j ∧
      evtTime r j ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := by
  intro d η c ready
  let Δ := r.1.ΔAC
  let u := 4 * Δ * s + Δ
  obtain ⟨lo, hi⟩ := emittedAt_time hv cast
  change 4 * Δ * v.slot ≤ d at lo
  change d ≤ 4 * Δ * v.slot + Δ at hi
  rw [slot] at lo hi
  push_cast at lo hi
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hud : u < d := by dsimp only [u]; linarith
  obtain ⟨q, hq, hvq, _⟩ := emittedAt_iff.mp cast
  have len := (head_cast_sends hv hq hvq).1.2.1
  let laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have horizon : d ≤ r.2.horizon := laws.cutTime_le_horizon (i + 1) len
  obtain ⟨hon, awake⟩ := (Finset.mem_filter.mp ready).2
  have huh : r.2.point.HonestAt (r.2.key k) u :=
    fun hf => hon (r.2.point.faultyAt_mono hud.le hf)
  have hs' : ((s - 1 : Nat) : Time) = (s : Time) - 1 := by
    exact_mod_cast (Int.natCast_sub hs : ((s - 1 : Nat) : Int) = (s : Int) - 1)
  have look : max 0 (d - c - 1) ≤ 4 * Δ * (s - 1 : Nat) := by
    have hc : η - 1 ≤ c := le_max_right _ _
    have hep : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    have hη : 10 * Δ ≤ η := by
      change 10 * Δ ≤ (12 * (ep.k : Time) + 7) * Δ
      nlinarith [mul_nonneg (sub_nonneg.mpr hep) hΔ.le]
    apply max_le (by positivity)
    rw [hs']
    linarith
  have haw : r.2.point.AwakeOnClosed (r.2.key k) (4 * Δ * (s - 1 : Nat)) u :=
    fun t ht htu => awake t (look.trans ht) (htu.trans hud.le)
  obtain ⟨m, _, _, hm, -⟩ := outage_holder_timeout_logged hv hs (hud.le.trans horizon) huh haw
  have hrestart := restart_le_of_awake_tick hv hm haw
  rw [hs'] at hrestart
  have hseat : r.2.ownKey (r.2.key k) ∈ r.2.sel (.c1 s) := by
    simpa [Model.Run.ownKey] using hk
  obtain ⟨a, j, _, hem, hak, has⟩ := seat_casts_by_deadline hv hm hseat hrestart huh
  have hjtime : evtTime r j ≤ u := by
    have ht := (emittedAt_time hv hem).2
    rw [has] at ht
    exact ht
  have hj : j < i := by
    by_contra! h
    obtain ⟨Q, hQ, hQa, _⟩ := emittedAt_iff.mp hem
    have hjlen := (head_cast_sends hv hQ hQa).1.2.1
    exact (not_lt_of_ge ((Family.evtTime_le_evtTime hv h hjlen).trans hjtime)) hud
  exact ⟨j, a, hj, by simpa [Model.Run.ownKey] using hak, has, hem, hjtime⟩

open Classical in
private theorem restored_cast_voter_pool' (hv : (epbsSystem ep V).Valid r)
    {v : HeadVote (Fintype.card V)} {i : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i) (hqv : q.emittedHead = some v)
    (honest : r.2.point.HonestAt (r.2.key v.signer) (evtTime r i)) :
    let y := r.2.key v.signer
    let sp := Family.params (Reads.atCut r y i)
    ∃ (p : Nat) (e : LogEntry sp) (ℓ : ACLabel (epbsAC sp)) (W : State sp.n),
      (eventLog r y i)[p]? = some e ∧ e.cut = .ac ℓ ∧ HonestHeadAt r y i p v ∧
      q.frame = eraseFrame ℓ.frame ∧ AC.joined sp e.acPre (evtTime r i) ∧
      q ∈ tallyDelta e ∧ q.slot = sp.slot q.time - 1 ∧
      q.heads = AC.views sp W q.frame q.time false ∧
      e.acPre.heads ⊆ W.heads ∧ W.heads ⊆ (Reads.atCut r y (i + 1)).node.ac.heads ∧
      (Reads.atCut r y i).node.ac.blocks ⊆ W.blocks ∧ e.acPre.envelopes ⊆ W.envelopes := by
  intro y sp
  obtain ⟨p, e, he, hdelta⟩ := (mem_talliesAt_iff hv).mp hq
  obtain ⟨ℓ, hc⟩ := tallyDelta_ac he hdelta
  have hem := List.mem_of_getElem? he
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv hem hc
  have hnr : ℓ.call ≠ .restart := by
    intro h
    rw [h] at hr
    have ht : e.acPost.tallies = e.acPre.tallies := (congrArg (fun z => z.1.tallies) hr).symm
    rw [tallyDelta_eq, ht, Nat.sub_self, List.take_zero] at hdelta
    cases hdelta
  obtain ⟨_, hk, _, _, _⟩ := walkInput_of_head_cast r hv hq hqv
  obtain ⟨qs, hqs, hV⟩ := AC.voter_step e.acPre ℓ.frame (evtTime r i) self ℓ.call hnr
  rw [congrArg Prod.fst hr] at hqs hV
  have hq' := hdelta
  rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hq'
  obtain ⟨hf, ht, W, hW, hrestart, hin, hout, henv, hblocks⟩ := hV q hq' hk
  have hj : AC.joined sp e.acPre (evtTime r i) := by
    have hj := (AC.voterTally_iff.mp hW).2.2
    unfold AC.joined at hj ⊢
    rwa [hrestart, ht] at hj
  obtain ⟨_, xs, hxs, hcast⟩ := AC.tallies_step e.acPre ℓ.frame (evtTime r i) self ℓ.call hnr
  rw [congrArg Prod.fst hr] at hxs
  have hq'' := hdelta
  rw [tallyDelta_eq, hxs, List.length_append, Nat.add_sub_cancel, List.take_left] at hq''
  have hEmit := (hcast q hq'' v hqv).1
  rw [hr] at hEmit
  have hi := (head_cast_sends hv hq hqv).1.2.1
  exact ⟨p, e, ℓ, W, he, hc, honestHeadAt_iff.mpr ⟨hi, honest, e, he, ℓ, hc, hEmit⟩,
    hf, hj, hdelta, (AC.voterTally_iff.mp hW).2.1, (AC.voterTally_iff.mp hW).1, hin,
    fun _ hx => entry_heads_cut hv y hem _ (hout _ hx),
    fun _ hx => hblocks _ (blocks_before_entry hv hem hx), fun _ hx => henv _ hx⟩


end RestoredCastCopies

/-- A ballot of the predecessor slot stamped in the pool before the freeze is held by the voter
views, whatever its target: `Pool.read` filters by slot and stamp only. -/
private theorem views_held_of_pool' {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {c : HeadVote sp.n} (hs0 : sp.slot t ≠ 0)
    (hs : c.slot = sp.slot t - 1)
    (hVote : ∃ u < Goldilocks.AC.freeze sp (sp.slot t), (c, u) ∈ A.heads) :
    c ∈ (AC.views sp A Φ t false).held := by
  classical
  obtain ⟨u, hu, hc⟩ := hVote
  have hheld : c ∈ (A.headView Φ (sp.slot t - 1)
      (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot t)))).held := by
    unfold State.headView Pool.read
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨(c, u), ⟨hc, decide_eq_true
      ⟨hs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hu)⟩⟩, rfl⟩
  unfold AC.views
  simp only [hs0, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
  exact (AC.merge_base _ _ _ _ _).1 hheld

open Classical in
/-- A restored predecessor's ballot is held by the joined caster's view, as its signer's only
held ballot. Holding needs only the relayed stamp before the freeze, not the target's place in
the cast frame. -/
private theorem restored_cast_prev_held' {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {b₁ : Time} (post : PostStopService r b₁)
    {v a : HeadVote (Fintype.card V)} {i j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i) (hqv : q.emittedHead = some v)
    (honest : r.2.point.HonestAt (r.2.key a.signer) (evtTime r i))
    (slot : v.slot = a.slot + 1) (restore : b₁ ≤ 4 * r.1.ΔAC * a.slot + r.1.ΔAC)
    (prior : EmittedAt r a j) :
    let y := r.2.key v.signer
    let sp := Family.params (Reads.atCut r y i)
    ∀ (p : Nat) (e : LogEntry sp) (ℓ : ACLabel (epbsAC sp)) (W : State sp.n),
      (eventLog r y i)[p]? = some e → e.cut = .ac ℓ → HonestHeadAt r y i p v →
      AC.joined sp e.acPre (evtTime r i) →
      q ∈ tallyDelta e → q.slot = sp.slot q.time - 1 →
      q.heads = AC.views sp W q.frame q.time false →
      e.acPre.heads ⊆ W.heads → W.heads ⊆ (Reads.atCut r y (i + 1)).node.ac.heads →
      a ∈ q.heads.held ∧ ∀ b ∈ q.heads.held, b.signer = a.signer → b = a := by
  intro y sp p e ℓ W he hc cast joined hqδ hs view pre pool
  obtain ⟨hi, hy, _⟩ := honestHeadAt_iff.mp cast
  have awake := cast_awakeOnClosed hv hq hqv hy
  rw [slot, Nat.add_sub_cancel] at awake
  obtain ⟨Q, hQ, hQa, hhon⟩ := emittedAt_iff.mp prior
  obtain ⟨send, time, _, hdeadline⟩ := head_cast_sends hv hQ hQa
  have hx := time ▸ hhon
  have hcastSlot := (cast_times hv hq hqv (by omega)).1
  have hfreeze := (cast_times hv hq hqv (by omega)).2.1
  rw [slot, Nat.add_sub_cancel] at hfreeze
  have hqslot : q.slot = a.slot := by
    change q.slot = (Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time - 1 at hs
    rwa [hcastSlot, slot, Nat.add_sub_cancel] at hs
  have consume : Consumes e (evtTime r i) (.head a) :=
    ⟨ℓ, hc, joined, Or.inl ⟨q, (tallyDelta_eq e) ▸ hqδ, hqslot⟩⟩
  have retained := restored_cast_prev_retained' hv post cast slot awake restore hx send hdeadline
    he consume
  have counts : Pool.counts (W.heads.filter fun z =>
      decide (z.2 < Goldilocks.AC.freeze sp (sp.slot q.time))) a := by
    rw [hfreeze]
    exact AC.counts_mono retained fun x hx =>
      let hm := List.mem_filter.mp hx
      List.mem_filter.mpr ⟨pre hm.1, hm.2⟩
  obtain ⟨u, hu, -⟩ := nextSlot_counted_head hv hi
    (fun _ hz => pool (List.mem_filter.mp hz).1) honest counts
  obtain ⟨huW, huf⟩ := List.mem_filter.mp hu
  have hs1 : a.slot = sp.slot q.time - 1 := by
    change a.slot = (Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time - 1
    rw [hcastSlot, slot, Nat.add_sub_cancel]
  rw [view]
  have hs0 : sp.slot q.time ≠ 0 := by
    rw [show sp.slot q.time = a.slot + 1 from hcastSlot.trans slot]; omega
  refine ⟨views_held_of_pool' hs0 hs1 ⟨u, of_decide_eq_true huf, huW⟩, fun b hb hk => ?_⟩
  obtain ⟨hbslot, hbcount⟩ := AC.views_held_counts hb
  obtain ⟨_, _, m, _, hbm⟩ := nextSlot_counted_head hv hi pool (hk ▸ honest) hbcount
  exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b a m j hbm prior hk
    (hbslot.trans hs1.symm)

-- `adm` and `pre` are kept so the statement matches its consumer; the proof needs neither.
set_option linter.unusedVariables false in
open Classical in
/-- **Every honest slot-`(s + 1)` cast view holds the ready slot-`s` holders' ballots above `P`,
outnumbering the others.** The cast must be honest at its time; no floor on its finalized
block is needed, since holding a ballot depends only on its stamp, not on its target. -/
theorem restored_slot_scored {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Relayed r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    {s : Nat} (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) {P : Node}
    (carry : ∀ (w c : HeadVote (Fintype.card V)) (k m : Nat), EmittedAt r w k → w.slot = s + 1 →
      EmittedAt r c m → c.slot = s →
      let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
      let cc := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
      r.2.key c.signer ∈ (r.2.point.retain (evtTime r k)).readyAt cc (evtTime r k) →
      RunExtends r P c.target) :
    ∀ (w : HeadVote (Fintype.card V)) (k : Nat) (qw : Tally (Fintype.card V)),
      qw ∈ Reads.talliesAt r (r.2.key w.signer) k → qw.emittedHead = some w → w.slot = s + 1 →
      r.2.point.HonestAt (r.2.key w.signer) (evtTime r k) →
      ∃ H O : Finset (Fin (Fintype.card V)), O.card < H.card ∧ H ⊆ qw.heads.participants ∧
        qw.heads.participants ⊆ H ∪ O ∧
        ∀ c ∈ qw.heads.held, c.signer ∈ H → ∃ m, EmittedAt r c m ∧
          RunExtends r P c.target ∧ evtTime r m ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := by
  intro w k qw hq hqw slot honest
  have hv := clean.1
  let d := evtTime r k
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  let cc := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  let K := r.2.sel (.c1 s)
  let H := K.filter fun k' => r.2.key k' ∈ (r.2.point.retain d).readyAt cc d
  let O := K.filter fun k' => r.2.key k' ∈ ((r.2.point.retain d).awakeIn (max 0 (d - η)) d \
    (r.2.point.retain d).readyAt cc d) ∪ r.2.point.faultyAt d
  obtain ⟨send, htime, lo, hi⟩ := head_cast_sends hv hq hqw
  have hl := send.2.1
  have he : EmittedAt r w k := emittedAt_iff.mpr ⟨qw, hq, hqw, by rw [← htime]; exact honest⟩
  obtain ⟨p, e, ℓ, W, log, cut, cast, -, joined, delta, qs, views, preH, pool, -, -⟩ :=
    restored_cast_voter_pool' hv hq hqw honest
  have hΔ := r.1.ΔAC_pos
  have hpos : 1 ≤ s := by
    by_contra h0
    obtain rfl : s = 0 := by omega
    obtain ⟨hT, lag, stopOrder, _⟩ := hout.1
    change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at lag
    push_cast at lag restore
    have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    nlinarith
  have support : ∀ k' ∈ H, ∃ j a, a.signer = k' ∧ EmittedAt r a j ∧ RunExtends r P a.target ∧
      evtTime r j ≤ 4 * r.1.ΔAC * s + r.1.ΔAC ∧ a ∈ qw.heads.held ∧
      ∀ b ∈ qw.heads.held, b.signer = k' → b = a := by
    intro k' hk'
    obtain ⟨hseat, hready⟩ := Finset.mem_filter.mp hk'
    obtain ⟨j, a, _, signer, label, emitted, time⟩ :=
      restored_cast_prev_holder' hv he slot hpos hseat hready
    have ready : r.2.key a.signer ∈ (r.2.point.retain d).readyAt cc d := signer.symm ▸ hready
    have path := carry w a k j he slot emitted label ready
    have ha : r.2.point.HonestAt (r.2.key a.signer) d := (Finset.mem_filter.mp ready).2.1
    obtain ⟨held, unique⟩ := restored_cast_prev_held' hv post hq hqw ha
      (slot.trans (congrArg (· + 1) label).symm) (label.symm ▸ restore) emitted p e ℓ W log cut
      cast joined delta qs views preH pool
    exact ⟨j, a, signer, emitted, path, time, held,
      fun b hb hbk => unique b hb (hbk.trans signer.symm)⟩
  have hor : d ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (k + 1) hl
  change 4 * r.1.ΔAC * w.slot ≤ d at lo
  change d ≤ 4 * r.1.ΔAC * w.slot + r.1.ΔAC at hi
  rw [slot] at lo hi
  push_cast at lo hi
  have lower : max 0 (d - η) ≤ 4 * r.1.ΔAC * s := by
    apply max_le (by positivity)
    have hη : 5 * r.1.ΔAC ≤ η := by
      dsimp only [η]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := Time) ep.k) hΔ.le]
    linarith
  have hne : K.Nonempty := Finset.card_pos.mp (by
    change 0 < (r.2.sel (.c1 s)).card
    rw [show (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) from hv.selValid (.c1 s)]
    exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨r.2.key w.signer⟩))
  have count : O.card < H.card := (outage_vote_signer_counts hout s d hor hne
    ⟨lower.trans (by linarith), by linarith⟩).1
  have hs : (Family.params (Reads.atCut r (r.2.key w.signer) k)).slot qw.time = s + 1 :=
    (cast_times hv hq hqw (by omega)).1.trans slot
  have backed a (ha : a ∈ qw.heads.held) :
      a.slot = s ∧ (Reads.atCut r (r.2.key w.signer) (k + 1)).node.ac.heads.counts a := by
    rw [views] at ha
    obtain ⟨haS, haP⟩ := AC.views_held_counts ha
    rw [hs, Nat.add_sub_cancel] at haS
    exact ⟨haS, AC.counts_mono haP pool⟩
  have parts : qw.heads.participants ⊆ H ∪ O :=
    (outage_declaration_signers hv (Nat.succ_le_of_lt hl) backed lower le_rfl).1
  refine ⟨H, O, count, fun k' hk' => ?_, parts, fun c hc hcH => ?_⟩
  · obtain ⟨_, a, signer, _, _, _, held, _⟩ := support k' hk'
    exact Finset.mem_image.mpr ⟨a, held, signer⟩
  · obtain ⟨j, a, _, emitted, path, time, _, unique⟩ := support c.signer hcH
    obtain rfl := unique c hc rfl
    exact ⟨j, emitted, path, time⟩

end Consensus.EpbsGoldilocks.Correct

end
