module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.OlderHeadRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # An earlier honest FULL ballot's payload is ready at a later honest cast

In a Sleepy run under pre-stop AC service through the horizon, let an honest caster `v` cast a
HEAD `a` and let an honestly emitted ballot `c` of an earlier slot extend `⟨B, FULL⟩` among the
honest blocks. Then `B`'s payload is ready in the cast's walk input, with a binding envelope and a
sample stamped strictly before freeze.

The voter of `c` sampled `B`'s payload by `ts(a.slot − 1) + Δ`
(`payloadSample_of_emittedFull_honestCut`). The sampled envelope reaches `v` before
`ts(a.slot − 1) + 2Δ` (`ACServiceBefore`'s message row at the cast; `v` restarted at most at
`ts(a.slot − 1)`, `head_cast_restarts`), and `v` is awake from `ts(a.slot − 1)` through the cast,
so ServiceR samples the payload in time (`castInput_ready_of_envelope`). No honesty at the
horizon is assumed. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Family

omit [Fintype V] [DecidableEq V] in
private theorem awakeOnClosed_of_no_wake {env : Env V} {w : V} {a b : Int}
    (hb : env.awake w b = true) (hn : ∀ u : Int, a < u → u ≤ b → ¬ Wakes env w u) :
    ∀ u : Int, a ≤ u → u ≤ b → env.awake w u = true := by
  intro u hau hub
  suffices h : ∀ k : Nat, a ≤ b - k → env.awake w (b - k) = true by
    have he : b - ((b - u).toNat : Int) = u := by omega
    exact he ▸ h (b - u).toNat (he.symm ▸ hau)
  intro k
  induction k with
  | zero => simpa using fun _ : a ≤ b => hb
  | succ k ih =>
    rw [Nat.cast_succ]
    intro hk
    have he : b - ((k : Int) + 1) = b - k - 1 := by omega
    have hp : a < b - k := by omega
    have hs : env.awake w (b - k) = true := ih hp.le
    rw [he]
    cases hprev : env.awake w (b - k - 1)
    · have hbk : b - (k : Int) ≤ b := by omega
      exact (hn (b - k) hp hbk ⟨hs, hprev⟩).elim
    · rfl

/-- A node with a tally appended at event `j` is the node of that event. -/
private theorem talliesAt_node {r : (epbsSystem ep V).Run} {w : V} {j : Nat}
    {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r w j) : ∀ e, r.2.events[j]? = some e → e.node = w := by
  intro e he
  by_contra hw
  have hsame : Reads.atCut r w (j + 1) = Reads.atCut r w j := by
    unfold Reads.atCut
    rw [r.2.stateBefore_succ he]
    congr 1
    cases e <;> exact Function.update_of_ne (Ne.symm hw) ..
  unfold Reads.talliesAt at hq
  dsimp only at hq
  rw [hsame, Nat.sub_self, List.take_zero, List.reverse_nil] at hq
  exact List.not_mem_nil hq

/-- **A caster is awake from the previous slot's start through its cast.** The cast event is
not a restart (a restart appends no tally), so it is a tick or delivery of an awake node; a wake
after `ts(a.slot − 1)` would be a restart before the cast after the cast's `joined` bound. -/
theorem cast_awakeOnClosed {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V}
    {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hvHon : r.2.point.HonestAt v (evtTime r j)) :
    r.2.point.AwakeOnClosed v (4 * r.1.ΔAC * (a.slot - 1 : Nat)) (evtTime r j) := by
  have hev : r.2.ExecutionValid := hv
  obtain ⟨e, he, -⟩ := cast_event r hv hq ha
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hnode := talliesAt_node hq e he
  have htime : evtTime r j = e.time := evtTime_of he
  have hmem : e ∈ r.2.events := List.mem_of_getElem? he
  -- the cast event is not a restart
  have hnr : ∀ u, e ≠ .restart v u := by
    rintro u rfl
    obtain ⟨qs, hqs, -⟩ := tallies_event hv v j
    have := atCut_succ_restart_tallies v he
    have hqs' : qs = [] := by
      rw [this] at hqs
      have := congrArg List.length hqs
      simp only [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    simp only [Reads.talliesAt, hqs, hqs', List.nil_append, Nat.sub_self, List.take_zero,
      List.reverse_nil] at hq
    cases hq
  have hawake : r.1.awake v (evtTime r j) = true := by
    rw [htime]
    cases e with
    | tick w t =>
      change w = v at hnode
      subst hnode
      exact hev.tick_awake _ _ hmem
    | deliver w o t =>
      change w = v at hnode
      subst hnode
      exact hev.deliver_awake _ _ _ hmem
    | restart w t =>
      change w = v at hnode
      subst hnode
      exact (hnr t rfl).elim
  have hjoin := (mem_talliesAt hv hq ha).2.1
  obtain ⟨A, -, hs, -⟩ := walkInput_of_head_cast r hv hq ha
  apply awakeOnClosed_of_no_wake hawake
  intro u hau huj hw
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
  have hjH : evtTime r j ≤ r.2.horizon := htime ▸ (hev.in_horizon _ hmem).2
  have hr := hev.wake_restart v u (h0.trans_lt hau) (huj.trans hjH)
    (fun hf => hvHon (r.2.point.faultyAt_mono huj hf)) hw
  obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hr
  have hkj : k < j := by
    by_contra hn
    rcases (Nat.le_of_not_gt hn).lt_or_eq with hh | rfl
    · have hsort := List.pairwise_iff_getElem.mp hev.sorted j k hjl hk hh
      have hej : r.2.events[j] = e := (List.getElem?_eq_some_iff.mp he).2
      rw [hej, hgetk] at hsort
      rcases hsort with hs' | ⟨ht', hp⟩
      · change e.time < u at hs'
        rw [← htime] at hs'
        exact absurd huj (not_le.mpr hs')
      · cases e with
        | restart w t =>
          change w = v at hnode
          subst hnode
          exact hnr t rfl
        | tick w t => change 1 ≤ 0 at hp; omega
        | deliver w o t => change 2 ≤ 0 at hp; omega
    · have hej := (List.getElem?_eq_some_iff.mp he).2
      rw [hgetk] at hej
      exact hnr u hej.symm
  have hle := restart_le_atCut r hv v hkj (List.getElem?_eq_some_iff.mpr ⟨hk, hgetk⟩)
  unfold AC.joined at hjoin
  rw [← hs] at hjoin
  have hu' := WithBot.coe_le_coe.mp (hle.trans hjoin)
  have : ((a.slot : Int) - 1) ≤ ((a.slot - 1 : Nat) : Int) := by
    rcases Nat.eq_zero_or_pos a.slot with h | h
    · simp [h]
    · rw [Nat.cast_sub h, Nat.cast_one]
  have hb : 4 * r.1.ΔAC * ((a.slot : Int) - 1) ≤ 4 * r.1.ΔAC * ((a.slot - 1 : Nat) : Int) := by
    nlinarith
  change u ≤ 4 * r.1.ΔAC * ((a.slot : Int) - 1) at hu'
  exact absurd (hu'.trans hb) (not_le.mpr hau)

private theorem receive_envelope_holds {sp : Goldilocks.AC.ACParams} (A : State sp.n) (t : Time)
    (P : Envelope sp.n) (hg : P.root ≠ sp.genesisRoot) :
    (AC.receive sp A t (.envelope P)).holds P := by
  classical
  simp only [AC.receive]
  split
  · rename_i h; exact h.resolve_right hg
  · exact ⟨t, List.mem_cons_self⟩

/-- **An envelope is held by a time `T` under pre-stop service.** Let an honest `x` send or admit
the envelope `P`. At an honest AC call of `y` whose relay deadline for it is at most `T`, itself
not after the call nor after the service bound `b`, `y` holds `P` stamped before `T`
(`ACServiceBefore`'s message row; the serving event is before `T`, and a receipt is stamped at
its cut). -/
theorem envelope_held_before_of_service {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {b : Time} (hsvc : ACServiceBefore r b) {x : V} {i : Nat}
    {P : Envelope (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hs : SendOrAdmitAt r x i (.envelope P)) {y : V} {j : Nat}
    (hy : r.2.point.HonestAt y (evtTime r j))
    (hc : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
        (eventLog r y j)[q]? = some e ∧ e.cut = .ac ℓ)
    {T : Time} (hdT : deadline r y j (evtTime r i) r.1.ΔAC ≤ T) (hTb : T ≤ b)
    (hTj : T ≤ evtTime r j) :
    ∃ u < T, (P, u) ∈ (Reads.atCut r y j).node.ac.envelopes := by
  obtain ⟨q, e, ℓ, he, hℓ⟩ := hc
  have hjl : j < r.2.events.length := by
    by_contra! hi
    simp [eventLog, List.getElem?_eq_none hi] at he
  obtain ⟨use, -, k, p, e', hearl, he', hcase, hlt, -⟩ :=
    hsvc.message x i (.envelope P) hx hs (evtTime_nonneg hv i) y j q e ℓ hy he hℓ
      (hdT.trans hTb) (hdT.trans hTj)
  have hkj : k ≤ j := by rcases hearl with h | ⟨h, -⟩ <;> omega
  have hkT : evtTime r k < T := lt_of_lt_of_le hlt ((deadline_mono hv hkj _ _).trans hdT)
  have hkj' : k < j := by
    rcases Nat.lt_or_eq_of_le hkj with h | rfl
    · exact h
    · exact absurd (lt_of_lt_of_le hkT hTj) (lt_irrefl _)
  have hkl : k < r.2.events.length := by omega
  have hmem := List.mem_of_getElem? he'
  have hpost : e'.acPost.holds P := by
    rcases hcase with ⟨-, ℓ', hℓ', hcall⟩ | hhold | ⟨hm, -⟩
    · obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hmem hℓ'
      rw [hcall] at hstep
      have h1 := congrArg Prod.fst hstep
      change (AC.tryHead _ (AC.optimistic _ (AC.receive _ (eraseState e'.acPre) _ (.envelope P))
        (eraseFrame ℓ'.frame) _) (eraseFrame ℓ'.frame) _ self).1 = e'.acPost at h1
      obtain ⟨u, hu⟩ := receive_envelope_holds (eraseState e'.acPre) (evtTime r k) P
        (envelope_root_ne_of_sendOrAdmit hv hs)
      refine ⟨u, ?_⟩
      rw [← h1, tryHead_envelopes, optimistic_envelopes]
      exact hu
    · exact hhold
    · exact hm.elim
  obtain ⟨u, hu⟩ := hpost
  have hu1 := entry_envelopes_cut hv y hmem _ hu
  have hm := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨i₀, hi₀, hcut, -⟩ := envelope_receipt_cut r.2 hv y (by omega) hu1
  have hu' : u ≤ evtTime r k := by
    have hcut' : r.2.cutTime i₀ = u := hcut
    rw [← hcut']
    have hk1 := hm.cutTime_mono i₀ (k + 1) hi₀ (show k + 1 ≤ r.2.events.length by omega)
    have : r.2.cutTime (k + 1) = evtTime r k := by
      simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hkl]
    exact hk1.trans this.le
  exact ⟨u, lt_of_le_of_lt hu' hkT,
    envelope_mono r.2 hv y (Nat.succ_le_of_lt hkj') hjl.le hu1⟩

open Classical in
/-- An earlier honest FULL emission supplies a binding envelope and a sample strictly before
the destination cast's freeze. The source needs to be honest at emission, not at the destination. -/
theorem earlier_full_receipts_before_freeze {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) (hSS : SampleSound r avail)
    {stop : Time} (svc : ACServiceBefore r stop) {v : V} {j i : Nat} {q : Tally (Fintype.card V)}
    {a c : HeadVote (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    (ha : q.emittedHead = some a) (hvHon : r.2.point.HonestAt v (evtTime r j))
    (hjb : evtTime r j ≤ stop)
    (hc : EmittedAt r c i) (hcs : c.slot < a.slot)
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    (hBc : RunExtends r ⟨B.root, .full⟩ c.target) {A : State (Fintype.card V)}
    (hEnv : ∀ e ∈ (Reads.atCut r v j).node.ac.envelopes, e ∈ A.envelopes)
    (hObs : ∀ e ∈ (Reads.atCut r v j).node.ac.observations, e ∈ A.observations) :
    let sp := Family.params (Reads.atCut r v j)
    let f := Goldilocks.AC.freeze sp (sp.slot q.time)
    ∃ P : Envelope (Fintype.card V), P.Binds B id ∧
      (∃ u < f, (P, u) ∈ A.envelopes) ∧
      ∃ τ < f, (⟨P.slot, P.root, P.payload⟩, τ) ∈ A.observations := by
  obtain ⟨hv, hnc⟩ := clean
  have hev : r.2.ExecutionValid := hv
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨hsend, _, hlo, -⟩ := head_cast_sends hv hq ha
  have hjl : j < r.2.events.length := hsend.2.1
  set w : Time := 4 * r.1.ΔAC * (a.slot - 1 : Nat) with hwdef
  have hw0 : (0 : Time) ≤ w :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
  have hwa : w + 4 * r.1.ΔAC = 4 * r.1.ΔAC * a.slot := by
    have h1 : ((a.slot - 1 : Nat) : Time) = a.slot - 1 := by
      rw [Nat.cast_sub (show 1 ≤ a.slot by omega), Nat.cast_one]
    rw [hwdef, h1, mul_sub, mul_one]
    linarith
  have hwc : 4 * r.1.ΔAC * c.slot ≤ w := by
    have h1 : (c.slot : Time) ≤ ((a.slot - 1 : Nat) : Time) := by
      exact_mod_cast (show c.slot ≤ a.slot - 1 by omega)
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have hjH : evtTime r j ≤ r.2.horizon := by
    simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hjl]
    exact (hev.in_horizon _ (List.getElem_mem hjl)).2
  -- the voter of `c` sampled `B`'s payload by `w + Δ`
  have hcT := (emittedAt_time hv hc).2
  obtain ⟨Q, hQ, hQc, hHon⟩ := emittedAt_iff.mp hc
  have hxc : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (i + 1)) :=
    show r.2.point.HonestAt (r.2.key c.signer) (evtTime r i) from
      (head_cast_sends hv hQ hQc).2.1.symm ▸ hHon
  obtain ⟨P, x, i', t, hPB, hsnd, hxH, hi'T, hav, htT⟩ := payloadSample_iff.mp
    (payloadSample_of_emittedFull_honestCut hv hnc hSS hc hxc hB hBc
      (T₀ := w + r.1.ΔAC) (by linarith))
  -- the envelope reaches `v` before `w + 2Δ`
  have hdl : deadline r v j (evtTime r i') r.1.ΔAC ≤ w + r.1.ΔAC + r.1.ΔAC :=
    (deadline_le (head_cast_restarts hv hq ha)).trans
      (by have := max_le hi'T (show w ≤ w + r.1.ΔAC by linarith); linarith)
  obtain ⟨e₀, he₀, ℓ₀, hℓ₀, -⟩ := (mem_talliesAt hv hq ha).1
  obtain ⟨p₀, hp₀⟩ := List.mem_iff_getElem?.mp he₀
  obtain ⟨u, hu, hheld⟩ := envelope_held_before_of_service hv svc hxH hsnd hvHon
    ⟨p₀, e₀, ℓ₀, hp₀, hℓ₀⟩ hdl (by linarith [hjb]) (by linarith)
  let pool := (Reads.atCut r v r.2.events.length).node.ac.envelopes
  let hits := pool.toFinset.filter (fun p : Envelope (Fintype.card V) × Time => p.1 = P)
  have huf := envelope_mono r.2 hv v hjl.le le_rfl hheld
  obtain ⟨⟨P', u₀⟩, hp, hmin⟩ := hits.exists_min_image Prod.snd
    ⟨(P, u), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huf, rfl⟩⟩
  obtain ⟨hpool, heq⟩ := Finset.mem_filter.mp hp
  change P' = P at heq
  subst P'
  have hfirst : ∀ l, (P, l) ∈ pool → u₀ ≤ l := fun l hl =>
    hmin (P, l) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hl, rfl⟩)
  have hu₀ := (hfirst u huf).trans_lt hu
  have hmax : max (max t w) u₀ + r.1.ΔAC ≤ w + 3 * r.1.ΔAC := by
    have : max (max t w) u₀ ≤ w + r.1.ΔAC + r.1.ΔAC :=
      max_le (max_le (by linarith) (by linarith)) hu₀.le
    linarith
  have hcast : w + 3 * r.1.ΔAC ≤ evtTime r j := by linarith
  have htime := hmax.trans hcast
  obtain ⟨k, hk, _, hkt, hPk, τ, hτt, hτ⟩ := sample_before_max hS hPB hav hw0
    (List.mem_toFinset.mp hpool) hfirst (htime.trans hjH)
    (fun hf => hvHon (r.2.point.faultyAt_mono htime hf))
    (fun t h₁ h₂ => cast_awakeOnClosed hv hq ha hvHon t h₁ (h₂.trans htime))
  have hkj : k ≤ j := by
    by_contra! h
    exact (hkt.trans_le htime).not_ge (cutTime_le hv h hk)
  have hf := (cast_times hv hq ha (by omega)).2.1
  have hid : (⟨P.slot, P.root, P.payload⟩ : PayloadId) = payloadId B := by
    obtain ⟨-, h1, h2, h3⟩ := hPB
    simp only [payloadId, h1, h2, ← h3, id]
  refine ⟨P, hPB, ⟨u₀, hf.symm ▸ (show u₀ < w + 3 * r.1.ΔAC by linarith),
    hEnv _ (envelope_mono r.2 hv v hkj hjl.le hPk)⟩,
    τ, hf.symm ▸ hτt.trans_lt (hkt.trans_le hmax), ?_⟩
  rw [hid]
  exact hObs _ (samples_mono r.2 v hkj hτ)

/-- The retained pre-freeze sample is in time for the later HEAD deadline. -/
theorem earlier_full_ready_for_cast {r : (epbsSystem ep V).Run} (sleepy : SleepyRun r)
    (svc : ACServiceBefore r r.2.horizon) {v : V} {j i : Nat} {q : Tally (Fintype.card V)}
    {a c : HeadVote (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    (ha : q.emittedHead = some a) (hvHon : r.2.point.HonestAt v (evtTime r j))
    (hc : EmittedAt r c i) (hcs : c.slot < a.slot)
    (_hcHon : r.2.point.HonestAt (r.2.key c.signer) (evtTime r j))
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    (hBc : RunExtends r ⟨B.root, .full⟩ c.target) {A : State (Fintype.card V)}
    (hEnv : ∀ e ∈ (Reads.atCut r v j).node.ac.envelopes, e ∈ A.envelopes)
    (hObs : ∀ e ∈ (Reads.atCut r v j).node.ac.observations, e ∈ A.observations) :
    let sp := Family.params (Reads.atCut r v j)
    ReadyPayload B A.holds (fun P => ∃ τ < sp.ts (sp.slot q.time) + sp.Δ,
      (⟨P.slot, P.root, P.payload⟩, τ) ∈ A.observations) id := by
  obtain ⟨avail, hS, hSS⟩ := sleepy.2.1
  have hv := sleepy.1.1
  have hjb := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    (j + 1) (head_cast_sends hv hq ha).1.2.1
  obtain ⟨P, hbind, ⟨u, _, hu⟩, τ, hτ, hobs⟩ :=
    earlier_full_receipts_before_freeze sleepy.1 hS hSS svc hq ha hvHon hjb hc hcs hB hBc hEnv hObs
  exact ⟨P, ⟨u, hu⟩, hbind, τ, hτ.trans ((cast_times sleepy.1.1 hq ha (by omega)).2.2), hobs⟩

end Consensus.EpbsGoldilocks

end
