module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.CommitteeRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts

public section

/-! # Goldilocks under `Sleepy`: an honest row signed after an optimistic check

The three steps of "no optimistic check of slot `s + 1` before a row held at a slot-`(s+1)` vote"
(R4). Each reads one run with one honest set, so a fault model applies each at the cut it needs:

* `held_row_sign_time`: an honest signing from a time of slot `s + 1` on and by `t_{s+1} + Δ` is
  at `t_{s+1}` or at `t_{s+1} + Δ`, the public times there (`held_row_sign_time_node`: in a run
  of any node AC);
* `held_row_late_absurd`: an honest slot-`(s+1)` voter accepted, before its vote, no block with a
  row signed at `t_{s+1} + Δ` before the acceptance;
* `held_row_early_count`: an honest optimistic check of slot `s + 1` before an honest signing at
  `t_{s+1}` leaves `n = 1` and an honest slot-`(s+1)` vote no later than the check. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- An honest signing is at a public time (a cut of a tick), for any node AC. (As
`Persist/Attest`'s `sign_public`.) -/
private theorem sign_at_public {A : NodeAC sp.toParams}
    {dg : Digest (List (FG.Att sp.n)) A.Payload} {sg : A.Msg → Fin sp.n} {tr : RunTrace A}
    {ini : Fin sp.n → A.State} (hl : Node.LocalRun proposer dg H sg tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat} {C : A.Blk} {a : FG.Att sp.n}
    (hc : tr.CallAt y j (.fg (.attest C (some a)))) : sp.toParams.IsPublic (tr.time j) := by
  obtain ⟨j₀, e, k, hg, -, hk⟩ := call_in_group hl hy hc
  obtain ⟨xt, rfl⟩ := @signed_only_in_ticks sp.toParams A proposer dg y
    (tr.state y j₀) (tr.time j) e C a (List.mem_of_getElem? hk)
  exact hl.tick_public y hy j₀ (tr.time j) ⟨xt, true, hg⟩

/-- At `t = t_{slot(t)} + Δ`, `ac_on_tick` of a joined node that has not voted in the slot casts
a vote. (As `Persist/Attest`'s `acOnTick_votes`.) -/
private theorem tick_votes (self : Fin sp.n) (A : AC.ACState sp.n)
    (Φ : AC.Frm sp.n (List (FG.Att sp.n))) {t : Time} (hj : AC.joined sp A t)
    (hv : A.votedSlot ≠ sp.slot t) (ht : t = sp.ts (sp.slot t) + sp.Δ)
    (hm : A.mayVote (sp.slot t) = true) :
    ((AC.goldilocksAC sp (List (FG.Att sp.n))).step self A Φ t .tick).2 ≠ [] := by
  change (AC.acOnTick sp self A Φ t).2 ≠ []
  rw [AC.acOnTick_emissions_eq, ite_eq_left ⟨hj, ht⟩]
  unfold AC.tryVote
  dsimp only
  have hlate : ¬ t < sp.ts (sp.slot t) + sp.Δ := not_lt.mpr ht.ge
  simp only [hlate, false_and, ite_false]
  simp only [hm, ↓reduceIte]
  split_ifs with h₁
  · rcases h₁ with h | h | h
    · exact absurd hj h
    · exact absurd h hv
    · exact absurd ht (ne_of_gt h)
  all_goals simp

/-- The AC calls of a tick, for any node AC: `ac_on_tick`, `ac_proposal`, `ac_to_fg`, and the own
block's `ac_on_block` when the node proposes. -/
private theorem tick_ac_call {A : NodeAC sp.toParams}
    {dg : Digest (List (FG.Att sp.n)) A.Payload} {y : Fin sp.n} {st : NodeState A} {t : Time}
    {x : Nat} {fgDue : Bool} {ℓ : ACLabel A}
    (h : Cut.ac ℓ ∈ (Node.exec proposer dg y st t (.tick x fgDue)).2) :
    ℓ.call = .tick ∨ ℓ.call = .proposal ∨ ℓ.call = .toFG ∨ Node.Proposes proposer y t := by
  obtain ⟨ℓt, pc, uc, hlt, hcs, hpc, hupdate⟩ :=
    @tick_order sp.toParams A proposer dg y st t x fgDue
  have h' : Cut.ac ℓ ∈ (Node.onTick proposer dg y st t x fgDue).2 := h
  rw [hcs] at h'
  rcases List.mem_cons.1 h' with h' | h'
  · rw [Cut.ac.inj h']
    exact Or.inl hlt
  rcases List.mem_append.1 h' with h' | h'
  · rcases hpc with ⟨-, rfl⟩ | ⟨hp, -⟩
    · exact absurd h' List.not_mem_nil
    · exact Or.inr (Or.inr (Or.inr hp))
  · right; right; left
    cases fgDue
    · simp only [Bool.false_eq_true, ↓reduceIte] at hupdate
      simp [hupdate] at h'
    simp only [↓reduceIte] at hupdate
    obtain ⟨ℓu, hlu, huc⟩ := hupdate
    rcases huc with rfl | ⟨C, rfl⟩ | ⟨C, a, rfl⟩ <;> rcases List.mem_cons.1 h' with h' | h'
    all_goals first
      | (rw [Cut.ac.inj h']; exact hlu)
      | (simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false] at h')

/-- A time of slot `s + 1` is at least `t_{s+1} = t_s + 4Δ`. -/
private theorem slot_start_le {t : Time} (ht : 0 ≤ t) {s : Nat} (hsl : sp.slot t = s + 1) :
    sp.ts s + 4 * sp.Δ ≤ t := by
  have h := (AC.ts_le_iff_le_slot sp ht ((s + 1 : Nat) : Int)).2 (le_of_eq (by rw [hsl]))
  have h' : sp.ts ((s + 1 : Nat) : Int) ≤ t := h
  simp only [ACParams.ts] at h' ⊢
  push_cast at h'
  linarith only [h']

/-- Transport a time bound using `t_{s+1} + Δ = t_s + 5Δ`.
Kept for a downstream consumer. -/
theorem le_ts_add_five {t : Time} {s : Nat}
    (h : t ≤ sp.ts ((s + 1 : Nat) : Int) + sp.Δ) : t ≤ sp.ts s + 5 * sp.Δ := by
  simp only [ACParams.ts] at h ⊢
  push_cast at h
  linarith only [h]

/-- **The time of an honest signing in slot `s + 1` by `t_{s+1} + Δ`**, for any node AC. An
honest signing at cut `k`, from a time `t` of slot `s + 1` on and by `t_{s+1} + Δ`, is at
`t_{s+1}` (then `t` is `t_{s+1}` too) or at `t_{s+1} + Δ`: it is a cut of a tick, at a public
time. -/
theorem held_row_sign_time_node {A : NodeAC sp.toParams}
    {dg : Digest (List (FG.Att sp.n)) A.Payload} {sg : A.Msg → Fin sp.n} {tr : RunTrace A}
    {ini : Fin sp.n → A.State} (hl : Node.LocalRun proposer dg H sg tr ini) {a : FG.Att sp.n}
    (hav : a.val ∈ H) {k : Nat} (hsg : tr.SignAt a.val k a) {s : Nat} {t : Time} (ht : 0 ≤ t)
    (hsl : sp.slot t = s + 1) (htk : t ≤ tr.time k)
    (hk : tr.time k ≤ sp.ts ((s + 1 : Nat) : Int) + sp.Δ) :
    (tr.time k = sp.ts s + 4 * sp.Δ ∧ t = tr.time k) ∨ tr.time k = sp.ts s + 5 * sp.Δ := by
  have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
  obtain ⟨src, hsgc⟩ := hsg
  obtain ⟨q, hq⟩ := sign_at_public hl hav hsgc
  have hq' : tr.time k = sp.Δ * q := hq
  have ht4 := slot_start_le ht hsl
  have h4 := ht4.trans htk
  have h5 := le_ts_add_five hk
  simp only [ACParams.ts] at ht4 h4 h5 ⊢
  have hq1 : 4 * (s : Int) + 4 ≤ q := by
    by_contra h
    have : q + 1 ≤ 4 * (s : Int) + 4 := by omega
    linarith only [h4, hq', hΔ, mul_le_mul_of_nonneg_left this hΔ.le]
  have hq2 : q ≤ 4 * (s : Int) + 5 := by
    by_contra h
    have : 4 * (s : Int) + 6 ≤ q := by omega
    linarith only [h5, hq', hΔ, mul_le_mul_of_nonneg_left this hΔ.le]
  rcases (show q = 4 * (s : Int) + 4 ∨ q = 4 * (s : Int) + 5 by omega) with h | h
  · have h4' : tr.time k = 4 * sp.Δ * s + 4 * sp.Δ := by rw [hq', h]; ring
    exact Or.inl ⟨h4', le_antisymm htk (h4'.trans_le ht4)⟩
  · right; rw [hq', h]; ring

/-- **The time of an honest signing in slot `s + 1` by `t_{s+1} + Δ`** on a Goldilocks run
(`held_row_sign_time_node`). -/
theorem held_row_sign_time {ini} (hrun : GoldilocksRun proposer dg H tr ini) {a : FG.Att sp.n}
    (hav : a.val ∈ H) {k : Nat} (hsg : tr.SignAt a.val k a) {s : Nat} {t : Time} (ht : 0 ≤ t)
    (hsl : sp.slot t = s + 1) (htk : t ≤ tr.time k)
    (hk : tr.time k ≤ sp.ts ((s + 1 : Nat) : Int) + sp.Δ) :
    (tr.time k = sp.ts s + 4 * sp.Δ ∧ t = tr.time k) ∨ tr.time k = sp.ts s + 5 * sp.Δ :=
  held_row_sign_time_node hrun.toLocalRun hav hsg ht hsl htk hk

/-- **No held row signed at `t_{s+1} + Δ`.** An honest slot-`(s+1)` voter accepted, before its
vote, no block with a row signed at `t_{s+1} + Δ` before the acceptance: the voter's own tick at
`t_{s+1} + Δ` precedes the acceptance and casts a slot-`(s+1)` vote, a second one. -/
theorem held_row_late_absurd {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {s : Nat} {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    {X : AC.Blk sp.n (List (FG.Att sp.n))} {m : Nat} (hm : tr.AcceptAt y m X) (hmi : m < i)
    {k : Nat} (hkm : k < m) (hT : tr.time k = sp.ts s + 5 * sp.Δ) : False := by
  have hr' := goldilocks_ac_projection_from hrun hnc
  have hr := hr'.localRun
  have hl := hrun.toLocalRun
  have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
  obtain ⟨hrs, hti⟩ := honest_vote_restarts hrun hnc hy hc hs
  have hti' : tr.time i ≤ sp.ts s + 5 * sp.Δ :=
    le_ts_add_five (by rw [← hs]; exact (cast_head_fcRoot hr hrun.vstart hy hc).2)
  have hsi : sp.slot (tr.time i) = s + 1 := ((AC.castAt_specU hr.toU hy hc).2.1.symm.trans hs)
  have hvi : AC.VoteAt tr.projAC y i e := ⟨ℓ, hc.1, hc.2⟩
  have hkm' := hrun.time_mono hkm.le
  have hmi' := hrun.time_mono hmi.le
  have htm : tr.time m = sp.ts s + 5 * sp.Δ := le_antisymm (hmi'.trans hti') (hT ▸ hkm')
  have hti5 : tr.time i = tr.time m := le_antisymm (hti'.trans htm.ge) hmi'
  have hslm : sp.slot (tr.time m) = s + 1 := hti5 ▸ hsi
  rcases blockCall_cases hl hy hm with hgm | ⟨-, -, -, -, -, hp, -⟩
  swap
  · obtain ⟨-, hpt', -⟩ := hp
    have h1 : sp.toParams.slotOf (tr.time m) = s + 1 := hslm
    rw [h1, sp.slotTime_eq, htm] at hpt'
    simp only [ACParams.ts] at hpt'
    push_cast at hpt'
    linarith only [hpt', hΔ]
  obtain ⟨jt, xt, fgDue, hgt⟩ := hl.tick_of_awake y hy (tr.time m) (hl.time_nonneg m)
    ⟨4 * (s : Int) + 5, by rw [htm]; simp only [ACParams.ts]; ring⟩
    (hl.awake_of_call y hy m ⟨_, hm⟩)
  have hjm : jt < m := by
    rcases lt_trichotomy jt m with h | rfl | h
    · exact h
    · have := group_phase hgm hgt
      simp [Node.Event.phase] at this
    · have := hl.phase_order y hy y hy m jt _ _ _ hgm hgt h (.inl rfl)
      simp [Node.Event.phase] at this
  -- the tick's first cut is `ac_on_tick`
  obtain ⟨ℓt, pc, uc, hlt, hcs, -, -⟩ :=
    @tick_order sp.toParams (goldilocksNode sp) proposer dg y
      (tr.state y jt) (tr.time m) xt fgDue
  have hlen : 0 < (Node.exec proposer dg y (tr.state y jt)
      (tr.time m) (.tick xt fgDue)).2.length := by
    change 0 < (Node.onTick proposer dg y (tr.state y jt) (tr.time m) xt fgDue).2.length
    rw [hcs]; simp
  obtain ⟨hn₀, ht₀, -, -, hl₀⟩ := hgt.2.1 0 hlen
  have hct : tr.CallAt y jt (.ac ℓt) := by
    refine ⟨hn₀, ?_⟩
    simp only [Nat.add_zero] at hl₀
    rw [hl₀]
    change some (Node.onTick proposer dg y (tr.state y jt) (tr.time m) xt fgDue).2[0] = _
    simp [hcs]
  simp only [Nat.add_zero] at ht₀
  have hpt0 : tr.projAC.CallAt y jt ℓt := projAC_callAt.2 hct
  have hmay : (tr.projAC.state y jt).mayVote (s + 1) = true := by
    rw [(AC.trace_mayVote hr hy jt).trans (AC.trace_mayVote hr hy i).symm, ← hs]
    exact AC.mayVote_of_castAt hr hy hc
  by_cases hvs : (tr.projAC.state y jt).votedSlot = ((s + 1 : Nat) : Int)
  · rcases AC.cast_of_votedSlotU hr.toU hrun.vstart hy jt (s + 1) hvs with
      ⟨j, hj, e', hv', hes'⟩ | hmf
    · have := (AC.one_vote_per_slotU sp _ H _ tr.projAC hr.toU y hy j i e' e hv' hvi
        (hes'.trans hs.symm)).1
      omega
    · exact absurd hmay (by rw [hmf]; decide)
  -- joined at the tick: its restarts are at or before `t_s`
  have hjr : tr.JoinedAt y (tr.time m) := by
    intro k' hk' hk'T
    refine ⟨by change 0 < sp.slot (tr.time m); omega, ?_⟩
    change tr.time k' ≤ sp.toParams.slotTime (sp.slot (tr.time m) - 1)
    rw [hslm, Nat.add_sub_cancel, sp.slotTime_eq]
    rcases le_or_gt k' i with hki | hki
    · have := hrs k' hki (projAC_restartAt.2 hk')
      simp only [ACParams.ts] at this
      exact this
    · obtain ⟨u, -, hu, -, hbefore⟩ := hl.sleep_of_restart y hy k' hk'
      have := hbefore i hki ⟨_, projAC_callAt.1 hc.1⟩
      linarith only [this, hu, hk'T, hti5]
  have hnr : ¬ tr.RestartAt y jt := by
    rintro ⟨ℓk, hck, hkr⟩
    have h₁ := hck.2
    rw [hct.2] at h₁
    cases h₁
    rw [hlt] at hkr
    cases hkr
  have hjoined : AC.joined sp (tr.projAC.state y jt) (tr.time m) := by
    rw [projAC_state hl hy]
    exact ((joined_projection_from hrun hy (tr.time m)).2.1 jt ⟨_, hct⟩ hnr
      ht₀).mp hjr
  have hexec := hr.exec jt ℓt hpt0.2 (hpt0.1 ▸ hy)
  rw [hpt0.1, hlt] at hexec
  have hne := tick_votes y (tr.projAC.state y jt) ℓt.frame hjoined
    (by rw [hslm]; exact hvs)
    (by rw [hslm, htm]; simp only [ACParams.ts]; push_cast; ring)
    (by rw [hslm]; exact hmay)
  rw [show tr.projAC.time jt = tr.time m from ht₀] at hexec
  rw [hexec] at hne
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hne
  have hsl₀ : e₀.msg.slot = sp.slot (tr.time m) := (AC.castAt_specU hr.toU hy ⟨hpt0, he₀⟩).2.1.trans
    (by rw [show tr.projAC.time jt = tr.time m from ht₀])
  have := (AC.one_vote_per_slotU sp _ H _ tr.projAC hr.toU y hy jt i e₀ e ⟨ℓt, hpt0, he₀⟩ hvi
    (hsl₀.trans (hslm.trans hs.symm))).1
  omega

/-- **An optimistic check before an honest signing at `t_{s+1}`.** An honest optimistic check of
slot `s + 1` at a cut before an honest signing at `t_{s+1}` leaves a one-member slot-`(s+1)`
committee, whose member is honest with a slot-`(s+1)` vote at a cut no later than the check: the
check is at `t_{s+1}` too, its honest seats are the slot's proposer, its voters are members (P),
and three quarters of the committee size are at most `f + 1` with
`2|K(s+1) ∩ Hᶜ| < committeeSize`. -/
theorem held_row_early_count
    {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    (K : AC.CommitteeDict sp.n)
    (hP : AC.CommitteeP K tr.projAC H) (hsize : ∀ σ, (K.committee σ).ncard = sp.committeeSize)
    {s : Nat} (hfK : 2 * (K.committee (s + 1) ∩ Hᶜ).ncard < sp.committeeSize)
    {a : FG.Att sp.n} (hav : a.val ∈ H) {k : Nat} (hsg : tr.SignAt a.val k a)
    (hT0 : tr.time k = sp.ts s + 4 * sp.Δ)
    {z : Fin sp.n} (hz : z ∈ H) {c : Nat} (hck : c < k) {C : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} (hO : AC.OptimisticLockAt tr.projAC z c (s + 1) C CV) :
    ∃ u ∈ H, (∀ y ∈ K.committee (s + 1), y = u) ∧
      ∃ j' ≤ c, ∃ e', AC.VoteAt tr.projAC u j' e' ∧ e'.msg.slot = s + 1 := by
  have hr' := goldilocks_ac_projection_from hrun hnc
  have hr := hr'.localRun
  have hl := hrun.toLocalRun
  have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
  obtain ⟨ℓO, AO, hpt, hslc, hsel, -⟩ := hO
  have hc0 : sp.ts s + 4 * sp.Δ ≤ tr.time c := slot_start_le (hr.time_nonneg c) hslc
  have hck' := hrun.time_mono hck.le
  obtain ⟨src, hsgc⟩ := hsg
  have htc : tr.time c = tr.time k := le_antisymm hck' (hT0 ▸ hc0)
  obtain ⟨gx, ex, kx, hgx, hkeq, hkx⟩ := call_in_group hl hav hsgc
  obtain ⟨xt, rfl⟩ := @signed_only_in_ticks sp.toParams (goldilocksNode sp) proposer dg a.val
    (tr.state a.val gx) (tr.time k) ex src a (List.mem_of_getElem? hkx)
  have hklen := (List.getElem?_eq_some_iff.1 hkx).1
  have h34 := AC.optimisticSelect_pass hsel
  rw [hslc] at h34
  have hprop : ∀ u ∈ AC.optimisticVoters sp AO ℓO.frame (s + 1) C, u ∈ H →
      u = proposer (sp.toParams.slotOf (tr.time k)) ∧
        ∃ j' ≤ c, ∃ e', AC.VoteAt tr.projAC u j' e' ∧ e'.msg.slot = s + 1 := by
    rintro u ⟨v, hv, hvu, -⟩ huH
    subst hvu
    obtain ⟨hvs, j', hj', e', ⟨ℓ', hc', he'⟩, rfl⟩ :=
      AC.optimisticPoint_pool_voteU hr'.toU hz hpt hv huH
    refine ⟨?_, j', hj', e', ⟨ℓ', hc', he'⟩, hvs⟩
    -- the vote is cast at `t_{s+1}`
    have hsl' : sp.slot (tr.time j') = s + 1 :=
      (AC.castAt_specU hr.toU huH ⟨hc', he'⟩).2.1.symm.trans hvs
    have htj : tr.time j' = tr.time k := by
      refine le_antisymm ((hrun.time_mono hj').trans (htc ▸ le_rfl)) ?_
      rw [hT0]; exact slot_start_le (hr.time_nonneg j') hsl'
    -- in a tick or a restart: before the signer's tick, or in it
    obtain ⟨g, eu, k₁, hg, hjeq, hk₁⟩ := call_in_group hl huH (projAC_callAt.1 hc')
    rw [htj] at hg hk₁
    have hph : eu.phase ≤ 1 := by
      rcases lt_trichotomy g gx with h | rfl | h
      · have := hl.phase_order _ huH _ hav g gx (tr.time k) eu _ hg hgx h
          (.inr (not_ownPublicationAt_of_ac_cut hg hk₁))
        simpa [Node.Event.phase] using this
      · obtain ⟨_, hn₁⟩ := (group_call hg).1
        obtain ⟨_, hn₂⟩ := (group_call hgx).1
        have hnode : (e'.msg).val = a.val := hn₁.1.symm.trans hn₂.1
        rw [hnode] at hg
        rw [group_phase hg hgx]
        simp [Node.Event.phase]
      · exact absurd (group_start hgx hg h.le (by omega)) h.ne'
    have hmem := List.mem_of_getElem? hk₁
    obtain ⟨htick, hnp, hnt, hnr⟩ := honest_vote_call hrun hnc huH ⟨hc', he'⟩
    cases eu with
    | tick xu fgDueu =>
      rcases tick_ac_call hmem with h | h | h | hp
      · have h5 := htick h
        rw [hsl', htj, hT0] at h5
        simp only [ACParams.ts] at h5
        push_cast at h5
        linarith only [h5, hΔ]
      · exact absurd h hnp
      · exact absurd h hnt
      · exact hp.2.2.symm
    | restart =>
      obtain ⟨lr, hlr, hcuts⟩ := Node.restart_cuts (e'.msg).val
        (tr.state (e'.msg).val g) (tr.time k)
      simp only [Node.exec, hcuts, List.mem_singleton, Cut.ac.injEq] at hmem
      exact absurd (hmem ▸ hlr) hnr
    | _ => simp [Node.Event.phase] at hph
  -- counting: the voters are members (P), so `3·committeeSize ≤ 4(f + 1)` with
  -- `2f < committeeSize` leaves a one-member committee
  have hOK : AC.optimisticVoters sp AO ℓO.frame (s + 1) C ⊆ K.committee (s + 1) := by
    rintro u ⟨v, hv, rfl, -⟩
    exact hP.2 z hz c ℓO AO hpt (s + 1) v hv
  have hsub : AC.optimisticVoters sp AO ℓO.frame (s + 1) C ⊆
      (K.committee (s + 1) ∩ Hᶜ) ∪ {proposer (sp.toParams.slotOf (tr.time k))} := fun u hu => by
    by_cases huH : u ∈ H
    · exact Or.inr (hprop u hu huH).1
    · exact Or.inl ⟨hOK hu, huH⟩
  have hcard := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_union_le _ _).trans (by rw [Set.ncard_singleton]))
  have hn1 : sp.committeeSize = 1 := by omega
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero
    (show (AC.optimisticVoters sp AO ℓO.frame (s + 1) C).ncard ≠ 0 by omega)
  have huH : u ∈ H := by
    by_contra h
    have := (Set.ncard_pos (Set.toFinite (K.committee (s + 1) ∩ Hᶜ))).2 ⟨u, hOK hu, h⟩
    omega
  obtain ⟨a₀, ha₀⟩ := Set.ncard_eq_one.1 ((hsize (s + 1)).trans hn1)
  have huK := hOK hu
  rw [ha₀, Set.mem_singleton_iff] at huK
  obtain ⟨-, j', hj', e', hv', hs'⟩ := hprop u hu huH
  refine ⟨u, huH, fun y hy => ?_, j', hj', e', hv', hs'⟩
  rw [ha₀, Set.mem_singleton_iff] at hy
  exact hy.trans huK.symm

end Consensus.Goldilocks.Compose

end
