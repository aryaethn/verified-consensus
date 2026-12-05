module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews

/-! # The cast-view cover above a frame block

The voter-view support of honest casts (`voter_view_supports_honest_cast`, RegularSupport.lean)
with the finalized-ancestry premise taken relative to an emitting cast's own frame instead of the
post-event finalized block. Used for the later-slot status cover, whose source beacon is in the
cast frame. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An honest cast's views hold and support an honest cast of their slot, above a frame
block.** `voter_view_supports_honest_cast` for an emitting cast `q₂`, with the finalized-ancestry
premise relative to the cast's own frame: the cast `a`'s target is above every honest block of
the root of some block `R` of `q₂`'s frame. `R` is above the cast store's finalized block, so the
relayed target block is too, and in the cast store (`reachable_anc_of_honest_anc`); the post-event
finalized block, which may advance after the cast, is not used. -/
theorem cast_view_supports_honest_cast_above (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {a : HeadVote (Fintype.card V)} {j : Nat} (haE : EmittedAt r a j)
    (haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon) {s : Nat} (hs1 : 1 ≤ s)
    (has : a.slot = s) (hg : g ≤ 4 * r.1.ΔAC * s) {v₂ : V} {i₂ : Nat}
    {q₂ : Tally (Fintype.card V)} (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .voter)
    (hs₂ : q₂.slot = s) (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1)))
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z)
    {c₂ : HeadVote (Fintype.card V)} (hq₂e : q₂.emittedHead = some c₂)
    (hAbove : ∃ R ∈ q₂.frame.tree, ∀ R₀ ∈ HonestBlocks r, R₀.root = R.root →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root → Goldilocks.Anc (HonestBlocks r) R₀ B)
    (hShape : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) :
    a ∈ q₂.heads.held ∧ a ∈ q₂.heads.support ∧ ∃ X ∈ q₂.frame.tree, X.root = a.target.root := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨q₁, hq₁, ha, hax⟩ := emittedAt_iff.mp haE
  -- the caster's send, in `[ts s, ts s + Δ]`
  obtain ⟨hsa, hta, hla, hra⟩ := head_cast_sends hv hq₁ ha
  rw [has] at hla hra
  have hx : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := hta ▸ hax
  -- the reader: a walk of slot `s + 1` on `W`, joined, so not restarted after `ts(s)`
  obtain ⟨hl₂, hne₂, hnr₂, hqt₂, W, hV, hWL, hWU, hWr, hRF⟩ := voter_event hv v₂ hq₂ hk₂
  obtain ⟨hheads, hslq, hjoin⟩ := AC.voterTally_iff.mp hV
  have hsl : (params (Reads.atCut r v₂ i₂)).slot q₂.time = s + 1 := by omega
  have h0 : 0 ≤ q₂.time := by
    by_contra hn
    have h' : (params (Reads.atCut r v₂ i₂)).slot q₂.time = 0 := by
      change Nat.findGreatest
        (fun x => (params (Reads.atCut r v₂ i₂)).toParams.slotTime x ≤ q₂.time) q₂.time.toNat = 0
      rw [Int.toNat_eq_zero.mpr (le_of_lt (not_le.mp hn))]; rfl
    omega
  have hts : 4 * r.1.ΔAC * (s + 1 : Nat) ≤ q₂.time :=
    (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r v₂ i₂)) h0 ((s + 1 : Nat) : Int)).mpr
      (by rw [hsl])
  have hS4 : (4 * r.1.ΔAC * (s + 1 : Nat) : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    push_cast; ring
  have hc : IsCall r v₂ i₂ := ⟨hl₂, hne₂⟩
  have hf : 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ≤ evtTime r i₂ := by
    rw [has]
    have : q₂.time ≤ evtTime r i₂ := hqt₂
    linarith
  have hrs : ∀ j' ≤ i₂, RestartAt r v₂ j' → evtTime r j' ≤ 4 * r.1.ΔAC * a.slot := by
    intro j' hj' hR
    obtain ⟨w, hw⟩ := restart_event hv hR
    have hne : j' ≠ i₂ := by rintro rfl; exact hnr₂ w hw
    have hle := restart_le_atCut r hv v₂ (lt_of_le_of_ne hj' hne) hw
    rw [← hWr] at hle
    unfold AC.joined at hjoin
    rw [hsl] at hjoin
    have hw' := WithBot.coe_le_coe.mp (hle.trans hjoin)
    rw [evtTime_of hw, has]
    refine hw'.trans (le_of_eq ?_)
    change 4 * r.1.ΔAC * (((s + 1 : Nat) : Int) - 1) = 4 * r.1.ΔAC * (s : Int)
    push_cast; ring
  have hy : r.2.point.HonestAt v₂ (evtTime r i₂) := hh₂
  -- the reader's tick at the freeze, within the service horizon
  have hT0 : 0 ≤ 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := by positivity
  obtain ⟨k, hk⟩ := tick_before hv hc (fun w => hnr₂ w) hT0 hf hy
    (fun j' hj' hR => lt_of_le_of_lt (hrs j' hj' hR) (by linarith))
  have hkt : evtTime r k = 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := evtTime_of hk
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have hki : k < i₂ := by
    by_contra hn
    have h1 := evtTime_le_evtTime hv (not_lt.mp hn) hkl
    have h2 : q₂.time ≤ evtTime r i₂ := hqt₂
    rw [hkt, has] at h1
    linarith
  have hyk : r.2.point.HonestAt v₂ (evtTime r k) :=
    fun hf' => hy (r.2.point.faultyAt_mono (evtTime_le_evtTime hv hki.le hl₂) hf')
  have hdk : deadline r v₂ k (max (evtTime r j) g) r.1.ΔAC ≤
      4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := by
    have h1 := deadline_le (r := r) (y := v₂) (k := k) (τ := max (evtTime r j) g)
      (δ := r.1.ΔAC) (fun j' hj' hR => hrs j' (hj'.trans hki.le) hR)
    have h2 : max (max (evtTime r j) g) (4 * r.1.ΔAC * a.slot) ≤
        4 * r.1.ΔAC * a.slot + r.1.ΔAC :=
      max_le (max_le (by rw [has]; exact hra) (by rw [has]; linarith)) (by linarith)
    linarith
  have hpers := heads_persist hv v₂ hki.le fun j' h1 h2 w hw => by
    have hR := hrs j' (by omega) (atCut_succ_restart (r := r) v₂ hw).2.1
    have hm := evtTime_le_evtTime hv h1 (by omega : j' < r.2.events.length)
    linarith
  have hTk : max (max (evtTime r j) g) (4 * r.1.ΔAC * a.slot) + r.1.ΔAC ≤
      4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := by
    have : max (max (evtTime r j) g) (4 * r.1.ΔAC * a.slot) ≤
        4 * r.1.ΔAC * a.slot + r.1.ΔAC :=
      max_le (max_le (by rw [has]; exact hra) (by rw [has]; linarith)) (by linarith)
    linarith
  -- the cast is pooled before the freeze: two other ballots of its honest signer cannot be
  have hcutH : r.2.cutTime (i₂ + 1) ≤ r.2.horizon := by
    change evtTime r i₂ ≤ _
    rw [evtTime_of (List.getElem?_eq_getElem hl₂)]
    exact (hv.in_horizon _ (List.getElem_mem hl₂)).2
  have hkH : r.2.cutTime k ≤ r.2.horizon := (cutTime_le hv (by omega) hl₂).trans hcutH
  have emitted : ∀ c : HeadVote (Fintype.card V), c.signer = a.signer → c.slot = a.slot →
      ∀ u, (c, u) ∈ (Reads.atCut r v₂ k).node.ac.heads → c = a := by
    intro c hcs hcl u hu
    obtain ⟨j', -, he'⟩ := pool_ballot_emitted hv (i := k) hkl.le hu (by
      rw [hcs]; exact fun hf => haH (r.2.point.faultyAt_mono hkH hf))
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c a j' j he' haE hcs hcl
  obtain ⟨u, hu, hm⟩ : ∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC,
      (a, u) ∈ (Reads.atCut r v₂ k).node.ac.heads := by
    rcases head_held_before_of_max hv hnet hx hsa hTk le_rfl hyk (tick_isCall hv hk)
        (by rw [hkt, has]; exact hdz) hdk hkt.ge
        (fun j' hj' hR => hrs j' (hj'.trans hki.le) hR) with
      h | ⟨a₁, a₂, h12, -, -, hs1', hs2', hl1, hl2, ⟨u₁, -, hm₁⟩, u₂, -, hm₂⟩
    · exact h
    · exact absurd ((emitted a₁ hs1' hl1 u₁ hm₁).trans (emitted a₂ hs2' hl2 u₂ hm₂).symm) h12
  rw [has] at hu
  have hWa := hWL _ (hpers _ hm)
  -- the target: relayed to the tick at the freeze, in the read's frame
  have hl₂' : i₂ + 1 ≤ r.2.events.length := hl₂
  have hjl : j < r.2.events.length := hsa.2.1
  have hcut1 : r.2.cutTime (j + 1) = q₁.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq₁ ha
    simp only [Model.Run.cutTime, hev]; exact het
  have hxH := store_subset_honestBlocks hv (z := r.2.key a.signer) (k := j + 1) hjl (hcut1 ▸ hax)
  have hyH := store_subset_honestBlocks hv (z := v₂) (k := i₂ + 1) hl₂' hh₂
  -- the cast store, and the frame block `R₀` above its finalized block below the target
  obtain ⟨st, hstr, -, hst, hlo, hhi, -⟩ := Family.castStore_in_cut hq₂ hq₂e
  have hstH : st.tree ⊆ HonestBlocks r := fun _ h => hyH (hhi h)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨R, hR, hRB⟩ := hAbove
  rw [hst] at hR
  obtain ⟨R₀, ⟨hR₀, hFR₀⟩, rfl⟩ := hR
  have hR₀H : R₀ ∈ HonestBlocks r := hstH hR₀
  have hpre := cast_pre_finalized_anc hv hq₂ hq₂e hstr hst hhi
  have hy₂ : r.2.point.HonestAt v₂ (r.2.cutTime i₂) := fun hf' =>
    hh₂ (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ i₂) hl₂) hf')
  have hyH₀ := store_subset_honestBlocks hv (z := v₂) (k := i₂) hl₂.le hy₂
  have hFk : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v₂ k).node.fg.F R₀ :=
    ((Goldilocks.Anc.mono hyH₀ (F_anc_le hv v₂ hki.le)).trans
      (Goldilocks.Anc.mono hyH hpre)).trans (Goldilocks.Anc.mono hstH hFR₀)
  obtain ⟨D, hD, hDr, hDk, ⟨ub, hub, hbk⟩, henvk⟩ := cast_target_relayed_early hv hnet hq₁ ha
    hax has hg hyk (tick_isCall hv hk) (by rw [hkt, has]; exact hdz) (by rw [hkt, has]; linarith)
    (fun j' hj' hR => has ▸ hrs j' (hj'.trans hki.le) hR)
    (fun D hD hDr => hFk.trans (hRB R₀ hR₀H rfl D (hxH hD) hDr))
  have hDL := fg_blocks_mono hv v₂ hki.le hDk
  obtain ⟨hRFe, hRFb, -, -, -, -⟩ := regFrame_iff.mp hRF
  have hDst' : D ∈ st.tree := hlo hDL
  have hDst : D ∈ st.toFrame.tree :=
    ⟨hDst', hFR₀.trans (reachable_anc_of_honest_anc hinj hstr hstH
      (hRB R₀ hR₀H rfl D (hxH hD) hDr) hDst')⟩
  have hXq : eraseBlock D ∈ q₂.frame.tree := by rw [hst]; exact ⟨D, hDst, rfl⟩
  have hE := blocks_erased hv v₂ i₂
  have hbW : (eraseBlock D, ub) ∈ W.blocks := hRFb hE _ (blocks_persist hv v₂ hki.le hbk)
  have hfz : Goldilocks.AC.freeze (params (Reads.atCut r v₂ i₂))
      ((params (Reads.atCut r v₂ i₂)).slot q₂.time) = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    rw [hsl]
    change 4 * r.1.ΔAC * (((s + 1 : Nat) : Int) - 1) + 3 * r.1.ΔAC = _
    push_cast; ring
  have hview := AC.views_mem_of_pool (sp := params (Reads.atCut r v₂ i₂)) (A := W)
    (Φ := q₂.frame) (t := q₂.time) (c := a) (by omega) (by omega) ⟨u, by rw [hfz]; exact hu, hWa⟩
    ⟨eraseBlock D, hXq, hDr, (hShape D (hxH hD) hDr).1, (hShape D (hxH hD) hDr).2⟩
    ⟨_, ub, hbW, hDr, by rw [hfz]; linarith⟩
    (fun hfull => by
      obtain ⟨E, w, hw, hEm, hb⟩ := henvk hfull
      exact ⟨E, w, _, ub, hRFe _ (envelope_mono r.2 hv v₂ hki.le hl₂.le hEm), by rw [hfz]; linarith,
        hbW, hDr, hb⟩)
  rw [hheads]
  exact ⟨hview.1, hview.2, eraseBlock D, hXq, hDr⟩

/-- **The honest seats are a strict majority of an honest cast's views, above a frame block**
(`honestViewMajorityH_of_casts` for an emitting cast, with the finalized-ancestry premise relative
to the cast's frame, `cast_view_supports_honest_cast_above`). -/
theorem castViewMajority_above_of_service (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hHl : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hnet : NetService r g z)
    (hcast : ∀ s, 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z → ∀ k ∈ r.2.sel (.c1 s),
        r.2.point.HonestAt (r.2.key k) r.2.horizon →
        ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s)
    (v : V) (i : Nat) (q : Tally (Fintype.card V)) (s : Nat) (hi : i < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (i + 1))) (hq : q ∈ Reads.talliesAt r v i)
    (hk : q.kind = .voter) (hs : q.slot = s) (hs1 : 1 ≤ s) (hg : g ≤ 4 * r.1.ΔAC * (s - 1 : Nat))
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z)
    {c₂ : HeadVote (Fintype.card V)} (hqe : q.emittedHead = some c₂)
    (hAbove : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∃ R ∈ q.frame.tree, ∀ R₀ ∈ HonestBlocks r, R₀.root = R.root →
        ∀ B ∈ HonestBlocks r, B.root = a.target.root → Goldilocks.Anc (HonestBlocks r) R₀ B)
    (hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) :
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      (r.2.sel (.c1 s)).card < 2 * H.card ∧
      ∀ k ∈ H, k ∈ r.2.sel (.c1 s) ∧ r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
        ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
          (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧
          (∃ X ∈ q.frame.tree, X.root = a.target.root) ∧ ∃ j < i, EmittedAt r a j := by
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hss : (4 * r.1.ΔAC * (s - 1 : Nat) : Time) ≤ 4 * r.1.ΔAC * s :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le s 1) (by linarith)
  have hgs : g ≤ 4 * r.1.ΔAC * s := hg.trans hss
  -- the walk: of slot `s + 1`, at most at the event's time, its pool kept after the event
  obtain ⟨-, -, -, hqt, W, hV, -, hWU, -, -⟩ := voter_event hv v hq hk
  obtain ⟨hheads, hslq, -⟩ := AC.voterTally_iff.mp hV
  have hsl : (params (Reads.atCut r v i)).slot q.time = s + 1 := by omega
  have h0 : 0 ≤ q.time := by
    by_contra hn
    have h' : (params (Reads.atCut r v i)).slot q.time = 0 := by
      change Nat.findGreatest
        (fun x => (params (Reads.atCut r v i)).toParams.slotTime x ≤ q.time) q.time.toNat = 0
      rw [Int.toNat_eq_zero.mpr (le_of_lt (not_le.mp hn))]; rfl
    omega
  have hts : 4 * r.1.ΔAC * (s + 1 : Nat) ≤ q.time :=
    (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r v i)) h0 ((s + 1 : Nat) : Int)).mpr
      (by rw [hsl])
  have hS4 : (4 * r.1.ΔAC * (s + 1 : Nat) : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    push_cast; ring
  have hqt' : 4 * r.1.ΔAC * s + 4 * r.1.ΔAC ≤ r.2.cutTime (i + 1) := by
    have h : q.time ≤ evtTime r i := hqt
    change _ ≤ evtTime r i
    linarith
  have hcutH : r.2.cutTime (i + 1) ≤ r.2.horizon := by
    change evtTime r i ≤ _
    rw [evtTime_of (List.getElem?_eq_getElem hi)]
    exact (hv.in_horizon _ (List.getElem_mem hi)).2
  -- every held name counts in the walk's pool, kept after the event
  have counts : ∀ b ∈ q.heads.held, b.slot = s ∧
      ((∃ w, (b, w) ∈ (Reads.atCut r v (i + 1)).node.ac.heads) ∨
        ∃ b₁ b₂ : HeadVote (Fintype.card V), b₁ ≠ b₂ ∧ b₁.slot = b.slot ∧ b₂.slot = b.slot ∧
          b₁.signer = b.signer ∧ b₂.signer = b.signer ∧
          (∃ w, (b₁, w) ∈ (Reads.atCut r v (i + 1)).node.ac.heads) ∧
          ∃ w, (b₂, w) ∈ (Reads.atCut r v (i + 1)).node.ac.heads) := by
    intro b hb
    rw [hheads] at hb
    obtain ⟨hbs, hc⟩ := AC.views_held_counts hb
    refine ⟨by omega, ?_⟩
    rcases hc with hc | ⟨b₁, h₁, b₂, h₂, h12, hs1', hs2', hg1, hg2⟩
    · obtain ⟨⟨_, w⟩, hw, rfl⟩ := List.mem_map.mp hc
      exact Or.inl ⟨w, hWU _ hw⟩
    · obtain ⟨⟨_, w₁⟩, hw₁, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨⟨_, w₂⟩, hw₂, rfl⟩ := List.mem_map.mp h₂
      exact Or.inr ⟨_, _, h12, hs1', hs2', hg1, hg2, ⟨w₁, hWU _ hw₁⟩, w₂, hWU _ hw₂⟩
  let H := (r.2.sel (.c1 s)).filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  have seat : ∀ k ∈ H, k ∈ r.2.sel (.c1 s) ∧ r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
      ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
        (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧
        (∃ X ∈ q.frame.tree, X.root = a.target.root) ∧ ∃ j < i, EmittedAt r a j := by
    intro k hkH
    obtain ⟨hkS, hkh⟩ := Finset.mem_filter.mp hkH
    obtain ⟨a, j, ha, hak, has⟩ := hcast s hs1 hg hdz k hkS hkh
    have pooled : ∀ c : HeadVote (Fintype.card V), c.signer = k → c.slot = s →
        ∀ w, (c, w) ∈ (Reads.atCut r v (i + 1)).node.ac.heads → c = a := by
      intro c hcs hcl w hw
      obtain ⟨j', -, he'⟩ := pool_ballot_emitted hv (i := i + 1) hi hw (by
        rw [hcs]; exact fun hf => hkh (r.2.point.faultyAt_mono hcutH hf))
      exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c a j' j he' ha
        (hcs.trans hak.symm) (hcl.trans has.symm)
    have uniq : ∀ a' ∈ q.heads.held, a'.signer = k → a' = a := by
      intro a' ha' hk'
      obtain ⟨hs', hc⟩ := counts a' ha'
      rcases hc with ⟨w, hw⟩ | ⟨b₁, b₂, h12, hs1', hs2', hg1, hg2, ⟨w₁, hw₁⟩, w₂, hw₂⟩
      · exact pooled a' hk' hs' w hw
      · exact absurd ((pooled b₁ (hg1.trans hk') (hs1'.trans hs') w₁ hw₁).trans
          (pooled b₂ (hg2.trans hk') (hs2'.trans hs') w₂ hw₂).symm) h12
    have hjlt : j < i := by
      by_contra hn
      have hjl := emittedAt_lt_length hv ha
      have h1 := cutTime_le hv (show i + 1 ≤ j + 1 by omega) (by omega)
      have h2 := (emittedAt_time hv ha).2
      rw [has] at h2
      linarith
    obtain ⟨hh, hsu, hX⟩ := cast_view_supports_honest_cast_above hv hnc hnet ha (hak ▸ hkh) hs1
      has hgs hq hk hs hvh hdz hqe (hAbove a j ha has (hak ▸ hkh))
      (fun B hB hBr => hShape a j ha has (hak ▸ hkh) B hB hBr)
    exact ⟨hkS, hkh, a, hh, hak, has, hsu, uniq, hX, j, hjlt, ha⟩
  have hsub : q.heads.participants ⊆ r.2.sel (.c1 s) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hbs, hc⟩ := counts b hb
    rcases hc with ⟨w, hw⟩ | ⟨b₁, -, -, hs1', -, hg1, -, ⟨w₁, hw₁⟩, -⟩
    · exact hbs ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv v (i + 1))).2 _ hw
    · rw [← hg1, ← hbs, ← hs1']
      exact (Compat.seated_iff.mp (Compat.seated_atCut hv v (i + 1))).2 _ hw₁
  have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hcard]; exact lt_min (Fintype.card_pos_iff.mpr ⟨v⟩) ep.headSeats_pos)
  have hSM := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hHl (s := s)
    (max_le (by linarith) (by positivity)) (by linarith)) hne
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := r.2.sel (.c1 s)) (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hle := Finset.card_le_card hsub
  refine ⟨H, fun k hk => ?_, ?_, ?_, seat⟩
  · obtain ⟨-, -, a, ha, hak, -⟩ := seat k hk
    exact Finset.mem_image.mpr ⟨a, ha, hak⟩
  · change q.heads.participants.card < 2 * ((r.2.sel (.c1 s)).filter
      fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon).card
    omega
  · change (r.2.sel (.c1 s)).card < 2 * ((r.2.sel (.c1 s)).filter
      fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon).card
    omega

/-- **The later-slot status cover in a drained run** (`StatusCoverInput` past the first
successor, `L.slot + 1 < c.slot`). The source's beacon `R` is in the cast frame (the clause's
hypothesis), and every honest seat ballot of slot `c.slot − 1` is above it (`hBA`), so its target
is above a frame block (`castViewMajority_above_of_casts`, no post-event finalized ancestry): the
honest seats are a strict majority of the cast's views, each holding one supported ballot that
extends the source (prior carry), in the cast frame too (`frame_extends_of_runExtends`). -/
theorem statusCoverLater_of_prior (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hHl : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) {Q : Lock → Nat → Prop} {L : Lock}
    {n : Nat} (hL : Q L n) (hgL : g ≤ 4 * r.1.ΔAC * L.slot) (hst : L.target.status ≠ .pending)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hs : L.slot + 1 < c.slot)
    (hprev : ∀ b j', j' < j → EmittedAt r b j' → L.slot < b.slot →
      BallotAbove r L.target.root b)
    (hprior : StatusPrior r Q z j) :
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
        (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
          Extends q.frame L.target v.target) ∧
        K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
          2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩ := by
  classical
  intro q hq hqe hBf
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hv' : r.2.ExecutionValid := hv
  obtain ⟨q₀, hq₀, hq₀e, hhon⟩ := emittedAt_iff.mp hc
  obtain ⟨ev, hev, -⟩ := cast_event r hv hq hqe
  have hi : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hqt := (tally_frame_retained r.2 hv' _ j hi q hq).1
  have hvj : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) :=
    (tally_frame_retained r.2 hv' _ j hi q₀ hq₀).1 ▸ hhon
  obtain ⟨A, hk, hslot, -, -, -, hWI, -⟩ := walkInput_of_head_cast r hv hq hqe
  obtain ⟨q', hq', -, hq's, -⟩ := walk_head_fields A q.frame q.time
  rw [hWI] at hq'
  obtain rfl := (Option.some.inj hq').symm
  have hqs : q.slot = c.slot - 1 := by rw [hslot]; exact hq's
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hT0 : 0 ≤ r.2.cutTime (j + 1) := by
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hi]
    exact (hv'.in_horizon _ (List.getElem_mem hi)).1
  have hts := (ProtocolBlocks.ts_le_iff_le_slot
    (Family.params (Reads.atCut r (r.2.key c.signer) j)) (hqt ▸ hT0) _).mpr le_rfl
  change 4 * r.1.ΔAC * (((Family.params (Reads.atCut r (r.2.key c.signer) j)).slot q.time : Nat) :
    Int) ≤ q.time at hts
  rw [← hslot, hqt] at hts
  have hz : 4 * r.1.ΔAC * ((c.slot - 1 : Nat) : Int) + 3 * r.1.ΔAC ≤ z := by
    have : ((c.slot - 1 : Nat) : Int) + 1 = (c.slot : Int) := by omega
    nlinarith
  have hg : g ≤ 4 * r.1.ΔAC * ((c.slot - 1 - 1 : Nat) : Int) :=
    hgL.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega)) (by linarith))
  -- every honest seat ballot of the previous slot is above the source's frame block
  have hAbove : ∀ a j', EmittedAt r a j' → a.slot = c.slot - 1 →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∃ R ∈ q.frame.tree, ∀ R₀ ∈ HonestBlocks r, R₀.root = R.root →
        ∀ B ∈ HonestBlocks r, B.root = a.target.root → Goldilocks.Anc (HonestBlocks r) R₀ B := by
    intro a j' ha has _
    obtain ⟨R, hR, hRr⟩ := hBf
    refine ⟨R, hR, fun R₀ hR₀ hR₀r B hB hBr => ?_⟩
    have hjj : j' < j := by
      by_contra hn
      have h1 := emittedAt_time_lt hv ha hc (by omega)
      have h2 := cutTime_le hv (show j + 1 ≤ j' + 1 by omega) (emittedAt_lt_length hv ha)
      linarith
    obtain ⟨R', hR', hR'r, T, hT, hTr, hRT⟩ :=
      ballotAbove_iff.mp (hprev a j' hjj ha (by omega))
    obtain rfl : R₀ = R' := hinj hR₀ hR' (hR₀r.trans (hRr.trans hR'r.symm))
    obtain rfl : B = T := hinj hB hT (hBr.trans hTr.symm)
    exact hRT
  obtain ⟨H, hH, hHc, -, hHa⟩ := castViewMajority_above_of_service hv hnc hHl hnet
    (honest_seat_casts hv hzH hHl.2.1.2) _ j q (c.slot - 1) hi hvj hq hk hqs
    (by omega) hg hz hqe hAbove
    fun a j' ha _ _ => honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) a j' ha
  obtain ⟨st, hr, -, hsub, hfr⟩ :=
    castFrameStore_iff.mp (castFrameStore_of_run hv) _ j q c hq hqe hvj
  obtain ⟨B, hB, hBr⟩ := hBf
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  refine Or.inl ⟨H, q.heads.participants, hH, fun _ h => h, fun k hk' => ?_, ?_⟩
  · obtain ⟨-, -, a, ha, hak, has, hsup, -, ⟨X, hX, hXr⟩, j', hj', hem⟩ := hHa k hk'
    have htime : r.2.cutTime (j' + 1) ≤ z := (hmono (j' + 1) (j + 1) (by omega) hi).trans hjz
    have hla : L.slot < a.slot := by omega
    have hrun := statusPrior_iff.mp hprior L n hL hst a j' hj' hem htime hla
      (hprev a j' hj' hem hla)
    refine Or.inr ⟨a, ha, hak, hsup, ?_⟩
    rw [hfr] at hB hX ⊢
    exact frame_extends_of_runExtends hinj hr hsub ⟨B, hB, hBr⟩ ⟨X, hX, hXr⟩ hrun
  · have hempty : (H.filter fun i =>
        1 < (q.heads.held.filter fun v => v.signer = i).card) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun k hk' hlt' => ?_
      obtain ⟨-, -, a, -, -, -, -, huniq, -⟩ := hHa k hk'
      have : (q.heads.held.filter fun v => v.signer = k).card ≤ 1 :=
        Finset.card_le_one.mpr fun x hx y hy =>
          (huniq x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2).trans
            (huniq y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2).symm
      omega
    rw [hempty, Finset.card_empty, Nat.add_zero]
    exact hHc

/-- `statusCoverLater_of_prior` for every source, with every later ballot above it. -/
theorem statusCoverLater_of_service (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hHl : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) {Q : Lock → Nat → Prop}
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b) :
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot + 1 < c.slot →
      BallotAbove r L.target.root c →
      StatusPrior r Q z j →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
          (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
            ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
            Extends q.frame L.target v.target) ∧
          K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
            2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩ := by
  intro L n hL hst c j hc hjz hs _ hprior
  exact statusCoverLater_of_prior hv hnc hHl hnet hzH hL (hQg L n hL) hst hc hjz hs
    (fun b j' _ hb hlt => hBA L n hL (hQz L n hL) b j' hb
      ((cutTime_le hv (by omega) (emittedAt_lt_length hv hc)).trans hjz) hlt) hprior

/-- `castViewMajority_above_of_service` in a drained run. -/
theorem castViewMajority_above_of_casts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z)
    (hcast : ∀ s, 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z → ∀ k ∈ r.2.sel (.c1 s),
        r.2.point.HonestAt (r.2.key k) r.2.horizon →
        ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s)
    (v : V) (i : Nat) (q : Tally (Fintype.card V)) (s : Nat) (hi : i < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (i + 1))) (hq : q ∈ Reads.talliesAt r v i)
    (hk : q.kind = .voter) (hs : q.slot = s) (hs1 : 1 ≤ s) (hg : g ≤ 4 * r.1.ΔAC * (s - 1 : Nat))
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z)
    {c₂ : HeadVote (Fintype.card V)} (hqe : q.emittedHead = some c₂)
    (hAbove : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∃ R ∈ q.frame.tree, ∀ R₀ ∈ HonestBlocks r, R₀.root = R.root →
        ∀ B ∈ HonestBlocks r, B.root = a.target.root → Goldilocks.Anc (HonestBlocks r) R₀ B)
    (hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) :
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      (r.2.sel (.c1 s)).card < 2 * H.card ∧
      ∀ k ∈ H, k ∈ r.2.sel (.c1 s) ∧ r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
        ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
          (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧
          (∃ X ∈ q.frame.tree, X.root = a.target.root) ∧ ∃ j < i, EmittedAt r a j :=
  castViewMajority_above_of_service hv hnc hD.2.2.1 hD.2.2.2.1.1 hcast v i q s hi hvh
    hq hk hs hs1 hg hdz hqe hAbove hShape

/-- `statusCoverLater_of_service` in a drained run. -/
theorem statusCoverLater_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop}
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b) :
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot + 1 < c.slot →
      BallotAbove r L.target.root c →
      StatusPrior r Q z j →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
          (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
            ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
            Extends q.frame L.target v.target) ∧
          K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
            2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩ :=
  statusCoverLater_of_service hv hnc hD.2.2.1 hD.2.2.2.1.1 hD.2.2.2.2.2 hQg hQz hBA

end Consensus.EpbsGoldilocks

end
