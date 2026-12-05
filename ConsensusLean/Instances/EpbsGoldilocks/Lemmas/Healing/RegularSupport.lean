module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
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

public section

/-! # An honest regular read supports the honest casts of its slot

A regular read of slot `s` happens at the reader's tick at `ts(s+1) + 2Δ`; it holds the whole
slot-`s` pool and supports the entries stamped before the early cut `ts(s) + 2Δ` whose target
resolves before it (`AC.RegTally`). An honest cast of slot `s` is sent by `ts(s) + Δ`, so after
the GST it reaches the reader before the early cut (`head_held_before_of_max`); with its target
block stored, above the reader's finalized block, and its block entry (and envelope, when FULL)
stamped before the early cut, the read supports it (`honest_votes_in_early_view`). Stock
Goldilocks' analogue is the honest vote count of a regular read
(Goldilocks/Lemmas/Growing/Healing/Clean/ResetSuppliers.lean, `honest_votes_carry_reset_at`);
the target-resolution premises exist because ePBS targets carry a payload status. -/

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An honest regular read supports an honest cast of its slot.** Let an honest `x` cast a
HEAD `a` of slot `s` at event `j`, with the GST `g` at or before `ts(s)`, and let an honest `v₂`
record a regular tally `q₂` of slot `s` at event `i₂`, with the freeze `ts(s) + 3Δ` within the
service horizon `z`. Let `v₂` hold, at its tick at the freeze, a block `B` of `a`'s target root,
of at most `a`'s slot (PENDING when equal), above `v₂`'s finalized block after the read, with an
AC block entry (and, for a FULL target, a binding envelope) stamped before `ts(s) + 2Δ`
(`cast_target_relayed_early`). Then `q₂` holds and supports `a`, or holds two other slot-`s`
ballots of its signer. -/
theorem regular_read_supports_cast (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {j : Nat} {q₁ : Tally (Fintype.card V)}
    (hq₁ : q₁ ∈ Reads.talliesAt r x j) {a : HeadVote (Fintype.card V)}
    (ha : q₁.emittedHead = some a) (hax : r.2.point.HonestAt x q₁.time) {s : Nat}
    (has : a.slot = s) (hg : g ≤ 4 * r.1.ΔAC * s) {v₂ : V} {i₂ : Nat}
    {q₂ : Tally (Fintype.card V)} (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂)
    (hk₂ : q₂.kind = .regular) (hs₂ : q₂.slot = s)
    (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1)))
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z)
    (htarget : ∀ k, r.2.events[k]? = some (.tick v₂ (4 * r.1.ΔAC * s + 3 * r.1.ΔAC)) → k < i₂ →
      (∀ j' ≤ i₂, RestartAt r v₂ j' → evtTime r j' ≤ 4 * r.1.ΔAC * s) →
      ∃ B ∈ (Reads.atCut r v₂ k).node.fg.tree, B.root = a.target.root ∧
        (B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) ∧
        (Reads.atCut r v₂ (i₂ + 1)).node.fg.Anc (Reads.atCut r v₂ (i₂ + 1)).node.fg.F B ∧
        (∃ u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC,
          (eraseBlock B, u) ∈ (Reads.atCut r v₂ k).node.ac.blocks) ∧
        (a.target.status = .full → ∃ E u, u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ∧
          (E, u) ∈ (Reads.atCut r v₂ k).node.ac.envelopes ∧ E.Binds (eraseBlock B) id)) :
    (a ∈ q₂.heads.held ∧ a ∈ q₂.heads.support) ∨ ∃ a₁ ∈ q₂.heads.held, ∃ a₂ ∈ q₂.heads.held,
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = a.slot ∧ a₂.slot = a.slot := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  -- the caster's send, in `[ts s, ts s + Δ]`
  obtain ⟨hsa, hta, hla, hra⟩ := head_cast_sends hv hq₁ ha
  rw [has] at hla hra
  have hx : r.2.point.HonestAt x (evtTime r j) := hta ▸ hax
  -- the reader: its tick at `ts(s) + 6Δ`, joined
  obtain ⟨hl₂, hne₂, hnr₂, hqt₂, A₂, hR₂, hA₂L, -, hA₂r, hRF⟩ := regular_event hv v₂ hq₂ hk₂
  obtain ⟨htime, hjoin, hheld, -, -, hsupp⟩ := AC.regTally_iff.mp hR₂
  rw [hs₂] at htime
  have hc : IsCall r v₂ i₂ := ⟨hl₂, hne₂⟩
  have hS6 : (4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC : Time) =
      4 * r.1.ΔAC * s + 6 * r.1.ΔAC := by push_cast; ring
  have hq₂t : q₂.time = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := htime.trans hS6
  have hf : 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ≤ evtTime r i₂ := by
    rw [has]
    have : q₂.time ≤ evtTime r i₂ := hqt₂
    linarith
  -- no restart of `v₂` after `ts(s)`
  have hrs : ∀ j' ≤ i₂, RestartAt r v₂ j' → evtTime r j' ≤ 4 * r.1.ΔAC * a.slot := by
    intro j' hj' hR
    obtain ⟨w, hw⟩ := restart_event hv hR
    have hne : j' ≠ i₂ := by rintro rfl; exact hnr₂ w hw
    have hle := restart_le_atCut r hv v₂ (lt_of_le_of_ne hj' hne) hw
    rw [← hA₂r] at hle
    unfold AC.joined at hjoin
    have hsl : (params (Reads.atCut r v₂ i₂)).slot q₂.time = s + 1 := by
      refine ProtocolBlocks.slot_of_mem _ (s + 1) ?_ ?_
      · change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) ≤ q₂.time
        rw [htime]; change _ ≤ 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC; linarith
      · change q₂.time < 4 * r.1.ΔAC * ((s + 1 + 1 : Nat) : Int)
        rw [htime]; change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC < _
        push_cast; linarith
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
      4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC := by
    have : max (max (evtTime r j) g) (4 * r.1.ΔAC * a.slot) ≤
        4 * r.1.ΔAC * a.slot + r.1.ΔAC :=
      max_le (max_le (by rw [has]; exact hra) (by rw [has]; linarith)) (by linarith)
    linarith
  have inHeld : ∀ c : HeadVote (Fintype.card V), c.slot = a.slot →
      ∀ u, (c, u) ∈ (Reads.atCut r v₂ k).node.ac.heads → c ∈ q₂.heads.held :=
    fun c hcs u hu => hheld c u (hA₂L _ (hpers _ hu)) (hcs.trans (has.trans hs₂.symm))
  rcases head_held_before_of_max hv hnet hx hsa hTk (by linarith) hyk (tick_isCall hv hk)
      (by rw [hkt, has]; exact hdz) hdk hkt.ge
      (fun j' hj' hR => hrs j' (hj'.trans hki.le) hR) with
    ⟨u, hu, hm⟩ | ⟨a₁, a₂, h12, h1, h2, hs1, hs2, hl1, hl2, ⟨u₁, -, hm₁⟩, u₂, -, hm₂⟩
  swap
  · exact Or.inr ⟨a₁, inHeld a₁ hl1 u₁ hm₁, a₂, inHeld a₂ hl2 u₂ hm₂, h12, h1, h2, hs1, hs2,
      hl1, hl2⟩
  refine Or.inl ⟨inHeld a rfl u hm, ?_⟩
  rw [has] at hu
  have hA₂u := hA₂L _ (hpers _ hm)
  -- the target is in the read's frame, resolved before the early cut
  obtain ⟨B, hBk, hBr, hBs, hFB, ⟨ub, hub, hbk⟩, henvk⟩ :=
    htarget k (by rw [← has]; exact hk) hki (fun j' hj' hR => has ▸ hrs j' hj' hR)
  have hB := fg_blocks_mono hv v₂ hki.le hBk
  have hent : ∃ u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC,
      (eraseBlock B, u) ∈ (Reads.atCut r v₂ i₂).node.ac.blocks :=
    ⟨ub, hub, blocks_persist hv v₂ hki.le hbk⟩
  have henv : a.target.status = .full → ∃ E u, u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ∧
      (E, u) ∈ (Reads.atCut r v₂ i₂).node.ac.envelopes ∧ E.Binds (eraseBlock B) id :=
    fun hf => let ⟨E, u, hu, hE, hb⟩ := henvk hf
      ⟨E, u, hu, envelope_mono r.2 hv v₂ hki.le hl₂.le hE, hb⟩
  obtain ⟨hRFe, hRFb, st, hst, hLst, hFst⟩ := regFrame_iff.mp hRF
  have hE := blocks_erased hv v₂ i₂
  have restrict : ∀ Y, Goldilocks.Anc (Reads.atCut r v₂ (i₂ + 1)).node.fg.tree st.F Y →
      Y ∈ (Reads.atCut r v₂ i₂).node.fg.tree →
      Goldilocks.Anc (Reads.atCut r v₂ i₂).node.fg.tree st.F Y := by
    intro Y h
    induction h with
    | refl => exact fun _ => .refl
    | tail _ hPY ih =>
      intro hY
      have hPm := anc_stored hv v₂ (Nat.le_succ i₂) hY (Relation.ReflTransGen.single hPY)
      exact (ih hPm).tail ⟨hPm, hY, hPY.2.2⟩
  have hBst : B ∈ st.toFrame.tree :=
    ⟨hLst B hB, Goldilocks.Anc.mono hLst (restrict B (hFst.trans hFB) hB)⟩
  have hcut : ∀ {w : Time}, w < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC →
      Goldilocks.AC.ETime.of w < Goldilocks.AC.ETime.of (4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :=
    fun h => WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr h)
  obtain ⟨ub, hub, hbm⟩ := hent
  have hbA : (eraseBlock (eraseBlock B), ub) ∈ (eraseState A₂).blocks :=
    List.mem_map.mpr ⟨_, hRFb hE _ hbm, rfl⟩
  have hview := honest_votes_in_early_view (A := eraseState A₂) (Φ := q₂.frame) has
    ⟨u, hu, hA₂u⟩
    ⟨eraseBlock B, by rw [hst]; exact ⟨B, hBst, rfl⟩, hBr, hBs.1, hBs.2⟩
    ⟨_, ub, hbA, hBr, hub⟩
    (fun hfull => by
      obtain ⟨E, w, hw, hEm, hb⟩ := henv hfull
      exact ⟨E, w, _, ub, hRFe _ hEm, hw, hbA, hBr, hb⟩)
  unfold State.headView Pool.read at hview
  simp only [Finset.mem_filter] at hview
  exact hsupp a u hA₂u (has.trans hs₂.symm) (by rw [hs₂]; exact hu) (by rw [hs₂]; exact hview.2)

/-- **An honest cast's target reaches a reader before the early cut.** Let an honest `x` cast a
HEAD `a` of slot `s` at event `j`, with the GST `g` at or before `ts(s)`, and let `y` be honest at
a call `k` at or after `ts(s) + 2Δ` within the service horizon `z`, not restarted after `ts(s)`,
with every block of `x`'s store after the cast with `a`'s target root above `y`'s finalized block.
Then such a block `D` is in `y`'s store at `k`, with an AC block entry stamped before
`ts(s) + 2Δ`, and, for a FULL target, an envelope binding it, also so stamped. As
`resolved_relayed`, with the caster's own target and the early cut. -/
theorem cast_target_relayed_early (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {j : Nat} {q₁ : Tally (Fintype.card V)}
    (hq₁ : q₁ ∈ Reads.talliesAt r x j) {a : HeadVote (Fintype.card V)}
    (ha : q₁.emittedHead = some a) (hax : r.2.point.HonestAt x q₁.time) {s : Nat}
    (has : a.slot = s) (hg : g ≤ 4 * r.1.ΔAC * s) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k) (hz : evtTime r k ≤ z)
    (hk : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ evtTime r k)
    (hrs : ∀ j' ≤ k, RestartAt r y j' → evtTime r j' ≤ 4 * r.1.ΔAC * s)
    (hanc : ∀ D ∈ (Reads.atCut r x (j + 1)).node.fg.tree, D.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F D) :
    ∃ D ∈ (Reads.atCut r x (j + 1)).node.fg.tree, D.root = a.target.root ∧
      D ∈ (Reads.atCut r y k).node.fg.tree ∧
      (∃ u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC,
        (eraseBlock D, u) ∈ (Reads.atCut r y k).node.ac.blocks) ∧
      (a.target.status = .full → ∃ E u, u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ∧
        (E, u) ∈ (Reads.atCut r y k).node.ac.envelopes ∧ E.Binds (eraseBlock D) id) := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨-, hta, -, hra⟩ := head_cast_sends hv hq₁ ha
  rw [has] at hra
  have hjl : j < r.2.events.length := by
    obtain ⟨e, he, -⟩ := cast_event r hv hq₁ ha
    exact (List.getElem?_eq_some_iff.mp he).1
  have hxi {i : Nat} (hi : i ≤ j) : r.2.point.HonestAt x (evtTime r i) :=
    fun hf' => hax (r.2.point.faultyAt_mono (hta ▸ evtTime_le_evtTime hv hi hjl) hf')
  have hdl {i : Nat} (hi : i ≤ j) : ∀ k' ≤ k, deadline r y k' (max (evtTime r i) g) r.1.ΔAC ≤
      4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    intro k' hk'
    have h1 := deadline_le (r := r) (y := y) (k := k') (τ := max (evtTime r i) g)
      (δ := r.1.ΔAC) (fun j' hj' hR => hrs j' (hj'.trans hk') hR)
    have hi' := evtTime_le_evtTime hv hi hjl
    have h2 : max (max (evtTime r i) g) (4 * r.1.ΔAC * s) ≤ 4 * r.1.ΔAC * s + r.1.ΔAC :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  -- the target's block in the caster's store
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq₁ ha
  obtain ⟨B₀, hB₀, hB₀r⟩ := tryHead_target_root A q₁.frame q₁.time self
    (cast_frame_F_mem r hv hq₁ ha) e he a hm
  obtain ⟨D, hD, rfl⟩ := (tally_frame_retained r.2 hv x j hjl q₁ hq₁).2 hB₀
  have hDr : D.root = a.target.root := hB₀r
  -- the block entry
  have hent : D ∈ (Reads.atCut r y k).node.fg.tree ∧
      ∃ u, (eraseBlock D, u) ∈ (Reads.atCut r y k).node.ac.blocks ∧
        u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    rcases tree_first x hD with h0 | ⟨i, hi, hn, hP1⟩
    · have h0' : D ∈ (Reads.atCut r y 0).node.fg.tree := h0
      obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).1 D h0'
      have hu0 : u = 0 := by
        change (eraseBlock D, u) ∈ [((params (Reads.atCut r y 0)).toParams.genesisBlock
          (epbsAC (params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at hu
        exact (Prod.mk.inj (List.mem_singleton.mp hu)).2
      subst hu0
      exact ⟨fg_blocks_mono hv y (Nat.zero_le k) h0', 0, blocks_persist hv y (Nat.zero_le k) hu,
        by positivity⟩
    obtain ⟨hacc, -⟩ := new_block hv x hn hP1
    have hij : i ≤ j := by omega
    obtain ⟨k', hk'k, hAy, hlt⟩ := hnet.block _ i D (hxi hij) (Or.inl hacc) y k hy hc hz
      (by have := hdl hij k le_rfl; linarith) (hanc D hD hDr)
    have hk't : evtTime r k' < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
      lt_of_lt_of_le hlt (hdl hij k' hk'k)
    have hk'lt : k' < k := by
      rcases Nat.lt_or_eq_of_le hk'k with h | rfl
      · exact h
      · exfalso; linarith
    obtain ⟨u, hu, hut⟩ := stored_block_entry hv y hAy.1 hk'lt (accept_tree hv hAy)
    exact ⟨fg_blocks_mono hv y hk'lt (accept_tree hv hAy), u, hu, by linarith⟩
  obtain ⟨hDk, u, hu, huT⟩ := hent
  refine ⟨D, hD, hDr, hDk, ⟨u, huT, hu⟩, fun hfull => ?_⟩
  -- the caster's frame block of the target is `D`, bound by an envelope it held
  obtain ⟨-, -, hfr, -⟩ := mem_talliesAt hv hq₁ ha
  obtain ⟨B', hB', hB'r, p, hp, hpb⟩ :=
    AC.fullReady_iff.mp hfr (cast_frame_F_mem r hv hq₁ ha) hfull
  obtain ⟨D', hD', rfl⟩ := (tally_frame_retained r.2 hv x j hjl q₁ hq₁).2 hB'
  have hDD : D' = D := by
    have h1 : (Reads.atCut r x (j + 1)).node.fg.blocks D'.root = some D' := hD'
    have h2 : (Reads.atCut r x (j + 1)).node.fg.blocks D.root = some D := hD
    have hr : D'.root = D.root := hB'r.trans hDr.symm
    rw [hr, h2] at h1
    exact (Option.some.inj h1).symm
  subst hDD
  obtain ⟨i, hi, hs⟩ := envelope_admitted hv x hp
  have hij : i ≤ j := by omega
  obtain ⟨u', hu'F, hu'⟩ := envelope_held_before_of_max hv hnet (hxi hij) hs hy hc hz
    (T := 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) (hdl hij k le_rfl) hk
  exact ⟨p, u', hu'F, hu', hpb⟩

/-- **An honest regular read supports an honest cast of its slot**, with the target premises
over the honest blocks: every honest block of `a`'s target root is above the reader's finalized
block after the read (stock's `hFB`, ResetSuppliers.lean:304-312) and of at most `a`'s slot,
`a` PENDING when equal. The target is relayed to the reader's tick at the freeze
(`cast_target_relayed_early`) and read there (`regular_read_supports_cast`). -/
theorem regular_read_supports_honest_cast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z) {x : V}
    {j : Nat} {q₁ : Tally (Fintype.card V)} (hq₁ : q₁ ∈ Reads.talliesAt r x j)
    {a : HeadVote (Fintype.card V)} (ha : q₁.emittedHead = some a)
    (hax : r.2.point.HonestAt x q₁.time) {s : Nat} (has : a.slot = s)
    (hg : g ≤ 4 * r.1.ΔAC * s) {v₂ : V} {i₂ : Nat} {q₂ : Tally (Fintype.card V)}
    (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .regular) (hs₂ : q₂.slot = s)
    (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1)))
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z)
    (hFB : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v₂ (i₂ + 1)).node.fg.F B)
    (hShape : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) :
    (a ∈ q₂.heads.held ∧ a ∈ q₂.heads.support) ∨ ∃ a₁ ∈ q₂.heads.held, ∃ a₂ ∈ q₂.heads.held,
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = a.slot ∧ a₂.slot = a.slot := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hl₂ : i₂ < r.2.events.length := (regular_event hv v₂ hq₂ hk₂).1
  have hjl : j < r.2.events.length := by
    obtain ⟨e, he, -⟩ := cast_event r hv hq₁ ha
    exact (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j + 1) = q₁.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq₁ ha
    simp only [Model.Run.cutTime, hev]; exact het
  have hxH := store_subset_honestBlocks hv (z := x) (k := j + 1) hjl (hcut ▸ hax)
  have hyH := store_subset_honestBlocks hv (z := v₂) (k := i₂ + 1) hl₂ hh₂
  refine regular_read_supports_cast hv hnet hq₁ ha hax has hg hq₂ hk₂ hs₂ hh₂ hdz
    fun k hk hki hrs => ?_
  have hkt : evtTime r k = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := evtTime_of hk
  have hyk : r.2.point.HonestAt v₂ (evtTime r k) :=
    fun hf' => hh₂ (r.2.point.faultyAt_mono (evtTime_le_evtTime hv hki.le hl₂) hf')
  have hFk : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v₂ k).node.fg.F
      (Reads.atCut r v₂ (i₂ + 1)).node.fg.F :=
    Goldilocks.Anc.mono hyH (F_anc_le hv v₂ (by omega))
  obtain ⟨D, hD, hDr, hDk, hent, henv⟩ := cast_target_relayed_early hv hnet hq₁ ha hax has hg
    hyk (tick_isCall hv hk) (by rw [hkt]; exact hdz) (by rw [hkt]; linarith)
    (fun j' hj' hR => hrs j' (hj'.trans hki.le) hR)
    (fun D hD hDr => hFk.trans (hFB D (hxH hD) hDr))
  have hDU := fg_blocks_mono hv v₂ (show k ≤ i₂ + 1 by omega) hDk
  exact ⟨D, hDk, hDr, hShape D (hxH hD) hDr,
    store_anc_of_held_anc (heldBlocks_coherent hv hnc)
      (Goldilocks.Anc.mono honestBlocks_subset_held (hFB D (hxH hD) hDr)) hDU, hent, henv⟩

/-- **An honest voter walk's views hold and support an honest cast of their slot.** Let an
honest `x` cast a HEAD `a` of slot `s ≥ 1` at event `j`, its signer honest at the horizon, with
the GST `g` at or before `ts(s)`, and let an honest `v₂` record a voter tally `q₂` of slot `s` at
event `i₂` (a walk of slot `s + 1`, emitting or not), with the freeze `ts(s) + 3Δ` within the
service horizon `z`, every honest block of `a`'s target root above `v₂`'s finalized block after
the event and of at most `a`'s slot (`a` PENDING when equal). Then the walk's views hold and
support `a`, with a frame block of its target root. The cast reaches `v₂`'s pool before the
freeze (`head_held_before_of_max`; two other ballots of its honest signer cannot, since it emits
once per slot), and its target before the early cut (`cast_target_relayed_early`); the views read
the pool frozen at the freeze (`AC.views_mem_of_pool`). -/
theorem voter_view_supports_honest_cast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {a : HeadVote (Fintype.card V)} {j : Nat} (haE : EmittedAt r a j)
    (haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon) {s : Nat} (hs1 : 1 ≤ s)
    (has : a.slot = s) (hg : g ≤ 4 * r.1.ΔAC * s) {v₂ : V} {i₂ : Nat}
    {q₂ : Tally (Fintype.card V)} (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .voter)
    (hs₂ : q₂.slot = s) (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1)))
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z)
    (hFB : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v₂ (i₂ + 1)).node.fg.F B)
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
  have hFk : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v₂ k).node.fg.F
      (Reads.atCut r v₂ (i₂ + 1)).node.fg.F :=
    Goldilocks.Anc.mono hyH (F_anc_le hv v₂ (by omega))
  obtain ⟨D, hD, hDr, hDk, ⟨ub, hub, hbk⟩, henvk⟩ := cast_target_relayed_early hv hnet hq₁ ha
    hax has hg hyk (tick_isCall hv hk) (by rw [hkt, has]; exact hdz) (by rw [hkt, has]; linarith)
    (fun j' hj' hR => has ▸ hrs j' (hj'.trans hki.le) hR)
    (fun D hD hDr => hFk.trans (hFB D (hxH hD) hDr))
  have hDL := fg_blocks_mono hv v₂ hki.le hDk
  have hDU := fg_blocks_mono hv v₂ (show k ≤ i₂ + 1 by omega) hDk
  have hFD := store_anc_of_held_anc (heldBlocks_coherent hv hnc)
    (Goldilocks.Anc.mono honestBlocks_subset_held (hFB D (hxH hD) hDr)) hDU
  obtain ⟨hRFe, hRFb, st, hst, hLst, hFst⟩ := regFrame_iff.mp hRF
  have restrict : ∀ Y, Goldilocks.Anc (Reads.atCut r v₂ (i₂ + 1)).node.fg.tree st.F Y →
      Y ∈ (Reads.atCut r v₂ i₂).node.fg.tree →
      Goldilocks.Anc (Reads.atCut r v₂ i₂).node.fg.tree st.F Y := by
    intro Y h
    induction h with
    | refl => exact fun _ => .refl
    | tail _ hPY ih =>
      intro hY
      have hPm := anc_stored hv v₂ (Nat.le_succ i₂) hY (Relation.ReflTransGen.single hPY)
      exact (ih hPm).tail ⟨hPm, hY, hPY.2.2⟩
  have hDst : D ∈ st.toFrame.tree :=
    ⟨hLst D hDL, Goldilocks.Anc.mono hLst (restrict D (hFst.trans hFD) hDL)⟩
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

end Consensus.EpbsGoldilocks

end
