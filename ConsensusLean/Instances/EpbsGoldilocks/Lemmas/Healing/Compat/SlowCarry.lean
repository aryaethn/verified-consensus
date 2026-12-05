module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # Slow-lock provenance and the first successor

The regular read counts a seat only if it holds a single ballot from that seat. If the
successor view's held names relay back to the reader (as themselves or equivocations),
that seat cannot equivocate in the successor view either. This matters because a wildcard
scores for the competing branch too: preserving just the score for the majority branch
does not suffice. -/

public section

namespace Consensus.EpbsGoldilocks

/-- A slow source lies below the confirmation of its honest regular writer. An optimistic
write cannot account for it, even if its target has since moved to an ancestor. -/
theorem slowSource_regularRead {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {σ : Nat} {l : Lock} {n : Nat} (hl : SourceLock r σ l n) (hf : l.fast = false) :
    ∃ v j q x, j < n ∧ RegularRead r v j q l.slot x ∧ RunExtends r l.target x := by
  obtain ⟨v, j, q, x, hw, hopt⟩ := sourceLock_writer hv hl
  obtain ⟨hjn, hj, hvj, hq, hslot, -, hconf, hx⟩ := writtenBy_iff.mp hw
  rcases Compat.confirms_iff.mp hconf with ⟨hreg, hget⟩ | ⟨hkind, -⟩
  · exact ⟨v, j, q, x, hjn, regularRead_iff.mpr ⟨hj, hvj, hq, hreg, hslot, hslot ▸ hget⟩, hx⟩
  · exact (Bool.false_ne_true (hf.symm.trans (hopt hkind))).elim

/-- A slow source held by the service horizon was written by that horizon, even though
its first successor may have cast before the write. -/
theorem slowSource_regularRead_by {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {σ : Nat} {l : Lock} {n : Nat} {z : Time} (hl : SourceLock r σ l n)
    (hnz : r.2.cutTime n ≤ z) (hf : l.fast = false) :
    ∃ v j q x, r.2.cutTime (j + 1) ≤ z ∧ RegularRead r v j q l.slot x ∧
      RunExtends r l.target x := by
  have hn : n ≤ r.2.events.length := by
    rcases sourceLock_iff.mp hl with hj | ⟨hn, -⟩
    · rcases jointLock_iff.mp hj with hh | ⟨_, j, _, _, _, heq, he, _, _, _, _, _, _⟩
      · exact (honestFastLock_iff.mp hh).1
      · exact heq ▸ (List.getElem?_eq_some_iff.mp he).1
    · exact hn
  obtain ⟨v, j, q, x, hj, hq, hx⟩ := slowSource_regularRead hv hl hf
  exact ⟨v, j, q, x, (cutTime_le hv (by omega) hn).trans hnz, hq, hx⟩

open Family Model in
/-- A ballot pooled by an honest successor by its cast reaches a bounded regular read as
itself or a capped equivocation. The ordinary freeze relay does not cover these late names. -/
theorem regularRead_holds_of_admitted_by_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w v : V} {i j : Nat}
    {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)} {x : Node}
    (hR : RegularRead r v j q a.slot x) (hjz : evtTime r j ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * a.slot)
    (hrs : ∀ k ≤ j, RestartAt r v k → evtTime r k ≤ 4 * r.1.ΔAC * a.slot)
    (hi : r.2.point.HonestAt w (evtTime r i)) (hs : SendOrAdmitAt r w i (.head a))
    (ht : evtTime r i ≤ 4 * r.1.ΔAC * a.slot + 5 * r.1.ΔAC) :
    HoldsOrEquivocates q.heads a := by
  obtain ⟨-, hj, hq, hk, hslot, -⟩ := regularRead_iff.mp hR
  obtain ⟨hjl, hjcall, -, hqt, A, hreg, hpool, -, -⟩ := regular_event hv v hq hk
  obtain ⟨hqtime, -, hheld, -⟩ := AC.regTally_iff.mp hreg
  have hΔ := r.1.ΔAC_pos
  have h6 : 4 * r.1.ΔAC * a.slot + 6 * r.1.ΔAC ≤ evtTime r j := by
    rw [hslot] at hqtime
    change q.time = 4 * r.1.ΔAC * ((a.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at hqtime
    push_cast at hqtime
    linarith
  have hdl {k : Nat} (hkj : k ≤ j) :
      deadline r v k (max (evtTime r i) g) r.1.ΔAC ≤ 4 * r.1.ΔAC * a.slot + 6 * r.1.ΔAC := by
    have h := deadline_le (r := r) (y := v) (k := k) (τ := max (evtTime r i) g)
      (δ := r.1.ΔAC) (fun k' hk' hr => hrs k' (hk'.trans hkj) hr)
    have hmax : max (max (evtTime r i) g) (4 * r.1.ΔAC * a.slot) ≤
        4 * r.1.ΔAC * a.slot + 5 * r.1.ΔAC := max_le (max_le ht (by linarith)) (by linarith)
    linarith
  obtain ⟨k, hkj, hcase, hkt⟩ := hnet.message w i (.head a) hi hs v j hj ⟨hjl, hjcall⟩ hjz
    ((hdl le_rfl).trans h6)
  have hk6 := hkt.trans_le (hdl hkj)
  have hkj' : k < j := lt_of_le_of_ne hkj fun h => (not_lt_of_ge h6) (h ▸ hk6)
  have hkl : k < r.2.events.length := hkj'.trans hjl
  obtain ⟨k₀, hk₀, hin⟩ : ∃ k₀ ≤ j, AC.HeadIn a (evtTime r k) (Reads.atCut r v k₀).node.ac := by
    rcases hcase with ⟨ℓ, ⟨-, e, he, hecut⟩, hℓ⟩ | ⟨u, hu⟩
    · have hentry := headEntry_iff.mpr ⟨ℓ, hecut, hℓ⟩
      have hsend : Sends r v k := by
        generalize hev' : r.2.events[k] = ev
        have hev : r.2.events[k]? = some ev :=
          (List.getElem?_eq_getElem hkl).trans (congrArg some hev')
        have hn : ev.node = v := by
          by_contra hn
          rw [(atCut_succ_other (r := r) v (i := k) (fun ev' h => by
            rw [hev] at h; cases h; exact hn)).2] at he
          cases he
        cases ev with
        | tick w t =>
          have hw : w = v := hn
          exact sends_iff.mpr ⟨t, Or.inl (hw ▸ hev)⟩
        | deliver w o t =>
          have hw : w = v := hn
          exact sends_iff.mpr ⟨t, Or.inr ⟨o, hw ▸ hev⟩⟩
        | restart w t =>
          have hw : w = v := hn
          exact (((atCut_succ_restart (r := r) v (hw ▸ hev)).2.2 e he).head a hentry).elim
      obtain ⟨t, hev⟩ := sends_iff.mp hsend
      have htt : evtTime r k = t := by rcases hev with h | ⟨o, h⟩ <;> exact evtTime_of h
      have ht0 : 0 ≤ t := htt ▸ (evtTime_of (List.getElem?_eq_getElem hkl)).symm ▸
        (hv.in_horizon _ (List.getElem_mem hkl)).1
      have hp := poolInv hv v k
      have hb := poolBound_atCut hv v hkl hp
      rw [htt] at hb
      have hw : (params (Reads.atCut r v k)).slot t ≤ a.slot + 1 := by
        by_contra h
        have hle := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r v k)) ht0
          ((a.slot : Int) + 2)).2 (by omega)
        change 4 * r.1.ΔAC * ((a.slot : Int) + 2) ≤ t at hle
        rw [htt] at hk6
        linarith
      exact ⟨k + 1, hkj', htt ▸ (HeadFrame.event v ht0 hev).hit hb (poolInv_iff.mp hp).1 a hw e he
        hentry⟩
    · obtain ⟨e, he, -, hte⟩ := (poolInv_iff.mp (poolInv hv v k)).2.2 _ hu
      have h := hte.trans (evtTime_le_evtTime hv he.le hkl)
      exact ⟨k, hkj, AC.headIn_iff.mpr (Or.inl ⟨u, h, hu⟩)⟩
  have pool_to_read {c : HeadVote (Fintype.card V)} {t : Time}
      (hc : (c, t) ∈ (Reads.atCut r v k₀).node.ac.heads) (hcs : c.slot = a.slot) :
      c ∈ q.heads.held := by
    refine hheld c t (hpool _ (heads_persist hv v hk₀ ?_ _ hc)) (hcs.trans hslot.symm)
    intro m hkm hm u he
    obtain ⟨ht0, hts⟩ := slotOk_iff.mp (poolInv_iff.mp (poolInv hv v k₀)).2.1 _ hc
    have hlo := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r v k₀)) ht0 c.slot).2
      (by exact_mod_cast hts)
    change 4 * r.1.ΔAC * c.slot ≤ t at hlo
    rw [hcs] at hlo
    obtain ⟨e, he₀, hsend, hte⟩ := (poolInv_iff.mp (poolInv hv v k₀)).2.2 _ hc
    have hel : e < m := he₀.trans_le hkm
    have hml := hm.trans hjl
    have htu := hrs m hm.le (atCut_succ_restart (r := r) v he).2.1
    obtain ⟨ev, hev, hphase⟩ : ∃ ev, r.2.events[e]? = some ev ∧ ev.phase ≠ 0 := by
      obtain ⟨t', h⟩ := sends_iff.mp hsend
      rcases h with h | ⟨o, h⟩ <;> exact ⟨_, h, by simp [Event.phase]⟩
    have horder := List.pairwise_iff_getElem.mp hv.sorted e m (hel.trans hml) hml hel
    rw [(List.getElem?_eq_some_iff.mp hev).2, (List.getElem?_eq_some_iff.mp he).2] at horder
    rw [evtTime_of hev] at hte
    rw [evtTime_of he] at htu
    rcases horder with h | ⟨-, h⟩
    · change ev.time < u at h
      exact (not_lt_of_ge (hlo.trans hte)) (h.trans_le htu)
    · simp [Event.phase] at h
      exact hphase h
  apply holdsOrEquivocates_iff.mpr
  rcases AC.headIn_iff.mp hin with ⟨t, -, ht⟩ |
    ⟨c, d, hcd, hca, hda, hck, hdk, hcs, hds, ⟨u, -, hu⟩, t, -, ht⟩
  · exact Or.inl (pool_to_read ht rfl)
  · exact Or.inr ⟨c, pool_to_read hu hcs, d, pool_to_read ht hds, hcd, hca, hda, hck, hdk, hcs, hds⟩

open Family Model in
/-- Reverse relay for any successor-view name backed by the voter's pool. A declaration can
name an absent ballot backed by two signatures; both backing signatures relay instead. -/
theorem regularRead_holds_of_successor_counts {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w v : V} {i j : Nat}
    {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)} {x : Node}
    (hR : RegularRead r v j q a.slot x) (hjz : evtTime r j ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * a.slot)
    (hrs : ∀ k ≤ j, RestartAt r v k → evtTime r k ≤ 4 * r.1.ΔAC * a.slot)
    (hil : i < r.2.events.length) (hi : r.2.point.HonestAt w (evtTime r i))
    (ht : evtTime r i ≤ 4 * r.1.ΔAC * a.slot + 5 * r.1.ΔAC)
    (ha : (Reads.atCut r w (i + 1)).node.ac.heads.counts a) : HoldsOrEquivocates q.heads a := by
  have relay {b : HeadVote (Fintype.card V)} (hbs : b.slot = a.slot)
      (hb : b ∈ (Reads.atCut r w (i + 1)).node.ac.heads.map Prod.fst) :
      HoldsOrEquivocates q.heads b := by
    obtain ⟨⟨c, t⟩, hpool, rfl⟩ := List.mem_map.mp hb
    obtain ⟨e, hei, he, het⟩ := pool_head_admitted hv hpool
    have htime := evtTime_le_evtTime hv (Nat.lt_succ_iff.mp hei) hil
    exact regularRead_holds_of_admitted_by_successor hv hnet (hbs ▸ hR) hjz (hbs ▸ hg) (hbs ▸ hrs)
      (fun hf => hi (r.2.point.faultyAt_mono htime hf)) he (hbs ▸ htime.trans ht)
  rcases ha with ha | ⟨b, hb, c, hc, hbc, hbs, hcs, hbk, hck⟩
  · exact relay rfl ha
  apply holdsOrEquivocates_iff.mpr
  by_cases h : a ∈ q.heads.held
  · exact Or.inl h
  right
  rcases holdsOrEquivocates_iff.mp (relay hbs hb) with hb' |
    ⟨d, hd, e, he, hde, -, -, hdk, hek, hds, hes⟩
  · rcases holdsOrEquivocates_iff.mp (relay hcs hc) with hc' |
      ⟨d, hd, e, he, hde, -, -, hdk, hek, hds, hes⟩
    · exact ⟨b, hb', c, hc', hbc, fun he => h (he ▸ hb'), fun he => h (he ▸ hc'),
        hbk, hck, hbs, hcs⟩
    · exact ⟨d, hd, e, he, hde, fun he => h (he ▸ hd), fun eq => h (eq ▸ he), hdk.trans hck,
        hek.trans hck, hds.trans hcs, hes.trans hcs⟩
  · exact ⟨d, hd, e, he, hde, fun he => h (he ▸ hd), fun eq => h (eq ▸ he), hdk.trans hbk,
      hek.trans hbk, hds.trans hbs, hes.trans hbs⟩

open Family Model in
/-- Reverse relay for the first successor in a drained run. Only the pool-backing fact
for the cast view is needed, not the stronger claim that its held names were frozen. -/
theorem regularRead_holds_of_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g aR z : Time} {u : Nat} (hD : DrainedAt ep r g aR u z)
    {v : V} {i j : Nat} {q : Tally (Fintype.card V)} {a b : HeadVote (Fintype.card V)} {x : Node}
    (hR : RegularRead r v j q a.slot x) (hjz : evtTime r j ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * a.slot) (hb : EmittedAt r b i) (hbs : b.slot = a.slot + 1)
    (ha : (Reads.atCut r (r.2.key b.signer) (i + 1)).node.ac.heads.counts a) :
    HoldsOrEquivocates q.heads a := by
  obtain ⟨qb, hqb, heb, hhon⟩ := emittedAt_iff.mp hb
  obtain ⟨-, htime, -, -⟩ := head_cast_sends hv hqb heb
  have hi : r.2.point.HonestAt (r.2.key b.signer) (evtTime r i) := htime.symm ▸ hhon
  have hjl := (regularRead_iff.mp hR).1
  have hΔ := r.1.ΔAC_pos
  have ht := (emittedAt_time hv hb).2
  change evtTime r i ≤ _ at ht
  rw [hbs] at ht
  push_cast at ht
  apply regularRead_holds_of_successor_counts hv hD.2.2.2.1.1 hR hjz hg _
    (emittedAt_lt_length hv hb) hi (by linarith) ha
  intro k hkj hk
  have hle := evtTime_le_evtTime hv hkj hjl
  have hh : r.2.point.HonestAt v (evtTime r k) :=
    fun hf => (regularRead_iff.mp hR).2.1 (r.2.point.faultyAt_mono hle hf)
  obtain ⟨-, -, -, -, -, hrestart⟩ := hD.2.2.2.1
  have hr := hrestart v k hh hk (hle.trans hjz)
  exact hr.trans (max_le hg (by positivity))

/-- The slot preceding a clean slow source's slot starts after GST. The first reset
signature must be after the reset cut: before then its height would be in the snapshot. -/
theorem slowSource_prevSlot_after_gst {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ)
    {l : Lock} {n : Nat} (hl : SourceLock r σ l n) :
    1 ≤ l.slot ∧ g ≤ 4 * r.1.ΔAC * (l.slot - 1 : Nat) := by
  obtain ⟨v, j, a, hv, hs, hh, hj⟩ := hD.2.2.2.1.2.1.1
  have ha : resetCut r g < aR := by
    by_contra! h
    have ht : evtTime r j ≤ resetCut r g := hj ▸ h
    have hv' : r.2.point.HonestAt v (resetCut r g) := by
      rwa [max_eq_left ht] at hv
    have := signed_height_le_at_resetCut hv' hs ht
    omega
  let d := 4 * r.1.ΔAC
  have hd : 0 < d := Int.mul_pos (by decide) r.1.ΔAC_pos
  have hcut : d * ((g / d).toNat + 3 : Nat) ≤ aR := (resetCut_eq g).symm.trans_le ha.le
  have hfloor : (g / d).toNat + 3 ≤ (aR / d).toNat := by
    have h : ((g / d).toNat + 3 : Nat) ≤ (aR / d : Int) := by
      apply (Int.le_ediv_iff_mul_le hd).2
      rwa [mul_comm]
    exact_mod_cast Int.toNat_le_toNat h
  change (aR / d).toNat + ep.k + 5 ≤ σ at hσ
  have hls := hl.slot_ge
  refine ⟨by omega, (g_le_floor g d hd).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hd.le
  exact_mod_cast (show (g / d).toNat + 3 ≤ l.slot - 1 by omega)

open Classical in
/-- The supporters of a regular majority give a strict majority of unique supporters in
the successor view. The backward relay accounts for all held names, including merged ones.
`p` is evaluated in the reader's frame and `q` in the voter's. -/
theorem regularMajority_successor_cover {n : Nat} {α : Type} (R M : Declaration n α)
    (p q : α → Prop) (hRM : ∀ a ∈ R.support, HoldsOrEquivocates M a)
    (hMR : ∀ a ∈ M.held, HoldsOrEquivocates R a)
    (hSupport : ∀ a ∈ R.support, p a.target → a ∈ M.held → a ∈ M.support ∧ q a.target)
    (hR : R.participants.card < 2 * R.score p) :
    ∃ S : Finset (Fin n), M.participants.card < 2 * S.card ∧
      ∀ k ∈ S, ∃ a ∈ M.held, a.signer = k ∧ a ∈ M.support ∧ q a.target ∧
        ∀ b ∈ M.held, b.signer = k → b = a := by
  classical
  have relay {D : Declaration n α} {a : Ballot n α} (ha : HoldsOrEquivocates D a) :
      a.signer ∈ D.participants ∧
      ((D.held.filter fun b => b.signer = a.signer).card ≤ 1 → a ∈ D.held) := by
    rcases holdsOrEquivocates_iff.mp ha with h | ⟨b, hb, c, hc, hbc, -, -, hba, hca, -⟩
    · exact ⟨Finset.mem_image.mpr ⟨a, h, rfl⟩, fun _ => h⟩
    · refine ⟨Finset.mem_image.mpr ⟨b, hb, hba⟩, fun h => ?_⟩
      exact (hbc (Finset.card_le_one.mp h b (Finset.mem_filter.mpr ⟨hb, hba⟩)
        c (Finset.mem_filter.mpr ⟨hc, hca⟩))).elim
  have hpart : M.participants ⊆ R.participants := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact (relay (hMR a ha)).1
  let S := R.participants.filter fun k =>
    let own := R.held.filter fun a => a.signer = k
    if 1 < own.card then false = true else ∃ a ∈ own, a ∈ R.support ∧ p a.target
  refine ⟨S, (Finset.card_le_card hpart).trans_lt hR, fun k hk => ?_⟩
  have hs := (Finset.mem_filter.mp hk).2
  dsimp only at hs
  split at hs
  · cases hs
  rename_i hsize
  obtain ⟨a, haOwn, hSa, hpa⟩ := hs
  obtain ⟨ha, rfl⟩ := Finset.mem_filter.mp haOwn
  have huniq : ∀ b ∈ M.held, b.signer = a.signer → b = a := by
    intro b hb hba
    have hc : (R.held.filter fun c => c.signer = b.signer).card ≤ 1 := by
      rw [hba]; omega
    exact Finset.card_le_one.mp (Nat.le_of_not_gt hsize)
      b (Finset.mem_filter.mpr ⟨(relay (hMR b hb)).2 hc, hba⟩) a
      (Finset.mem_filter.mpr ⟨ha, rfl⟩)
  have haM : a ∈ M.held := by
    apply (relay (hRM a hSa)).2
    exact Finset.card_le_one.mpr fun b hb c hc =>
      (huniq b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).trans
        (huniq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).symm
  obtain ⟨hMa, hqa⟩ := hSupport a hSa hpa haM
  exact ⟨a, haM, rfl, hMa, hqa, huniq⟩

end Consensus.EpbsGoldilocks

end
