module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.SelectedLateDelivery
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.PrefixSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Causal order of selected held rows

Actual signing groups and the recipient's vote tick exclude current-slot
optimistic origins. No late-delivery contradiction is assumed by the endpoint.
-/

namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

theorem selected_sign_unique_at
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {v : Fin sp.n} {d d' : Nat} {att : FG.Att sp.n}
    (hv : v ∈ H (tr.time d)) (hdd : d' ≤ d)
    (hs : tr.SignAt v d' att) (hs' : tr.SignAt v d att) : d' = d := by
  by_contra hne
  have hlt : d' < d := lt_of_le_of_ne hdd hne
  have retain : ∀ c < d, ∀ h T,
      (tr.state v c).record.target h = some T ∨ T ∈ (tr.state v c).record.timeout h →
      (tr.state v (c + 1)).record.target h = some T ∨
        T ∈ (tr.state v (c + 1)).record.timeout h := by
    intro c hcd h T hb
    have hvc := hrun.antitone (hrun.time_mono hcd.le) hv
    by_cases hc : ∃ cut, tr.CallAt v c cut
    · obtain ⟨cut, hc⟩ := hc
      have hlaw := hrun.cutLaw v c cut hc hvc
      rw [tr.state_succ_of_call hc]
      cases cut with
      | ac ell => rw [hlaw.2.2.2]; exact hb
      | fg ell =>
        cases ell with
        | block B acc =>
          cases acc with
          | true => rw [hlaw.2.2.2]; exact hb
          | false => rw [hlaw.2]; exact hb
        | attestation a => rw [hlaw.2.2]; exact hb
        | attest C s =>
          cases s with
          | none => rw [hlaw.2]; exact hb
          | some a =>
            obtain ⟨_, hr, _, _, _, _, _, _, ht⟩ := FG.Record.createAtt_some hlaw.1
            rw [hr, FG.Record.recordAtt_entry_iff ht.mp]
            exact Or.inl hb
    · rw [tr.state_succ_of_not fun cut hc' => hc ⟨cut, hc'⟩]
      exact hb
  obtain ⟨C, hc⟩ := hs
  obtain ⟨D, hd⟩ := hs'
  have hcut := hrun.cutLaw v d' _ hc (hrun.antitone (hrun.time_mono hdd) hv)
  have hcut' := hrun.cutLaw v d _ hd hv
  have hstart : (tr.state v (d' + 1)).record.target att.h = some att.T ∨
      att.T ∈ (tr.state v (d' + 1)).record.timeout att.h := by
    obtain ⟨_, hr, _, _, _, _, _, _, ht⟩ := FG.Record.createAtt_some hcut.1
    rw [tr.state_succ_of_call hc, hr, FG.Record.recordAtt_entry_iff ht.mp]
    exact Or.inr ⟨rfl, rfl⟩
  have hmem : ∀ c, d' + 1 ≤ c → c ≤ d →
      (tr.state v c).record.target att.h = some att.T ∨
        att.T ∈ (tr.state v c).record.timeout att.h := by
    intro c hdc
    induction c, hdc using Nat.le_induction with
    | base => exact fun _ => hstart
    | succ c hdc ih => exact fun hcd => retain c (by omega) _ _ (ih (by omega))
  obtain ⟨_, _, _, _, _, _, ht, hm, _⟩ := FG.Record.createAtt_some hcut'.1
  exact (hmem d hlt le_rfl).elim ht hm

/-- An honest signature carried by an accepted row strictly precedes acceptance. -/
theorem selected_sign_before_accept
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {y v : Fin sp.n} {i d : Nat} {att : FG.Att sp.n}
    {W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (ha : att ∈ W.fgPayload) (hA : tr.AcceptAt y i W)
    (hv : v ∈ H (tr.time d)) (hs : tr.SignAt v d att) : d < i := by
  by_contra hdi
  have hid : i ≤ d := by omega
  obtain ⟨C, hc⟩ := hs
  have hav : att.val = v := (FG.Record.createAtt_some (hrun.cutLaw v d _ hc hv).1).1
  have hvi := hrun.antitone (hrun.time_mono hid) hv
  obtain ⟨d₀, hd₀, hs₀⟩ := hrun.att_unforgeable y i att hy
    (Or.inr ⟨W, ⟨true, hA⟩, ha⟩) (hav ▸ hvi)
  rw [hav] at hs₀
  have := selected_sign_unique_at hrun hv (hd₀.le.trans hid) hs₀ ⟨C, hc⟩
  omega

/-- Only a same-slot optimistic write needs a separate event-order exclusion. -/
theorem selected_origin_label_lt_of_not_optimistic
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : Growing.ACLocalRun (goldilocksNode sp) H (tr.HonestBlocksAt H) tr.projAC acIni)
    {g : Time} {v y : Fin sp.n} {r k l : Nat}
    {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g v r l O) (hrk : r ≤ k)
    (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e)
    (hnot : ∀ D CV, ¬ AC.OptimisticLockAt tr.projAC v r e.msg.slot D CV) :
    l < e.msg.slot := by
  have hr := hac.upTo (hrun.time_nonneg k)
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have hk : e.msg.slot = sp.slot (tr.time k) := (AC.castAt_specU hr.toU hy hc').2.1
  have htr := hrun.time_mono hrk
  obtain ⟨_, _, ⟨CV, _, D, _, hfl, _⟩, _⟩ := ho
  rcases hfl with ⟨_, _, ⟨_, _, ht, _⟩, _⟩ | hopt
  · have h₁ : sp.ts (l + 1 : Nat) ≤ tr.time k := by
      have he : sp.ts (l + 1 : Nat) = sp.ts l + 4 * sp.Δ := by
        simp only [AC.ACParams.ts]; push_cast; ring
      rw [he]
      change tr.time r = sp.ts l + 6 * sp.Δ at ht
      linarith [sp.toParams.hΔ]
    have := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg k) _).mp h₁
    omega
  · have hl : l ≤ e.msg.slot := by
      obtain ⟨_, _, _, hsl, _⟩ := hopt
      rw [hk, ← hsl]
      exact AC.slot_mono sp (hrun.time_nonneg r) htr
    rcases hl.lt_or_eq with hl | rfl
    · exact hl
    · exact (hnot D CV hopt).elim

private theorem slot_start_optimistic
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hacrun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {v : Fin sp.n} {d jt m r : Nat} (hv : v ∈ H (tr.time d))
    (hdt : tr.time d = sp.ts m) (hrd : r < d)
    (hnomsg : ∀ i, jt ≤ i → i ≤ d → ∀ ell, tr.projAC.CallAt v i ell →
      ∀ mm, ell.call ≠ .message mm)
    (hpre : ∀ i < jt, ∀ ell, tr.projAC.CallAt v i ell →
      tr.time i = sp.ts m → ell.call = .restart)
    {D : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hopt : AC.OptimisticLockAt tr.projAC v r m D CV) (hcs : 0 < sp.committeeSize) :
    sp.committeeSize ≤ 1 ∧ ∃ j' ≤ r, ∃ e', AC.VoteAt tr.projAC v j' e' ∧ e'.msg.slot = m := by
  have hfull := hacrun.upTo (hrun.time_nonneg d)
  have hr := hfull.localRun
  have hini := hacrun.vstart
  have hm := hrun.time_mono
  have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
  obtain ⟨ellv, A, hpt, hsl, hsel, _⟩ := hopt
  change sp.slot (tr.time r) = m at hsl
  have hpt' := (AC.upTo_optimisticPoint hm).mpr ⟨hm hrd.le, hpt⟩
  have hslm : sp.slot (sp.ts m) = m := AC.slot_of_mem sp m le_rfl
    ((AC.ts_lt_iff sp).2 (by push_cast; omega))
  have hrt : tr.time r = sp.ts m := by
    refine le_antisymm (hdt ▸ hm hrd.le) ?_
    exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg r) (m : Int)).2 (by rw [hsl])
  have hjr : jt ≤ r := by
    by_contra hn
    have hcl := hpre r (by omega) ellv hpt.1 hrt
    rcases hpt.2 with ⟨mm, hmm, _⟩ | ⟨B, hB, _⟩ | ⟨e, he, _⟩
    · rw [hcl] at hmm; cases hmm
    · rw [hcl] at hB; cases hB
    · have hce := (hr.exec r ellv hpt'.1.2 (hpt'.1.1 ▸ hv))
      rw [hpt'.1.1, hcl] at hce
      have hemit := congrArg Prod.snd hce
      dsimp only at hemit
      have hn : ellv.emits = [] := by
        rw [← hemit]
        exact ((AC.restart_state sp) _ v _ ellv.frame _
          (AC.frameIn_of_callAt hr hv hpt'.1).1 (hr.time_nonneg r)).1
      rw [hn] at he; cases he
  have hQ : ∀ c ≤ d, ∀ w ∈ ((tr.projAC.upTo (tr.time d)).state v c).pool m, w.val = v := by
    intro c hc w hw
    have hws := AC.state_pool_slotU sp hr.toU hini hv c m w hw
    have hle : ∀ k₁, k₁ < c → sp.slot (tr.time k₁) ≤ m := fun k₁ hk₁ => by
      rw [← hslm, ← hdt]
      exact AC.slot_mono sp (hrun.time_nonneg k₁) (hm (by omega))
    rcases AC.pool_origin hr hini hv c w (by rw [hws]; exact hw) with
      ⟨k₁, hk₁, hsend, _, hsl₁⟩ | ⟨k₁, hk₁, ell₁, hc₁, _, _, B, hB, hwB⟩
    · change w.slot ≤ sp.slot (tr.time k₁) at hsl₁
      have hsk : sp.slot (tr.time k₁) = m := le_antisymm (hle k₁ hk₁) (by omega)
      have htk : tr.time k₁ = sp.ts m := le_antisymm (hdt ▸ hm (by omega))
        ((AC.ts_le_iff_le_slot sp (hrun.time_nonneg k₁) _).2 (by rw [hsk]))
      obtain ⟨ell₁, hc₁, ⟨e₁, he₁, rfl⟩ | ⟨hnr, hn, hh⟩⟩ := hsend
      · exact (AC.castAt_specU hr.toU hv ⟨hc₁, he₁⟩).1
      · have hjk : jt ≤ k₁ := by
          by_contra hn
          exact hnr (hpre k₁ (by omega) ell₁ ((Trace.upTo_callAt _).mp hc₁).2 htk)
        have he := hr.exec k₁ ell₁ hc₁.2 (hc₁.1 ▸ hv)
        rw [hc₁.1] at he
        change w ∈ ((tr.projAC.upTo (tr.time d)).post k₁).pool w.slot at hh
        have hpost : (tr.projAC.upTo (tr.time d)).post k₁ =
            ((AC.goldilocksAC sp (List (FG.Att sp.n))).step v
              ((tr.projAC.upTo (tr.time d)).state v k₁) ell₁.frame (tr.time k₁) ell₁.call).1 := by
          exact (congrArg Prod.fst he).symm
        rw [hpost] at hh
        rcases Healing.step_pool_new v _ ell₁.frame
          (show tr.time k₁ = sp.ts (sp.slot (tr.time k₁)) by rw [hsk]; exact htk)
          hΔ ell₁.call (hnomsg k₁ hjk (by omega) ell₁ ((Trace.upTo_callAt _).mp hc₁).2) hnr hh
          with h | h | ⟨B, hB, hwB⟩
        · exact absurd h hn
        · exact h
        · have hBt := (AC.accept_new sp hr hv ⟨ell₁, hc₁, hB⟩).1 ell₁ hc₁
          have h₁ := (AC.frame_validPayloadU sp hr.toU hv hc₁ B hBt).1 w hwB
          have h₂ := AC.frame_slot_leU sp hr.toU hv hc₁ B hBt
          change B.slot ≤ sp.slot (tr.time k₁) at h₂
          omega
    · have h₁ := (AC.frame_validPayloadU sp hr.toU hv hc₁ B hB).1 w hwB
      have h₂ := AC.frame_slot_leU sp hr.toU hv hc₁ B hB
      change B.slot ≤ sp.slot (tr.time k₁) at h₂
      have h₃ := hle k₁ hk₁
      omega
  have hP : ∀ w ∈ A.pool m, w.val = v := by
    intro w hw
    have hws := AC.optimisticPoint_pool_slotU hr.toU hini hv hpt' hw
    obtain ⟨hcv, hcase⟩ := hpt'
    rcases hcase with ⟨mm, hmm, _⟩ | ⟨B, hB, rfl⟩ | ⟨e, he, rfl⟩
    · exact absurd hmm (hnomsg r hjr hrd.le ellv ((Trace.upTo_callAt _).mp hcv).2 mm)
    · rcases Healing.receipt_pool_mem hw with hw | hwB
      · exact hQ r hrd.le w hw
      · have hBt := (AC.accept_new sp hr hv ⟨ellv, hcv, hB⟩).1 ellv hcv
        have h₁ := (AC.frame_validPayloadU sp hr.toU hv hcv B hBt).1 w hwB
        have h₂ := AC.frame_slot_leU sp hr.toU hv hcv B hBt
        change B.slot ≤ sp.slot (tr.time r) at h₂
        omega
    · rcases Healing.admit_pool_mem hw with hw | rfl
      · exact hQ (r + 1) hrd w (AC.readPoint_poolU hr.toU hv ⟨hcv, he⟩ hw).1
      · exact (AC.castAt_specU hr.toU hv ⟨hcv, he⟩).1
  have h34 : 3 * sp.committeeSize ≤ 4 * (AC.optimisticVoters sp A ellv.frame m D).ncard := by
    have := AC.optimisticSelect_pass hsel
    change 3 * sp.committeeSize ≤
      4 * (AC.optimisticVoters sp A ellv.frame (sp.slot (tr.time r)) D).ncard at this
    rwa [hsl] at this
  have hsub : AC.optimisticVoters sp A ellv.frame m D ⊆ {v} := by
    rintro i ⟨w, hw, rfl, _⟩
    exact hP w hw
  have hle1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_singleton] at hle1
  refine ⟨by omega, ?_⟩
  obtain ⟨i, w, hw, rfl, _⟩ :=
    Set.nonempty_of_ncard_ne_zero (s := AC.optimisticVoters sp A ellv.frame m D) (by omega)
  have hwv := hP w hw
  obtain ⟨hws, j', hj', e', hve', he'⟩ :=
    AC.optimisticPoint_pool_voteU hfull.toU hv hpt' hw (hwv ▸ hv)
  exact ⟨j', hj', e', ((AC.upTo_voteAt.mp (hwv ▸ hve')).2), by rw [he', hws]⟩

private theorem cast_committee
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    {y : Fin sp.n} {i : Nat} {ell : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ell e) : y ∈ K.committee e.msg.slot := by
  have hr := hac.upTo (hrun.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have hm := AC.mayVote_of_castAt hr.localRun hy hc'
  rw [Trace.upTo_state tr.projAC y (fun q hq => hrun.time_mono hq.le),
    selected_ac_state_at hrun (hrun.time_nonneg i)
      (fun q hq => hrun.time_mono hq.le) hy] at hm
  exact (hK.hGate (tr.time i) (hrun.time_nonneg i) y hy i
    (fun q hq => hrun.time_mono hq.le) _).mp hm

/-- A slot-start signing window excludes an earlier same-slot optimistic lock. -/
theorem selected_slot_start_row_exclusion
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    {v y : Fin sp.n} {d jt k r : Nat} (hv : v ∈ H (tr.time d))
    (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e) (hdk : d < k)
    (hdt : tr.time d = sp.ts e.msg.slot) (hrd : r < d)
    (hnomsg : ∀ i, jt ≤ i → i ≤ d → ∀ ell, tr.projAC.CallAt v i ell →
      ∀ mm, ell.call ≠ .message mm)
    (hpre : ∀ i < jt, ∀ ell, tr.projAC.CallAt v i ell →
      tr.time i = sp.ts e.msg.slot → ell.call = .restart)
    {D : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)} :
    ¬ AC.OptimisticLockAt tr.projAC v r e.msg.slot D CV := by
  intro hopt
  have hyK := cast_committee hrun hac hK hy hc
  have hpos : 0 < sp.committeeSize := hK.hsize _ ▸
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hyK⟩
  obtain ⟨hsize, j, hj, e', he', hes⟩ :=
    slot_start_optimistic hrun hac hv hdt hrd hnomsg hpre hopt hpos
  have hvj := hrun.antitone (hrun.time_mono (hj.trans hrd.le)) hv
  obtain ⟨ell', hcall, hemit⟩ := he'
  have hvK := cast_committee hrun hac hK hvj ⟨hcall, hemit⟩
  rw [hes] at hvK
  have hvy : v = y := (Set.ncard_le_one (Set.toFinite _)).mp
    ((hK.hsize _).le.trans hsize) v hvK y hyK
  subst v
  have hr := (hac.upTo (hrun.time_nonneg k)).localRun
  have hvote := AC.upTo_voteAt.mpr
    ⟨hrun.time_mono (hj.trans (hrd.le.trans hdk.le)), ⟨ell', hcall, hemit⟩⟩
  have hcast := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have heq := (AC.one_vote_per_slotU sp _ _ _ _ hr.toU y hy j k e' e
    hvote ⟨ell, hcast⟩ hes).1
  omega

/-- An accepted signed row excludes an earlier same-slot optimistic lock. -/
theorem selected_accepted_row_origin_not_current
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    (calendar : Compose.TickCalendar labels) (events : Compose.SelectedEventLaws tr H labels)
    {v y : Fin sp.n} {d jt k r i : Nat} (hv : v ∈ H (tr.time k))
    (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e)
    {W : AC.Blk sp.n (List (FG.Att sp.n))} {att : FG.Att sp.n}
    (hA : tr.AcceptAt y i W) (hik : i < k) (ha : att ∈ W.fgPayload)
    (hs : tr.SignAt v d att) (hdk : d ≤ k) (hrd : r < d)
    {x : Nat} {due : Bool}
    (hg : tr.InGroupWith labels v jt d (tr.time d) (.tick x due))
    (hnomsg : ∀ q, jt ≤ q → q ≤ d → ∀ ell, tr.projAC.CallAt v q ell →
      ∀ mm, ell.call ≠ .message mm)
    (hpre : ∀ q < jt, ∀ ell, tr.projAC.CallAt v q ell →
      tr.time q = tr.time d → ell.call = .restart)
    {D : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)} :
    ¬ AC.OptimisticLockAt tr.projAC v r e.msg.slot D CV := by
  intro hopt
  have hvd := hrun.antitone (hrun.time_mono hdk) hv
  have hyi := hrun.antitone (hrun.time_mono hik.le) hy
  have hdi := selected_sign_before_accept hrun hyi ha hA hvd hs
  have hr := (hac.upTo (hrun.time_nonneg k)).localRun
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have hkt : tr.time k ≤ sp.ts e.msg.slot + sp.Δ :=
    (Compose.cast_head_fcRoot hr hac.vstart hy hc').2
  have hrt : sp.ts e.msg.slot ≤ tr.time r := by
    obtain ⟨_, _, _, hsl, _⟩ := hopt
    change sp.slot (tr.time r) = e.msg.slot at hsl
    exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg r) _).mpr (by rw [hsl])
  obtain ⟨c, hpublic⟩ := hrun.tick_public v jt (tr.time d) hvd ⟨x, due, hg.1⟩
  have hΔ : (0 : Time) < sp.Δ := sp.toParams.hΔ
  have hts : sp.ts e.msg.slot = sp.Δ * (4 * (e.msg.slot : Int)) := by
    simp only [AC.ACParams.ts]; ring
  have h₁ := hrun.time_mono hrd.le
  have h₂ := hrun.time_mono hdi.le
  have h₃ := hrun.time_mono hik.le
  have hc₁ : 4 * (e.msg.slot : Int) ≤ c :=
    le_of_mul_le_mul_left (show sp.Δ * (4 * (e.msg.slot : Int)) ≤ sp.Δ * c by
      linarith only [hrt, hpublic, hts, h₁]) hΔ
  have hc₂ : c ≤ 4 * (e.msg.slot : Int) + 1 :=
    le_of_mul_le_mul_left (show sp.Δ * c ≤ sp.Δ * (4 * (e.msg.slot : Int) + 1) by
      rw [mul_add, mul_one]; linarith only [hkt, hpublic, hts, h₂, h₃]) hΔ
  have hcases : c = 4 * (e.msg.slot : Int) ∨ c = 4 * (e.msg.slot : Int) + 1 := by omega
  rcases hcases with hzero | hone
  · have hdt : tr.time d = sp.ts e.msg.slot := by rw [hpublic, hzero, hts]
    exact selected_slot_start_row_exclusion hrun hac hK hvd hy hc (hdi.trans hik)
      hdt hrd hnomsg (fun q hq ell hc ht => hpre q hq ell hc (ht.trans hdt.symm)) hopt
  · have hdt : tr.time d = sp.ts e.msg.slot + sp.Δ := by
      rw [hpublic, hone, hts]; ring
    exact Healing.Growing.KernelProof.selected_vote_before_late_delivery
      hrun hac calendar events hy hc hA hik
      (le_antisymm (by linarith only [hkt, h₃]) (by linarith only [h₂, hdt]))

/-- A held honest row's high origin is strictly older than its consuming vote. -/
theorem selected_held_row_origin_label_lt
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    (calendar : Compose.TickCalendar labels) (events : Compose.SelectedEventLaws tr H labels)
    {g : Time} {v y : Fin sp.n} {d k r l : Nat} (hv : v ∈ H (tr.time k))
    (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e)
    {W O : AC.Blk sp.n (List (FG.Att sp.n))} {att : FG.Att sp.n}
    (hW : W ∈ (tr.state y k).fg.tree) (ha : att ∈ W.fgPayload)
    (hs : tr.SignAt v d att) (hdk : d ≤ k) (hrd : r < d)
    (ho : Healing.Growing.HighOrigin tr H g v r l O) : l < e.msg.slot := by
  have hvd := hrun.antitone (hrun.time_mono hdk) hv
  obtain ⟨jt, x, due, hg, hnomsg, hpre⟩ := events.signing v d att hvd hs
  apply selected_origin_label_lt_of_not_optimistic hrun hac.localRun ho
    (hrd.le.trans hdk) hy hc
  intro D CV hopt
  have hr := hrun.upTo (hrun.time_nonneg k)
  have hW' : W ∈ ((tr.upTo (tr.time k)).state y k).fg.tree := by
    rw [Trace.upTo_state tr y (fun q hq => hrun.time_mono hq.le)]
    exact hW
  rcases Compose.tree_casesWith hr hy hW' with hgW | ⟨i, hik, hA⟩
  · subst W
    cases ha
  · have hA' : tr.AcceptAt y i W := ((Trace.upTo_callAt tr).mp hA).2
    exact selected_accepted_row_origin_not_current hrun hac hK calendar events hv hy hc hA'
      hik ha hs hdk hrd hg hnomsg hpre hopt

/-- A high self-naming left entry retains the actual honest signing and its origin. -/
theorem selected_left_entry_origin_of_rows_geometry
    {horizon : Time} (G : HeldStoreGeometry horizon tr H)
    (S : SelectedSourceCalls tr H horizon) (hp : Compose.EventPairing labels)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (hU : Coherent (tr.HonestBlocksAt H))
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : Growing.ACLocalRun (goldilocksNode sp) H (tr.HonestBlocksAt H) tr.projAC acIni)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (acIni y))
    {g t : Time} {y : Fin sp.n} {k c : Nat}
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hle : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t)
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g t)
    {E : AC.Blk sp.n (List (FG.Att sp.n))}
    (hE : E ∈ (tr.state y k).fg.tree)
    (hET : ((tr.state y k).fg.σ E.root).Th = E.root)
    (hEh : Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y k).fg.σ E.root).h)
    (hrow : ∃ W ∈ (tr.state y k).fg.tree, ∃ att ∈ W.fgPayload,
      att.val ∈ H (max (Healing.cutZ sp.toParams g) t) ∧
      att.h = ((tr.state y k).fg.σ E.root).h ∧
      att.T = ((tr.state y k).fg.σ E.root).Th) :
    ∃ W ∈ (tr.state y k).fg.tree, ∃ att ∈ W.fgPayload, ∃ d < k,
      tr.SignAt att.val d att ∧ att.val ∈ H t ∧ att.T = E.root ∧
      ∃ r < d, ∃ l O, Healing.Growing.HighOrigin tr H g att.val r l O ∧
        Anc (tr.HonestBlocksAt H) E O := by
  obtain ⟨W, hW, att, ha, hav, hah, haT⟩ := hrow
  have haE := haT.trans hET
  obtain ⟨d, hdk, hs, hvd, _, _, _⟩ := selected_observed_row_entry_of_geometry G S hU hrun
    ht le_rfl htb hle hy hE hW ha haE (hrun.antitone (le_max_right _ _) hav)
  have hdt := hle d hdk
  have hv := hrun.antitone (max_le_max le_rfl hdt) hav
  obtain ⟨r, hrd, l, O, ho, E', hE', hEr, hEO, _⟩ :=
    selected_high_signed_entry_origin_of_geometry G S hp hrun hac hini hz0 hzb hsnap
      hv hs (hdt.trans htb) (hah ▸ hEh) (fun D hD => hdt.trans (hq D hD))
  have hvr := hrun.antitone (hrun.time_mono hrd.le) hvd
  have hr0 := hrun.time_nonneg r
  have hpre : ∀ q < r, tr.time q ≤ tr.time r := fun _ hqr => hrun.time_mono hqr.le
  have he : E' = E := hU.1 ⟨att.val, r, tr.time r, hr0, hpre, hvr, hE'⟩
    ⟨y, k, t, ht, hle, hy, hE⟩ (hEr.trans haE)
  exact ⟨W, hW, att, ha, d, hdk, hs, hrun.antitone (le_max_right _ _) hav,
    haE, r, hrd, l, O, ho, he ▸ hEO⟩

/-- The retained left-entry origin has a strictly older label than the actual vote. -/
theorem selected_left_entry_vote_origin_of_rows_geometry
    {horizon : Time} (G : HeldStoreGeometry horizon tr H)
    (S : SelectedSourceCalls tr H horizon) (hp : Compose.EventPairing labels)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (hU : Coherent (tr.HonestBlocksAt H))
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    (events : Compose.SelectedEventLaws tr H labels) (calendar : Compose.TickCalendar labels)
    {g : Time} {y : Fin sp.n} {k c : Nat}
    (hy : y ∈ H (tr.time k)) (hkb : tr.time k ≤ horizon)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e)
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g (tr.time k))
    {E : AC.Blk sp.n (List (FG.Att sp.n))}
    (hE : E ∈ (tr.state y k).fg.tree)
    (hET : ((tr.state y k).fg.σ E.root).Th = E.root)
    (hEh : Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y k).fg.σ E.root).h)
    (hrow : ∃ W ∈ (tr.state y k).fg.tree, ∃ att ∈ W.fgPayload,
      att.val ∈ H (max (Healing.cutZ sp.toParams g) (tr.time k)) ∧
      att.h = ((tr.state y k).fg.σ E.root).h ∧
      att.T = ((tr.state y k).fg.σ E.root).Th) :
    ∃ v r l O, Healing.Growing.HighOrigin tr H g v r l O ∧ r < k ∧
      l < e.msg.slot ∧ Anc (tr.HonestBlocksAt H) E O := by
  obtain ⟨W, hW, att, ha, d, hdk, hs, hv, _, r, hrd, l, O, ho, hEO⟩ :=
    selected_left_entry_origin_of_rows_geometry G S hp hrun hU hac.localRun hac.vstart
      (hrun.time_nonneg k) hkb (fun q hq => hrun.time_mono hq.le) hy
      hz0 hzb hsnap hq hE hET hEh hrow
  have hl := selected_held_row_origin_label_lt hrun hac hK calendar events hv hy hc
    hW ha hs hdk.le hrd ho
  exact ⟨att.val, r, l, O, ho, hrd.trans hdk, hl, hEO⟩

end Consensus.Goldilocks.Generic
end
