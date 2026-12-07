module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedEventLaws
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Attest
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected late-delivery ordering at the recipient's vote tick -/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload)

variable {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

private theorem joined_before_cast
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e) {q : Nat} (hq : q ≤ k) :
    AC.joined sp ((tr.projAC.upTo (tr.time k)).state y q) (tr.time k) := by
  have hr := (hac.upTo (d := tr.time k) (hac.localRun.time_nonneg k)).localRun
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have hj : AC.joined sp ((tr.projAC.upTo (tr.time k)).post k) (tr.time k) := by
    have hv := (AC.castAt_specU hr.toU hy hc').2.2.1
    unfold AC.joined at hv ⊢
    rw [AC.restartTime_of_castAtU hr.toU hy hc']
    exact hv
  have hrestart := (AC.joined_awakeU sp _ _ _ _ hr.toU y hy k ell hc'.1 hj).2
  unfold AC.joined
  induction q with
  | zero =>
    change ((tr.projAC.upTo (tr.time k)).init y).restartTime ≤ _
    rw [hr.init y hy]
    obtain ⟨m, hm⟩ := hac.vstart y
    rw [hm]
    exact bot_le
  | succ q ih =>
    have hqk : q ≤ k := by omega
    have ih := ih hqk
    rw [Trace.state]
    split_ifs with hn
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.mp hn.2
      have hcall : (tr.projAC.upTo (tr.time k)).CallAt y q ℓ := ⟨hn.1, hℓ⟩
      have he := hr.exec q ℓ hℓ (hn.1 ▸ hy)
      rw [hn.1] at he
      by_cases hR : ℓ.call = .restart
      · have hΦ := (AC.frameIn_of_callAt hr hy hcall).1
        have hs := AC.restart_state sp _ y ((tr.projAC.upTo (tr.time k)).state y q)
          ℓ.frame ((tr.projAC.upTo (tr.time k)).time q) hΦ (hr.time_nonneg q)
        rw [hR] at he
        change AC.acRestart sp y _ _ _ = _ at he
        have hs := hs.2.2.2.2.2.1
        rw [he] at hs
        rw [hs]
        exact WithBot.coe_le_coe.mpr (hrestart q hqk ⟨ℓ, hcall, hR⟩)
      · have hs := AC.step_restartTime y ((tr.projAC.upTo (tr.time k)).state y q)
          ℓ.frame ((tr.projAC.upTo (tr.time k)).time q) ℓ.call hR
        rw [he] at hs
        rw [hs]
        exact ih
    · exact ih

/-- At the late vote time, the recipient's selected tick precedes block acceptance.
Only event provenance, the tick calendar and actual AC execution are used. -/
theorem selected_vote_before_late_delivery
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    (hcal : Compose.TickCalendar labels) (hlaws : Compose.SelectedEventLaws tr H labels)
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e) {i : Nat} {W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hA : tr.AcceptAt y i W) (hik : i < k)
    (ht : tr.time i = sp.ts e.msg.slot + sp.Δ) : False := by
  have hr := (hac.upTo (hrun.time_nonneg k)).localRun
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  set u := sp.ts e.msg.slot + sp.Δ with hu
  have hm0 : 0 ≤ sp.ts e.msg.slot := by simp only [ACParams.ts]; positivity
  have htk : tr.time k = u :=
    le_antisymm (Compose.cast_head_fcRoot hr hac.vstart hy hc').2
      (ht ▸ hrun.time_mono hik.le)
  have hyu : y ∈ H u := htk ▸ hy
  have hslot : sp.slot u = e.msg.slot := AC.slot_of_mem sp _ (by linarith)
    (by simp only [hu, ACParams.ts]; push_cast; linarith)
  have hnstart : u ≠ sp.ts (sp.slot u) := by rw [hslot]; linarith
  obtain ⟨jt, x, due, hgt⟩ := hrun.tick_of_awake y u hyu (by linarith)
    ⟨4 * (e.msg.slot : Int) + 1, by simp only [hu, ACParams.ts]; ring⟩
    (htk ▸ hrun.awake_of_call y k hy ⟨_, Compose.projAC_callAt.mp hc.1⟩)
  have hm : false ∈ Compose.calendarCalls (labels y jt u (.tick x due)) := by
    rw [(Compose.tickCalendar_iff labels).mp hcal y jt u x due]
    simp
  obtain ⟨ellt, hm, hcl⟩ := (Compose.calendarCalls_mem _ false).mp hm
  simp only [Bool.false_eq_true, ↓reduceIte] at hcl
  obtain ⟨o, ho, he⟩ := List.getElem_of_mem hm
  obtain ⟨hct, htt⟩ := Compose.group_cutWith hgt
    (List.getElem?_eq_some_iff.mpr ⟨ho, he⟩)
  have hjti : jt + o < i := by
    by_contra hn
    by_cases hji : jt ≤ i
    · have hlen : i - jt < (labels y jt u (.tick x due)).length := by omega
      have h := (hgt.2.1 (i - jt) hlen).2.2.2.2
      rw [Nat.add_sub_cancel' hji, hA.2] at h
      have hk : (labels y jt u (.tick x due))[i - jt]? = some (.fg (.block W true)) :=
        List.getElem?_eq_some_iff.mpr ⟨hlen, (Option.some.inj h).symm⟩
      rcases hlaws.accepted y jt u (.tick x due) (i - jt) W hyu hgt hk with hp | hs
      · simp [Node.Event.phase] at hp
      · exact hnstart hs
    · have hyi := hrun.antitone (hrun.time_mono hik.le) hy
      obtain ⟨j, tag, hg, hji, hij⟩ := hrun.grouped y i _ hA hyi
      have hlen : i - j < (labels y j (tr.time i) tag).length := by omega
      have h := (hg.2.1 (i - j) hlen).2.2.2.2
      rw [Nat.add_sub_cancel' hji, hA.2] at h
      have hk : (labels y j (tr.time i) tag)[i - j]? = some (.fg (.block W true)) :=
        List.getElem?_eq_some_iff.mpr ⟨hlen, (Option.some.inj h).symm⟩
      rw [ht] at hg hk
      rcases hlaws.accepted y j u tag (i - j) W hyu hg hk with hp | hs
      · have hp' := hrun.phase_order y y j jt u tag (.tick x due) hyu hyu hg hgt
          (by omega) (Or.inl rfl)
        rw [hp] at hp'
        simp only [Node.Event.phase] at hp'
        omega
      · exact hnstart hs
  have hqk : jt + o ≤ k := by omega
  have hct' := (Trace.upTo_callAt_of_le tr.projAC
    (show tr.time (jt + o) ≤ tr.time k by rw [htt, htk])).mpr
    (Compose.projAC_callAt.mpr hct)
  have hjt := joined_before_cast hac hy hc hqk
  have hslotk : sp.slot (tr.time k) = e.msg.slot := htk ▸ hslot
  have hmay : ((tr.projAC.upTo (tr.time k)).state y (jt + o)).mayVote e.msg.slot = true := by
    rw [(AC.trace_mayVote hr hy (jt + o)).trans (AC.trace_mayVote hr hy k).symm]
    exact AC.mayVote_of_castAt hr hy hc'
  have hve : AC.VoteAt (tr.projAC.upTo (tr.time k)) y k e := ⟨ell, hc'⟩
  by_cases hvs : ((tr.projAC.upTo (tr.time k)).state y (jt + o)).votedSlot =
      (e.msg.slot : Int)
  · rcases AC.cast_of_votedSlotU hr.toU hac.vstart hy (jt + o) e.msg.slot hvs with
      ⟨j', hj', e', hv', hes⟩ | hfalse
    · have heq := (AC.one_vote_per_slotU sp _ _ _ _ hr.toU y hy j' k e' e hv' hve hes).1
      omega
    · exact absurd hmay (by rw [hfalse]; decide)
  · have hexec := hr.exec (jt + o) ellt hct'.2 (hct'.1 ▸ hy)
    rw [hct'.1, hcl] at hexec
    have hne := Compose.acOnTick_votes y _ ellt.frame hjt
      (by rw [hslotk]; exact hvs) (by rw [hslotk]; exact hmay)
      (by rw [hslotk]; exact htk.trans hu)
    rw [show (tr.projAC.upTo (tr.time k)).time (jt + o) = tr.time k from
      htt.trans htk.symm] at hexec
    rw [hexec] at hne
    obtain ⟨e', he'⟩ := List.exists_mem_of_ne_nil _ hne
    have hs := (AC.castAt_specU hr.toU hy ⟨hct', he'⟩).2.1
    have heq := (AC.one_vote_per_slotU sp _ _ _ _ hr.toU y hy (jt + o) k e' e
      ⟨ellt, hct', he'⟩ hve (by
        rw [hs]
        change sp.slot (tr.time (jt + o)) = _
        rw [htt, hslot])).1
    omega

end Consensus.Goldilocks.Healing.Growing.KernelProof

end
