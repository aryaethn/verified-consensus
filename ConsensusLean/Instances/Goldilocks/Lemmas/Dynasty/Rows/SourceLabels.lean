module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedVoteCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTickPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Coherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native held-row source labels at a vote

Timing is read from the selected engine groups. Source provenance retains
the actual signing store and the original historical block universe.
-/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
open Compose.Growing

section Timing

variable {sp : AC.ACParams} {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {b : Time}
  {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini}

private theorem vote_restarts
    (facts : SleepyKernel.HistoricalFacts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i s : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) :
    ∀ q ≤ i, tr.projAC.RestartAt y q → tr.time q ≤ sp.ts s := by
  have hr := facts.acRun.upTo (facts.run.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  obtain ⟨_, hslot, hjoin, _⟩ := AC.castAt_specU hr.localRun.toU hy hc'
  have hj : AC.joined sp ((tr.projAC.upTo (tr.time i)).post i) (tr.time i) := by
    unfold AC.joined
    rw [AC.restartTime_of_castAtU hr.localRun.toU hy hc']
    exact hjoin
  intro q hqi hq
  have h := (AC.joined_awakeU sp _ _ _ _ hr.localRun.toU y hy i ℓ hc'.1 hj).2 q hqi
    (ACTrace.upTo_restartAt.mpr ⟨facts.run.time_mono hqi, hq⟩)
  have hsi : sp.slot (tr.time i) = s + 1 := hslot.symm.trans hs
  change tr.time q ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) at h
  simpa only [hsi, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h

private theorem sign_time (facts : SleepyKernel.HistoricalFacts law labels b proposer dg H tr ini)
    {a : FG.Att sp.n} {k c s : Nat} (hav : a.val ∈ H (tr.time k))
    (ha : tr.SignAt a.val k a) (hsl : sp.slot (tr.time c) = s + 1)
    (hck : tr.time c ≤ tr.time k) (hk : tr.time k ≤ sp.ts (s + 1 : Nat) + sp.Δ) :
    (tr.time k = sp.ts s + 4 * sp.Δ ∧ tr.time c = tr.time k) ∨
      tr.time k = sp.ts s + 5 * sp.Δ := by
  obtain ⟨j, x, due, hg, _, _⟩ := facts.eventLaws.signing _ _ _ hav ha
  obtain ⟨q, hq⟩ := facts.run.tick_public _ _ _ hav ⟨x, due, hg.1⟩
  have h4 : sp.ts (s + 1 : Nat) ≤ tr.time c :=
    (AC.ts_le_iff_le_slot sp (facts.run.time_nonneg c) _).mpr (by rw [hsl])
  have hΔ := sp.toParams.hΔ
  have hlow : 4 * (s : Int) + 4 ≤ q := by
    by_contra! h
    have hq' : q + 1 ≤ 4 * (s : Int) + 4 := by omega
    have hm := mul_le_mul_of_nonneg_left hq' hΔ.le
    simp only [AC.ACParams.ts] at h4
    push_cast at h4
    linarith
  have hhigh : q ≤ 4 * (s : Int) + 5 := by
    by_contra! h
    have hq' : 4 * (s : Int) + 6 ≤ q := by omega
    have hm := mul_le_mul_of_nonneg_left hq' hΔ.le
    simp only [AC.ACParams.ts] at hk
    push_cast at hk
    linarith
  rcases (show q = 4 * (s : Int) + 4 ∨ q = 4 * (s : Int) + 5 by omega) with he | he
  · have ht : tr.time k = sp.ts s + 4 * sp.Δ := by
      rw [hq, he]; simp only [AC.ACParams.ts]; ring
    refine Or.inl ⟨ht, le_antisymm hck ?_⟩
    simp only [AC.ACParams.ts] at h4 ht
    push_cast at h4
    linarith
  · right
    rw [hq, he]; simp only [AC.ACParams.ts]; ring

private theorem early_count (facts : SleepyKernel.HistoricalFacts law labels b proposer dg H tr ini)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {k c s : Nat} {z : Fin sp.n}
    {C : (goldilocksNode sp).Blk} {CV : Set (AC.Vote sp.n)}
    (ht : tr.time k = sp.ts (s + 1 : Nat)) (hz : z ∈ H (tr.time c)) (hck : c < k)
    (ho : AC.OptimisticLockAt tr.projAC z c (s + 1) C CV)
    (hf : 2 * (K.committee (s + 1) ∩ (H (tr.time c))ᶜ).ncard < sp.committeeSize)
    (p : Fin sp.n)
    (only_p : ∀ u j ℓ e, j ≤ c → AC.CastAt tr.projAC u j ℓ e →
      tr.time j = sp.ts (s + 1 : Nat) → u = p) :
    ∃ u ∈ H (tr.time c), (∀ v ∈ K.committee (s + 1), v = u) ∧
      ∃ j ≤ c, ∃ e, AC.VoteAt tr.projAC u j e ∧ e.msg.slot = s + 1 := by
  have hr := facts.acRun.upTo (facts.run.time_nonneg c)
  obtain ⟨ℓ, A, hpt, hslot, hsel, _⟩ := ho
  have h34 := AC.optimisticSelect_pass hsel
  rw [hslot] at h34
  change sp.slot (tr.time c) = s + 1 at hslot
  have hct : tr.time c = sp.ts (s + 1 : Nat) := by
    apply le_antisymm ((facts.run.time_mono hck.le).trans ht.le)
    exact (AC.ts_le_iff_le_slot sp (facts.run.time_nonneg c) _).mpr (by rw [hslot])
  have prop : ∀ u ∈ AC.optimisticVoters sp A ℓ.frame (s + 1) C,
      u ∈ H (tr.time c) → u = p ∧
        ∃ j ≤ c, ∃ e, AC.VoteAt tr.projAC u j e ∧ e.msg.slot = s + 1 := by
    rintro u ⟨v, hv, hvu, _⟩ hu
    subst hvu
    obtain ⟨hvs, j, hj, e, hvote, he⟩ := AC.optimisticPoint_pool_voteU hr.toU hz
      ((AC.upTo_optimisticPoint facts.run.time_mono).mpr ⟨le_rfl, hpt⟩) hv hu
    obtain ⟨hjt, hvote⟩ := AC.upTo_voteAt.mp hvote
    obtain ⟨ℓj, hcj⟩ := hvote
    have hes := (congrArg AC.Vote.slot he).trans hvs
    have hsj := (SleepyKernel.castAt_spec_at facts.run facts.acRun
      (facts.run.antitone hjt hu) hcj).2.1.symm.trans hes
    have htj : tr.time j = sp.ts (s + 1 : Nat) :=
      le_antisymm (hjt.trans hct.le)
        ((AC.ts_le_iff_le_slot sp (facts.run.time_nonneg j) _).mpr (by rw [hsj]))
    exact ⟨only_p _ _ _ _ hj hcj htj, j, hj, e, ⟨ℓj, hcj⟩, hes⟩
  have subK : AC.optimisticVoters sp A ℓ.frame (s + 1) C ⊆ K.committee (s + 1) := by
    rintro u ⟨v, hv, rfl, _⟩
    exact hKB.hP.2 z c ℓ A hz hpt (s + 1) v hv
  have sub : AC.optimisticVoters sp A ℓ.frame (s + 1) C ⊆
      (K.committee (s + 1) ∩ (H (tr.time c))ᶜ) ∪ {p} := by
    intro u hu
    by_cases h : u ∈ H (tr.time c)
    · exact Or.inr (prop u hu h).1
    · exact Or.inl ⟨subK hu, h⟩
  have card := (Set.ncard_le_ncard sub (Set.toFinite _)).trans
    ((Set.ncard_union_le _ _).trans (by rw [Set.ncard_singleton]))
  have hsize : sp.committeeSize = 1 := by omega
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero
    (show (AC.optimisticVoters sp A ℓ.frame (s + 1) C).ncard ≠ 0 by omega)
  have huH : u ∈ H (tr.time c) := by
    by_contra h
    have := (Set.ncard_pos (Set.toFinite (K.committee (s + 1) ∩ (H (tr.time c))ᶜ))).2
      ⟨u, subK hu, h⟩
    omega
  obtain ⟨v, hv⟩ := Set.ncard_eq_one.1 ((hKB.hsize (s + 1)).trans hsize)
  have huK := subK hu
  rw [hv, Set.mem_singleton_iff] at huK
  obtain ⟨_, j, hj, e, he, hes⟩ := prop u hu huH
  refine ⟨u, huH, fun w hw => ?_, j, hj, e, he, hes⟩
  rw [hv, Set.mem_singleton_iff] at hw
  exact hw.trans huK.symm

private theorem late_absurd (facts : SleepyKernel.HistoricalFacts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i s : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    {m : Nat} {X : (goldilocksNode sp).Blk} (hm : tr.AcceptAt y m X) (hmi : m < i)
    (ht : tr.time m = sp.ts (s + 1 : Nat) + sp.Δ)
    (first : ∀ j, tr.TickAtWith labels y j (tr.time i) →
      AC.JoinedAt tr.projAC y (tr.time i) →
      (∃ l, tr.projAC.CallAt y j l ∧ l.call = .tick ∧ tr.time j = tr.time i) ∧
      ∀ q < j, tr.time q = tr.time i → ¬ tr.IsCall y q) : False := by
  have hr := facts.acRun.upTo (facts.run.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hti : tr.time i = sp.ts (s + 1 : Nat) + sp.Δ :=
    le_antisymm (hs ▸ (SleepyKernel.cast_head_fcRoot_at facts.run facts.acRun hy hc).2)
      (ht ▸ facts.run.time_mono hmi.le)
  have hsi : sp.slot (tr.time i) = s + 1 :=
    (AC.castAt_specU hr.localRun.toU hy hc').2.1.symm.trans hs
  have hj : AC.JoinedAt tr.projAC y (tr.time i) := by
    intro q hq hqt
    by_cases hqi : q ≤ i
    · have h := vote_restarts facts hy hc hs q hqi hq
      change tr.time q ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1)
      simpa only [hsi, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h
    · obtain ⟨l, hcall, hl⟩ := hq
      have hcall' := (Trace.upTo_callAt_of_le tr.projAC hqt).mpr hcall
      obtain ⟨u, _, hu, _, hbefore⟩ := hr.localRun.sleep_of_restart y hy q l hcall' hl
      have h := hbefore i (by omega) ℓ hc'.1
      change tr.time i < u at h
      change u < tr.time q at hu
      exact (not_lt_of_ge hqt (h.trans hu)).elim
  obtain ⟨j, hg⟩ := facts.run.tick_of_awake y (tr.time i) hy (facts.run.time_nonneg i)
    (by rw [hti]; exact ⟨4 * ((s + 1 : Nat) : Int) + 1,
      by simp only [AC.ACParams.ts]; ring⟩)
    (facts.run.awake_of_call y i hy ⟨_, Compose.projAC_callAt.mp hc.1⟩)
  obtain ⟨⟨l, hjc, hjl, hjt⟩, hfirst⟩ := first j hg hj
  have hjm : j < m := by
    rcases lt_trichotomy j m with h | rfl | h
    · exact h
    · have he := (Compose.projAC_callAt.mp hjc).2.symm.trans hm.2
      cases he
    · exact (hfirst m h (ht.trans hti.symm) ⟨_, hm⟩).elim
  have hjc' := (Trace.upTo_callAt_of_le tr.projAC hjt.le).mpr hjc
  have hjoined := Generic.selected_joined_prestate hr hy
    (fun q hq hqt => hj q (ACTrace.upTo_restartAt.mp hq).2 hqt) j hjt.le
  have hmay : ((tr.projAC.upTo (tr.time i)).state y j).mayVote (s + 1) = true := by
    rw [AC.trace_mayVote hr.localRun hy j,
      ← AC.trace_mayVote hr.localRun hy i, ← hs]
    exact AC.mayVote_of_castAt hr.localRun hy hc'
  by_cases hv : ((tr.projAC.upTo (tr.time i)).state y j).votedSlot = ((s + 1 : Nat) : Int)
  · rcases AC.cast_of_votedSlotU hr.localRun.toU hr.vstart hy j (s + 1) hv with
      ⟨q, hqj, e', hv', hes⟩ | hfalse
    · have := (AC.one_vote_per_slotU sp _ _ _ _ hr.localRun.toU y hy q i e' e hv'
        ⟨ℓ, hc'⟩ (hes.trans hs.symm)).1
      omega
    · exact absurd (hmay.symm.trans hfalse) (by decide)
  have htick : ∃ e', AC.CastAt (tr.projAC.upTo (tr.time i)) y j l e' := by
    have hex := hr.localRun.exec j l hjc'.2 (hjc'.1 ▸ hy)
    rw [hjc'.1, hjl] at hex
    have htime : (tr.projAC.upTo (tr.time i)).time j = tr.time i := hjt
    rw [htime] at hex
    have hdeadline : tr.time i = sp.ts (sp.slot (tr.time i)) + sp.Δ := by rw [hsi, hti]
    have he : (AC.acOnTick sp y ((tr.projAC.upTo (tr.time i)).state y j)
        l.frame (tr.time i)).2 ≠ [] := by
      rw [AC.acOnTick_emissions_eq, ite_eq_left ⟨hjoined, hdeadline⟩]
      unfold AC.tryVote
      dsimp only
      have hlate : ¬ tr.time i < sp.ts (sp.slot (tr.time i)) + sp.Δ :=
        not_lt.mpr hdeadline.ge
      simp only [hlate, false_and, ite_false]
      have hmay' : ((tr.projAC.upTo (tr.time i)).state y j).mayVote
          (sp.slot (tr.time i)) = true := hsi ▸ hmay
      simp only [hmay', ↓reduceIte]
      split_ifs with h
      · rcases h with h | h | h
        · exact (h hjoined).elim
        · exact (hv (h.trans (congrArg (fun n : Nat => (n : Int)) hsi))).elim
        · exact (ne_of_gt h hdeadline).elim
      all_goals simp
    change (AC.acOnTick sp y _ _ _) = _ at hex
    rw [hex] at he
    obtain ⟨e', he'⟩ := List.exists_mem_of_ne_nil _ he
    exact ⟨e', hjc', he'⟩
  obtain ⟨e', he'⟩ := htick
  have hes : e'.msg.slot = e.msg.slot :=
    (AC.castAt_specU hr.localRun.toU hy he').2.1.trans
      ((show sp.slot (tr.time j) = sp.slot (tr.time i) by rw [hjt]).trans
        (AC.castAt_specU hr.localRun.toU hy hc').2.1.symm)
  have := (AC.one_vote_per_slotU sp _ _ _ _ hr.localRun.toU y hy j i e' e
    ⟨l, he'⟩ ⟨ℓ, hc'⟩ hes).1
  omega

end Timing

section Native

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

set_option backward.isDefEq.respectTransparency false in
private theorem early_vote_selected
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))) :
    let tr := projectedTrace S epochOf rho hn
    let labels := Simulation.nativeEventLabels S epochOf rho hn tr proposer dg
    ∀ {y u : Fin (Fintype.card V)} {k j g s : Nat} {x : Nat} {due : Bool},
      tr.InGroupWith labels y g k ((S.params (pubOf E) hn).ts s) (.tick x due) →
      j ≤ k → ∀ {ℓ e}, AC.CastAt tr.projAC u j ℓ e →
      tr.time j = (S.params (pubOf E) hn).ts s →
      u ∈ (rho.sel (.proposer s) : Finset (Fin (Fintype.card V))) := by
  dsimp only
  intro y u k j g s x due hg hjk ℓ e hc ht
  obtain ⟨g', tag, hg'⟩ := Simulation.projectedTrace_grouped S epochOf rho hn hv proposer dg
    (Compose.projAC_callAt.mp hc.1)
  rw [ht] at hg'
  have hp : (S.params (pubOf E) hn).toParams.IsPublic
      ((S.params (pubOf E) hn).ts s) :=
    ⟨4 * (s : Int), by simp only [AC.ACParams.ts]; ring⟩
  have hphase : tag.phase ≤ 1 := by
    rcases lt_or_ge g' g with h | h
    · exact Simulation.nativeTrace_phase_order S epochOf rho hn _
        (projectedTrace_node S epochOf rho hn)
        (projectedTrace_time S epochOf rho hn)
        (Simulation.projectedTrace_event S epochOf rho hn)
        (projectedTrace_pos S epochOf rho hn)
        (projectedTrace_label S epochOf rho hn) proposer dg hv hp hg'.1 hg.1 h
    · have hsame : g' = g := by
        have hstart := hg'.2.1
        have hend := hg.2.2
        have hid := (hg.1.2.1 (g' - g) (by omega)).2.2.1
        rw [Nat.add_sub_cancel' h] at hid
        have hb := (hg'.1.2.2 g hid.symm).1
        omega
      subst g'
      obtain ⟨a, off, ea, ha, hga, _, hpa, hla⟩ :=
        Simulation.nativeTrace_group_phase S epochOf rho hn _
        (projectedTrace_node S epochOf rho hn)
        (projectedTrace_time S epochOf rho hn)
        (Simulation.projectedTrace_event S epochOf rho hn)
        (projectedTrace_pos S epochOf rho hn)
        (projectedTrace_label S epochOf rho hn) proposer dg hv hp hg.1
      obtain ⟨a', off', ea', ha', hga', _, hpa', hla'⟩ :=
        Simulation.nativeTrace_group_phase S epochOf rho hn _
        (projectedTrace_node S epochOf rho hn)
        (projectedTrace_time S epochOf rho hn)
        (Simulation.projectedTrace_event S epochOf rho hn)
        (projectedTrace_pos S epochOf rho hn)
        (projectedTrace_label S epochOf rho hn) proposer dg hv hp hg'.1
      have hle : a ≤ a' := by
        by_contra! h
        have hm := Simulation.nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
        rw [Simulation.nativeCutMap_succ] at hm
        omega
      have hge : a' ≤ a := by
        by_contra! h
        have hm := Simulation.nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
        rw [Simulation.nativeCutMap_succ] at hm
        omega
      obtain rfl : a = a' := Nat.le_antisymm hle hge
      cases ha.symm.trans ha'
      rw [← hpa', hpa]
      exact le_rfl
  have hc' := hc
  rw [projectedTrace_projAC] at hc'
  obtain ⟨_, _, _, _, hsel, _, _⟩ :=
    Simulation.nativeACTrace_slot_vote_in_early_group S epochOf rho hn hv proposer dg hc'
      (by rw [Simulation.nativeACTrace_time_eq, ← projectedTrace_time]; exact ht)
      hg' hphase
  exact hsel

set_option backward.isDefEq.respectTransparency false in
theorem no_optimistic
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    (law) (b : Time) (H : Time → Set (Fin (Fintype.card V))) (ini)
    (facts : SleepyKernel.HistoricalFacts law
      (Simulation.nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg)
      b proposer dg H (projectedTrace S epochOf rho hn) ini)
    (K : AC.CommitteeDict (Fintype.card V))
    (hKB : CommitteeFacts (projectedTrace S epochOf rho hn) H K) :
    let tr := projectedTrace S epochOf rho hn
    ∀ {y i s ℓ e}, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ℓ e →
      e.msg.slot = s + 1 →
    ∀ {m X}, tr.AcceptAt y m X → m < i →
    ∀ {a : FG.Att (Fintype.card V)} {k}, a.val ∈ H (tr.time k) →
      tr.SignAt a.val k a → k < m →
    ∀ {z c C CV}, z ∈ H (tr.time c) → c < k →
      AC.OptimisticLockAt tr.projAC z c (s + 1) C CV →
      2 * (K.committee (s + 1) ∩ (H (tr.time c))ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize → False := by
  dsimp only
  intro y i s ℓ e hy hc hs m X hm hmi a k hav ha hkm z c C CV hz hck ho hf
  obtain ⟨_, _, _, hslot, _, _⟩ := id ho
  change (S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time c) = s + 1 at hslot
  rcases sign_time facts hav ha hslot (facts.run.time_mono hck.le)
      ((facts.run.time_mono hkm.le).trans ((facts.run.time_mono hmi.le).trans
        (by rw [← hs]; exact (SleepyKernel.cast_head_fcRoot_at facts.run facts.acRun hy hc).2)))
      with ⟨ht, _⟩ | ht
  · have ht' : (projectedTrace S epochOf rho hn).time k = (S.params (pubOf E) hn).ts (s + 1 :
      Nat) := by
      rw [ht]; simp only [AC.ACParams.ts]; push_cast; ring
    obtain ⟨g, x, due, hg, _, _⟩ := facts.eventLaws.signing _ _ _ hav ha
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp
      (Simulation.proposer_selection_card S epochOf rho hn hv (s + 1))
    obtain ⟨u, hu, hall, j, hj, e', hv', hes⟩ := early_count facts hKB ht' hz hck ho hf p
      (by
        intro u j ℓj ej hjc hcj htj
        have hsel := early_vote_selected S epochOf rho hn hv proposer dg
          (ht' ▸ hg) (hjc.trans hck.le) hcj htj
        rwa [hp, Finset.mem_singleton] at hsel)
    have hyK : y ∈ K.committee (s + 1) := by
      rw [← hs]
      exact (hKB.hGate _ (facts.run.time_nonneg i) y hy i
        (fun q hq => facts.run.time_mono hq.le) _).1
          (SleepyKernel.mayVote_of_castAt_at facts.run facts.acRun hy hc)
    obtain rfl : u = y := (hall y hyK).symm
    obtain ⟨ℓj, hcj⟩ := hv'
    have := (SleepyKernel.one_vote_per_slot_at facts.run facts.acRun
      (hVoteAt_iff.2 ⟨facts.run.antitone (facts.run.time_mono (hj.trans (by omega))) hu, ℓj, hcj⟩)
      (hVoteAt_iff.2 ⟨hy, ℓ, hc⟩) (hes.trans hs.symm)).1
    omega
  · apply late_absurd facts hy hc hs hm hmi
      (show (projectedTrace S epochOf rho hn).time m = (S.params (pubOf E) hn).ts (s + 1 : Nat) +
        (S.params (pubOf E) hn).Δ from by
        have he : (projectedTrace S epochOf rho hn).time k =
            (S.params (pubOf E) hn).ts (s + 1 : Nat) + (S.params (pubOf E) hn).Δ := by
          rw [ht]; simp only [AC.ACParams.ts]; push_cast; ring
        exact le_antisymm ((facts.run.time_mono hmi.le).trans
          (by rw [← hs]; exact (SleepyKernel.cast_head_fcRoot_at facts.run facts.acRun hy hc).2))
          (he ▸ facts.run.time_mono hkm.le))
    intro j hg hj
    rw [projectedTrace_projAC] at hj
    obtain ⟨x, due, hg⟩ := hg
    exact Simulation.projectedTrace_tick_first_call S epochOf rho hn hv proposer dg hg hj

set_option backward.isDefEq.respectTransparency false in
/-- An origin observed before the signing of a row held at an honest slot-`s + 1`
vote has a label at most `s`, given the slot-`s + 1` committee bound over the
first `2Δ` of that slot. -/
theorem native_vote_origin_label_le
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    (law) (b : Time) (H : Time → Set (Fin (Fintype.card V))) (ini)
    (facts : SleepyKernel.HistoricalFacts law
      (Simulation.nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg)
      b proposer dg H (projectedTrace S epochOf rho hn) ini)
    (K : AC.CommitteeDict (Fintype.card V))
    (hKB : CommitteeFacts (projectedTrace S epochOf rho hn) H K) :
    let tr := projectedTrace S epochOf rho hn
    ∀ {y i s ℓ e}, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ℓ e →
      e.msg.slot = s + 1 → tr.time i ≤ b →
      (∀ d, (S.params (pubOf E) hn).ts (s + 1 : Nat) ≤ d → d ≤ b →
        d ≤ (S.params (pubOf E) hn).ts (s + 1 : Nat) + 2 * (S.params (pubOf E) hn).Δ →
        2 * (K.committee (s + 1) ∩ (H d)ᶜ).ncard < (K.committee (s + 1)).ncard) →
    ∀ {m X}, tr.AcceptAt y m X → m < i →
    ∀ {a : FG.Att (Fintype.card V)} {k}, a.val ∈ H (tr.time k) →
      tr.SignAt a.val k a → k < m →
    ∀ {C l}, OriginBefore tr H C l k → l ≤ s := by
  dsimp only
  intro y i s ℓ e hy hc hs hib hBK m X hm hmi a k hav ha hkm C l ho
  obtain ⟨z, c, CV, hck, hz, hRO⟩ := originBefore_iff.1 ho
  have hci : c < i := by omega
  have hti := (SleepyKernel.cast_head_fcRoot_at facts.run facts.acRun hy hc).2
  rw [hs] at hti
  have hmono := facts.run.time_mono hci.le
  have hΔ := (S.params (pubOf E) hn).toParams.hΔ
  by_contra hl
  have hle : (s : Int) + 1 ≤ (l : Int) := by exact_mod_cast Nat.lt_of_not_le hl
  rcases hRO with ⟨ℓR, ⟨_, _, htR, _⟩, _⟩ | hO
  · change (projectedTrace S epochOf rho hn).time c =
      (S.params (pubOf E) hn).ts l + 6 * (S.params (pubOf E) hn).Δ at htR
    have hmul := mul_le_mul_of_nonneg_left hle hΔ.le
    simp only [AC.ACParams.ts] at htR hti
    push_cast at hti
    linarith
  · obtain ⟨_, _, _, hslot, _, _⟩ := id hO
    change (S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time c) = l at hslot
    have ht0 : (S.params (pubOf E) hn).ts l ≤ (projectedTrace S epochOf rho hn).time c :=
      (AC.ts_le_iff_le_slot _ (facts.run.time_nonneg c) l).mpr (by rw [hslot])
    by_cases he : l = s + 1
    · rw [he] at ht0 hO
      have ht2 : (projectedTrace S epochOf rho hn).time c ≤
          (S.params (pubOf E) hn).ts (s + 1 : Nat) + 2 * (S.params (pubOf E) hn).Δ := by
        linarith
      have hf := hBK _ ht0 (hmono.trans hib) ht2
      rw [hKB.hsize] at hf
      exact no_optimistic S epochOf rho hn hv proposer dg law b H ini facts K hKB
        hy hc hs hm hmi hav ha hkm hz hck hO hf
    · have hle2 : (s : Int) + 2 ≤ (l : Int) := by omega
      have hmul := mul_le_mul_of_nonneg_left hle2 hΔ.le
      simp only [AC.ACParams.ts] at ht0 hti
      push_cast at hti
      linarith

set_option backward.isDefEq.respectTransparency false in
/-- A row held at an honest vote retains its actual signing store and source.
The source is genesis or below an origin whose label precedes the vote slot. -/
theorem native_vote_row_source
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    (law) (b : Time) (H : Time → Set (Fin (Fintype.card V))) (ini)
    (facts : SleepyKernel.Facts law
      (Simulation.nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg)
      b proposer dg H (projectedTrace S epochOf rho hn) ini)
    (K : AC.CommitteeDict (Fintype.card V))
    (hKB : CommitteeFacts (projectedTrace S epochOf rho hn) H K)
    (hBK : ∀ (s : Nat) (d : Time), 0 ≤ s →
      (S.params (pubOf E) hn).ts s ≤ d → d ≤ b →
      d ≤ (S.params (pubOf E) hn).ts s + 2 * (S.params (pubOf E) hn).Δ →
      2 * (K.committee s ∩ (H d)ᶜ).ncard < (K.committee s).ncard) :
    let tr := projectedTrace S epochOf rho hn
    ∀ {y i s ℓ e}, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ℓ e →
      e.msg.slot = s + 1 → tr.time i ≤ b →
    ∀ {X}, X ∈ (tr.state y i).fg.tree → ∀ {a : FG.Att (Fintype.card V)},
      a ∈ X.fgPayload → a.val ∈ H (tr.time i) →
      ∃ k < i, ∃ D E', D ∈ (tr.state a.val k).fg.tree ∧
        E' ∈ (tr.state a.val k).fg.tree ∧ E'.root = a.T ∧
        (tr.state a.val k).fg.Anc E' D ∧
        ((tr.state a.val k).fg.σ E'.root).h = ((tr.state a.val k).fg.σ D.root).h ∧
        ((tr.state a.val k).fg.σ D.root).Th = a.T ∧
        (D.root = (S.params (pubOf E) hn).genesisRoot ∨
          ∃ C j, OriginBefore tr H C j i ∧ j ≤ s ∧ Anc (tr.HonestBlocksAt H) D C) := by
  dsimp only
  intro y i s ℓ e hy hc hs hib X hX a ha hav
  have hi : ∀ q < i, (projectedTrace S epochOf rho hn).time q ≤
      (projectedTrace S epochOf rho hn).time i := fun q hq => facts.run.time_mono hq.le
  have hX' : X ∈ (((projectedTrace S epochOf rho hn).upTo
      ((projectedTrace S epochOf rho hn).time i)).state y i).fg.tree := by
    rw [Trace.upTo_state _ y hi]; exact hX
  rcases Compose.tree_casesWith (facts.run.upTo (facts.run.time_nonneg i)).toLocalRun hy hX' with
      rfl | ⟨m, hmi, hm⟩
  · cases ha
  obtain ⟨_, hm⟩ := (Trace.upTo_callAt _).mp hm
  have hym := facts.run.antitone (hi m hmi) hy
  have havm := facts.run.antitone (hi m hmi) hav
  obtain ⟨k, hkm, hk⟩ := facts.run.att_unforgeable y m a hym
    (Or.inr ⟨X, ⟨true, hm⟩, ha⟩) havm
  have hki : k < i := hkm.trans hmi
  obtain ⟨D, E', hD, hE, hr, hED, hh, _, hT, ho⟩ :=
    SleepyKernel.signed_source_entry facts (facts.run.time_nonneg i) hib (hi k hki) hav hk
  refine ⟨k, hki, D, E', hD, hE, hr, hED, hh, hT, ho.imp_right ?_⟩
  rintro ⟨C, j, hC, hDC⟩
  have hj := native_vote_origin_label_le S epochOf rho hn hv proposer dg law b H ini
      facts.historical
    K hKB hy hc hs hib (fun d h₁ h₂ h₃ => hBK (s + 1) d (Nat.zero_le _) h₁ h₂ h₃)
    hm hmi (facts.run.antitone (hi k hki) hav) hk hkm hC
  obtain ⟨z, q, CV, hqk, hz, hO⟩ := originBefore_iff.1 hC
  exact ⟨C, j, originBefore_iff.2 ⟨z, q, CV, hqk.trans hki, hz, hO⟩, hj, hDC⟩

set_option backward.isDefEq.respectTransparency false in
/-- The native source-label supplier for the frozen vote-frame kernel.
The named target may be read in another store; the source remains `D`. -/
theorem native_vote_frame_sources
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    (law) (b : Time) (H : Time → Set (Fin (Fintype.card V))) (ini)
    (facts : SleepyKernel.Facts law
      (Simulation.nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg)
      b proposer dg H (projectedTrace S epochOf rho hn) ini)
    (K : AC.CommitteeDict (Fintype.card V))
    (hKB : CommitteeFacts (projectedTrace S epochOf rho hn) H K)
    (hBK : ∀ (s : Nat) (d : Time), 0 ≤ s →
      (S.params (pubOf E) hn).ts s ≤ d → d ≤ b →
      d ≤ (S.params (pubOf E) hn).ts s + 2 * (S.params (pubOf E) hn).Δ →
      2 * (K.committee s ∩ (H d)ᶜ).ncard < (K.committee s).ncard) :
    let tr := projectedTrace S epochOf rho hn
    ∀ {y i s ℓ e}, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ℓ e →
      e.msg.slot = s + 1 → tr.time i ≤ b →
    ∀ Z ∈ (tr.state y i).fg.tree, ∀ a ∈ Z.fgPayload, a.val ∈ H (tr.time i) →
    ∀ B ∈ (tr.state y i).fg.tree, B.root = a.T →
      ∃ D ∈ tr.HonestBlocksAt H, Anc (tr.HonestBlocksAt H) B D ∧
        (D.root = (S.params (pubOf E) hn).genesisRoot ∨
          ∃ C j, OriginBefore tr H C j i ∧ j ≤ s ∧ Anc (tr.HonestBlocksAt H) D C) := by
  dsimp only
  intro y i s ℓ e hy hc hs hib Z hZ a ha hav B hB hBr
  obtain ⟨k, hki, D, B', hD, hB', hr, hBD, _, _, ho⟩ :=
    native_vote_row_source S epochOf rho hn hv proposer dg law b H ini facts K hKB hBK
      hy hc hs hib hZ ha hav
  have hit : ∀ q < i, (projectedTrace S epochOf rho hn).time q ≤
      (projectedTrace S epochOf rho hn).time i := fun q hq => facts.run.time_mono hq.le
  have hkt : ∀ q < k, (projectedTrace S epochOf rho hn).time q ≤
      (projectedTrace S epochOf rho hn).time i := fun q hq => hit q (hq.trans hki)
  have hDU : D ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt H :=
    ⟨a.val, k, _, facts.run.time_nonneg i, hkt, hav, hD⟩
  obtain rfl : B' = B := facts.coherent.1
    ⟨a.val, k, _, facts.run.time_nonneg i, hkt, hav, hB'⟩
    ⟨y, i, _, facts.run.time_nonneg i, hit, hy, hB⟩ (hr.trans hBr.symm)
  exact ⟨D, hDU, hBD.mono (fun _ h =>
    ⟨a.val, k, _, facts.run.time_nonneg i, hkt, hav, h⟩), ho⟩

set_option backward.isDefEq.respectTransparency false in
/-- Historically authenticated rows retain a source below an origin preceding
the vote slot, even if the signer has since been compromised. -/
theorem native_historical_vote_frame_sources
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    (law) (b : Time) (H : Time → Set (Fin (Fintype.card V))) (ini)
    (facts : SleepyKernel.HistoricalFacts law
      (Simulation.nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg)
      b proposer dg H (projectedTrace S epochOf rho hn) ini)
    (K : AC.CommitteeDict (Fintype.card V))
    (hKB : CommitteeFacts (projectedTrace S epochOf rho hn) H K)
    (hBK : ∀ (s : Nat) (d : Time), 0 ≤ s →
      (S.params (pubOf E) hn).ts s ≤ d → d ≤ b →
      d ≤ (S.params (pubOf E) hn).ts s + 2 * (S.params (pubOf E) hn).Δ →
      2 * (K.committee s ∩ (H d)ᶜ).ncard < (K.committee s).ncard) :
    let tr := projectedTrace S epochOf rho hn
    ∀ {y i s ℓ e}, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ℓ e →
      e.msg.slot = s + 1 → tr.time i ≤ b →
    ∀ Z ∈ (tr.state y i).fg.tree, ∀ a ∈ Z.fgPayload,
      (∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j)) →
    ∀ B ∈ (tr.state y i).fg.tree, B.root = a.T →
      ∃ D ∈ tr.HonestBlocksAt H, Anc (tr.HonestBlocksAt H) B D ∧
        (D.root = (S.params (pubOf E) hn).genesisRoot ∨
          ∃ C j, OriginBefore tr H C j i ∧ j ≤ s ∧ Anc (tr.HonestBlocksAt H) D C) := by
  dsimp only
  intro y i s ℓ e hy hc hs hib Z hZ a ha ⟨j, hji, hsig, hjH⟩ B hB hBr
  let tr := projectedTrace S epochOf rho hn
  have hit : ∀ q < i, tr.time q ≤ tr.time i := fun q hq => facts.run.time_mono hq.le
  have hZ' : Z ∈ ((tr.upTo (tr.time i)).state y i).fg.tree := by
    rw [Trace.upTo_state _ y hit]
    exact hZ
  rcases Compose.tree_casesWith (facts.run.upTo (facts.run.time_nonneg i)).toLocalRun hy hZ' with
      rfl | ⟨m, hmi, hm⟩
  · cases ha
  obtain ⟨_, hm⟩ := (Trace.upTo_callAt _).mp hm
  have preSigned : ∃ k < m, tr.SignAt a.val k a ∧ a.val ∈ H (tr.time k) := by
    by_cases hjm : j < m
    · exact ⟨j, hjm, hsig, hjH⟩
    · have hmj : m ≤ j := Nat.le_of_not_gt hjm
      have hym := facts.run.antitone (hit m hmi) hy
      have havm := facts.run.antitone (facts.run.time_mono hmj) hjH
      obtain ⟨k, hkm, hk⟩ := facts.run.att_unforgeable y m a hym
        (Or.inr ⟨Z, ⟨true, hm⟩, ha⟩) havm
      exact ⟨k, hkm, hk, facts.run.antitone (facts.run.time_mono hkm.le) havm⟩
  obtain ⟨k, hkm, hk, hkH⟩ := preSigned
  have hki : k < i := hkm.trans hmi
  obtain ⟨D, B', hD, hB', hr, hBD, _, _, _, ho⟩ :=
    SleepyKernel.Historical.signed_source_entry facts ((hit k hki).trans hib) hkH hk
  have hkprefix : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => facts.run.time_mono hq.le
  have hDU : D ∈ tr.HonestBlocksAt H :=
    ⟨a.val, k, tr.time k, facts.run.time_nonneg k, hkprefix, hkH, hD⟩
  have hB'U : B' ∈ tr.HonestBlocksAt H :=
    ⟨a.val, k, tr.time k, facts.run.time_nonneg k, hkprefix, hkH, hB'⟩
  obtain rfl : B' = B := facts.coherent.1 hB'U
    ⟨y, i, tr.time i, facts.run.time_nonneg i, hit, hy, hB⟩ (hr.trans hBr.symm)
  refine ⟨D, hDU, hBD.mono (fun _ h =>
    ⟨a.val, k, tr.time k, facts.run.time_nonneg k, hkprefix, hkH, h⟩), ho.imp_right ?_⟩
  rintro ⟨C, l, hC, hDC⟩
  have hl := native_vote_origin_label_le S epochOf rho hn hv proposer dg law b H ini facts K hKB
    hy hc hs hib (fun d h₁ h₂ h₃ => hBK (s + 1) d (Nat.zero_le _) h₁ h₂ h₃)
    hm hmi hkH hk hkm hC
  obtain ⟨z, q, CV, hqk, hz, hO⟩ := originBefore_iff.1 hC
  exact ⟨C, l, originBefore_iff.2 ⟨z, q, CV, hqk.trans hki, hz, hO⟩, hl, hDC⟩

end Native

end Consensus.Goldilocks.Dynasty
end
