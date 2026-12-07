module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFGRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The final query's native regime up to a cutoff -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- The final query's horizon-charged population bound `β = 1/3` bounds the
faults at every cut up to the horizon. -/
private theorem final_fault_fraction (Q : HealthyQueryAt S A V cfg M cap) {t : Time}
    (ht : t ≤ Q.run.2.horizon) :
    3 * ({y | Q.run.2.key y ∉ Q.run.2.faultyAt t}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
      Fintype.card V - 1 := by
  have hpop := Q.healthy.2.1.1
  change ((Q.run.2.faultyAt Q.run.2.horizon).card : ℚ) < 1 / 3 * Fintype.card V at hpop
  have heq : ({y | Q.run.2.key y ∉ Q.run.2.faultyAt t}ᶜ : Set (Fin (Fintype.card V))) =
      Q.run.2.key ⁻¹' (↑(Q.run.2.faultyAt t) : Set V) := by
    ext y
    simp
  rw [heq, Set.ncard_preimage_of_injective_subset_range Q.run.2.key.injective
    (by simp [Q.run.2.key.surjective.range_eq]), Set.ncard_coe_finset]
  have hcard := Finset.card_le_card (Q.run.2.faultyAt_mono ht)
  have hnat : 3 * (Q.run.2.faultyAt Q.run.2.horizon).card < Fintype.card V := by
    exact_mod_cast (show (3 : ℚ) * (Q.run.2.faultyAt Q.run.2.horizon).card <
      Fintype.card V by linarith)
  omega

set_option backward.isDefEq.respectTransparency false in
/-- The vote committee of slot `r` is the external selection at the slot start. -/
private theorem final_mem_voteK_iff_selected (Q : HealthyQueryAt S A V cfg M cap) (r : Nat)
    (x : Fin (Fintype.card V)) :
    x ∈ (voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2).committee r ↔
      Q.run.2.key x ∈ (Model.sysExternal _ (compiled (Shape.unweighted (AsChainShape.goldilocks S
        (fun n => (cfg.policies M n).toFGPolicy)))) V).selected Q.run.1
          (Q.run.2.key, Q.run.2.sel) (Q.params.ts r) := by
  have ht : (0 : Time) ≤ Q.params.ts r := by
    simp only [AC.ACParams.ts]
    have := Q.params.toParams.hΔ
    positivity
  have hslot : (Q.params.ts r / (4 * Q.params.Δ)).toNat = r := by
    have h := AC.slot_eq Q.params ht
    have hs : Q.params.slot (Q.params.ts r) = r :=
      AC.slot_of_mem Q.params r le_rfl (by
        simp only [AC.ACParams.ts]; push_cast; linarith [Q.params.toParams.hΔ])
    omega
  have hrole : (Model.protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)))) Q.run.1).participationRole (Q.params.ts r) =
      S.vote.participationKind.map (fun k => ShapeRole.duty r k) := by
    conv_rhs => rw [← hslot]
    rfl
  rw [← NodeAsChainShape.CanonicalTrace.mem_runCommittee_iff_selected Q.run.2,
    NodeAsChainShape.CanonicalTrace.runCommittee_eq, hrole]
  rw [(voteK S _ Q.run.2).bindsSel_iff Q.run.2 S.vote.voteRole |>.1
    (voteK_bindsSel S _ Q.run.2)]
  unfold VoteBinding.voteRole
  rcases S.vote.participationKind with _ | k
  · simp only [Option.map_none, Finset.mem_univ, iff_true]
    exact (Finset.ext_iff.1 (NodeAsChainShape.CanonicalTrace.selValid_poll Q.run.2
      Q.valid.selValid rfl) x).2 (Finset.mem_univ x)
  · rfl

set_option backward.isDefEq.respectTransparency false in
/-- The vote committee of slot `r` is the run committee at the slot start. -/
theorem final_voteK_eq_runCommittee (Q : HealthyQueryAt S A V cfg M cap) (r : Nat) :
    (voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2).committee r =
      ↑(NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2 (Q.params.ts r)) := by
  ext x
  rw [final_mem_voteK_iff_selected, Finset.mem_coe,
    NodeAsChainShape.CanonicalTrace.mem_runCommittee_iff_selected]

/-- The final query's horizon-charged committee bound `βK = 1/2` bounds the
faulty members of each nonempty run committee selected from GST onward,
against the faults at any cut up to the horizon. -/
theorem final_runCommittee_fraction (Q : HealthyQueryAt S A V cfg M cap) {t d : Time}
    (hg : AC.gbar Q.gst ≤ t) (ht : t ≤ Q.run.2.horizon) (hd : d ≤ Q.run.2.horizon)
    (hne : (NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2 t).Nonempty) :
    2 * ((↑(NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2 t) :
      Set (Fin (Fintype.card V))) ∩ {y | Q.run.2.key y ∉ Q.run.2.faultyAt d}ᶜ).ncard <
      (NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2 t).card := by
  classical
  let Sel := (Model.sysExternal _ (compiled (Shape.unweighted (AsChainShape.goldilocks S
    (fun n => (cfg.policies M n).toFGPolicy)))) V).selected Q.run.1
      (Q.run.2.key, Q.run.2.sel) t
  have hK : (↑(NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2 t) :
      Set (Fin (Fintype.card V))) = Q.run.2.key ⁻¹' (↑Sel : Set V) := by
    ext x
    exact NodeAsChainShape.CanonicalTrace.mem_runCommittee_iff_selected Q.run.2 t x
  have hrange : (↑Sel : Set V) ⊆ Set.range Q.run.2.key := by
    simp [Q.run.2.key.surjective.range_eq]
  have hcard : (NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2 t).card = Sel.card := by
    rw [← Set.ncard_coe_finset, hK,
      Set.ncard_preimage_of_injective_subset_range Q.run.2.key.injective hrange,
      Set.ncard_coe_finset]
  have hSel : Sel.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hne)
  have hlt := Q.healthy.2.2.2 t hg ht hSel
  change ((Q.run.2.faultyAt Q.run.2.horizon ∩ Sel).card : ℚ) < 1 / 2 * Sel.card at hlt
  have hle : ((↑(NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2 t) :
      Set (Fin (Fintype.card V))) ∩ {y | Q.run.2.key y ∉ Q.run.2.faultyAt d}ᶜ).ncard ≤
      (Q.run.2.faultyAt Q.run.2.horizon ∩ Sel).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn Q.run.2.key ?_ Q.run.2.key.injective.injOn
      (Finset.finite_toSet _)
    rintro y ⟨hy, hyt⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hyt
    rw [hK] at hy
    rw [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_coe]
    exact ⟨Q.run.2.faultyAt_mono hd hyt, hy⟩
  have hnat : 2 * (Q.run.2.faultyAt Q.run.2.horizon ∩ Sel).card < Sel.card := by
    exact_mod_cast (show (2 : ℚ) * (Q.run.2.faultyAt Q.run.2.horizon ∩ Sel).card <
      Sel.card by linarith)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) (hcard ▸ hnat)

/-- The final query's horizon-charged committee bound `βK = 1/2` bounds the
faulty members of each vote committee selected after GST at every cut up to
the horizon. -/
private theorem final_committee_fraction (Q : HealthyQueryAt S A V cfg M cap) {t : Time}
    (ht : t ≤ Q.run.2.horizon) {r : Nat} (hg : AC.gbar Q.gst ≤ Q.params.ts r)
    (hrt : Q.params.ts r ≤ t) :
    2 * ((voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2).committee r ∩
      {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}ᶜ).ncard < Q.params.committeeSize := by
  have hsize := voteK_ncard S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid r
  rw [final_voteK_eq_runCommittee Q r, Set.ncard_coe_finset] at hsize
  have hpos := S.committeeSize_pos (Model.pubOf Q.run.1) Q.hn
  rw [final_voteK_eq_runCommittee Q r, ← hsize]
  exact final_runCommittee_fraction Q hg (hrt.trans ht) ht
    (Finset.card_pos.mp (hsize ▸ hpos))

set_option backward.isDefEq.respectTransparency false in
/-- The final query's native regime up to any cutoff `hi ≤ Q.deadline`, in the
shapes the native receiving services consume: partial synchrony from `Q.gst`,
bootstrap and post-GST wakefulness, the population and vote-committee fault
bounds, no honest restart after `gbar Q.gst`, and the observation horizon. -/
theorem final_native_regime (Q : HealthyQueryAt S A V cfg M cap) {hi : Time}
    (hdl : hi ≤ Q.deadline) :
    hi ≤ Q.run.2.horizon ∧
    Q.run.2.log.PSync Q.run.2.point Q.gst ∧
    (∀ v t, max Q.gst 0 ≤ t → t ≤ Q.run.2.horizon →
      t ≤ max Q.gst 0 + Q.run.1.ΔAC - 1 → v ∉ Q.run.2.faultyAt t →
      Q.run.1.awake v t = true) ∧
    (∀ y t, Q.run.2.key y ∉ Q.run.2.faultyAt t → AC.gbar Q.gst ≤ t → t ≤ hi →
      Q.trace.awake y t) ∧
    (∀ t, 0 ≤ t → t ≤ hi →
      3 * ({y | Q.run.2.key y ∉ Q.run.2.faultyAt t}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1) ∧
    (∀ t, 0 ≤ t → t ≤ hi → ∀ r : Nat,
      AC.gbar Q.gst ≤ Q.params.ts r → Q.params.ts r ≤ t →
      2 * ((voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2).committee r ∩
        {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}ᶜ).ncard < Q.params.committeeSize) ∧
    (∀ y j, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      Q.trace.projAC.RestartAt y j → Q.trace.time j ≤ hi →
      Q.trace.time j ≤ AC.gbar Q.gst) ∧
    (∀ horizon ∈ Q.trace.observationHorizon, hi ≤ horizon) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hb := hdl.trans Q.deadline_bounded
  have hawake : ∀ y t, Q.run.2.key y ∉ Q.run.2.faultyAt t → AC.gbar Q.gst ≤ t →
      t ≤ hi → Q.trace.awake y t := by
    intro y t hy hgt hti
    rw [projectedTrace_awake, Simulation.nativeTrace_awake_iff]
    have htb := hti.trans hb
    exact ⟨Q.healthy.2.1.2 _ t hgt htb hy, (le_max_right Q.gst 0).trans hgt, htb⟩
  refine ⟨hb, (Model.sysOf_delivers_iff Q.run.2 _ _ _).mp Q.healthy.1,
    fun v t hgt htb _ hv => Q.healthy.2.1.2 v t hgt htb hv, hawake,
    fun _ _ hti => final_fault_fraction Q (hti.trans hb),
    fun _ _ hti _ hgr hrt => final_committee_fraction Q (hti.trans hb) hgr hrt, ?_, ?_⟩
  · intro y j hy hr hj
    refine le_of_not_gt fun hlt => ?_
    have hyt : ∀ t, t ≤ Q.trace.time j → Q.run.2.key y ∉ Q.run.2.faultyAt t :=
      fun t ht hfa => hy (Q.run.2.faultyAt_mono ht hfa)
    have awake : ∀ t, AC.gbar Q.gst ≤ t → t ≤ Q.trace.time j → Q.trace.awake y t :=
      fun t hgt ht => hawake y t (hyt t ht) hgt (ht.trans hj)
    obtain ⟨u₀, hu₀, hu, hs, hprior⟩ := Simulation.projectedTrace_sleep_of_restart S policy
      Q.run.2 Q.hn Q.valid (Compose.projAC_restartAt.mp hr)
    have hug : u₀ < AC.gbar Q.gst := lt_of_not_ge fun h => hs (awake u₀ h hu.le)
    obtain ⟨k, ⟨l, hk, _⟩, huk, _⟩ := Simulation.projectedTrace_restart_at_wake S policy
      Q.run.2 Q.hn Q.valid (hyt _ hlt.le) hu₀ hug hs (awake _ le_rfl hlt.le)
    rcases lt_or_ge k j with hkj | hjk
    · exact absurd (hprior k hkj ⟨_, hk⟩) (not_lt.mpr huk.le)
    · have := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid hjk
      linarith
  · intro horizon hh
    have heq := congrArg (fun tr => tr.observationHorizon)
      (projectedTrace_projAC S policy Q.run.2 Q.hn)
    have hhor : Q.trace.observationHorizon = some Q.run.2.horizon := by
      simpa only [RunTrace.projAC, Simulation.nativeACTrace_observationHorizon_eq] using heq
    rw [hhor] at hh
    exact Option.some.inj (Option.mem_def.mp hh) ▸ hb

end Consensus.Goldilocks.Dynasty.FinalProgress
end
