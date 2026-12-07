module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWarmParent
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalClientInputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Compatibility
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteHeads
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Warm-parent ancestry from early-call propagation -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- The final query's horizon-charged population bound `β = 1/3` bounds the
faults at every cut up to the horizon. -/
private theorem final_fault_fraction (Q : FinalQueryAt S A V cfg M) {t : Time}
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
private theorem final_mem_voteK_iff_selected (Q : FinalQueryAt S A V cfg M) (r : Nat)
    (x : Fin (Fintype.card V)) :
    x ∈ (voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2).committee r ↔
      Q.run.2.key x ∈ (Model.sysExternal _ (compiled (AsChainShape.goldilocks S
        (fun n => (cfg.policies M n).toFGPolicy))) V).selected Q.run.1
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
  have hrole : (Model.protoOf (compiled (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy))) Q.run.1).participationRole (Q.params.ts r) =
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
/-- The final query's horizon-charged committee bound `βK = 1/2` bounds the
faulty members of each vote committee selected after GST at every cut up to
the horizon. -/
private theorem final_committee_fraction (Q : FinalQueryAt S A V cfg M) {t : Time}
    (ht : t ≤ Q.run.2.horizon) {r : Nat} (hg : AC.gbar Q.gst ≤ Q.params.ts r)
    (hrt : Q.params.ts r ≤ t) :
    2 * ((voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2).committee r ∩
      {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}ᶜ).ncard < Q.params.committeeSize := by
  classical
  let Sel := (Model.sysExternal _ (compiled (AsChainShape.goldilocks S
    (fun n => (cfg.policies M n).toFGPolicy))) V).selected Q.run.1
      (Q.run.2.key, Q.run.2.sel) (Q.params.ts r)
  have hmem := final_mem_voteK_iff_selected Q r
  have hK : (voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2).committee r =
      Q.run.2.key ⁻¹' (↑Sel : Set V) := by
    ext x
    exact hmem x
  have hrange : (↑Sel : Set V) ⊆ Set.range Q.run.2.key := by
    simp [Q.run.2.key.surjective.range_eq]
  have hsize := voteK_ncard S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid r
  rw [hK, Set.ncard_preimage_of_injective_subset_range Q.run.2.key.injective hrange,
    Set.ncard_coe_finset] at hsize
  have hpos := S.committeeSize_pos (Model.pubOf Q.run.1) Q.hn
  have hne : Sel.Nonempty := Finset.card_pos.mp (hsize ▸ hpos)
  have hlt := Q.healthy.2.2.2 (Q.params.ts r) hg (hrt.trans ht) hne
  change ((Q.run.2.faultyAt Q.run.2.horizon ∩ Sel).card : ℚ) < 1 / 2 * Sel.card at hlt
  have hle : ((voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2).committee r ∩
      {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}ᶜ).ncard ≤
      (Q.run.2.faultyAt Q.run.2.horizon ∩ Sel).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn Q.run.2.key ?_ Q.run.2.key.injective.injOn
      (Finset.finite_toSet _)
    rintro y ⟨hy, hyt⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hyt
    rw [hK] at hy
    rw [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_coe]
    exact ⟨Q.run.2.faultyAt_mono ht hyt, hy⟩
  have hnat : 2 * (Q.run.2.faultyAt Q.run.2.horizon ∩ Sel).card < Sel.card := by
    exact_mod_cast (show (2 : ℚ) * (Q.run.2.faultyAt Q.run.2.horizon ∩ Sel).card <
      Sel.card by linarith)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) (hsize ▸ hnat)

set_option backward.isDefEq.respectTransparency false in
/-- The final query's native receiving services propagate a warm honest
proposal `B` at slot `u` to a later honest proposal's held parent. The deadline
tick of `B`'s proposer supplies the early viable call, and warm unanimity makes
every honest slot-`(u + 1)` vote extend `B`. Health supplies the fault and
vote-committee bounds up to `hi ≤ Q.deadline` and excludes in-horizon restarts
after GST. The frame window and the warm proposal stay inputs. -/
theorem final_warm_parent_of_early_call (Q : FinalQueryAt S A V cfg M)
    {lo hi : Time} {m s₀ u x : Nat} {top : Prop} {J B X : Blk Q.params}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) lo hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u)
    (hls : lo ≤ Q.params.ts s₀) (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {qB aB : Nat}
    (hoB : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z qB aB B)
    (hta : Q.trace.time aB = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    (hux : u + 2 ≤ x) {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (ht : Q.trace.time (q + 1) = Q.params.ts x) (hcut : Q.trace.time (q + 1) ≤ hi) :
    let st := ((Simulation.nativeTrace S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn).state p (q + 1)).fg
    ∀ pr, X.parent = some pr →
      ∃ P ∈ st.toStore.tree, P.root = pr ∧ B ∈ st.toStore.tree ∧ st.toStore.Anc B P := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  let facts := selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget
  have hΔ := Q.params.toParams.hΔ
  have crossing := selectedCrossingFacts S policy Q.run.2 Q.hn H facts
    (by funext y i pair q root j
        exact propext (selectedQuorumFacts_counted_iff S (cfg.policies M) Q.run
          Q.hn Q.valid Q.noCollision Q.observationBudget y i pair q root j))
  have hnet : Q.run.2.log.PSync Q.run.2.point Q.gst :=
    (Model.sysOf_delivers_iff Q.run.2 _ _ _).mp Q.healthy.1
  have hawakeAt : ∀ y t, Q.run.2.key y ∉ Q.run.2.faultyAt t → AC.gbar Q.gst ≤ t →
      t ≤ Q.deadline → Q.trace.awake y t := by
    intro y t hy hgt htd
    rw [projectedTrace_awake, Simulation.nativeTrace_awake_iff]
    have htb := htd.trans Q.deadline_bounded
    exact ⟨Q.healthy.2.1.2 _ t hgt htb hy, (le_max_right Q.gst 0).trans hgt, htb⟩
  have hhorizonAt : ∀ b, b ≤ Q.deadline →
      ∀ horizon ∈ Q.trace.observationHorizon, b ≤ horizon := by
    intro b hb horizon hh
    have heq := congrArg (fun tr => tr.observationHorizon)
      (projectedTrace_projAC S policy Q.run.2 Q.hn)
    have hhor : Q.trace.observationHorizon = some Q.run.2.horizon := by
      simpa only [RunTrace.projAC, Simulation.nativeACTrace_observationHorizon_eq] using heq
    rw [hhor] at hh
    exact Option.some.inj (Option.mem_def.mp hh) ▸ hb.trans Q.deadline_bounded
  have hnrAt : ∀ b, b ≤ Q.deadline → ∀ y j,
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      Q.trace.RestartAt y j → Q.trace.time j ≤ b →
      Q.trace.time j ≤ AC.gbar Q.gst := by
    intro b hb y j hy hr hj
    refine le_of_not_gt fun hlt => ?_
    have hyt : ∀ t, t ≤ Q.trace.time j → Q.run.2.key y ∉ Q.run.2.faultyAt t :=
      fun t ht hfa => hy (Q.run.2.faultyAt_mono ht hfa)
    have awake : ∀ t, AC.gbar Q.gst ≤ t → t ≤ Q.trace.time j → Q.trace.awake y t :=
      fun t hgt ht => hawakeAt y t (hyt t ht) hgt (ht.trans (hj.trans hb))
    obtain ⟨u₀, hu₀, hu, hs, hprior⟩ := Simulation.projectedTrace_sleep_of_restart S policy
      Q.run.2 Q.hn Q.valid hr
    have hug : u₀ < AC.gbar Q.gst := lt_of_not_ge fun h => hs (awake u₀ h hu.le)
    obtain ⟨k, ⟨l, hk, _⟩, huk, hkg⟩ := Simulation.projectedTrace_restart_at_wake S policy
      Q.run.2 Q.hn Q.valid (hyt _ hlt.le) hu₀ hug hs (awake _ le_rfl hlt.le)
    rcases lt_or_ge k j with hkj | hjk
    · exact absurd (hprior k hkj ⟨_, hk⟩) (not_lt.mpr huk.le)
    · have := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid hjk
      linarith
  have hnr : ∀ y j, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      Q.trace.projAC.RestartAt y j → Q.trace.time j ≤ hi →
      Q.trace.time j ≤ AC.gbar Q.gst :=
    fun y j hy hr hj => hnrAt hi hdl y j hy (Compose.projAC_restartAt.mp hr) hj
  have hN : Q.params.ts x ≤ hi := ht ▸ hcut
  have hu1x : Q.params.ts (u + 1 : Nat) ≤ Q.params.ts x :=
    (AC.ts_le_iff Q.params).mpr (by omega)
  have hk := Q.params.two_le_k
  have hsu : s₀ ≤ u := by omega
  have hsu' : Q.params.ts s₀ ≤ Q.params.ts u := (AC.ts_le_iff Q.params).mpr (by omega)
  have hg : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u := hm.trans hsu'
  have hnext : Q.params.ts (u + 1 : Nat) = Q.params.ts u + 4 * Q.params.Δ := by
    simp only [AC.ACParams.ts]
    push_cast
    ring
  have hUi : Q.params.ts u + Q.params.Δ ≤ hi := by linarith
  have hUd := hUi.trans hdl
  have hgu : AC.gbar Q.gst ≤ Q.params.ts u := by linarith
  obtain ⟨w, a, ellw, D, hw, hal, hau, hat, ha, hvi, hBD⟩ :=
    Simulation.projectedTrace_warm_early_viable_call S policy Q.run.2 Q.hn Q.valid
      Q.noCollision facts crossing (win.mono hls hUi) (hhorizonAt _ hUd)
      (fun _ _ hy _ _ _ _ _ _ hc => final_counted_budget_at Q hy hc hUd) hnet
      (hnrAt _ hUd) hgu hsu hBs hoB hta hz
      (hawakeAt z _ hz (by linarith) hUd)
  have hlo : lo ≤ Q.params.ts (u + 1 : Nat) := by linarith
  have hf : ∀ t, 0 ≤ t → t ≤ hi → 3 * ({y | Q.run.2.key y ∉ Q.run.2.faultyAt t}ᶜ :
      Set (Fin (Fintype.card V))).ncard ≤ Fintype.card V - 1 :=
    fun _ _ hti => final_fault_fraction Q (hti.trans (hdl.trans Q.deadline_bounded))
  have hcs : ∀ t, 0 ≤ t → t ≤ hi → ∀ r : Nat,
      AC.gbar Q.gst ≤ Q.params.ts r → Q.params.ts r ≤ t →
      2 * ((voteK S policy Q.run.2).committee r ∩
        {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}ᶜ).ncard < Q.params.committeeSize :=
    fun _ _ hti _ hgr hrt =>
      final_committee_fraction Q (hti.trans (hdl.trans Q.deadline_bounded)) hgr hrt
  have hboot : ∀ v t, max Q.gst 0 ≤ t → t ≤ Q.run.2.horizon →
      t ≤ max Q.gst 0 + Q.run.1.ΔAC - 1 → v ∉ Q.run.2.faultyAt t →
      Q.run.1.awake v t = true :=
    fun v t hgt htb _ hv => Q.healthy.2.1.2 v t hgt htb hv
  have hawake : ∀ y t, Q.run.2.key y ∉ Q.run.2.faultyAt t → AC.gbar Q.gst ≤ t → t ≤ hi →
      Q.trace.awake y t :=
    fun y t hy hgt hti => hawakeAt y t hy hgt (hti.trans hdl)
  have hbudget : ∀ y j, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      lo ≤ Q.trace.time j → Q.trace.time j ≤ hi →
      ∀ pair votes root k, facts.Counted y j pair votes root k → facts.LiveBudget pair hi :=
    fun _ _ hy _ _ _ _ _ _ hc => final_counted_budget_at Q hy hc hdl
  have hU1 : Q.params.ts (u + 1 : Nat) + Q.params.Δ ≤ hi := by
    have : Q.params.ts (u + 2 : Nat) ≤ Q.params.ts x := (AC.ts_le_iff Q.params).mpr (by omega)
    have h2 : Q.params.ts (u + 2 : Nat) = Q.params.ts (u + 1 : Nat) + 4 * Q.params.Δ := by
      simp only [AC.ACParams.ts]
      push_cast
      ring
    linarith
  have hbase := Simulation.projectedTrace_warm_next_votes_extend S policy Q.run.2 Q.hn
    Q.valid Q.noCollision facts crossing (win.mono hls hU1) (hhorizonAt _ (hU1.trans hdl))
    (fun _ _ hy _ _ _ _ _ _ hc => final_counted_budget_at Q hy hc (hU1.trans hdl)) hnet
    (hdl.trans Q.deadline_bounded) hboot hawake hf hcs hnr hm hwarm hU1 hBs hoB hta hdes hz
  have hlater := Simulation.projectedTrace_later_heads_of_early_call S policy Q.run.2 Q.hn
    Q.valid Q.noCollision hnet (hdl.trans Q.deadline_bounded) hboot hawake hf hcs hnr
    facts crossing
    (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid Q.noCollision)
    (fun _ _ _ _ hy hc => final_attest_input Q hy hc) win
    (heldStoreGeometry S policy Q.run.2 Q.hn hi Q.valid Q.noCollision) (hhorizonAt hi hdl)
    hbudget hg hN hlo hBD hw (hls.trans (hsu'.trans hal)) (hau.trans hUi) ha hat hvi hbase
  apply final_warm_parent_ancestry Q hpX ho ht
  intro ell d pay hc hcall hd
  obtain ⟨_, _, _, _, _, _, htime, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time q) := by
    rw [htime, ht]
    intro hfa
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hfa
  exact (hlater x (by omega) le_rfl).2 hux p q ell hp hc hcall (htime.trans ht)
    (htime.le.trans hcut) d pay hd

end Consensus.Goldilocks.Dynasty.FinalProgress
end
