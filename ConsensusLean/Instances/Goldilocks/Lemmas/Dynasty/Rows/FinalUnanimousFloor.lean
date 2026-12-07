module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSync
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeHealthyPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedOriginSupport
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # High origins below a unanimous slot at the final query

Every bounded high origin written before the slot after a unanimous slot `u` is below the
unanimous head: an older label through a surviving slot-`u` voter (R2), the label `u` through an
actual honest supporter of its raw write. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- Some honest member of the slot-`u` committee votes at slot `u` by `ts u + Δ`. -/
private theorem final_honest_slot_vote (Q : FinalQueryAt S A V cfg M) {u : Nat}
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hub : Q.params.ts u + Q.params.Δ ≤ Q.deadline) :
    ∃ w j e, Q.run.2.key w ∉ Q.run.2.faultyAt (Q.trace.time j) ∧
      AC.VoteAt Q.trace.projAC w j e ∧ e.msg.slot = u ∧
      Q.trace.time j ≤ Q.params.ts u + Q.params.Δ := by
  classical
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  have hg0 := AC.gbar_nonneg Q.gst
  have hd0 : 0 ≤ Q.params.ts u + Q.params.Δ := by linarith
  obtain ⟨hhor, hnet, hboot, hawake, hf, hcs, hnr, -⟩ := final_native_regime Q hub
  have hS := Simulation.projectedTrace_healthyBaseUpTo S policy Q.run.2 Q.hn Q.valid
    Q.noCollision hnet hd0 hhor hboot
    (fun y hy t hgt htd => hawake y t (fun h => hy (Q.run.2.faultyAt_mono htd h)) hgt
      htd)
    (hf _ hd0 le_rfl) (hcs _ hd0 le_rfl)
  have hvotes := AC.honest_votes_in_slot_before hS hgu le_rfl (by
    intro x hx r hr hrest
    obtain ⟨hrd, hrest⟩ := ACTrace.upTo_restartAt.mp hrest
    have hle : Q.trace.time r ≤ AC.gbar Q.gst :=
      hnr x r (fun h => hx (Q.run.2.faultyAt_mono hrd h)) hrest hrd
    change Q.trace.time r ≤ Q.params.ts ((u : Int) - 1)
    rw [AC.ts_sub_one]
    linarith)
  -- an honest member of the slot-`u` committee
  have hcnt := hcs _ hd0 le_rfl u (by linarith) (by linarith)
  have hsize := voteK_ncard S policy Q.run.2 Q.hn Q.valid u
  obtain ⟨hpos, -⟩ := final_cutZ_snapshot Q
  have hex : ∃ w, w ∈ (voteK S policy Q.run.2).committee u ∧
      Q.run.2.key w ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ) := by
    by_contra hn
    push Not at hn
    have hsub : (voteK S policy Q.run.2).committee u ⊆
        (voteK S policy Q.run.2).committee u ∩
          {y | Q.run.2.key y ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ)}ᶜ :=
      fun w hw => ⟨hw, fun h => h (hn w hw)⟩
    have hle : ((voteK S policy Q.run.2).committee u).ncard ≤
        ((voteK S policy Q.run.2).committee u ∩
          {y | Q.run.2.key y ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ)}ᶜ).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hcnt' : 2 * ((voteK S policy Q.run.2).committee u ∩
        {y | Q.run.2.key y ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ)}ᶜ).ncard <
        Q.params.committeeSize := hcnt
    have hsize' : ((voteK S policy Q.run.2).committee u).ncard = Q.params.committeeSize :=
      hsize
    have hpos' : 0 < Q.params.committeeSize := hpos
    omega
  obtain ⟨w, hwK, hw⟩ := hex
  obtain ⟨j, e, hv, hes, hjt⟩ := hvotes w hw hwK
  obtain ⟨hjd, hv⟩ := AC.upTo_voteAt.mp hv
  exact ⟨w, j, e, fun h => hw (Q.run.2.faultyAt_mono hjd h), hv, hes, hjd⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every bounded high origin written before slot `u + 1` is below the head of a
unanimous honest slot `u`: an older label through a surviving slot-`u` voter (R2), the label
`u` through an actual honest supporter of its raw fast-lock write. -/
theorem final_high_origin_below_unanimous (Q : FinalQueryAt S A V cfg M) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} {P : Blk Q.params}
    (hP : P ∈ Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hub : Q.params.ts u + Q.params.Δ ≤ Q.deadline)
    {x : Fin (Fintype.card V)} {r m : Nat} {B : Blk Q.params}
    (ho : Healing.Growing.HighOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x r m B)
    (ht : Q.trace.time r < Q.params.ts (u + 1 : Nat)) (hrb : Q.trace.time r ≤ Q.deadline) :
    Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B P := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac.localRun.coherent
  have G : Generic.HeldStoreGeometry Q.deadline Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  obtain ⟨hpos, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  have hx : Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r) :=
    hrun.antitone (le_max_right _ _) ho.1
  obtain ⟨ell, D, CV, hcall, hfl, hBD⟩ := Generic.selected_highOrigin_raw_head_at G src hrun
    ho hrb
  -- the vote head of an honest slot-`u` vote extending `X` is `P`
  have below : ∀ {X : Blk Q.params} z q e,
      Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time q) → Q.trace.time q ≤ Q.deadline →
      AC.VoteAt Q.trace.projAC z q e → e.msg.slot = u →
      AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg X →
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) X P := by
    rintro X z q e hz hqb hv hes ⟨Hd, hHd, he, hXH⟩
    obtain rfl : Hd = P := hU.1 hHd hP (he.trans (hun z q e hz hv hqb hes))
    exact hXH
  have hstart : Q.params.ts m ≤ Q.trace.time r := by
    rcases hfl with ⟨ell', C, hu, _⟩ | ⟨ell', A', _, hs, _⟩
    · have htime : Q.trace.time r = Q.params.ts m + 6 * Q.params.Δ := hu.2.2.1
      linarith
    · exact (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg r) (m : Int)).mpr
        (by exact_mod_cast (show Q.params.slot (Q.trace.time r) = m from hs).ge)
  have hmu : m ≤ u := by
    have := (AC.ts_lt_iff Q.params).mp (hstart.trans_lt ht)
    omega
  rcases lt_or_eq_of_le hmu with hmu | rfl
  · obtain ⟨w, j, e, hw, hv, hes, hjt⟩ := final_honest_slot_vote Q hgu hub
    obtain ⟨ellv, hcast⟩ := id hv
    exact below w j e hw (hjt.trans hub) hv hes
      ((final_high_origin_votes_of_cover Q hcover).1 j (hjt.trans hub) x r m B ho hrb w ellv e
        hw hcast (by omega))
  · -- the unanimous label: an honest supporter of the raw write
    refine hBD.trans ?_
    obtain ⟨-, hnet, -, hawake, -, -, -, -⟩ := final_native_regime Q (le_refl Q.deadline)
    obtain ⟨-, -, -, -, -, hcs, -, -⟩ := final_native_regime Q hrb
    have hsync := Simulation.nativeACTrace_syncACAt S policy Q.run.2 Q.hn Q.valid
      Q.noCollision hnet
    rw [← projectedTrace_projAC] at hsync
    have hsyncD := projectedTrace_syncACAt_window S policy Q.run.2 Q.hn Q.valid _ hsync
      (lo := Q.gst) (hi := Q.deadline) le_rfl
    have hK := native_committeeFacts S policy Q.run.2 Q.hn Q.valid Q.noCollision
    have hf := hcs _ (hrun.time_nonneg r) le_rfl m (by linarith) hstart
    have hcut := Generic.selected_origin_cutZ_le_label_geometry G src hrun hac hpos ho hrb
      hz0 hzd hsnap
    rcases hfl with ⟨ell', C, hupd, hC, hD, _⟩ | hop
    · have hcu := (Trace.upTo_callAt Q.trace.projAC).mpr (And.intro le_rfl hupd.1)
      have hDC := (AC.deepest_mem hD).1.1.2.2.mono
        (AC.frameIn_of_callAt (hac.upTo (hrun.time_nonneg r)).localRun hx hcu).2
      obtain ⟨z, q, e, hz, hqb, hv, hes, he⟩ := Generic.selected_result_supporter hrun
        (Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn Q.valid _ _ _) hac
        hawake hsyncD hK hcut hx hrb hf ⟨ell', hupd, hC, rfl⟩ hDC
      exact below z q e hz hqb hv hes he
    · obtain ⟨z, q, e, hz, hqb, hv, hes, he⟩ := Generic.selected_optimistic_supporter_geometry
        src hrun hac hK hpos hx hrb hf hop
      exact below z q e hz hqb hv hes he

end Consensus.Goldilocks.Dynasty.FinalProgress
end
