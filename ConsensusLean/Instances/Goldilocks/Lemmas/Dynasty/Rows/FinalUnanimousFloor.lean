module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHealedVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSync
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeHealthyPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedOriginSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ResetVoterFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SelectedEventLaws
import ConsensusLean.Lemmas.Problem.Valset.Basic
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
/-- A bounded honest result (with `D` below its block) or optimistic write of label `u`, after
`c_z`, is below the head of a unanimous honest slot `u`: an actual honest supporter of the write
votes at slot `u` by the deadline, and its head is the unanimous head. -/
private theorem final_same_slot_below_unanimous (Q : FinalQueryAt S A V cfg M)
    {u : Nat} {P : Blk Q.params} (hP : P ∈ (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})))
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = P.root)
    {x : Fin (Fintype.card V)} {r : Nat} {D : Blk Q.params}
    (hx : Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r))
    (hrb : Q.trace.time r ≤ Q.deadline)
    (hcut : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u)
    (hsrc : (∃ C CV, AC.ResultAt Q.trace.projAC x r u C CV ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) D C) ∨
      ∃ CV, AC.OptimisticLockAt Q.trace.projAC x r u D CV) :
    Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) D P := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac.localRun.coherent
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  obtain ⟨hpos, -⟩ := final_cutZ_snapshot Q
  have below : ∀ {X : Blk Q.params} z q e,
      Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time q) → Q.trace.time q ≤ Q.deadline →
      AC.VoteAt Q.trace.projAC z q e → e.msg.slot = u →
      AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg X →
          Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) X P := by
    rintro X z q e hz hqb hv hes ⟨Hd, hHd, he, hXH⟩
    obtain rfl : Hd = P := hU.1 hHd hP (he.trans (hun z q e hz hv hqb hes))
    exact hXH
  have hstart : Q.params.ts u ≤ Q.trace.time r := by
    rcases hsrc with ⟨C, CV, ⟨ell, hu, -⟩, -⟩ | ⟨CV, ell, A', -, hs, -⟩
    · have htime : Q.trace.time r = Q.params.ts u + 6 * Q.params.Δ := hu.2.2.1
      linarith
    · exact (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg r) (u : Int)).mpr
        (by exact_mod_cast (show Q.params.slot (Q.trace.time r) = u from hs).ge)
  obtain ⟨-, hnet, -, hawake, -, -, -, -⟩ := final_native_regime Q (le_refl Q.deadline)
  obtain ⟨-, -, -, -, -, hcs, -, -⟩ := final_native_regime Q hrb
  have hsync := Simulation.nativeACTrace_syncACAt S policy Q.run.2 Q.hn Q.valid
    Q.noCollision hnet
  rw [← projectedTrace_projAC] at hsync
  have hsyncD := projectedTrace_syncACAt_window S policy Q.run.2 Q.hn Q.valid _ hsync
    (lo := Q.gst) (hi := Q.deadline) le_rfl
  have hK := native_committeeFacts S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have hf := hcs _ (hrun.time_nonneg r) le_rfl u (Healing.gbar_le_of_cutZ_le Q.params hcut)
    hstart
  rcases hsrc with ⟨C, CV, hres, hDC⟩ | ⟨CV, hop⟩
  · obtain ⟨z, q, e, hz, hqb, hv, hes, he⟩ := Generic.selected_result_supporter hrun
      (Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn Q.valid _ _ _) hac
      hawake hsyncD hK hcut hx hrb hf hres hDC
    exact below z q e hz hqb hv hes he
  · obtain ⟨z, q, e, hz, hqb, hv, hes, he⟩ := Generic.selected_optimistic_supporter_geometry
      src hrun hac hK hpos hx hrb hf hop
    exact below z q e hz hqb hv hes he

set_option backward.isDefEq.respectTransparency false in
/-- An honest fast or slow lock write of block `D` is an optimistic write of `D`, or a result
whose block is above `D`. -/
private theorem final_lock_same_slot_source (Q : FinalQueryAt S A V cfg M)
    {x : Fin (Fintype.card V)} {r u : Nat} {D : Blk Q.params}
    (hx : Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r))
    (hlock : (∃ CV, AC.FastLockAt Q.trace.projAC x r u D CV) ∨
      AC.SlowLockAt Q.trace.projAC x r u D) :
    (∃ C CV, AC.ResultAt Q.trace.projAC x r u C CV ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) D C) ∨
      ∃ CV, AC.OptimisticLockAt Q.trace.projAC x r u D CV := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have result : ∀ ell C, AC.UpdateAt Q.trace.projAC x r u ell →
      AC.getConfirmation Q.params (Q.trace.projAC.state x r) ell.frame u = some C →
      D ∈ AC.confirmationPath Q.params ell.frame C →
      (∃ C CV, AC.ResultAt Q.trace.projAC x r u C CV ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) D C) := by
    intro ell C hupd hC hD
    have hcu := (Trace.upTo_callAt Q.trace.projAC).mpr (And.intro le_rfl hupd.1)
    exact ⟨C, _, ⟨ell, hupd, hC, rfl⟩, hD.2.2.mono
      (AC.frameIn_of_callAt (hac.upTo (hrun.time_nonneg r)).localRun hx hcu).2⟩
  rcases hlock with ⟨CV, ⟨ell, C, hupd, hC, hD, -⟩ | hop⟩ | ⟨ell, C, hupd, hC, hD⟩
  · exact Or.inl (result ell C hupd hC (AC.deepest_mem hD).1.1)
  · exact Or.inr ⟨CV, hop⟩
  · exact Or.inl (result ell C hupd hC (AC.deepest_mem hD).1.1)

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
    exact hBD.trans (final_same_slot_below_unanimous Q hP hun hx hrb
      (Generic.selected_origin_cutZ_le_label_geometry G src hrun hac hpos ho hrb hz0 hzd hsnap)
      (final_lock_same_slot_source Q hx (Or.inl ⟨CV, hfl⟩)))


set_option backward.isDefEq.respectTransparency false in
/-- In quarantine or under the high-source cover, a member of the healed family of the reset
`a` with a label below `u + 1` is below the head of a unanimous honest slot `u`: an older label by
the deadline-scoped healed votes against a surviving slot-`u` voter, the label `u` through an
actual honest supporter of its write, after `c_z` by the reset seed. -/
theorem final_healed_below_unanimous (Q : FinalQueryAt S A V cfg M) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    (ha : Healing.Growing.IsReset Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a) (had : a ≤ Q.deadline)
    {u : Nat} {P : Blk Q.params} (hP : P ∈ (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})))
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hub : Q.params.ts u + Q.params.Δ ≤ Q.deadline)
    {C : Blk Q.params} {s : Nat}
    (hC : Compose.Growing.HealedOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
      (Healing.Growing.healedLockFloor Q.params a)
      (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline)
    (hs : s < u + 1) :
    Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C P := by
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
  have pairing := Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn Q.trace
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
  obtain ⟨hpos, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  have ha0 : 0 ≤ a := by
    obtain ⟨⟨_, k, _, _, _, _, hk⟩, _⟩ := ha
    exact hk ▸ hrun.time_nonneg k
  have hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a := by
    intro D hD
    rcases hcover with hq | hc
    · linarith [hq D hD]
    · have hdr := hc.drain_le D hD
      have hD0 : (0 : Time) ≤ 4 * D * Q.params.Δ := by positivity
      linarith [Healing.lt_drainTime (sp := Q.params) ha0]
  rcases Nat.lt_or_ge s u with hsu | hsu
  · -- an older label: healed votes against a surviving slot-`u` voter
    obtain ⟨w, j, e, hw, hv, hes, hjt⟩ := final_honest_slot_vote Q hgu hub
    obtain ⟨Hd, hHd, he, hCH⟩ := final_healed_votes_of_cover Q hz0 hzd hsnap ha had hqa
      (final_reset_slot_floor Q ha had hqa) hcover hC w j e
      (Compose.Growing.hVoteAt_iff.2 ⟨hw, hv⟩) (hjt.trans hub) (by omega)
    obtain rfl : Hd = P := hU.1 hHd hP (he.trans (hun w j e hw hv (hjt.trans hub) hes))
    exact hCH
  have hsu : s = u := by omega
  subst hsu
  -- the reset seed places `c_z` before every floor label
  obtain ⟨x₀, r₀, m₀, S₀, hS, hr₀a, hm₀⟩ := Generic.selected_reset_seed_of_geometry G src
    pairing hrun hac.localRun hac.vstart hz0 hzd hsnap ha had hqa
  have hcutS := Generic.selected_origin_cutZ_le_label_geometry G src hrun hac hpos hS
    (hr₀a.trans had) hz0 hzd hsnap
  have hfl : Healing.Growing.healedLockFloor Q.params a =
      Q.params.slot a + 3 + Q.params.k + 2 := by
    change Healing.cleanLabel Q.params a + Q.params.k + 2 = _
    rw [Healing.cleanLabel_eq]
  have hfo : Healing.Growing.healedOriginFloor Q.params a =
      Healing.Growing.healedLockFloor Q.params a + Q.params.k - 1 := rfl
  have hm₀' : m₀ ≤ Q.params.slot a := hm₀
  have hk2 := Q.params.two_le_k
  have hcut : Healing.Growing.healedLockFloor Q.params a ≤ s →
      Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts s := fun h =>
    hcutS.trans ((AC.ts_le_iff Q.params).mpr (by omega))
  rcases Compose.Growing.healedOrigin_iff.1 hC with ⟨hrO, horig⟩ | ⟨hrL, hlock⟩ |
      ⟨x, i, hib, ho⟩
  · obtain ⟨x, i, CV, hx, hib, hres | hop⟩ := Compose.Growing.originWithin_iff.1 horig
    · exact final_same_slot_below_unanimous Q hP hun hx hib (hcut (by omega))
        (Or.inl ⟨C, CV, hres, .refl⟩)
    · exact final_same_slot_below_unanimous Q hP hun hx hib (hcut (by omega))
        (Or.inr ⟨CV, hop⟩)
  · obtain ⟨x, i, hx, hib, hl⟩ := Compose.Growing.lockWithin_iff.1 hlock
    exact final_same_slot_below_unanimous Q hP hun hx hib (hcut hrL)
      (final_lock_same_slot_source Q hx hl)
  · have hx : Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time i) :=
      hrun.antitone (le_max_right _ _) ho.1
    obtain ⟨ell, D, CV, -, hflk, hCD⟩ := Generic.selected_highOrigin_raw_head_at G src hrun
      ho hib
    exact hCD.trans (final_same_slot_below_unanimous Q hP hun hx hib
      (Generic.selected_origin_cutZ_le_label_geometry G src hrun hac hpos ho hib hz0 hzd hsnap)
      (final_lock_same_slot_source Q hx (Or.inl ⟨CV, hflk⟩)))

set_option backward.isDefEq.respectTransparency false in
/-- Every high origin written before an honest slot-`u + 1` cast, with a label below `u + 1`,
is below the head of a unanimous honest slot `u`, by `final_high_origin_below_unanimous`: the
write is before `ts (u + 1)`, as the cast is by `ts (u + 1) + Δ`. -/
private theorem final_unanimous_origin_bound (Q : FinalQueryAt S A V cfg M) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} {P : Blk Q.params} (hP : P ∈ (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})))
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    {y : Fin (Fintype.card V)} {k : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hkb : Q.trace.time k ≤ Q.deadline)
    {ell : ACLabel (goldilocksNode Q.params)}
    {e : AC.Em Q.params (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt Q.trace.projAC y k ell e) (hes : e.msg.slot = u + 1) :
    Q.params.ts u + Q.params.Δ ≤ Q.deadline ∧
    ∀ v r l O, Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst v r l O → r < k →
      l < e.msg.slot → Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O P := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  have hR := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hrun := hR.toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hrk := (hac.upTo (hrun.time_nonneg k)).localRun
  have hsk : e.msg.slot = Q.params.slot (Q.trace.time k) := (AC.castAt_specU hrk.toU hy hc').2.1
  have hkt : Q.trace.time k ≤ Q.params.ts e.msg.slot + Q.params.Δ :=
    (Compose.cast_head_fcRoot hrk hR.vstart hy hc').2
  rw [hes] at hkt
  have hks : Q.params.ts (u + 1 : Nat) ≤ Q.trace.time k :=
    (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg k) _).mpr
      (by rw [← hes, hsk])
  have hsucc := AC.ts_succ u (sp := Q.params)
  have hub : Q.params.ts u + Q.params.Δ ≤ Q.deadline := by linarith
  refine ⟨hub, fun v r l O ho hrk hl => ?_⟩
  have hrt := hrun.time_mono hrk.le
  have hrb : Q.trace.time r ≤ Q.deadline := hrt.trans hkb
  have G : Generic.HeldStoreGeometry Q.deadline Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  obtain ⟨-, D, CV, -, hfl, -⟩ := Generic.selected_highOrigin_raw_head_at G src hrun ho hrb
  refine final_high_origin_below_unanimous Q hcover hP hun hgu hub ho ?_ hrb
  rcases hfl with ⟨ell', C, hu, -⟩ | ⟨ell', A', -, hsl, -⟩
  · have htime : Q.trace.time r = Q.params.ts l + 6 * Q.params.Δ := hu.2.2.1
    have hlu : l < u := by
      have := (AC.ts_lt_iff Q.params).mp (show Q.params.ts l < Q.params.ts u by linarith)
      omega
    have h2 := (AC.ts_le_iff Q.params).mpr (show ((l + 2 : Nat) : Int) ≤ (u + 1 : Nat) by
      push_cast; omega)
    have hl2 : Q.params.ts (l + 2 : Nat) = Q.params.ts l + 8 * Q.params.Δ := by
      simp only [AC.ACParams.ts]; push_cast; ring
    linarith
  · by_contra h
    have h2 : ((u + 1 : Nat) : Int) ≤ (Q.params.slot (Q.trace.time r) : Int) :=
      (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg r) _).mp (not_lt.mp h)
    have hsl' : Q.params.slot (Q.trace.time r) = l := hsl
    omega


set_option backward.isDefEq.respectTransparency false in
/-- The reset voter floor at a unanimous head: an honest slot-`u + 1` cast after the reset has
its finalized block below the head `P` of a unanimous honest slot `u`, and `P` is viable in the
voter's store when held there. Earlier high origins pass below `P` by
`final_high_origin_below_unanimous`; under the cover, earlier healed members by S2 or their
same-slot supporters. -/
theorem final_unanimous_voter_floor (Q : FinalQueryAt S A V cfg M) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} {P : Blk Q.params}
    (hP : P ∈ Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    {y : Fin (Fintype.card V)} {k : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hkb : Q.trace.time k ≤ Q.deadline)
    {ell : ACLabel (goldilocksNode Q.params)}
    {e : AC.Em Q.params (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt Q.trace.projAC y k ell e) (hes : e.msg.slot = u + 1)
    (hak : a < Q.trace.time k) (has : Q.params.slot a < u + 1) :
    Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
        (Q.trace.state y k).fg.F P ∧
      (P ∈ (Q.trace.state y k).fg.tree → (Q.trace.state y k).fg.IsViable P) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  have hbh := Q.deadline_bounded
  obtain ⟨-, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  obtain ⟨-, -, -, -, -, hfrac, -, -⟩ := final_native_regime Q (le_refl Q.deadline)
  obtain ⟨hub, hbound⟩ := final_unanimous_origin_bound Q hcover hP hun hgu hy hkb hc hes
  have hgue : AC.gbar Q.gst ≤ Q.params.ts e.msg.slot := by
    rw [hes, AC.ts_succ u]
    linarith
  exact native_reset_voter_floor S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
    Q.observationBudget.1 Q.observationBudget 0 le_rfl
    (Valset.pairBudget_of_horizonBudget Q.observationBudget.1 0) Q.gst a Q.deadline hz0
    (hzd.trans hbh) _ _ _ _ _ _
    (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
      Q.noCollision).toLocalRun
    (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
    (Simulation.projectedTrace_selectedEventLaws S policy Q.run.2 Q.hn Q.valid _ _ _)
    (Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn Q.valid _ _ _) _
    (voteK S policy Q.run.2) (projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision)
    (native_committeeFacts S policy Q.run.2 Q.hn Q.valid Q.noCollision) hfrac c hsnap ha y k hy
    (hkb.trans hbh) hkb hcover hc hgue hak (hes ▸ has) hbound
    (fun hcv C s hm hs => final_healed_below_unanimous Q (Or.inr hcv) ha (hak.le.trans hkb) hP
      hun hgu hub hm.healedOrigin (hes ▸ hs))

end Consensus.Goldilocks.Dynasty.FinalProgress
end
