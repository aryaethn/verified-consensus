module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SourceCoverDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProposalPasses
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalUnanimousFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalUpdateLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativePostDrainNext
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ChainAccountability
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedLowFinal
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Finality before the update of a unanimous slot, natively

At a cut of a node honest at it, after the reset and by the update deadline `ts u + 6Δ` of a
unanimous post-drain slot `u`, the finalized block compares with the unanimous head `P`. The
native finalized-cache comparison needs `P` compatible with every high origin written by the
cut and every healed member labelled up to the cut's slot: origins and members labelled up to
`u` are below `P`; those labelled `u + 1` have an honest supporter whose slot-`(u + 1)` vote
extends `P` by the next-slot extension. A low cache is below the reset seed, below `P`. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- The update deadline of slot `u` lies in slot `u + 1`. -/
private theorem slot_update_deadline (Q : HealthyQueryAt S A V cfg M cap) {u : Nat} :
    Q.params.slot (Q.params.ts u + 6 * Q.params.Δ) = u + 1 := by
  apply AC.slot_of_mem Q.params (u + 1) <;>
    simp only [AC.ACParams.ts] <;> push_cast <;> linarith [Q.params.toParams.hΔ]

set_option backward.isDefEq.respectTransparency false in
/-- **Finality before the update compares with a unanimous head.** At a cut `k` of a node
honest at it, after the reset `a` and by the update deadline `ts u + 6Δ` of a unanimous
post-drain slot `u`, the finalized block compares with the unanimous head `P`. -/
theorem final_finalized_compatible_before_update (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} {P : Blk Q.params}
    (hP : P ∈ Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
    (hslot : P.slot = u) (_hu : 0 < u)
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts (u + 1 : Nat))
    (hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline)
    {y : Fin (Fintype.card V)} {k : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time k))
    (ha : a ≤ Q.trace.time k) (ht : Q.trace.time k ≤ Q.params.ts u + 6 * Q.params.Δ) :
    Compatible (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
      (Q.trace.state y k).fg.F P := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hm := hrun.time_mono
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac.localRun.coherent
  have G : Generic.HeldStoreGeometry Q.deadline Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.deadline
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have srcAll := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  have pairing := Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn Q.trace
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
  obtain ⟨-, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  have hsucc := AC.ts_succ u (sp := Q.params)
  have hkb : Q.trace.time k ≤ Q.deadline := ht.trans hTb
  have hub : Q.params.ts u + Q.params.Δ ≤ Q.deadline := by linarith
  have ha0 : 0 ≤ a := by
    obtain ⟨⟨_, i, _, _, _, _, hi⟩, _⟩ := hreset
    exact hi ▸ hrun.time_nonneg i
  have had : a ≤ Q.deadline := ha.trans hkb
  have hsa : Q.params.slot a < u := by
    rw [Healing.drainTime_eq] at hR
    have := (AC.ts_le_iff Q.params).mp hR
    push_cast at this
    have := Q.params.two_le_k
    omega
  have hks : Q.params.slot (Q.trace.time k) ≤ u + 1 :=
    (slot_update_deadline Q (u := u)) ▸ AC.slot_mono Q.params (hrun.time_nonneg k) ht
  -- a vote of slot `u + 1` extending `X` makes `X` compatible with `P`
  have next {X : Blk Q.params} {z : Fin (Fintype.card V)} {q : Nat}
      {e : AC.Em Q.params (List (FG.Att (Fintype.card V)))}
      (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time q))
      (hqb : Q.trace.time q ≤ Q.deadline) (hv : AC.VoteAt Q.trace.projAC z q e)
      (hes : e.msg.slot = u + 1)
      (hX : AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg X) :
      Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) X P := by
    obtain ⟨Hd, hHd, he, hXH⟩ := hX
    obtain ⟨Hd', hHd', he', hPH⟩ := final_post_drain_next_votes_extend Q le_rfl hP hslot hgu
      (by linarith) hun hreset hcover (by omega) z q e hz hv hqb hes
    obtain rfl : Hd' = Hd := hU.1 hHd' hHd (he'.trans he.symm)
    exact AC.anc_total hU hXH hPH
  -- high origins written by the cut
  have hO1 : ∀ x r m B, Healing.Growing.HighOrigin Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst x r m B →
      Q.trace.time r ≤ Q.trace.time k → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B P := by
    intro x r m B ho hrk
    have hrb := hrk.trans hkb
    have hx : Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r) :=
      hrun.antitone (le_max_right _ _) ho.1
    obtain ⟨-, D, CV, -, hfl, hBD⟩ := Generic.selected_highOrigin_raw_head_at G src hrun ho hrb
    rcases Nat.lt_or_ge u m with hum | hmu
    · rcases hfl with ⟨ell', C', hupd, -⟩ | hop
      · have htime : Q.trace.time r = Q.params.ts m + 6 * Q.params.Δ := hupd.2.2.1
        have := (AC.ts_le_iff Q.params).mpr (show ((u + 1 : Nat) : Int) ≤ m by omega)
        linarith
      · obtain ⟨ell', A', -, hsl, -⟩ := id hop
        have hsl' : Q.params.slot (Q.trace.time r) = m := hsl
        have : Q.params.slot (Q.trace.time r) ≤ Q.params.slot (Q.trace.time k) :=
          AC.slot_mono Q.params (hrun.time_nonneg r) hrk
        obtain rfl : m = u + 1 := by omega
        exact Compose.Growing.compatible_of_anc_left hU hBD
          (final_next_optimistic_compatible Q hreset hcover (by omega) hP hslot hun hgu hx hrb
            hop)
    · exact Or.inl (final_high_origin_below_unanimous Q hcover hP hun hgu hub ho hmu hrb)
  -- healed members labelled up to the cut's slot
  have hO2 : ∀ C s, Compose.Growing.HealedOrigin Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
      (Healing.Growing.healedLockFloor Q.params a)
      (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      s ≤ Q.params.slot (Q.trace.time k) → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C P := by
    intro C s hC hs
    rcases Nat.lt_or_ge s (u + 1) with hsu | hsu
    · exact Or.inl (final_healed_below_unanimous Q hcover hreset had hP hun hgu hub hC hsu)
    obtain ⟨z, q, e, hz, hqb, hv, hes, he⟩ := final_healed_supporter Q hcover hreset had hC
    exact next hz hqb hv (by omega) he
  refine final_finalized_compatible Q hcover hy hkb hO1 (fun _ => hO2) fun hlow => ?_
  -- a low cache is below the reset seed
  obtain ⟨x₀, r₀, m₀, S₀, hS, hr₀a, hm₀⟩ := Generic.selected_reset_seed_of_geometry G src
    pairing hrun hac.localRun hac.vstart hz0 hzd hsnap hreset had
    (final_reset_quarantine Q hcover ha0 had)
  have hr₀b := hr₀a.trans had
  exact (Generic.selected_low_finalized_below_origin_geometry Gall srcAll hrun
    (nativeChainAccountabilityFacts S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
      Q.observationBudget _) (hrun.time_nonneg k) (hkb.trans hbh) (fun _ hq => hm hq.le) hy
      hlow hS (hr₀b.trans hbh)).trans
    (final_high_origin_below_unanimous Q hcover hP hun hgu hub hS
      (by have : m₀ ≤ Q.params.slot a := hm₀; omega) hr₀b)

end Consensus.Goldilocks.Dynasty.FinalProgress
end
