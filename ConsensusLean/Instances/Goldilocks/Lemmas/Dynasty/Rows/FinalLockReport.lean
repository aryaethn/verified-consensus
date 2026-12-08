module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SourceCoverDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProposalPasses
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalUnanimousFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ChainAccountability
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftHonestRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedHigherReport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedLowFinal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Supply.Fields
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Finality below a high origin, or an earlier strictly higher report

At a bounded cut of a node honest at it, the finalized block compares with every bounded high
origin `O` written by that cut (the native finalized-cache comparison). When `O` is strictly
below finality, a validator honest at the horizon signed the finalization row of the cache, and
the report preceding that signature extends finality, hence `O`, at a strictly greater height.
The reset seed places every descendant of a unanimous post-drain head above `H_z`. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- **Descendants of a unanimous post-drain head are high.** In quarantine or under the
high-source cover, every block above the head `P` of a unanimous honest slot `u` after the
drain of the reset, held by a node honest at a bounded cut, has height above `H_z`: the reset
seed is a high origin below `P`. -/
theorem final_high_above_unanimous (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} {P : Blk Q.params}
    (hP : P ∈ Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts (u + 1 : Nat))
    (hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline)
    {y : Fin (Fintype.card V)} {k : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hkd : Q.trace.time k ≤ Q.deadline) {X : Blk Q.params}
    (hX : X ∈ (Q.trace.state y k).fg.tree)
    (hPX : Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) P X) :
    Healing.Growing.HZ Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state y k).fg.σ X.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have G : Generic.HeldStoreGeometry Q.deadline Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.deadline
  have pairing := Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn Q.trace
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
  obtain ⟨-, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  have ha0 : 0 ≤ a := by
    obtain ⟨⟨_, i, _, _, _, _, hi⟩, _⟩ := hreset
    exact hi ▸ hrun.time_nonneg i
  have hau : a < Q.params.ts (u + 1 : Nat) :=
    (Healing.lt_drainTime (sp := Q.params) ha0).trans_le hR
  have hsucc := AC.ts_succ u (sp := Q.params)
  have hΔ := Q.params.toParams.hΔ
  have had : a ≤ Q.deadline := by linarith
  have hub : Q.params.ts u + Q.params.Δ ≤ Q.deadline := by linarith
  have hsa : Q.params.slot a ≤ u := by
    have := (AC.ts_le_iff_le_slot Q.params ha0 ((u + 1 : Nat) : Int)).not.mp (not_le.mpr hau)
    push_cast at this
    omega
  obtain ⟨x₀, r₀, m₀, S₀, hS, hr₀a, hm₀⟩ := Generic.selected_reset_seed_of_geometry G src
    pairing hrun hac.localRun hac.vstart hz0 hzd hsnap hreset had
    (final_reset_quarantine Q hcover ha0 had)
  have hm₀' : m₀ ≤ Q.params.slot a := hm₀
  have hSP := final_high_origin_below_unanimous Q hcover hP hun hgu hub hS (by omega)
    (hr₀a.trans had)
  exact Generic.selected_high_of_ancestor_geometry G src hrun hS (hr₀a.trans had)
    (hrun.time_nonneg k) hkd (fun _ hq => hrun.time_mono hq.le) hy hX (hSP.trans hPX)

set_option backward.isDefEq.respectTransparency false in
/-- **Finality below a compatible block, or an earlier strictly higher report above it.** At a
bounded cut `j` of a node honest at it, a block `Z` compatible with the finalized block is above
it, or a node honest at the horizon reports a block above `Z` before `j`, held in its store and
strictly higher than `Z` there: a finalized block strictly above `Z` is the target of an honest
finalization row, whose signer reported higher first. -/
theorem final_finality_below_or_higher_report_of_compatible (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    (hjd : Q.trace.time j ≤ Q.deadline)
    {Z : Blk Q.params}
    (hcompZ : Compatible (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) (Q.trace.state y j).fg.F Z) :
    Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
        (Q.trace.state y j).fg.F Z ∨
      ∃ z r' e C, Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r')) ∧ r' < j ∧
        AC.ToFGAt Q.trace.projAC z r' e C ∧ C ∈ (Q.trace.state z r').fg.tree ∧
        Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) Z C ∧
        ((Q.trace.state z r').fg.σ Z.root).h < ((Q.trace.state z r').fg.σ C.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let U := Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
  have hbh := Q.deadline_bounded
  have hR := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have hrun := hR.toLocalRun
  have hm := hrun.time_mono
  have hU :=
    (projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision).localRun.coherent
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have srcAll := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have ht0 := hrun.time_nonneg j
  have hle : ∀ q < j, Q.trace.time q ≤ Q.trace.time j := fun _ hq => hm hq.le
  have hjh := hjd.trans hbh
  rcases hcompZ with h | hOF
  · exact Or.inl h
  by_cases he : Z = (Q.trace.state y j).fg.F
  · exact Or.inl (he ▸ .refl)
  refine Or.inr ?_
  obtain ⟨hFt, -⟩ := Gall.cache y j _ ht0 hjh hle hy
  -- finality is not genesis: genesis has no strict ancestor
  have hng : (Q.trace.state y j).fg.F.root ≠ S.genesisRoot := by
    intro hg
    have hgen := (Gall.genesis y j _ ht0 hjh hle hy).1
    have hFg := hU.1 ⟨y, j, _, ht0, hle, hy, hFt⟩ ⟨y, j, _, ht0, hle, hy, hgen⟩ hg
    rcases Relation.ReflTransGen.cases_tail hOF with heq | ⟨Y, _, hY⟩
    · exact he heq.symm
    · rw [hFg] at hY
      exact absurd hY.2.2 (by simp [Params.genesisBlock])
  -- a finalization row of the cache, signed by a validator honest at the horizon
  obtain ⟨W, hW, att, ha, hav, haT⟩ := native_cache_honest_row S (cfg.policies M) Q.run Q.hn
    Q.valid Q.observationBudget.1 y j (Q.trace.time j) ht0
    (fun q hq => by simpa only [projectedTrace_time] using hle q hq) hy (Or.inr rfl) hng
  have havh : Q.run.2.key att.val ∉ Q.run.2.faultyAt Q.run.2.horizon := hav
  obtain ⟨q, hqj, hs, hvq, -, -, -⟩ := Generic.selected_observed_row_entry_of_geometry Gall
    srcAll hU hr ht0 hjh le_rfl hle hy hFt hW ha haT havh
  have hqh : Q.trace.time q ≤ Q.run.2.horizon := (hle q hqj).trans hjh
  obtain ⟨i, hiq, hti, D, hrep, hDt, hOD, hlt⟩ := Generic.selected_report_above_signed_target
    Gall srcAll hr hU hvq hqh hs ⟨y, j, _, ht0, hle, hy, hFt⟩ haT hOF he
  obtain ⟨e, hto⟩ := (Generic.reportAt_iff_toFGAtWith hR (hti ▸ hvq)).mp hrep
  refine ⟨att.val, i, e, D, ?_, hiq.trans hqj, hto, hDt, hOD, hlt⟩
  intro hf
  exact havh (Q.run.2.faultyAt_mono (max_le ((final_cutZ_snapshot Q).2.2.1.trans hbh)
    ((hm (hiq.trans hqj).le).trans hjh)) hf)

set_option backward.isDefEq.respectTransparency false in
/-- **Finality is below a block under a high origin, or an earlier report is strictly higher
above it.** At a bounded cut `j` of a node honest at it, in quarantine or under the
high-source cover, the finalized block is below every block `Z` under a bounded high origin `O`
written by `j`, or a node honest at the horizon reports a block above `Z` before `j`, held in
its store and strictly higher than `Z` there. Finality compares with `O`, hence with `Z`. -/
theorem final_finality_below_or_higher_report_of_origin_anc (Q : HealthyQueryAt S A V cfg M cap)
    {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    (hjd : Q.trace.time j ≤ Q.deadline)
    {x : Fin (Fintype.card V)} {r m : Nat} {O : Blk Q.params}
    (ho : Healing.Growing.HighOrigin Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst x r m O)
    (hrj : Q.trace.time r ≤ Q.trace.time j) {Z : Blk Q.params}
    (hZO : Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) Z O) :
    Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
        (Q.trace.state y j).fg.F Z ∨
      ∃ z r' e C, Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r')) ∧ r' < j ∧
        AC.ToFGAt Q.trace.projAC z r' e C ∧ C ∈ (Q.trace.state z r').fg.tree ∧
        Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) Z C ∧
        ((Q.trace.state z r').fg.σ Z.root).h < ((Q.trace.state z r').fg.σ C.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let U := Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
  have hbh := Q.deadline_bounded
  have hR := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have hrun := hR.toLocalRun
  have hm := hrun.time_mono
  have hU :=
    (projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision).localRun.coherent
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have srcAll := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have ht0 := hrun.time_nonneg j
  have hle : ∀ q < j, Q.trace.time q ≤ Q.trace.time j := fun _ hq => hm hq.le
  have hjh := hjd.trans hbh
  have hrd := hrj.trans hjd
  -- finality compares with the origin
  have hcomp : Compatible U (Q.trace.state y j).fg.F O :=
    final_finalized_compatible Q hcover hy hjd
      (fun _ _ _ _ hO' hr' => (final_high_origin_votes_of_cover Q hcover).2 hO' (hr'.trans hjd)
        ho hrd)
      (fun hc C s hC _ => hc.s1 C s O m hC (Compose.Growing.HealedOrigin.of_high hrd ho))
      fun hlow => Generic.selected_low_finalized_below_origin_geometry Gall srcAll hrun
        (nativeChainAccountabilityFacts S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
          Q.observationBudget _) ht0 hjh hle hy hlow ho (hrd.trans hbh)
  have hcompZ : Compatible U (Q.trace.state y j).fg.F Z := by
    rcases hcomp with h | h
    · exact Anc.total hU h hZO
    · exact Or.inr (hZO.trans h)
  exact final_finality_below_or_higher_report_of_compatible Q hy hjd hcompZ

/-- **Finality is below a high origin, or an earlier report is strictly higher above it**:
the instance `Z = O` of `final_finality_below_or_higher_report_of_origin_anc`. -/
theorem final_finality_below_origin_or_higher_report (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    (hjd : Q.trace.time j ≤ Q.deadline)
    {x : Fin (Fintype.card V)} {r m : Nat} {O : Blk Q.params}
    (ho : Healing.Growing.HighOrigin Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst x r m O)
    (hrj : Q.trace.time r ≤ Q.trace.time j) :
    Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
        (Q.trace.state y j).fg.F O ∨
      ∃ z r' e C, Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r')) ∧ r' < j ∧
        AC.ToFGAt Q.trace.projAC z r' e C ∧ C ∈ (Q.trace.state z r').fg.tree ∧
        Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O C ∧
        ((Q.trace.state z r').fg.σ O.root).h < ((Q.trace.state z r').fg.σ C.root).h :=
  final_finality_below_or_higher_report_of_origin_anc Q hcover hy hjd ho hrj .refl

end Consensus.Goldilocks.Dynasty.FinalProgress
end
