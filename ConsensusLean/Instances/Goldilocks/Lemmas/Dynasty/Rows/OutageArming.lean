module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OutageRegime
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.Premises
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OutageCrossing
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OutagePopulation
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Population
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native outage arming on the dynasty run

On the native projected history and historical honest set, under the consumption-time pair budget:

* `native_outage_arming`: a source honest at its read `(i, T)` is armed (`OutageArming`), from
  synchrony before the outage start and committee participation, through `outage_arming_with`
  with the native run, tick calendar, AC run, coherence and store geometry, the native Sleepy
  invariants through `min b₀ horizon` and `T`, and the native committee count shapes;
* `native_outageLockPremises`: the selected lock premise package (`OutageLockPremisesWith`), through
  `outageLockPremisesWith_of_arming`, with the native post-stop service and population counts, and
  the holders and opponents at the window end from `native_outage_population`.

The cache rows signed while honest are the native historical ones and the crossings are
`native_outage_crossing`; the window numbers are inputs; `native_outage_arming` also takes the
holder and opponent facts. -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Compose.Growing

variable {V : Type} [Fintype V] [DecidableEq V]
  (S : Setup) (P : ∀ n, PolicyConfig n)
  (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
  (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
  (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
  (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)

include hv hcol hahead hb

/-- **Native outage arming**: on the native run, a source honest at its read `(i, T)` within the
horizon is armed, from synchrony before the outage start `b₀`, committee participation, and the
holder and opponent facts of the proof window `[a, z]`. -/
theorem native_outage_arming {T b₀ a z : Time}
    {A₀ W : Set (Fin (Fintype.card V))}
    (hT0 : 0 ≤ T) (hTh : T ≤ run.2.horizon)
    (hlag : T + (4 * (S.params (Model.pubOf run.1) hn).k + 6) *
      (S.params (Model.pubOf run.1) hn).Δ ≤ b₀)
    (hnet : run.2.log.SyncUntil run.2.point b₀)
    {θ : ℚ} {η c L : Time} (hθ : 1 / 2 ≤ θ)
    (hc : 8 * (S.params (Model.pubOf run.1) hn).Δ ≤ c + 1)
    (hL : 5 * (S.params (Model.pubOf run.1) hn).Δ ≤ L)
    (hsl : run.2.point.CommitteeSleepyOn
      (fun t => (run.2.sel (S.vote.voteRole
        ((S.params (Model.pubOf run.1) hn).slot t))).map run.2.key.toEmbedding)
      θ η c L 0 run.2.horizon)
    (haj : a ≤ (S.params (Model.pubOf run.1) hn).ts
      ((Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ : Int) -
        (S.params (Model.pubOf run.1) hn).k))
    (hzj : ∀ d ≤ 6 * (S.params (Model.pubOf run.1) hn).Δ,
      (S.params (Model.pubOf run.1) hn).ts
          (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀) + d ≤ run.2.horizon →
      (S.params (Model.pubOf run.1) hn).ts
          (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀) + d ≤ z)
    (hz : z ≤ run.2.horizon)
    (hA₀ : A₀ ⊆ {y | run.2.key y ∉ run.2.faultyAt z})
    (hawake : ∀ x ∈ A₀, ∀ u, a ≤ u → u ≤ z →
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).awake x u)
    (hclass : ∀ x u, a ≤ u → u ≤ z → run.2.key x ∉ run.2.faultyAt z →
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).awake x u → x ∈ A₀ ∪ W)
    (hopp : ∀ m, Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ ≤ m →
      m ≤ Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ +
        (S.params (Model.pubOf run.1) hn).k →
      (S.params (Model.pubOf run.1) hn).ts m ≤ run.2.horizon → b₀ ≤ run.2.horizon →
      2 * ((voteK S (fun n => (P n).toFGPolicy) run.2).committee m ∩
        ({y | run.2.key y ∉ run.2.faultyAt z}ᶜ ∪ W)).ncard <
        (S.params (Model.pubOf run.1) hn).committeeSize)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hR : Generic.HonestReadPoint (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon y i T) :
    Nonempty (OutageArming (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀) run.2.horizon A₀ y i T) := by
  have hΔ := (S.params (Model.pubOf run.1) hn).toParams.hΔ
  have hTs : T ≤ b₀ := by
    have : (0 : Time) ≤ (4 * (S.params (Model.pubOf run.1) hn).k + 6) *
        (S.params (Model.pubOf run.1) hn).Δ := by positivity
    linarith
  have hσ : (0 : Time) ≤ (S.params (Model.pubOf run.1) hn).ts 0 +
      (S.params (Model.pubOf run.1) hn).Δ := by
    simp only [AC.ACParams.ts, mul_zero]
    linarith
  have facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  exact outage_arming_with facts.run facts.calendar facts.acRun facts.coherent
    (native_committeeFacts S (fun n => (P n).toFGPolicy) run.2 hn hv hcol) hlag
    (fun _ _ hk => Simulation.projectedTrace_call_le_horizon S _ run.2 hn hv hk)
    (fun _ hbh => heldStoreGeometry_mono facts.store hbh)
    (native_outage_sleepyService S (fun n => (P n).toFGPolicy) run.2 hn hv hcol hnet)
    (native_outage_sleepy_invariant S P run hn hv hcol ahead hahead hb (hT0.trans hTs) hnet hθ
      hc hL hsl)
    (sleepy_invariant_of_native_pair_regime_upTo S P run hn hv hcol ahead hahead hb hT0 hTh
      (syncUntil_delivers_gst_zero hnet hTs) hθ hc hL
      (fun t ht htb => hsl t ht (htb.trans hTh)))
    (fun _ hbh => native_committee_bounds S (fun n => (P n).toFGPolicy) run.2 hn hv hcol hθ hc hL
      hbh (fun t ht htb => hsl t ht (htb.trans hbh)) hσ (le_max_right _ _))
    haj hzj hz hA₀ hawake hclass hopp hR

/-- **The native selected lock premise package**: on the native run, from the outage network
`[b₀, b₁)`, η-sleepy population and shifted committee participation, the window numbers and
inequalities, and an honest read `(i, T)`. The cache rows signed while honest are the native
historical ones (`native_sleepy_historicalFacts`), the crossings are `native_outage_crossing`, and
the holders and opponents are the native ones at the window end (`native_outage_population`). -/
noncomputable def native_outageLockPremises
    {T b₀ b₁ a z : Time} {r : Nat}
    (hT0 : 0 ≤ T) (hTh : T ≤ run.2.horizon) (hsh : b₀ ≤ run.2.horizon)
    (hlag : T + (4 * (S.params (Model.pubOf run.1) hn).k + 6) *
      (S.params (Model.pubOf run.1) hn).Δ ≤ b₀)
    (hnet : run.2.log.OutageNet run.2.point b₀ b₁)
    {θ : ℚ} {η c L η' c' L' : Time} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1)
    (hc : 8 * (S.params (Model.pubOf run.1) hn).Δ ≤ c + 1)
    (hL : 5 * (S.params (Model.pubOf run.1) hn).Δ ≤ L)
    (hc' : 8 * (S.params (Model.pubOf run.1) hn).Δ ≤ c' + 1)
    (hL' : 5 * (S.params (Model.pubOf run.1) hn).Δ ≤ L')
    (hpop : run.2.point.EtaSleepyOn θ η' c' L' 0 run.2.horizon)
    (hη : 0 < η)
    (hsl : ∀ δ : Time, 0 ≤ δ → δ ≤ η → run.2.point.CommitteeSleepyOn
      (fun t => (run.2.sel (S.vote.voteRole ((S.params (Model.pubOf run.1) hn).slot
        (max 0 (t - δ))))).map run.2.key.toEmbedding) θ η c L 0 run.2.horizon)
    (hnum : (S.params (Model.pubOf run.1) hn).ts
        (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀) +
        2 * (S.params (Model.pubOf run.1) hn).Δ ≤ b₀ ∧
      b₀ < (S.params (Model.pubOf run.1) hn).ts
        (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ + 1 : Nat) +
        2 * (S.params (Model.pubOf run.1) hn).Δ ∧
      b₁ - b₀ ≤ (4 * ((S.params (Model.pubOf run.1) hn).k : Time) - 5) *
        (S.params (Model.pubOf run.1) hn).Δ ∧ b₀ ≤ b₁ ∧
      b₁ ≤ (S.params (Model.pubOf run.1) hn).ts
        (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ +
          (S.params (Model.pubOf run.1) hn).k : Nat) + (S.params (Model.pubOf run.1) hn).Δ ∧
      (S.params (Model.pubOf run.1) hn).ts
        (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ : Nat) +
        (S.params (Model.pubOf run.1) hn).Δ < b₁ ∧
      ∀ t, t ≤ (S.params (Model.pubOf run.1) hn).ts
          (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ +
            (S.params (Model.pubOf run.1) hn).k : Nat) +
          6 * (S.params (Model.pubOf run.1) hn).Δ → t ≤ run.2.horizon → t ≤ z)
    (hr : b₁ ≤ (S.params (Model.pubOf run.1) hn).ts r + (S.params (Model.pubOf run.1) hn).Δ ∧
      ∀ s : Nat, b₁ ≤ (S.params (Model.pubOf run.1) hn).ts s +
        (S.params (Model.pubOf run.1) hn).Δ → r ≤ s)
    (ha0 : 0 ≤ a)
    (haj : a ≤ (S.params (Model.pubOf run.1) hn).ts
      ((Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ : Int) -
        (S.params (Model.pubOf run.1) hn).k))
    (hzj : ∀ d ≤ 6 * (S.params (Model.pubOf run.1) hn).Δ,
      (S.params (Model.pubOf run.1) hn).ts
          (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀) + d ≤ run.2.horizon →
      (S.params (Model.pubOf run.1) hn).ts
          (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀) + d ≤ z)
    (hz0 : 0 ≤ z) (hz : z ≤ run.2.horizon)
    (haη : max 0 (z - η) ≤ a) (hac : max 0 (z - c - 1) ≤ a)
    (hwin : ∀ m, Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ ≤ m →
      m ≤ Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ +
        (S.params (Model.pubOf run.1) hn).k →
      (S.params (Model.pubOf run.1) hn).ts m ≤ run.2.horizon →
      max 0 (z - η) ≤ (S.params (Model.pubOf run.1) hn).ts m ∧
        (S.params (Model.pubOf run.1) hn).ts m ≤ z)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hR : Generic.HonestReadPoint (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon y i T) :
    OutageLockPremisesWith
      (OnBlockLaw.dynasty (policyRegistry ((P (Fintype.card V)).toFGPolicy))
        (AsChainShape.encodeAC (sp := S.params (Model.pubOf run.1) hn)))
      (Simulation.nativeEventLabels S (fun n => (P n).toFGPolicy) run.2 hn
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (NodeAsChainShape.CanonicalTrace.runProposer run.2 hn)
        (Goldilocks.Simulation.dgOf run.2.hash S.genesisRoot))
      run.2.horizon (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer run.2 hn)
      (Goldilocks.Simulation.dgOf run.2.hash S.genesisRoot)
      (Simulation.nativeACTrace S (fun n => (P n).toFGPolicy) run.2 hn).init :=
  have hΔ := (S.params (Model.pubOf run.1) hn).toParams.hΔ
  have hσ : (0 : Time) ≤ (S.params (Model.pubOf run.1) hn).ts 0 +
      (S.params (Model.pubOf run.1) hn).Δ := by
    simp only [AC.ACParams.ts, mul_zero]
    linarith
  have hTs : T ≤ b₀ := by
    have : (0 : Time) ≤ (4 * (S.params (Model.pubOf run.1) hn).k + 6) *
        (S.params (Model.pubOf run.1) hn).Δ := by positivity
    linarith
  have facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  have hsl0 := outage_committee_lag_zero hη.le hsl
  have pop := native_outage_population S (fun n => (P n).toFGPolicy) run.2 hn hv hθ hη
    (by linarith) hz0 hz ha0 haη hac hsl
  have hopp : ∀ m, Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ ≤ m →
      m ≤ Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ +
        (S.params (Model.pubOf run.1) hn).k →
      (S.params (Model.pubOf run.1) hn).ts m ≤ run.2.horizon → _ :=
    fun m h₁ h₂ hq => pop.2.2.2.2.2 m (hwin m h₁ h₂ hq).1 (hwin m h₁ h₂ hq).2
  have hBK : ∀ b ≤ run.2.horizon, CommitteeBoundsFrom
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      (voteK S (fun n => (P n).toFGPolicy) run.2) 0 b := fun _ hbh =>
    native_committee_bounds S (fun n => (P n).toFGPolicy) run.2 hn hv hcol hθ hc hL hbh
      (fun t ht htb => hsl0 t ht (htb.trans hbh)) hσ (le_max_right _ _)
  have hpre := native_outage_sleepy_invariant S P run hn hv hcol ahead hahead hb (hT0.trans hTs)
    hnet.1 hθ hc hL hsl0
  outageLockPremisesWith_of_arming
    facts.run facts.pairing facts.calendar facts.eventLaws
    facts.acRun facts.coherent
    (native_committeeFacts S (fun n => (P n).toFGPolicy) run.2 hn hv hcol)
    hT0 hlag (fun _ _ hk => Simulation.projectedTrace_call_le_horizon S _ run.2 hn hv hk)
    facts.store facts.sources facts.cacheSigned
    (fun y i t h0 _ h2 h3 =>
      native_outage_crossing S P run hn hv hcol ahead hahead hb y i t h0 h2 h3)
    (native_outage_sleepyService S (fun n => (P n).toFGPolicy) run.2 hn hv hcol hnet.1)
    (by rw [min_eq_left hsh] at hpre; exact hpre)
    (native_postStopService S (fun n => (P n).toFGPolicy) run.2 hn hv hcol hnet.2)
    (fun _ hbh => native_outage_bounds S (fun n => (P n).toFGPolicy) run.2 hn hv hcol hθ hθ1 hc'
      hL' hbh (fun t ht htb => hpop t ht (htb.trans hbh)))
    hBK hnum hr ha0 haj pop.1 pop.2.1 pop.2.2.1 pop.2.2.2.1 pop.2.2.2.2.1 hopp
    (Classical.choice (native_outage_arming S P run hn hv hcol ahead hahead hb hT0 hTh hlag hnet.1
      hθ hc hL hsl0 haj hzj hz pop.1 pop.2.2.2.1 pop.2.2.2.2.1
      (fun m h₁ h₂ hq _ => by
        have h := two_mul_opponents_lt_of_disjoint (sp := S.params (Model.pubOf run.1) hn)
          (H := fun t => {x | run.2.key x ∉ run.2.faultyAt t})
          (K := voteK S (fun n => (P n).toFGPolicy) run.2) (z := z) pop.1 pop.2.2.1
          (hopp m h₁ h₂ hq)
        rwa [voteK_ncard S _ run.2 hn hv m] at h) hR))

/-- The outage stop and committee dictionary of the native lock package, and the source's
confirmed read at `(i, T)` below its origin. -/
theorem native_outageLockPremises_spec
    {T b₀ b₁ a z : Time} {r : Nat}
    (hT0 : 0 ≤ T) (hTh : T ≤ run.2.horizon) (hsh : b₀ ≤ run.2.horizon)
    (hlag : T + (4 * (S.params (Model.pubOf run.1) hn).k + 6) *
      (S.params (Model.pubOf run.1) hn).Δ ≤ b₀)
    (hnet : run.2.log.OutageNet run.2.point b₀ b₁)
    {θ : ℚ} {η c L η' c' L' : Time} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1)
    (hc : 8 * (S.params (Model.pubOf run.1) hn).Δ ≤ c + 1)
    (hL : 5 * (S.params (Model.pubOf run.1) hn).Δ ≤ L)
    (hc' : 8 * (S.params (Model.pubOf run.1) hn).Δ ≤ c' + 1)
    (hL' : 5 * (S.params (Model.pubOf run.1) hn).Δ ≤ L')
    (hpop : run.2.point.EtaSleepyOn θ η' c' L' 0 run.2.horizon)
    (hη : 0 < η)
    (hsl : ∀ δ : Time, 0 ≤ δ → δ ≤ η → run.2.point.CommitteeSleepyOn
      (fun t => (run.2.sel (S.vote.voteRole ((S.params (Model.pubOf run.1) hn).slot
        (max 0 (t - δ))))).map run.2.key.toEmbedding) θ η c L 0 run.2.horizon)
    (hnum : (S.params (Model.pubOf run.1) hn).ts
        (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀) +
        2 * (S.params (Model.pubOf run.1) hn).Δ ≤ b₀ ∧
      b₀ < (S.params (Model.pubOf run.1) hn).ts
        (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ + 1 : Nat) +
        2 * (S.params (Model.pubOf run.1) hn).Δ ∧
      b₁ - b₀ ≤ (4 * ((S.params (Model.pubOf run.1) hn).k : Time) - 5) *
        (S.params (Model.pubOf run.1) hn).Δ ∧ b₀ ≤ b₁ ∧
      b₁ ≤ (S.params (Model.pubOf run.1) hn).ts
        (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ +
          (S.params (Model.pubOf run.1) hn).k : Nat) + (S.params (Model.pubOf run.1) hn).Δ ∧
      (S.params (Model.pubOf run.1) hn).ts
        (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ : Nat) +
        (S.params (Model.pubOf run.1) hn).Δ < b₁ ∧
      ∀ t, t ≤ (S.params (Model.pubOf run.1) hn).ts
          (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ +
            (S.params (Model.pubOf run.1) hn).k : Nat) +
          6 * (S.params (Model.pubOf run.1) hn).Δ → t ≤ run.2.horizon → t ≤ z)
    (hr : b₁ ≤ (S.params (Model.pubOf run.1) hn).ts r + (S.params (Model.pubOf run.1) hn).Δ ∧
      ∀ s : Nat, b₁ ≤ (S.params (Model.pubOf run.1) hn).ts s +
        (S.params (Model.pubOf run.1) hn).Δ → r ≤ s)
    (ha0 : 0 ≤ a)
    (haj : a ≤ (S.params (Model.pubOf run.1) hn).ts
      ((Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ : Int) -
        (S.params (Model.pubOf run.1) hn).k))
    (hzj : ∀ d ≤ 6 * (S.params (Model.pubOf run.1) hn).Δ,
      (S.params (Model.pubOf run.1) hn).ts
          (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀) + d ≤ run.2.horizon →
      (S.params (Model.pubOf run.1) hn).ts
          (Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀) + d ≤ z)
    (hz0 : 0 ≤ z) (hz : z ≤ run.2.horizon)
    (haη : max 0 (z - η) ≤ a) (hac : max 0 (z - c - 1) ≤ a)
    (hwin : ∀ m, Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ ≤ m →
      m ≤ Compose.coverLabel (S.params (Model.pubOf run.1) hn) b₀ +
        (S.params (Model.pubOf run.1) hn).k →
      (S.params (Model.pubOf run.1) hn).ts m ≤ run.2.horizon →
      max 0 (z - η) ≤ (S.params (Model.pubOf run.1) hn).ts m ∧
        (S.params (Model.pubOf run.1) hn).ts m ≤ z)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hR : Generic.HonestReadPoint (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon y i T) :
    let D :=
      (native_outageLockPremises S P run hn hv hcol ahead hahead hb hT0 hTh hsh hlag hnet hθ hθ1 hc
        hL hc' hL' hpop hη hsl hnum hr ha0 haj hzj hz0 hz haη hac hwin hR)
    D.b₁ = b₁ ∧ D.K = voteK S (fun n => (P n).toFGPolicy) run.2 ∧
      Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
          (fun t => {y | run.2.key y ∉ run.2.faultyAt t}))
        (Regimes.readAfter (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) y i T) D.P := by
  intro D
  obtain ⟨h₁, -, hK, hP⟩ := outageLockPremisesWith_of_arming_spec
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨h₁, hK, hP⟩

end Consensus.Goldilocks.Dynasty
end
