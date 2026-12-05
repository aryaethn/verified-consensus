module
public import ConsensusLean.Spec.Shape.Valset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import ConsensusLean.Lemmas.Problem.Valset.Static
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

@[expose] public section
namespace Consensus.Valset
noncomputable section
local instance controlsDecidable : DecidablePred (fun p : Prop => p) := Classical.propDecidable

namespace Control

def policy : Policy (Fin 2) where
  State := Bool × Bool
  init := (false, false)
  request s _ _ := (true, s.2)
  handoff s _ _ := (s.1, s.1)
  captured s v := if v = 0 ∨ s.2 = true then 1 else 0
  authorized x := x = 7
  owner _ := some 1
  nonce := id
  debit _ := True
  ownerConsent _ := True
  inert _ := False
  installedPair L := ⟨L, L⟩

/-- The finite partial-read control can use the canonical role schedule too. -/
def scheduledPolicy : Policy (Fin 2) := { policy with installedPair := markerPair }

theorem scheduled_pair_exact (L : CommittedLog) :
    scheduledPolicy.installedPair L = markerPair L := by rfl

theorem fold_pending (L : CommittedLog) (s : policy.State × List (Option (Fin 2) × Nat))
    (h : s.1.1 = true) :
    (L.foldl policy.step s).1.1 = true ∧
      (s.1.2 = true → (L.foldl policy.step s).1.2 = true) := by
  induction L generalizing s with
  | nil => exact ⟨h, id⟩
  | cons e L ih =>
    cases e with
    | request x t =>
      by_cases hx : policy.authorized x ∧ policy.replayKey x ∉ s.2
      · simp only [List.foldl, Policy.step, ite_eq_left hx]
        exact ih ((true, s.1.2), s.2 ++ [policy.replayKey x]) rfl
      · simpa only [List.foldl, Policy.step, ite_eq_right hx] using ih s h
    | handoff t f =>
      simp only [List.foldl, Policy.step]
      have hh := ih ((s.1.1, s.1.1), s.2) h
      exact ⟨hh.1, fun _ => hh.2 h⟩

theorem fold_invariant (L : CommittedLog) (s : policy.State × List (Option (Fin 2) × Nat))
    (h : s.1.2 = true → s.1.1 = true) :
    (L.foldl policy.step s).1.2 = true → (L.foldl policy.step s).1.1 = true := by
  induction L generalizing s with
  | nil => exact h
  | cons e L ih =>
    apply ih
    cases e with
    | request x t =>
      by_cases hx : policy.authorized x ∧ policy.replayKey x ∉ s.2
      · simp only [Policy.step, ite_eq_left hx]
        simp [policy]
      · simpa only [Policy.step, ite_eq_right hx] using h
    | handoff t f => simp [Policy.step, policy]

def serves : policy.Serves where
  due _ _ t := t
  backlog _ _ := 0
  churn := 1
  churn_pos := by decide
  baseDelay := 0
  reflects _ w := w 1 = 1
  conflicts _ _ := False
  conflictsFixed := rfl
  backlog_bound := by intros; exact Nat.zero_le _
  finalizedGate _ _ := 0
  assigned _ _ _ _ := True
  superseded _ _ _ := False
  superseded_sound := by simp
  fair := by intros; omega
  gate_le_due := by intros; exact Nat.zero_le _
  entrantEffect := by intros; contradiction
  effect := by
    intro pre x t mid h f _ fresh _ _ _ _ _
    have hp := fold_pending mid ((true, (policy.replay pre).1.2),
      (policy.replay pre).2 ++ [policy.replayKey x]) rfl
    change (policy.snapshot (pre ++ [.request x t] ++ mid ++ [.handoff h f])).2 1 = 1
    have hf : policy.authorized x ∧
        policy.replayKey x ∉ (policy.replay pre).2 := fresh
    simp only [Policy.snapshot, Policy.replay, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    change policy.captured
      (policy.step (mid.foldl policy.step (policy.step (policy.replay pre) (.request x t)))
        (.handoff h f)).1 1 = 1
    rw [Policy.step, ite_eq_left hf]
    change (if (1 : Fin 2) = 0 ∨
      (mid.foldl policy.step ((true, (policy.replay pre).1.2),
        (policy.replay pre).2 ++ [policy.replayKey x])).1.1 = true then 1 else 0) = 1
    simp [hp.1]
  persists := by
    intro L x suffix hx _
    have ha : (policy.replay L).1.2 = true := by
      simpa [Policy.snapshot, policy] using hx
    have hp : (policy.replay L).1.1 = true :=
      fold_invariant L (policy.init, []) (by simp [policy]) ha
    have hb := (fold_pending suffix (policy.replay L) hp).2 ha
    simpa [Policy.snapshot, Policy.replay, List.foldl_append, policy] using hb
  nonconstant := by
    refine ⟨[], 7, 0, [], 1, 0, ?_, by decide, ?_⟩
    · simp [Fresh, Policy.replay, policy]
    · intro he
      have he' := congrFun he 1
      simp [Policy.snapshot, Policy.replay, Policy.step, policy] at he'

theorem admissible : policy.Admissible := by
  refine ⟨?_, ?_⟩
  · intro L _
    have h0 : (policy.snapshot L).2 0 = 1 := by simp [Policy.snapshot, policy]
    have hle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 2)))
      (f := (policy.snapshot L).2) (fun v _ => Nat.zero_le _) (Finset.mem_univ 0)
    change 0 < ∑ v ∈ (Finset.univ : Finset (Fin 2)), (policy.snapshot L).2 v
    omega
  · intros; rfl

def logOf (L : Ledger) : CommittedLog :=
  L.flatMap fun x => [.request x 0, .handoff 1 0]

def source (L : Ledger) : Source (Fin 2) :=
  ⟨⟨(policy.snapshot (logOf L)).1, L.getLastD 0, (policy.snapshot (logOf L)).2⟩,
    L, L, logOf L⟩

def forkSource : Source (Fin 2) := { source [] with chain := [8] }

def ledger (i : Nat) : Ledger := if i = 0 then [] else [7]

def system : System (Fin 2) where
  schema := ⟨Unit, fun _ => some ()⟩
  Run := Unit
  trace _ :=
    { point :=
        { env := ⟨1, by decide, 1, by decide, fun _ _ => true⟩
          faultyAt := fun _ => ∅
          faultyAt_mono := monotone_const
          horizon := 4
          submit := fun v t => if v = 0 ∧ t = 0 then [7] else [] }
      cuts := 4
      cutTime i := i
      read _ _ i := ledger i }
  Valid _ := True
  Obs := Unit
  log _ := ⟨fun _ _ _ => False, fun _ _ _ => False, fun _ _ => [], fun _ => False⟩
  view _ _ _ := ∅
  convicts _ _ _ := False
  Excuse _ := False
  weights _ _ i :=
    { readSnapshots := fun _ => {(source (ledger i)).snapshot}
      uses := {(forkSource.snapshot, forkSource.snapshot)} }

def interface : Interface system where
  governing _ _ i := {source (ledger i)}
  tests _ _ _ := {(forkSource, forkSource)}
  events _ _ _ := ∅
  adoptedChain _ _ i := ledger i
  authentic _ s := s = source [] ∨ s = source [7] ∨ s = source [8] ∨ s = forkSource
  genesisRoot := 0
  commitLog _ := logOf
  finalLog _ _ _ i := logOf (ledger i)
  readChain _ _ _ i := ledger i
  transactions _ := id
  entryTime _ _ i := i
  entryFinalizedEpoch _ _ _ := 0
  entryFinalizedTime _ _ _ := 0
  onReadPath _ _ _ i s := s = source (ledger i)
  runKey _ := Equiv.refl (Fin 2)

/-- A nonidentity PKI moves asymmetric slot weights; leaving the observed
vector in slot order is rejected by source binding. -/
def swappedSource : Source (Fin 2) :=
  { source [] with snapshot.weights := pull (Equiv.swap 0 1) (policy.snapshot []).2 }

def swappedInterface : Interface system :=
  { interface with
    authentic := fun r s => interface.authentic r s ∨ s = swappedSource
    runKey := fun _ => Equiv.swap 0 1 }

theorem mapped_source_bound :
    Bound (V := Fin 2) policy swappedInterface () swappedSource := by
  refine ⟨⟨Or.inr rfl, rfl, rfl⟩, List.prefix_refl _, Or.inr ⟨rfl, rfl⟩, ?_⟩
  decide

theorem mapped_source_not_cosmetic :
    pull (swappedInterface.runKey ()) (policy.snapshot []).2 0 = 0 ∧
    pull (swappedInterface.runKey ()) (policy.snapshot []).2 1 = 1 ∧
    ¬ Bound (V := Fin 2) policy swappedInterface () (source []) := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  rcases h.2.2.1 with h | h
  · have hw := congrFun h.2.2.2 0
    have hn : (source []).snapshot.weights 0 ≠
        pull (swappedInterface.runKey ()) (policy.captured policy.init) 0 := by decide
    exact hn hw
  · have hw := congrFun h.2 0
    have hn : (source []).snapshot.weights 0 ≠
        pull (swappedInterface.runKey ()) (policy.snapshot (source []).log).2 0 := by decide
    exact hn hw

/-- Persons are Bool, not protocol slots; slot zero belongs to true. -/
def boolKey : Slot Bool ≃ Bool where
  toFun k := match k.val with | 0 => true | _ => false
  invFun b := match b with | true => 0 | false => 1
  left_inv := by
    intro k
    have h : k = 0 ∨ k = 1 := by
      have hlt : k.val < 2 := k.isLt
      have hv : k.val = 0 ∨ k.val = 1 := by omega
      exact hv.imp Fin.ext Fin.ext
    rcases h with rfl | rfl <;> rfl
  right_inv := by intro b; cases b <;> rfl

def boolSystem : System Bool where
  schema := ⟨Unit, fun _ => some ()⟩
  Run := Unit
  trace _ :=
    { point :=
        { env := ⟨1, by decide, 1, by decide, fun _ _ => true⟩
          faultyAt := fun _ => ∅
          faultyAt_mono := monotone_const
          horizon := 4
          submit := fun _ _ => [] }
      cuts := 0
      cutTime _ := 0
      read _ _ _ := [] }
  Valid _ := True
  Obs := Unit
  log _ := ⟨fun _ _ _ => False, fun _ _ _ => False, fun _ _ => [], fun _ => False⟩
  view _ _ _ := ∅
  convicts _ _ _ := False
  Excuse _ := False

def boolSource : Source Bool :=
  ⟨⟨1, 0, pull boolKey (policy.snapshot []).2⟩, [], [], []⟩

def boolInterface : Interface boolSystem where
  governing _ _ _ := {boolSource}
  tests _ _ _ := ∅
  events _ _ _ := ∅
  adoptedChain _ _ _ := []
  authentic _ s := s = boolSource
  genesisRoot := 0
  commitLog _ := logOf
  finalLog _ _ _ _ := []
  readChain _ _ _ _ := []
  transactions _ := id
  entryTime _ _ _ := 0
  entryFinalizedEpoch _ _ _ := 0
  entryFinalizedTime _ _ _ := 0
  onReadPath _ _ _ _ s := s = boolSource
  runKey _ := boolKey

/-- A non-Fin person type has separately typed slot and person vectors, and
the observed source binds only after resolving the nontrivial run key. -/
theorem bool_source_bound :
    boolInterface.runKey () 0 = true ∧ boolInterface.runKey () 1 = false ∧
    boolSource.snapshot.weights true = 1 ∧ boolSource.snapshot.weights false = 0 ∧
    Bound (V := Bool) policy boolInterface () boolSource := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨⟨rfl, rfl, rfl⟩, List.prefix_refl _, Or.inr ⟨rfl, rfl⟩, ?_⟩
  decide

theorem source_bound (L : Ledger)
    (h : L = [] ∨ L = [7] ∨ L = [8]) :
    Bound (V := Fin 2) policy interface () (source L) := by
  refine ⟨⟨?_, rfl, rfl⟩, List.prefix_refl _, Or.inr ⟨rfl, rfl⟩, ?_⟩
  · rcases h with rfl | rfl | rfl <;> simp [interface]
  · have h0 : (source L).snapshot.weights 0 = 1 := by
      simp [source, Policy.snapshot, policy]
    have hle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 2)))
      (f := (source L).snapshot.weights) (fun v _ => Nat.zero_le _) (Finset.mem_univ 0)
    change 0 < ∑ v ∈ (Finset.univ : Finset (Fin 2)), (source L).snapshot.weights v
    omega

theorem bind : Bind system policy interface () := by
  intro v i _ _
  refine ⟨⟨source (ledger i), rfl⟩, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : s = source (ledger i) := hs
    subst s
    refine ⟨source_bound _ ?_, ?_, rfl⟩
    · by_cases h : i = 0 <;> simp [ledger, h]
    · simp [Installed, Policy.installed, InstalledPair.logs, policy, source, interface]
  · intro a b hab
    have hab' : (a, b) = (forkSource, forkSource) := hab
    cases hab'
    have hb : Bound (V := Fin 2) policy interface () forkSource := by
      refine ⟨⟨by simp [interface], rfl, rfl⟩, ?_, Or.inr ⟨rfl, rfl⟩, ?_⟩
      · simp [forkSource, source]
      · exact (source_bound [] (by simp)).2.2.2
    exact ⟨hb, hb, rfl, rfl, rfl⟩
  · ext p
    simp [system, interface]

theorem below_empty (s : Source (Fin 2)) (h : 0 < total s.snapshot.weights) (f : ℚ)
    (hf : 0 < f) : Below s.snapshot.weights ∅ f := by
  refine ⟨h, ?_⟩
  simp only [mass, Finset.sum_empty, Nat.cast_zero]
  exact mul_pos hf (by exact_mod_cast h)

theorem horizon_budget : HorizonBudget system interface () := by
  intro v i _ _ a b hab
  have hab' : (a, b) = (forkSource, forkSource) := hab
  cases hab'
  exact ⟨below_empty _ (source_bound [] (by simp)).2.2.2 _ (by positivity),
    below_empty _ (source_bound [] (by simp)).2.2.2 _ (by positivity)⟩

theorem pair_budget (ahead : Time) : PairBudget system interface ahead () := by
  intro v i _ _ a b hab
  have hab' : (a, b) = (forkSource, forkSource) := hab
  cases hab'
  exact Or.inl (below_empty _ (source_bound [] (by simp)).2.2.2 _ (by positivity))

/-- The node really checks an incompatible fork, whose empty signer set fails
the two-thirds quorum. That test is included in Bind and both fault budgets. -/
theorem rejected_fork :
    (forkSource, forkSource) ∈ interface.tests () 0 1 ∧
    ¬ Compatible forkSource.chain ((system.trace ()).read () 0 1) ∧
    ¬ (0 < total forkSource.snapshot.weights ∧
       2 * total forkSource.snapshot.weights ≤
         3 * mass forkSource.snapshot.weights ∅) ∧
    Bind system policy interface () ∧ HorizonBudget system interface () ∧
    PairBudget system interface 0 () := by
  refine ⟨rfl, ?_, ?_, bind, horizon_budget, pair_budget 0⟩
  · simp [forkSource, system, ledger, Compatible]
  · simp [mass]
    have := (source_bound [] (by simp)).2.2.2
    omega

theorem changing_adoption :
    (source []).snapshot.weights ≠ (source [7]).snapshot.weights ∧
    (policy.snapshot (logOf [8, 7, 7])).2 = (policy.snapshot (logOf [7])).2 := by
  have h : (source []).snapshot.weights ≠ (source [7]).snapshot.weights := by
    intro e
    have := congrFun e 1
    simp [source, Policy.snapshot, Policy.replay, Policy.step, logOf, policy] at this
  exact ⟨h, by simp [Policy.snapshot, Policy.replay, Policy.step, logOf, policy]⟩

/-- A genesis source attached cosmetically to a changed candidate is rejected.
An old source on an actually old candidate remains permitted. -/
theorem stale_not_installed :
    ¬ Installed (V := Fin 2) policy interface () { source [] with chain := [7] } := by
  simp [Installed, Policy.installed, InstalledPair.logs, policy, interface, source, logOf]

/-- Distinct owners may safely use the same local nonce. -/
def twoOwners : Policy (Fin 2) :=
  { policy with
    authorized := fun x => x = 7 ∨ x = 9
    owner := fun x => if x = 7 then some 0 else some 1
    nonce := fun _ => 0 }

theorem cross_owner_fresh : Fresh twoOwners [.request 9 0] 7 := by
  simp [Fresh, twoOwners, Policy.replay, Policy.step, Policy.replayKey, policy]

def ownerless : Policy (Fin 2) :=
  { twoOwners with owner := fun _ => none }

theorem ownerless_fresh : Fresh ownerless [.request 9 0] 7 := by
  simp [Fresh, ownerless, twoOwners, Policy.replay, Policy.step, Policy.replayKey, policy]

/-- Cosmetic tests of an incompatible fork cannot justify the nonempty read.
Bind by itself remains fork-permissive, but full extraction rejects this control. -/
theorem irrelevant_tests_not_execution : ¬ Nonempty (ExecutionBinding system policy interface) := by
  rintro ⟨B⟩
  have hc := B.readTestCoverage () () 0 1 ⟨trivial, by simp [system]⟩ (by decide)
    (by simp [System.pt, system, EnvPoint.HonestAt]) rfl
  rcases hc with empty | ⟨j, e, _, he, _⟩
  · simp [interface, ledger] at empty
  · simp [interface] at he

def failedSameChain : Interface system :=
  { interface with events := fun _ _ i =>
      {e | e.candidate = ledger i ∧ e.passed = false} }

/-- Failed checks on the exact returned chain still cannot justify a read. -/
theorem failed_same_chain_not_execution :
    ¬ Nonempty (ExecutionBinding system policy failedSameChain) := by
  rintro ⟨B⟩
  have hc := B.readTestCoverage () () 0 1 ⟨trivial, by simp [system]⟩ (by decide)
    (by simp [System.pt, system, EnvPoint.HonestAt]) rfl
  rcases hc with empty | ⟨j, e, _, he, passed, _⟩
  · simp [failedSameChain, interface, ledger] at empty
  · have failed : e.passed = false := he.2
    rw [failed] at passed
    contradiction

theorem structurally_processed : Processed policy serves [] 7 0 (logOf [7]) := by
  rw [Processed, ite_eq_left (show policy.departure 7 from trivial)]
  refine ⟨[], 1, 0, [], ?_, by decide, by decide, trivial, ?_⟩
  · rfl
  · intro before h f after he
    have := congrArg List.length he
    simp at this

/-- Unlike a single changed-vector example, every later governing observation
reflects the deposit, independently of whether further tests are performed. -/
theorem governing_adoption (v : Fin 2) (i : Nat) (hi : 1 ≤ i) :
    ∀ s ∈ interface.governing () v i,
      [.request 7 0] <+: s.log ∧ serves.reflects 7 s.snapshot.weights := by
  intro s hs
  have hs' : s = source (ledger i) := hs
  subst s
  have hn : i ≠ 0 := by omega
  simp [ledger, hn, source, logOf, serves, Policy.snapshot, Policy.replay,
    Policy.step, policy]

theorem reads : ReadBinding system interface () := by
  intro g v i _
  constructor
  · rfl
  · by_cases hi : i = 0 <;>
      simp [system, interface, ledger, hi, List.eraseDups, List.eraseDupsBy,
        List.eraseDupsBy.loop]

theorem paths : PathBinding system interface () := by
  intro g v i _
  constructor
  · ext p
    simp [system, interface]
  · intro s hs
    have he : s = source (ledger i) := hs
    subst s
    rfl

theorem advertised : ∃ A : Advertisement (Fin 2), policy ∈ A.supports := by
  exact ⟨⟨{policy}, ⟨policy, rfl⟩,
    fun P h => by have : P = policy := h; subst P; exact admissible,
    fun P h => by
      have : P = policy := h
      subst P
      refine ⟨by simp [policy], by simp [policy], by simp [policy],
        by simp [policy], by simp [policy], ?_⟩
      intro s x t hx
      simp [Policy.step, hx],
    fun P h => by have : P = policy := h; subst P; exact serves⟩, rfl⟩

end Control

variable {V : Type} [Fintype V] [DecidableEq V]

theorem goldilocks_unitWeights (s : Goldilocks.AsChainShape.Setup) :
    UnitWeights (Model.sysOf Goldilocks.AsChainShape.schema
      (Shape.compiled (Goldilocks.AsChainShape.goldilocks s)) V) := by
  apply default_unitWeights
  intro r v i
  change Observations.reindex r.2.key.symm {} = {}
  simp only [Observations.reindex, Snapshot.reindex, unitSnapshot, Set.image_singleton,
    Set.image_empty, Observations.mk.injEq]
  exact ⟨rfl, trivial⟩

theorem epbs_unitWeights (ep : EpbsGoldilocks.EpbsParams) :
    UnitWeights (EpbsGoldilocks.epbsSystem ep V) := by
  apply default_unitWeights
  intro r v i
  change Observations.reindex r.2.key.symm {} = {}
  simp only [Observations.reindex, Snapshot.reindex, unitSnapshot, Set.image_singleton,
    Set.image_empty, Observations.mk.injEq]
  exact ⟨rfl, trivial⟩

theorem goldilocks_static (s : Goldilocks.AsChainShape.Setup)
    (a : Goldilocks.ContractAssumptions s)
    (D : Service (Goldilocks.goldilocksContract a (Goldilocks.contract_coefficients s a)).Idx) :
    CorrectProtocol ⟨Goldilocks.goldilocksContract a (Goldilocks.contract_coefficients s a), D,
      fun _ => none, by intros; contradiction⟩
      (.static (Model.sysOf Goldilocks.AsChainShape.schema
        (Shape.compiled (Goldilocks.AsChainShape.goldilocks s)) V)
        (Shape.shapeProgress (Goldilocks.AsChainShape.goldilocks s) V)) ↔
    Consensus.CorrectProtocol (Model.sysOf Goldilocks.AsChainShape.schema
      (Shape.compiled (Goldilocks.AsChainShape.goldilocks s)) V)
      (Shape.shapeProgress (Goldilocks.AsChainShape.goldilocks s) V)
      (Goldilocks.goldilocksContract a (Goldilocks.contract_coefficients s a)) :=
  static_iff _ _ _ D (goldilocks_unitWeights s)

theorem epbs_static (ep : EpbsGoldilocks.EpbsParams) (D : Service ℕ+) :
    CorrectProtocol ⟨EpbsGoldilocks.epbsContract ep, D, fun _ => none,
      by intros; contradiction⟩
      (.static (EpbsGoldilocks.epbsSystem ep V) (EpbsGoldilocks.epbsProgress ep V)) ↔
    Consensus.CorrectProtocol (EpbsGoldilocks.epbsSystem ep V) (EpbsGoldilocks.epbsProgress ep V)
      (EpbsGoldilocks.epbsContract ep) :=
  static_iff _ _ _ D (epbs_unitWeights ep)

end
end Consensus.Valset
end
