module
public import ConsensusLean.Dynamic.Spec.Shape
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Positivity

/-! # Rejection controls for the canonical-membership binding contract

A finite two-slot system whose tables are canonical membership of applied sets. It satisfies
`Bind`, `ReadBinding`, `PathBinding` and both fault budgets, while each control below is
rejected by the exact clause that names it: a fork quorum that fails, a cosmetically stale
table, tests that do not cover the read, an unpinned PKI, an applied set that is not downward
closed per owner, and an engine that counts with a stale table of the parent chain. -/

@[expose] public section
namespace Consensus.Valset
noncomputable section

namespace Control

/-- An exit request by slot 1 with nonce 0, in the problem-fixed transaction format. -/
def exitTx : Tx := Nat.pair 2 (Nat.pair 0 0)

/-- Each root of a toy ledger is a request transaction followed by a handoff marker. -/
theorem exitTx_ne : exitTx ≠ 8 := by decide

def logOf (L : Ledger) : CommittedLog :=
  L.flatMap fun x => [.request x 0, .handoff 1 0]

/-- A table that applies its whole log, captured at the end of `L`. -/
def source (L : Ledger) : Source (Fin 2) :=
  ⟨⟨L.length, L.getLastD 0, membersOn (logOf L) (Finset.range (logOf L).length)⟩,
    L, L, logOf L, Finset.range (logOf L).length⟩

/-- The genesis table authenticated on the incompatible fork `[8]`. -/
def forkSource : Source (Fin 2) := { source [] with chain := [8] }

def ledger (i : Nat) : Ledger := if i = 0 then [] else [exitTx]

theorem members_nil :
    (membersOn (logOf []) (Finset.range (logOf []).length) : Weight (Fin 2)) = fun _ => 1 := by
  funext i
  fin_cases i <;> simp [logOf, membersOn, genesis]

theorem members_exit :
    (membersOn (logOf [exitTx]) (Finset.range (logOf [exitTx]).length) : Weight (Fin 2)) =
      ![1, 0] := by
  funext i
  fin_cases i <;>
    simp [logOf, membersOn, List.zipIdx, memberStep, exitTx, Request.decode, applyRequest,
      genesis, Function.update]

theorem total_source (L : Ledger) (h : L = [] ∨ L = [exitTx]) :
    0 < total (source L).snapshot.weights := by
  rcases h with rfl | rfl
  · change 0 < total
      (membersOn (logOf []) (Finset.range (logOf []).length) : Weight (Fin 2))
    rw [members_nil]
    decide
  · change 0 < total
      (membersOn (logOf [exitTx]) (Finset.range (logOf [exitTx]).length) : Weight (Fin 2))
    rw [members_exit]
    decide

def system : WSystem (Fin 2) where
  schema := ⟨Unit, fun _ => some ()⟩
  Run := Unit
  trace _ :=
    { point :=
        { env := ⟨1, by decide, 1, by decide, fun _ _ => true⟩
          faultyAt := fun _ => ∅
          faultyAt_mono := monotone_const
          horizon := 4
          submit := fun v t => if v = 0 ∧ t = 0 then [exitTx] else [] }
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
  governingOf _ L := {source L}
  tests _ _ _ := {(forkSource, forkSource)}
  events _ _ _ := ∅
  adoptedChain _ _ i := ledger i
  authentic _ s := s = source [] ∨ s = source [exitTx] ∨ s = forkSource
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

theorem appliedSet_range (L : CommittedLog) :
    AppliedSet (Fintype.card (Fin 2)) L (Finset.range L.length) :=
  ⟨fun _ hi => Finset.mem_range.mp hi,
    fun _ hi _ hj _ _ => Finset.mem_range.mpr (hj.trans (Finset.mem_range.mp hi))⟩

theorem source_bound (L : Ledger) (h : L = [] ∨ L = [exitTx]) :
    Bound interface () (source L) := by
  refine ⟨⟨?_, rfl, rfl⟩, List.prefix_refl _, appliedSet_range _, rfl⟩
  rcases h with rfl | rfl <;> simp [interface]

theorem fork_bound : Bound interface () forkSource :=
  ⟨⟨Or.inr (Or.inr rfl), rfl, rfl⟩, List.nil_prefix, appliedSet_range _, rfl⟩

theorem ledger_cases (i : Nat) : ledger i = [] ∨ ledger i = [exitTx] := by
  by_cases h : i = 0 <;> simp [ledger, h]

theorem bind : Bind system interface () := by
  intro v i _ _
  refine ⟨⟨source (ledger i), rfl⟩, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : s = source (ledger i) := hs
    subst s
    exact ⟨source_bound _ (ledger_cases i), List.prefix_refl _, rfl⟩
  · intro a b hab
    have hab' : (a, b) = (forkSource, forkSource) := hab
    cases hab'
    exact ⟨fork_bound, fork_bound, rfl, List.prefix_refl _, List.nil_prefix,
      subset_refl _, ⟨source [], rfl, rfl, rfl, rfl, rfl⟩,
      ⟨source [], rfl, rfl, rfl, rfl, rfl⟩⟩
  · ext p
    simp [system, interface]

theorem below_empty (s : Source (Fin 2)) (h : 0 < total s.snapshot.weights) (f : ℚ)
    (hf : 0 < f) : Below s.snapshot.weights ∅ f := by
  refine ⟨h, ?_⟩
  simp only [mass, Finset.sum_empty, Nat.cast_zero]
  exact mul_pos hf (by exact_mod_cast h)

theorem fork_total : 0 < total forkSource.snapshot.weights := total_source [] (Or.inl rfl)

theorem horizon_budget : HorizonBudget system interface () := by
  intro v i _ _ a b hab
  have hab' : (a, b) = (forkSource, forkSource) := hab
  cases hab'
  exact ⟨below_empty _ fork_total _ (by positivity), below_empty _ fork_total _ (by positivity)⟩

theorem pair_budget (ahead : Time) : PairBudget system interface ahead () := by
  intro v i _ _ a b hab
  have hab' : (a, b) = (forkSource, forkSource) := hab
  cases hab'
  exact Or.inl (below_empty _ fork_total _ (by positivity))

/-- The node really checks an incompatible fork, whose empty signer set fails the two-thirds
quorum. That test is included in Bind and both fault budgets. -/
theorem rejected_fork :
    (forkSource, forkSource) ∈ interface.tests () 0 1 ∧
    ¬ Compatible forkSource.chain ((system.trace ()).read () 0 1) ∧
    ¬ (0 < total forkSource.snapshot.weights ∧
       2 * total forkSource.snapshot.weights ≤ 3 * mass forkSource.snapshot.weights ∅) ∧
    Bind system interface () ∧ HorizonBudget system interface () ∧
    PairBudget system interface 0 () := by
  refine ⟨rfl, ?_, ?_, bind, horizon_budget, pair_budget 0⟩
  · simp [forkSource, source, system, ledger, Compatible, exitTx_ne, exitTx_ne.symm]
  · have := fork_total
    simp only [mass, Finset.sum_empty]
    omega

/-- A genesis table attached cosmetically to the changed chain `[exitTx]` is not the table
that chain installs, so governing exactness (`governing = governingOf adopted`) and the
`SameTable` test clauses reject it. An old table on an actually old chain remains permitted. -/
theorem stale_not_installed :
    (¬ ∃ p ∈ interface.governingOf () [exitTx],
      p.SameTable { source [] with chain := [exitTx] }) ∧
    ∃ p ∈ interface.governingOf () [], p.SameTable (source []) := by
  refine ⟨?_, source [], rfl, rfl, rfl, rfl, rfl⟩
  rintro ⟨p, hp, _, _, hlog, _⟩
  have hp' : p = source [exitTx] := hp
  subst p
  simp [source, logOf] at hlog

/-- Cosmetic tests of an incompatible fork cannot justify the nonempty read. Bind by itself
remains fork-permissive, but full extraction rejects this control. -/
theorem irrelevant_tests_not_execution : ¬ Nonempty (ExecutionBinding system interface) := by
  rintro ⟨B⟩
  have hc := B.readTestCoverage () () 0 1 ⟨trivial, by simp [system]⟩ (by decide)
    (by simp [System.pt, system, EnvPoint.HonestAt]) rfl
  rcases hc with empty | ⟨j, e, _, he, _⟩
  · simp [interface, ledger] at empty
  · simp [interface] at he

def failedSameChain : Interface system :=
  { interface with events := fun _ _ i => {e | e.candidate = ledger i ∧ e.passed = false} }

/-- Failed checks on the exact returned chain still cannot justify a read. -/
theorem failed_same_chain_not_execution :
    ¬ Nonempty (ExecutionBinding system failedSameChain) := by
  rintro ⟨B⟩
  have hc := B.readTestCoverage () () 0 1 ⟨trivial, by simp [system]⟩ (by decide)
    (by simp [System.pt, system, EnvPoint.HonestAt]) rfl
  rcases hc with empty | ⟨j, e, _, he, passed, _⟩
  · simp [failedSameChain, interface, ledger] at empty
  · have failed : e.passed = false := he.2
    rw [failed] at passed
    contradiction

theorem reads : ReadBinding system interface () := by
  intro g v i _
  refine ⟨rfl, ?_⟩
  rcases ledger_cases i with h | h <;>
    simp [system, interface, h, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

theorem paths : PathBinding system interface () := by
  intro g v i _
  constructor
  · ext p
    simp [system, interface]
  · intro s hs
    have he : s = source (ledger i) := hs
    subst s
    rfl

/-- The asymmetric weights of `[exitTx]`: slot 1 exited. -/
def exitWeights : Weight (Fin 2) :=
  membersOn (logOf [exitTx]) (Finset.range (logOf [exitTx]).length)

theorem exitWeights_eq : exitWeights = ![1, 0] := members_exit

/-- The nonidentity run key exchanging the two slots. -/
def swapKey : Slot (Fin 2) ≃ Fin 2 := Equiv.swap 0 1

/-- A nonidentity PKI moves the asymmetric slot weights of `[exitTx]`; leaving the observed
vector in slot order is rejected by source binding. -/
def swappedSource : Source (Fin 2) :=
  { source [exitTx] with snapshot.weights := pull swapKey exitWeights }

def swappedInterface : Interface system :=
  { interface with
    authentic := fun r s => interface.authentic r s ∨ s = swappedSource
    runKey := fun _ => swapKey }

theorem mapped_source_bound : Bound swappedInterface () swappedSource :=
  ⟨⟨Or.inr rfl, rfl, rfl⟩, List.prefix_refl _, appliedSet_range _, rfl⟩

theorem mapped_source_not_cosmetic :
    swappedSource.snapshot.weights 0 = 0 ∧ swappedSource.snapshot.weights 1 = 1 ∧
    ¬ Bound swappedInterface () (source [exitTx]) := by
  have hw : swappedSource.snapshot.weights = pull swapKey ![1, 0] := by
    change pull swapKey exitWeights = _
    rw [exitWeights_eq]
  refine ⟨by rw [hw]; rfl, by rw [hw]; rfl, ?_⟩
  intro h
  have h0 := congrFun h.2.2.2 0
  change exitWeights 0 = pull swapKey exitWeights 0 at h0
  rw [exitWeights_eq] at h0
  exact absurd h0 (by decide)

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

def boolSystem : WSystem Bool where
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
  ⟨⟨1, exitTx, pull boolKey exitWeights⟩, [exitTx], [exitTx], logOf [exitTx],
    Finset.range (logOf [exitTx]).length⟩

def boolInterface : Interface boolSystem where
  governing _ _ _ := {boolSource}
  governingOf _ _ := {boolSource}
  tests _ _ _ := ∅
  events _ _ _ := ∅
  adoptedChain _ _ _ := [exitTx]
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

/-- A non-Fin person type has separately typed slot and person vectors, and the observed
source binds only after resolving the nontrivial run key. -/
theorem bool_source_bound :
    boolInterface.runKey () 0 = true ∧ boolInterface.runKey () 1 = false ∧
    boolSource.snapshot.weights true = 1 ∧ boolSource.snapshot.weights false = 0 ∧
    Bound boolInterface () boolSource := by
  have hw : boolSource.snapshot.weights = pull boolKey ![1, 0] := by
    change pull boolKey exitWeights = _
    rw [exitWeights_eq]
  refine ⟨rfl, rfl, by rw [hw]; rfl, by rw [hw]; rfl, ?_⟩
  exact ⟨⟨rfl, rfl, rfl⟩, List.prefix_refl _, appliedSet_range _, rfl⟩

/-- Two requests by the same owner (slot 1): an exit at index 0 and another exit at index 1. -/
def twoExits : CommittedLog :=
  [.request exitTx 0, .request (Nat.pair 2 (Nat.pair 0 1)) 0]

theorem twoExits_owner (j : Nat) (hj : j < 2) : ownerAt 2 twoExits j = some 1 := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · simp [ownerAt, twoExits, exitTx, Request.decode]
  · simp [ownerAt, twoExits, Request.decode]

/-- **Applied sets are downward closed per owner.** Applying an owner's second request without
its first is rejected, and a table claiming that applied set is not bound. -/
theorem applied_skip_rejected :
    ¬ AppliedSet 2 twoExits {1} ∧
    ¬ Bound interface () { source [] with log := twoExits, applied := {1} } := by
  have hn : ¬ AppliedSet 2 twoExits {1} := by
    intro h
    have := h.perOwner 1 (Finset.mem_singleton_self 1) 0 (by decide)
      (by rw [twoExits_owner 0 (by decide)]; simp)
      (by rw [twoExits_owner 0 (by decide), twoExits_owner 1 (by decide)])
    simp at this
  exact ⟨hn, fun h => hn h.2.2.1⟩

/-- A deposit by slot 0 followed by an exit by slot 1. -/
def crossOwners : CommittedLog :=
  [.request (Nat.pair 1 (Nat.pair 2 0)) 0, .request exitTx 0]

/-- Per-owner closure is not a global prefix: the second owner's request may apply before
the first owner's. -/
theorem applied_cross_owner_ok : AppliedSet 2 crossOwners {1} := by
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_singleton] at hi
    subst i
    decide
  · intro i hi j hj _ heq
    simp only [Finset.mem_singleton] at hi
    subst i
    have hj0 : j = 0 := by omega
    subst j
    simp [ownerAt, crossOwners, exitTx, Request.decode] at heq

/-- An engine that counts the parent chain `[exitTx]` with its stale genesis table. The pair
passes every other test clause of `Bind`: both roles are bound, on one chain, with nested
logs and applied sets inside the parent's committed log. -/
def staleTable : Source (Fin 2) := { source [] with chain := [exitTx, 8] }

def staleSystem : WSystem (Fin 2) :=
  { system with
    weights := fun _ _ i =>
      { readSnapshots := fun _ => {(source (ledger i)).snapshot}
        uses := {(staleTable.snapshot, staleTable.snapshot)} } }

def staleInterface : Interface staleSystem :=
  { interface with
    tests := fun _ _ _ => {(staleTable, staleTable)}
    authentic := fun r s => interface.authentic r s ∨ s = staleTable }

theorem stale_pair_clauses :
    Bound staleInterface () staleTable ∧
      staleTable.log <+: staleInterface.commitLog () staleTable.chain.dropLast ∧
      staleTable.applied ⊆ staleTable.applied :=
  ⟨⟨⟨Or.inr rfl, rfl, rfl⟩, List.nil_prefix, appliedSet_range _, rfl⟩, List.nil_prefix,
    subset_refl _⟩

/-- **A stale counting table fails Bind's `SameTable` clause.** The parent chain `[exitTx]`
installs only its own table, which applies the exit; the genesis table is not it. -/
theorem stale_table_not_bind : ¬ Bind staleSystem staleInterface () := by
  intro h
  obtain ⟨-, -, htests, -⟩ := h 0 0 (by decide)
    (by simp [System.pt, staleSystem, system, EnvPoint.HonestAt])
  obtain ⟨-, -, -, -, -, -, ⟨p, hp, _, _, hlog, _⟩, -⟩ :=
    htests staleTable staleTable rfl
  have hp' : p = source [exitTx] := hp
  subst p
  simp [staleTable, source, logOf] at hlog

end Control

end
end Consensus.Valset
end
