module
public import ConsensusLean.Spec.Problem.CorrectProtocol
public import ConsensusLean.Spec.Shape.Obligations
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import Mathlib.Tactic.Linarith

/-! # Dynasty contract envelope (not certified)

This file is deliberately outside every Lake library and the generated roots.
Check with `python3 drafts/check-dynasty.py`. All names are siblings,
not replacements of the reviewed definitions. Open proof contracts are `Prop`
definitions, never axioms or proofs with placeholders.

Weights are frozen and undiscounted, including inactivity scores frozen at
capture. PENDING SCOPE DECISION: the recommended two snapshot scopes and charge
times below remain a draft, not an approved change to correctness.
-/

@[expose] public section

namespace Consensus.Draft.Dynasty

abbrev Weight (V : Type) := V → Nat

def mass {V : Type} (w : Weight V) (A : Finset V) : Nat := ∑ v ∈ A, w v

def total {V : Type} [Fintype V] (w : Weight V) : Nat := mass w Finset.univ

def unit {V : Type} : Weight V := fun _ => 1

theorem mass_unit {V : Type} (A : Finset V) : mass unit A = A.card := by
  simp [mass, unit]

theorem total_unit {V : Type} [Fintype V] : total (unit : Weight V) = Fintype.card V := by
  simp [total, mass_unit]

/-- Index alone is not authentication: the capture root binds the fork-local
handoff. Equal vectors with different provenance are not the same snapshot. -/
structure Snapshot (V : Type) where
  index : Nat
  captureRoot : Nat
  weights : Weight V

def unitSnapshot (V : Type) : Snapshot V := ⟨0, 0, unit⟩

/-- The two observables have different scopes. `readSnapshots` is specific to
the output/read certificate. `uses` covers certificates validated or used by an
honest state, including historical certificates and late cache adoption. -/
structure Observations (V Id : Type) where
  readSnapshots : Id → Set (Snapshot V) := fun _ => {unitSnapshot V}
  uses : Set (Snapshot V × Snapshot V) := {(unitSnapshot V, unitSnapshot V)}

/-- L0 extension. The authenticated/counting predicate is part of the reviewed
instance semantics, not an unconstrained equality of stake vectors. -/
structure System (V : Type) extends Consensus.System V where
  weights : Run → V → Nat → Observations V schema.Id := fun _ _ _ => {}
  countedRead : Run → schema.Id → V → Nat → Snapshot V → Prop :=
    fun _ _ _ _ p => p = unitSnapshot V
  validationUse : Run → V → Nat → Snapshot V → Snapshot V → Prop :=
    fun _ _ _ p q => p = unitSnapshot V ∧ q = unitSnapshot V

namespace System

variable {V : Type} (S : System V)

/-- Membership is exact, not just sound, so budget snapshots cannot be hidden.
Read bindings must be established from actual authenticated certificate history
by the concrete instance; `countedRead` is not a new environment assumption. -/
structure Laws : Prop where
  base : S.toSystem.Laws
  read_exact : ∀ r g v i p,
    p ∈ (S.weights r v i).readSnapshots g ↔ S.countedRead r g v i p
  use_exact : ∀ r v i p q,
    (p, q) ∈ (S.weights r v i).uses ↔ S.validationUse r v i p q
  read_mono : ∀ r g v i j, i ≤ j →
    (S.weights r v i).readSnapshots g ⊆ (S.weights r v j).readSnapshots g
  use_mono : ∀ r v i j, i ≤ j →
    (S.weights r v i).uses ⊆ (S.weights r v j).uses

variable [Fintype V] [DecidableEq V]

def AccountablySafe (r : S.Run) (α : ℚ) (g : S.schema.Id) (t₀ : Time) : Prop :=
  ∀ u v i j, (S.trace r).InCuts t₀ i → (S.trace r).InCuts t₀ j →
    (S.trace r).point.HonestAt u ((S.trace r).cutTime i) →
    (S.trace r).point.HonestAt v ((S.trace r).cutTime j) →
    Compatible ((S.trace r).read g u i) ((S.trace r).read g v j) ∨
      ∃ p, p ∈ (S.weights r u i).readSnapshots g ∧
        p ∈ (S.weights r v j).readSnapshots g ∧ 0 < total p.weights ∧
        α * (total p.weights : ℚ) ≤
          mass p.weights (Consensus.convicted (S.convicts r) (S.view r u i ∪ S.view r v j))

/-- Both members of every honest-use pair, including pre-GST historical use,
are charged at the horizon. Counted `HealthyOn` is retained separately. -/
def StakeHealthy (β : ℚ) (r : S.Run) : Prop :=
  ∀ v i, i ≤ (S.trace r).cuts → (S.trace r).point.HonestAt v ((S.trace r).cutTime i) →
    ∀ p q, (p, q) ∈ (S.weights r v i).uses →
      ∀ a ∈ [p, q],
        (mass a.weights ((S.trace r).point.faultyAt (S.trace r).point.horizon) : ℚ) <
          β * (total a.weights : ℚ)

/-- Minimal honest-row budget at the consuming cut's fault time, not the
snapshot capture time. One side of each dual quorum suffices. No liveness
claim is inferred from this budget. -/
def SafeWeights (r : S.Run) : Prop :=
  ∀ v i, i ≤ (S.trace r).cuts → (S.trace r).point.HonestAt v ((S.trace r).cutTime i) →
    ∀ p q, (p, q) ∈ (S.weights r v i).uses →
      ∃ a ∈ [p, q], 0 < total a.weights ∧
        3 * mass a.weights ((S.trace r).point.faultyAt ((S.trace r).cutTime i)) <
          2 * total a.weights

/-- Convenient sufficient budget, with explicit theta range on its bridge. -/
def StockBudget (θ : ℚ) (r : S.Run) : Prop :=
  ∀ v i, i ≤ (S.trace r).cuts → (S.trace r).point.HonestAt v ((S.trace r).cutTime i) →
    ∀ p q, (p, q) ∈ (S.weights r v i).uses →
      ∀ a ∈ [p, q], 0 < total a.weights ∧
        (mass a.weights ((S.trace r).point.faultyAt ((S.trace r).cutTime i)) : ℚ) <
          (1 - θ) * (total a.weights : ℚ)

omit [DecidableEq V] in
theorem stockBudget_safeWeights {θ : ℚ} (hθ : 1 / 2 ≤ θ) (r : S.Run)
    (h : S.StockBudget θ r) : S.SafeWeights r := by
  intro v i hi hv p q hp
  obtain ⟨hpos, hb⟩ := h v i hi hv p q hp p (by simp)
  refine ⟨p, by simp, hpos, ?_⟩
  have hw : (0 : ℚ) ≤ total p.weights := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_right hθ hw
  have hh : (3 : ℚ) *
      mass p.weights ((S.trace r).point.faultyAt ((S.trace r).cutTime i)) <
      2 * total p.weights := by linarith
  exact_mod_cast hh

variable {Prog : Type}

def Healthy (X : External S.toSystem) (K : Contract Prog) (g : Time) (r : S.Run) : Prop :=
  S.toSystem.Healthy X K g r ∧ S.StakeHealthy K.params.β r

def Sleepy (X : External S.toSystem) (K : Contract Prog) (r : S.Run) : Prop :=
  S.toSystem.Sleepy X K r ∧ S.SafeWeights r

def Outage (X : External S.toSystem) (K : Contract Prog) (T b₀ b₁ : Time) (r : S.Run) : Prop :=
  S.toSystem.Outage X K T b₀ b₁ r ∧ S.SafeWeights r

/-- Prefix preservation is equality at every retained cut, for both observables
and their semantic bindings; merely preserving the final current vector is not
enough. The original prefixClosed remains required. -/
structure Adequate (X : Progress S.toSystem Prog) : Prop where
  base : S.toSystem.Adequate X
  prefixClosed : ∀ r, S.Valid r → ∀ b : Time, 0 ≤ b → b ≤ (S.trace r).point.horizon →
    ∃ r', S.Valid r' ∧ (S.trace r').PrefixOf (S.trace r) b ∧
      (∀ v i, i ≤ (S.trace r').cuts → S.view r' v i = S.view r v i) ∧
      (S.log r').AgreesUpTo (S.log r) b ∧ (S.Excuse r' → S.Excuse r) ∧
      (∀ π c s t, t ≤ b → X.holds π c s t (S.trace r).point (X.ext r) →
        X.holds π c s t (S.trace r').point (X.ext r')) ∧
      (∀ t, X.selected (S.trace r').point.env (X.ext r') t =
        X.selected (S.trace r).point.env (X.ext r) t) ∧
      (∀ v i, i ≤ (S.trace r').cuts → S.weights r' v i = S.weights r v i) ∧
      (∀ g v i p, i ≤ (S.trace r').cuts →
        (S.countedRead r' g v i p ↔ S.countedRead r g v i p)) ∧
      ∀ v i p q, i ≤ (S.trace r').cuts →
        (S.validationUse r' v i p q ↔ S.validationUse r v i p q)

end System

/-- L1/L2 state observables. Compilation forwards these unchanged; the L1
adapter reindexes validator weights through the run's key equivalence. -/
structure StateWeights (V Id State : Type) where
  observe : State → Observations V Id := fun _ => {}

/-- Default extension of a stock system; preserves reads, views and convictions
definitionally, including for ePBS's explicitly unit-pinned family. -/
def unitSystem {V : Type} (S : Consensus.System V) : System V := { S with }

def UnitStake {V : Type} (S : System V) : Prop :=
  ∀ r v i, S.weights r v i = ({} : Observations V S.schema.Id)

theorem unitSystem_unitStake {V : Type} (S : Consensus.System V) : UnitStake (unitSystem S) :=
  fun _ _ _ => rfl

/-- At an actual pair of reads the reader supplies nonemptiness, so this bridge
also covers the empty validator type without a global nonempty assumption. -/
theorem accountablySafe_unit {V : Type} [Fintype V]
    (S : Consensus.System V) (r : S.Run) (α : ℚ) (g : S.schema.Id) (t₀ : Time) :
    (unitSystem S).AccountablySafe r α g t₀ ↔ S.AccountablySafe r α g t₀ := by
  classical
  simp only [System.AccountablySafe, Consensus.System.AccountablySafe,
    Trace.AccountablySafe, unitSystem]
  constructor
  · intro h u v i j hi hj hu hv
    rcases h u v i j hi hj hu hv with hc | ⟨p, hp, _, _, hb⟩
    · exact Or.inl hc
    · have he : p = unitSnapshot V := hp
      subst p
      right
      dsimp only [unitSnapshot] at hb
      rw [total_unit, mass_unit] at hb
      convert hb using 1 <;> first | rfl | simp [mul_comm]
  · intro h u v i j hi hj hu hv
    rcases h u v i j hi hj hu hv with hc | hb
    · exact Or.inl hc
    · right
      refine ⟨unitSnapshot V, rfl, rfl, ?_, ?_⟩
      · simpa [unitSnapshot, total_unit] using Fintype.card_pos_iff.mpr ⟨u⟩
      · dsimp only [unitSnapshot]
        rw [total_unit, mass_unit]
        convert hb using 1 <;> first | rfl | simp [mul_comm]

/-! ## Concrete FG extension

No strategy callback is used. Registry application state is replayed input plus
an activation queue. The queue is popped before capture. The registry may read
the queue, so swapping pop/capture or capture/activate changes semantics.
-/

structure App where
  inputs : List Nat := []
  activationQueue : List Nat := []
  deriving DecidableEq

def App.update (a : App) (input : Nat) : App :=
  { a with inputs := a.inputs ++ [input] }

def App.pop (a : App) : App := { a with activationQueue := a.activationQueue.drop 1 }

def App.activate (a : App) (index : Nat) : App :=
  { a with activationQueue := a.activationQueue ++ [index] }

/-- Whole zero-input handoff cycle; the seed-reachable set is closed under
every activation index. Capture must see each of its intermediate phases as
the same snapshot, including the popped state actually captured by rotate. -/
def App.cycle (a : App) (index : Nat) : App := ((a.update 0).pop).activate index

inductive ZeroPath : App → Prop
  | seed : ZeroPath {}
  | update {a : App} : ZeroPath a → ZeroPath (a.update 0)
  | cycle {a : App} : ZeroPath a → ∀ index, ZeroPath (a.cycle index)

/-- Positivity is an admissibility law, not required to construct the unit
registry on n = 0. This distinction keeps all headline validator types. -/
structure Registry (n : Nat) where
  capture : App → Weight (Fin n)
  noop : ∀ a, ZeroPath a → ∀ index,
    capture (a.update 0) = capture a ∧
    capture (a.update 0).pop = capture a ∧
    capture (a.cycle index) = capture a

def Registry.Admissible {n : Nat} (R : Registry n) : Prop :=
  ∀ a, 0 < total (R.capture a)

def Registry.unit (n : Nat) : Registry n :=
  ⟨fun _ => Consensus.Draft.Dynasty.unit, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem Registry.zeroPath_capture {n : Nat} (R : Registry n) {a : App} (h : ZeroPath a) :
    R.capture a = R.capture {} := by
  induction h with
  | seed => rfl
  | update h ih => exact ((R.noop _ h 0).1).trans ih
  | cycle h index ih => exact ((R.noop _ h index).2.2).trans ih

/-- Registry families include the empty-population case, but positivity is
required only where the concrete FG can run (n ≥ 1). -/
structure Registries where
  registry : (n : Nat) → Registry n
  admissible : ∀ n, 0 < n → (registry n).Admissible

def unitRegistries : Registries where
  registry := Registry.unit
  admissible n hn _ := by simpa [Registry.unit, total_unit] using hn

structure Cfg (n : Nat) where
  dynasty : Nat
  startSlot : Nat
  previous : Snapshot (Fin n)
  current : Snapshot (Fin n)
  next : Snapshot (Fin n)
  app : App

structure FGParams extends Goldilocks.FG.FGParams where
  registry : Registry n := Registry.unit n

structure ChainState (n : Nat) extends Goldilocks.FG.ChainState n where
  cfg : Cfg n
  /-- Finalized slot is recovered from authenticated replay, not chosen by the
caller. Stock FG state stores only F's root and height. -/
  slots : Nat → Nat

structure FGBlock (n : Nat) extends Goldilocks.FG.FGBlock n where
  input : Nat := 0

def quorum {V : Type} [Fintype V] (p : Snapshot V) (A : Finset V) : Prop :=
  0 < total p.weights ∧ 2 * total p.weights ≤ 3 * mass p.weights A

def dualQuorum {n : Nat} (c : Cfg n) (A : Finset (Fin n)) : Prop :=
  quorum c.previous A ∧ quorum c.current A

instance {n : Nat} (c : Cfg n) (A : Finset (Fin n)) : Decidable (dualQuorum c A) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∧ (_ ∧ _)))

def bestFinal {n : Nat} (c : Cfg n) (s : Goldilocks.FG.ChainState n) : Option (Nat × Nat) :=
  s.pending.foldl (fun acc p =>
    if dualQuorum c (s.fin p.1) then
      match acc with
      | none => some p
      | some r => if r.1 < p.1 then some p else some r
    else acc) none

def heightEvents {n : Nat} (gp : Goldilocks.FG.FGParams)
    (c : Cfg n) (s : Goldilocks.FG.ChainState n) : Goldilocks.FG.ChainState n :=
  let t := match bestFinal c s with
    | some p => { s with F := p.2, hF := p.1 }
    | none => s
  let t := { t with pending := t.pending.filter (fun p => t.hF < p.1) }
  if dualQuorum c t.target ∧ (¬ t.previousHeightJustified ∨ t.hF = t.hj) then
    let ps := t.pending ++ [(t.h, t.Th)]
    Goldilocks.FG.ChainState.advance
      { t with J := t.Th, hj := t.h, pending := ps.drop (ps.length - 1),
                fin := Function.update t.fin t.h ∅ }
  else if dualQuorum c t.prog ∧ t.ThSlot + gp.δt ≤ t.s then
    Goldilocks.FG.ChainState.advance t
  else t

/-- At most one rotation, after finalization/pruning. Capture is fork-local to
the popped application state and root of this handoff block. -/
def rotate {n : Nat} (R : Registry n) (old : ChainState n)
    (s : Goldilocks.FG.ChainState n) (B : FGBlock n) (slots : Nat → Nat) : Cfg n :=
  let a := old.cfg.app.update B.input
  if old.h < s.h ∧ 0 < s.hF ∧ old.cfg.startSlot ≤ slots s.F then
    let popped := a.pop
    { dynasty := old.cfg.dynasty + 1, startSlot := B.slot,
      previous := old.cfg.current, current := old.cfg.next,
      next := ⟨old.cfg.dynasty + 2, B.root, R.capture popped⟩,
      app := popped.activate (old.cfg.dynasty + 1) }
  else { old.cfg with app := a }

def stateTransition (gp : FGParams) (s : ChainState gp.n) (B : FGBlock gp.n) :
    Option (ChainState gp.n) :=
  if s.s < B.slot ∧ ∀ a ∈ B.atts, a.WellFormed ∧ s.toChainState.validAtt a then
    let counted := { B.atts.foldl Goldilocks.FG.ChainState.processAtt
      { s.toChainState with s := B.slot } with L := B.root }
    let next := heightEvents gp.toFGParams s.cfg counted
    let slots := Function.update s.slots B.root B.slot
    some { next with cfg := rotate gp.registry s next B slots, slots := slots }
  else none

def initial (gp : FGParams) : ChainState gp.n :=
  let p : Snapshot (Fin gp.n) := ⟨0, gp.genesis, gp.registry.capture {}⟩
  { Goldilocks.FG.ChainState.init gp.toFGParams with
    cfg := ⟨0, 0, p, p, ⟨1, gp.genesis, p.weights⟩, {}⟩,
    slots := fun _ => 0 }

/-- Transparency concerns quorum weights and the projected FG state, not
equality of dynasty indices: unit rotations still advance the index. -/
def UnitCfg {n : Nat} (c : Cfg n) : Prop :=
  c.previous.weights = unit ∧ c.current.weights = unit ∧ c.next.weights = unit

/-- Exact threshold including the zero-population corner. The stock FG already
requires n ≥ 1; dropping positivity would make its n = 0 q-test true. -/
theorem unit_quorum_all_n (n k : Nat) :
    (0 < n ∧ 2 * n ≤ 3 * k) ↔ (0 < n ∧ (2 * n + 2) / 3 ≤ k) := by omega

theorem dualQuorum_unit {n : Nat} (c : Cfg n) (hc : UnitCfg c)
    (hn : 0 < n) (A : Finset (Fin n)) :
    dualQuorum c A ↔ (2 * n + 2) / 3 ≤ A.card := by
  simp only [dualQuorum, quorum, hc.1, hc.2.1, total_unit, mass_unit, Fintype.card_fin]
  omega

theorem rotate_unit {n : Nat} (s : ChainState n) (hs : UnitCfg s.cfg)
    (t : Goldilocks.FG.ChainState n) (B : FGBlock n) (slots : Nat → Nat) :
    UnitCfg (rotate (Registry.unit n) s t B slots) := by
  unfold rotate
  split
  · exact ⟨hs.2.1, hs.2.2, rfl⟩
  · exact hs

def replay (gp : FGParams) (blocks : List (FGBlock gp.n)) : Option (ChainState gp.n) :=
  blocks.foldl (fun acc b => acc.bind (fun s => stateTransition gp s b)) (some (initial gp))

/-- Certificate provenance is the pre-step cfg, including retained finality
bits consumed long after the target entry. No cfg.next is counted here. -/
def Uses {n : Nat} (c : Cfg n) (p : Snapshot (Fin n)) : Prop :=
  p = c.previous ∨ p = c.current

def countingState {n : Nat} (s : ChainState n) (B : FGBlock n) :
    Goldilocks.FG.ChainState n :=
  { B.atts.foldl Goldilocks.FG.ChainState.processAtt { s.toChainState with s := B.slot }
    with L := B.root }

def Counted (gp : FGParams) (chain : List (FGBlock gp.n)) (j : Nat)
    (c : Cfg gp.n) (votes : Finset (Fin gp.n)) : Prop :=
  ∃ pre B suf s t, chain = pre ++ B :: suf ∧ replay gp pre = some s ∧
    stateTransition gp s B = some t ∧ c = s.cfg ∧ dualQuorum c votes ∧
    ((∃ p, bestFinal c (countingState s B) = some p ∧ p.1 = j ∧
        votes = (countingState s B).fin j) ∨
      (j = s.h ∧ s.h < t.h ∧
        ((dualQuorum c (countingState s B).target ∧ votes = (countingState s B).target) ∨
          (¬ dualQuorum c (countingState s B).target ∧
            s.ThSlot + gp.δt ≤ B.slot ∧ votes = (countingState s B).prog))))

/-- Exact integer accountability target supplied by the critical proof lane.
Authentication reconstructs equal prefixes from block roots; it is not replay
injectivity assumed as a premise. The concrete instance binds read histories
and evidence to these counted certificates. -/
def ChainAccountability (gp : FGParams)
    (Authenticated : List (FGBlock gp.n) → List (FGBlock gp.n) → Prop)
    (Conflict : List (FGBlock gp.n) → List (FGBlock gp.n) → Nat → Nat → Prop)
    (Evidence : List (FGBlock gp.n) → List (FGBlock gp.n) → Finset (Fin gp.n)) : Prop :=
  ∀ c d s t, replay gp c = some s → replay gp d = some t → Authenticated c d →
    Conflict c d s.F t.F →
      ∃ j a b p qa qb, 1 ≤ j ∧ j ≤ min s.hF t.hF ∧
        Counted gp c j a qa ∧ Counted gp d j b qb ∧ Uses a p ∧ Uses b p ∧
        0 < total p.weights ∧
        2 * ((2 * total p.weights + 2) / 3) - total p.weights ≤
          mass p.weights (Evidence c d)

theorem bestFinal_unit (gp : Goldilocks.FG.FGParams) (c : Cfg gp.n) (hc : UnitCfg c)
    (s : Goldilocks.FG.ChainState gp.n) : bestFinal c s = gp.bestFinal s := by
  unfold bestFinal Goldilocks.FG.FGParams.bestFinal
  simp_rw [dualQuorum_unit c hc (by have := gp.hn; omega)]
  rfl

theorem heightEvents_unit (gp : Goldilocks.FG.FGParams) (c : Cfg gp.n) (hc : UnitCfg c)
    (s : Goldilocks.FG.ChainState gp.n) : heightEvents gp c s = gp.heightEvents s := by
  unfold heightEvents Goldilocks.FG.FGParams.heightEvents Goldilocks.FG.FGParams.finalizePrune
  rw [bestFinal_unit gp c hc]
  simp_rw [dualQuorum_unit c hc (by have := gp.hn; omega)]
  rfl

theorem stateTransition_unit (gp : FGParams) (s : ChainState gp.n) (hc : UnitCfg s.cfg)
    (B : FGBlock gp.n) :
    (stateTransition gp s B).map ChainState.toChainState =
      gp.toFGParams.stateTransition s.toChainState B.toFGBlock := by
  unfold stateTransition Goldilocks.FG.FGParams.stateTransition
  split
  · simp only [Option.map_some]
    exact congrArg some (heightEvents_unit gp.toFGParams s.cfg hc _)
  · rfl

/-- The row table is parameterized only at the four changed predicates. This
keeps every unaffected row exactly stock; instantiate it with chain reads and
ProposalLiveReady for L2, ledger reads and TxLive for L0. -/
structure Rows {V : Type} [Fintype V] [DecidableEq V] {Prog : Type}
    (S : Consensus.System V) (X : Progress S Prog) (K : Contract Prog)
    (Final : S.Run → S.schema.Id → Prop)
    (Healthy : Time → S.Run → Prop) (Sleepy : S.Run → Prop)
    (Outage : Time → Time → Time → S.Run → Prop)
    (Nested : S.Run → S.schema.Id → S.schema.Id → Prop)
    (Monotone : S.Run → S.schema.Id → Prop)
    (Safe : S.Run → S.schema.Id → Time → Prop)
    (Live : S.Run → S.schema.Id → Time → Capability → K.Idx → Prop)
    (Persist : S.Run → S.schema.Id → Time → Time → Prop) : Prop where
  nested : ∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → S.schema.output c₁ = some g₁ →
    S.schema.output c₂ = some g₂ → S.HoldsAlways (fun r => Nested r g₁ g₂)
  finalMonotone : ∀ g, S.schema.output .final = some g → S.HoldsAlways (fun r => Monotone r g)
  finalAccountable : ∀ g, S.schema.output .final = some g →
    S.Holds (fun _ => True) (fun r => Final r g)
  healthyLive : ∀ cap g, S.schema.output cap = some g → ∀ i gst, S.Holds
    (fun r => Healthy gst r ∧ S.prog X K cap i (S.ready K gst r) (S.pt r).horizon r)
    (fun r => Live r g (S.heal K cap i gst r) cap i)
  sleepySafe : ∀ cap g, (cap = .available ∨ cap = .stable) → S.schema.output cap = some g →
    S.Holds Sleepy (fun r => Safe r g 0)
  sleepyLive : ∀ cap g, (cap = .available ∨ cap = .stable) → S.schema.output cap = some g →
    ∀ i, S.Holds (fun r => Sleepy r ∧ S.prog X K cap i 0 (S.pt r).horizon r)
      (fun r => Live r g 0 cap i)
  healedSafe : ∀ cap g, (cap = .available ∨ cap = .stable) → S.schema.output cap = some g →
    ∀ i gst, S.Holds
      (fun r => Healthy gst r ∧ S.prog X K cap i (S.ready K gst r) (S.heal K cap i gst r) r)
      (fun r => Safe r g (S.heal K cap i gst r))
  persists : ∀ g, S.schema.output .stable = some g → ∀ T b₀ b₁,
    S.Holds (Outage T b₀ b₁) (fun r => Persist r g T (S.recoveryAt K b₁ r))

section L0

variable {V : Type} [Fintype V] [DecidableEq V] {Prog : Type}
  (S : System V) (X : Progress S.toSystem Prog) (K : Contract Prog)

def BehaviourRows : Prop :=
  Rows S.toSystem X K (fun r g => S.AccountablySafe r K.params.α g 0)
    (S.Healthy X.toExternal K) (S.Sleepy X.toExternal K) (S.Outage X.toExternal K)
    (fun r => (S.trace r).Nested) (fun r g => (S.trace r).Monotone g 0)
    (fun r g t => (S.trace r).ReadySafe (S.toSystem.cDur K r) g t)
    (fun r g start cap i => (S.trace r).TxLive (S.toSystem.cDur K r) g start
      (S.toSystem.lat K cap i r))
    (fun r g T start => (S.trace r).ProtectedReadyFrom (S.toSystem.cDur K r) g
      (resilienceTarget S.schema g) T start)

structure Behaviour : Prop where
  laws : S.Laws
  admissible : K.params.Admissible
  serves : S.schema.Serves
  nonFraming : S.toSystem.HoldsAlways S.toSystem.NonFraming
  rows : BehaviourRows S X K

def SleepyLive (activity : Capability → K.Idx → Time → S.Run → Prop)
    (cap : Capability) (i : K.Idx) (r : S.Run) : Prop :=
  S.Sleepy X.toExternal K r ∧ S.toSystem.prog X K cap i 0 (S.trace r).point.horizon r ∧
    (S.trace r).point.TxLiveActive (S.toSystem.cDur K r) 0 (S.toSystem.lat K cap i r) ∧
    activity cap i 0 r

def HealthyLive (activity : Capability → K.Idx → Time → S.Run → Prop)
    (cap : Capability) (i : K.Idx) (g : Time) (r : S.Run) : Prop :=
  (S.log r).EagerFrom (S.trace r).point g ∧ S.Healthy X.toExternal K g r ∧
    S.toSystem.prog X K cap i (S.toSystem.ready K g r) (S.trace r).point.horizon r ∧
    (S.trace r).point.TxLiveActive (S.toSystem.cDur K r) (S.toSystem.heal K cap i g r)
      (S.toSystem.lat K cap i r) ∧ activity cap i (S.toSystem.ready K g r) r

/-- All seven old witness clauses, with the weighted regimes on the *same*
witness as activity/progress. No NoWhale on Behaviour or Adequate. -/
structure Realizable
    (activity : Capability → K.Idx → Time → S.Run → Prop := fun _ _ _ _ => True) : Prop where
  sleepy : ∀ cap i (ΔAC ΔFG : Time), 1 < ΔAC → 1 < ΔFG →
    ∃ r, S.toSystem.WitnessAt ΔAC ΔFG r ∧ SleepyLive S X K activity cap i r
  healthy : ∀ cap i (ΔAC ΔFG g : Time), 1 < ΔAC → 1 < ΔFG →
    ΔFG ≤ (K.params.fgDelay : Time) * ΔAC → 0 ≤ g →
    ∃ r, S.toSystem.WitnessAt ΔAC ΔFG r ∧ HealthyLive S X K activity cap i g r ∧
      SafeActive (S.toSystem.cDur K r) (S.toSystem.heal K cap i g r) (S.trace r).point
  sleepyStress : ∀ cap, (cap = .available ∨ cap = .stable) → (S.schema.output cap).isSome →
    ∀ k : Nat, 2 ≤ k → K.params.θ * ((k : ℚ) + 1) < (k : ℚ) →
    ∃ i, ∀ ΔAC ΔFG : Time, 1 < ΔAC → 1 < ΔFG →
      ∃ r, S.toSystem.WitnessAt ΔAC ΔFG r ∧ SleepyLive S X K activity cap i r ∧
        (S.trace r).point.AwakeAtMost k
  outage : ∀ (ΔAC ΔFG : Time) (k : Nat), 1 < ΔAC → 1 < ΔFG →
    ∃ r T b₀ b₁, S.toSystem.WitnessAt ΔAC ΔFG r ∧ S.Outage X.toExternal K T b₀ b₁ r ∧
      OutageActive (S.toSystem.cDur K r) ((K.params.recovery : Time) * ΔAC)
        T b₀ b₁ (S.trace r).point ∧ (k : Time) * ΔAC ≤ T
  sleepyGrowth : ∀ cap i (ΔAC ΔFG : Time), 1 < ΔAC → 1 < ΔFG →
    ∃ r, S.Valid r ∧ ¬ S.Excuse r ∧ (S.trace r).point.env.ΔAC = ΔAC ∧
      (S.trace r).point.env.ΔFG = ΔFG ∧ SleepyLive S X K activity cap i r ∧
      GrowthActive (S.toSystem.cDur K r) 0 (S.toSystem.lat K cap i r) (S.trace r).point
  healthyGrowth : ∀ cap i (ΔAC ΔFG g : Time), 1 < ΔAC → 1 < ΔFG →
    ΔFG ≤ (K.params.fgDelay : Time) * ΔAC → 0 ≤ g →
    ∃ r, S.Valid r ∧ ¬ S.Excuse r ∧ (S.trace r).point.env.ΔAC = ΔAC ∧
      (S.trace r).point.env.ΔFG = ΔFG ∧ HealthyLive S X K activity cap i g r ∧
      GrowthActive (S.toSystem.cDur K r) (S.toSystem.heal K cap i g r)
        (S.toSystem.lat K cap i r) (S.trace r).point
  outageGrowth : ∀ (ΔAC ΔFG : Time) (k : Nat), 1 < ΔAC → 1 < ΔFG →
    ∃ r T b₀ b₁ u κ, S.Valid r ∧ ¬ S.Excuse r ∧ (S.trace r).point.env.ΔAC = ΔAC ∧
      (S.trace r).point.env.ΔFG = ΔFG ∧ S.Outage X.toExternal K T b₀ b₁ r ∧
      OutageActive (S.toSystem.cDur K r) ((K.params.recovery : Time) * ΔAC)
        T b₀ b₁ (S.trace r).point ∧ (k : Time) * ΔAC ≤ T ∧
      (S.trace r).point.Ready (S.toSystem.cDur K r) u T ∧ T < κ ∧
      u ∈ (S.trace r).point.faultyAt κ ∧ ∃ w t, S.toSystem.recoveryAt K b₁ r ≤ t ∧
        t ≤ (S.trace r).point.horizon ∧ κ ≤ t ∧
        (S.trace r).point.Ready (S.toSystem.cDur K r) w t

structure CorrectProtocol : Prop where
  behaviour : Behaviour S X K
  adequate : S.Adequate X
  realizable : K.params.Room (Fintype.card V) → Realizable S X K

def System.atRun (r : S.Run) : System V :=
  { S with toSystem := S.toSystem.atRun r }

structure CorrectProtocolWithExcuses (Structural Failure : S.Run → Prop) : Prop where
  behaviour : ∀ r, Structural r →
    Behaviour (System.atRun S r) (X.atRun r) K ∨ Failure r
  adequate : S.Adequate X
  realizable : K.params.Room (Fintype.card V) → Realizable S X K

end L0

/-- Reindex through the PKI without identifying snapshots just because vectors
coincide. Capture roots and indices survive compilation. -/
def Snapshot.reindex {V W : Type} (e : W → V) (p : Snapshot V) : Snapshot W :=
  ⟨p.index, p.captureRoot, fun w => p.weights (e w)⟩

def Observations.reindex {V W Id : Type} (e : W → V) (o : Observations V Id) :
    Observations W Id where
  readSnapshots g := Snapshot.reindex e '' o.readSnapshots g
  uses := (fun pq => (pq.1.reindex e, pq.2.reindex e)) '' o.uses

structure Protocol (pub : Model.Public) (Out : Type) extends Model.Protocol pub Out where
  weights : StateWeights (Fin pub.n) Out State := {}

structure ChainShape (pub : Model.Public) (Out Info : Type) [DecidableEq Info]
    [Countable Info] extends Shape.ChainShape pub Out Info where
  weights : StateWeights (Fin pub.n) Out State := {}

/-- A compiling L1 adapter over the actual engine states at event cuts. The
concrete family supplies state observables; its proofs must bind these to
replay/certificates. Public/selection/external inputs are unchanged. -/
def sysOf (O : OutputSchema) (F : Model.ProtocolFamily O)
    (W : ∀ pub, StateWeights (Fin pub.n) O.Id (F pub).State)
    (V : Type) [Fintype V] [DecidableEq V] : System V :=
  let base := Model.sysOf O F V
  let obs := fun (r : base.Run) v i =>
    ((W (Model.pubOf r.1)).observe (r.2.stateBefore i v).st).reindex r.2.key.symm
  { base with
    weights := obs
    countedRead := fun r g v i p => p ∈ (obs r v i).readSnapshots g
    validationUse := fun r v i p q => (p, q) ∈ (obs r v i).uses }

section L2

variable {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]

/-- Draft shape family over actual stock state-machine interfaces. S-FG replaces
the underlying concrete family; this envelope does not pretend the stock node
already runs the extended FG. -/
structure Family where
  shape : Shape.ChainShapeFamily O Info
  weights : ∀ pub, StateWeights (Fin pub.n) O.Id (shape pub).State := fun _ => {}

def Family.compiledWeights (F : Family (O := O) (Info := Info)) (pub : Model.Public) :
    StateWeights (Fin pub.n) O.Id (Shape.compiled F.shape pub).State where
  observe st := (F.weights pub).observe st.1

def Family.system (F : Family (O := O) (Info := Info)) (V : Type)
    [Fintype V] [DecidableEq V] : System V :=
  sysOf O (Shape.compiled F.shape) F.compiledWeights V

/-- L2 accountable safety is about chain reads, not payload erasure. -/
def ChainAccountable (F : Family (O := O) (Info := Info)) (V : Type)
    [Fintype V] [DecidableEq V] (K : Contract Blocks.ProgressReq)
    (r : (F.system V).Run) (g : O.Id) : Prop :=
  ∀ u v i j, (Shape.chainTrace r.2).InCuts 0 i → (Shape.chainTrace r.2).InCuts 0 j →
    r.2.point.HonestAt u (r.2.cutTime i) → r.2.point.HonestAt v (r.2.cutTime j) →
    Compatible ((Shape.chainTrace r.2).read g u i) ((Shape.chainTrace r.2).read g v j) ∨
      ∃ p, p ∈ ((F.system V).weights r u i).readSnapshots g ∧
        p ∈ ((F.system V).weights r v j).readSnapshots g ∧ 0 < total p.weights ∧
        K.params.α * (total p.weights : ℚ) ≤
          mass p.weights (Consensus.convicted r.2.Slashable (r.2.ViewIdx u i ∪ r.2.ViewIdx v j))

def ShapeRows (F : Family (O := O) (Info := Info)) (V : Type)
    [Fintype V] [DecidableEq V] (K : Contract Blocks.ProgressReq) : Prop :=
  let S := F.system V
  let X := Shape.shapeProgress F.shape V
  Rows S.toSystem X K (ChainAccountable F V K)
    (S.Healthy X.toExternal K) (S.Sleepy X.toExternal K) (S.Outage X.toExternal K)
    (fun r => (Shape.chainTrace r.2).Nested)
    (fun r g => (Shape.chainTrace r.2).Monotone g 0)
    (fun r g t => (Shape.chainTrace r.2).ReadySafe (S.toSystem.cDur K r) g t)
    (fun r g t cap i => Shape.ProposalLiveReady r.2 (S.toSystem.cDur K r) g t
      (K.params.latency cap i))
    (fun r g T t => (Shape.chainTrace r.2).ProtectedReadyFrom (S.toSystem.cDur K r) g
      (resilienceTarget O g) T t)

/-- Keep L2 activity and bad-proposer clauses in the same witness. This
strengthening is required in addition to the L0 witness shape. -/
structure RealizableActive (F : Family (O := O) (Info := Info))
    (K : Contract Blocks.ProgressReq) (V : Type) [Fintype V] [DecidableEq V] : Prop where
  base : Realizable (F.system V) (Shape.shapeProgress F.shape V) K
    (fun cap i start r => Shape.ProgressActive F.shape K cap i start r.2)
  badProposer : ∀ cap, (O.output cap).isSome → ∀ (ΔAC ΔFG g : Time),
    1 < ΔAC → 1 < ΔFG → ΔFG ≤ (K.params.fgDelay : Time) * ΔAC → 0 ≤ g →
    ∃ i r, (F.system V).toSystem.WitnessAt ΔAC ΔFG r ∧
      HealthyLive (F.system V) (Shape.shapeProgress F.shape V) K
        (fun cap i start r => Shape.ProgressActive F.shape K cap i start r.2) cap i g r ∧
      Shape.BadProposerEvery F.shape K cap i r.2

structure ShapeObligations (F : Family (O := O) (Info := Info))
    (K : Contract Blocks.ProgressReq) : Prop where
  claims : ∀ (V : Type) [Fintype V] [DecidableEq V], ShapeRows F V K
  outputValid : ∀ (V : Type) [Fintype V] [DecidableEq V],
    (F.system V).toSystem.HoldsAlways fun r => ∀ c g, O.output c = some g → Shape.OutputValid r.2 g
  laws : ∀ (V : Type) [Fintype V] [DecidableEq V], (F.system V).Laws
  admissible : K.params.Admissible
  serves : O.Serves
  progressFits : Shape.ProgressFits K F.shape
  progressTolerant : Shape.ProgressTolerant O K
  guardIdle : Shape.GuardIdleAlways F.shape
  realizable : ∀ (V : Type) [Fintype V] [DecidableEq V],
    K.params.Room (Fintype.card V) → RealizableActive F K V

def ShapeObligationsAs (p : Profile) (F : Family (O := O) (Info := Info))
    (K : Contract Blocks.ProgressReq) : Prop := p.Matches O ∧ ShapeObligations F K

def ObligationsSufficient : Prop :=
  ∀ {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    {F : Family (O := O) (Info := Info)} {K : Contract Blocks.ProgressReq},
    ShapeObligations F K → ∀ (V : Type) [Fintype V] [DecidableEq V],
      CorrectProtocol (F.system V) (Shape.shapeProgress F.shape V) K

/-- The reusable witness theorem is unit-restricted, not the headline. -/
def RegimesRealizable : Prop :=
  ∀ {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    (F : Family (O := O) (Info := Info)) (K : Contract Blocks.ProgressReq),
    (∀ (V : Type) [Fintype V] [DecidableEq V], UnitStake (F.system V)) →
    K.params.Admissible → Shape.ProgressFits K F.shape → Shape.ProgressTolerant O K →
    ∀ (V : Type) [Fintype V] [DecidableEq V],
      K.params.Room (Fintype.card V) → RealizableActive F K V

end L2

/-- Coverage is an induction target, not a global honest-finality premise.
`CapturedBeforeInstall` must mean finalized ancestry of the capture block in
the local chain; adversarially proposed finalized deposits are included. -/
structure CoverageInterface {V Id Run : Type} where
  observed : Run → V → Nat → Observations V Id
  seed : Snapshot V
  Installed : Run → V → Nat → Snapshot V → Prop
  CapturedBeforeInstall : Run → V → Nat → Snapshot V → Prop
  Handoff : Run → V → Nat → Snapshot V → Snapshot V → Prop
  /-- Concrete replay identifies the first divergent handoff, rather than
  assuming configurations on all honest-held branches already agree. -/
  FirstDivergence : Run → V → Nat → V → Nat → Prop
  LateAdoption : Run → V → Nat → Snapshot V → Snapshot V → Prop

def CoverageInduction {V Id Run : Type} (C : CoverageInterface (V := V) (Id := Id) (Run := Run)) :
    Prop :=
  (∀ r v i, C.Installed r v i C.seed) ∧
  (∀ r v i p q, C.Handoff r v i p q → C.Installed r v i p →
    C.CapturedBeforeInstall r v i q ∧ C.Installed r v i q) ∧
  (∀ r v i p q, C.LateAdoption r v i p q →
    C.CapturedBeforeInstall r v i p ∧ C.CapturedBeforeInstall r v i q) ∧
  (∀ r u i v j, C.FirstDivergence r u i v j →
    ∃ p, C.Installed r u i p ∧ C.Installed r v j p) ∧
  ∀ r v i p q, (p, q) ∈ (C.observed r v i).uses →
    C.Installed r v i p ∧ C.Installed r v i q

/-- Concrete transition bridge required of the unit lane. -/
def UnitTransitionBridge : Prop :=
  ∀ (gp : FGParams), gp.registry = Registry.unit gp.n →
    ∀ s B, UnitCfg s.cfg →
      (stateTransition gp s B).map ChainState.toChainState =
        gp.toFGParams.stateTransition s.toChainState B.toFGBlock

theorem unit_transition_bridge : UnitTransitionBridge := by
  intro gp _ s B hc
  exact stateTransition_unit gp s hc B

theorem healthy_unit {V : Type} [Fintype V] [DecidableEq V] {Prog : Type}
    (S : Consensus.System V) (X : External S) (K : Contract Prog) (g : Time) (r : S.Run) :
    (unitSystem S).Healthy X K g r ↔ S.Healthy X K g r := by
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    intro v i _ _ p q hp a ha
    have hpq : p = unitSnapshot V ∧ q = unitSnapshot V := by
      simpa only [unitSystem, Set.mem_singleton_iff, Prod.mk.injEq] using hp
    rcases hpq with ⟨rfl, rfl⟩
    have he : a = unitSnapshot V := by simpa using ha
    subst a
    have hb := h.2.1.1
    dsimp only [unitSnapshot]
    rw [total_unit, mass_unit]
    convert hb using 1
    rfl

/-- Read/evidence bridges use the actual compiled engine system and its
unchanged stock projections, not equality of currently stored stake vectors. -/
def UnitReadEvidenceBridge {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    (F : Family (O := O) (Info := Info)) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    (F.system V).toSystem = Shape.Sys F.shape V

theorem unit_read_evidence {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    (F : Family (O := O) (Info := Info)) : UnitReadEvidenceBridge F := by
  intro V _ _
  rfl

/-- Unit regime equivalences: theta's stock range is explicit; it is not
inserted into generic Params.Admissible. -/
def UnitRegimeBridges : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {Prog : Type}
    (S : Consensus.System V) (X : Progress S Prog) (K : Contract Prog),
    1 / 2 ≤ K.params.θ → K.params.Admissible → S.Laws →
      (∀ r, S.Valid r →
        ((unitSystem S).Sleepy X.toExternal K r ↔ S.Sleepy X.toExternal K r)) ∧
      (∀ g r, (unitSystem S).Healthy X.toExternal K g r ↔ S.Healthy X.toExternal K g r) ∧
      (∀ T b₀ b₁ r, S.Valid r → ((unitSystem S).Outage X.toExternal K T b₀ b₁ r ↔
        S.Outage X.toExternal K T b₀ b₁ r)) ∧
      (Realizable (unitSystem S) X K ↔ Consensus.Realizable S X K)

/-- The ePBS unit pin is a whole-system equality, preserving concrete reads,
evidence, regimes and witness obligations after the unit equivalences. -/
def EpbsUnitBridge {V : Type} (old : Consensus.System V) (new : System V) : Prop :=
  new.toSystem = old ∧ UnitStake new

theorem epbs_unit_default {V : Type} (old : Consensus.System V) :
    EpbsUnitBridge old (unitSystem old) := ⟨rfl, unitSystem_unitStake old⟩

/-- S-FG supplies the concrete extended node family at every registry. This
record is a parameter of the early envelope, not an assumed proof or a claim
that the dynasty node has already been implemented. -/
structure GoldilocksImplementation where
  family : Goldilocks.AsChainShape.Setup → Registries →
    Family (O := Goldilocks.AsChainShape.schema) (Info := Nat)

def MeetsObligations (I : GoldilocksImplementation) : Prop :=
  ∀ (S : Goldilocks.AsChainShape.Setup) (A : Goldilocks.ContractAssumptions S) (R : Registries),
    ShapeObligationsAs .ebbAndFlow (I.family S R)
      (Goldilocks.goldilocksContract A (Goldilocks.contract_coefficients S A))

def GoldilocksCorrect (I : GoldilocksImplementation) : Prop :=
  ∀ (S : Goldilocks.AsChainShape.Setup) (A : Goldilocks.ContractAssumptions S)
    (R : Registries) (V : Type) [Fintype V] [DecidableEq V],
    CorrectProtocol ((I.family S R).system V) (Shape.shapeProgress (I.family S R).shape V)
      (Goldilocks.goldilocksContract A (Goldilocks.contract_coefficients S A)) ∧
      (Goldilocks.goldilocksContract A
        (Goldilocks.contract_coefficients S A)).params.OptimalFaultTolerance

def GoldilocksCorrectWithExcuses (I : GoldilocksImplementation) : Prop :=
  ∀ (S : Goldilocks.AsChainShape.Setup) (A : Goldilocks.ContractAssumptions S)
    (R : Registries) (V : Type) [Fintype V] [DecidableEq V],
    CorrectProtocolWithExcuses ((I.family S R).system V)
      (Shape.shapeProgress (I.family S R).shape V)
      (Goldilocks.goldilocksContract A (Goldilocks.contract_coefficients S A))
      (fun r => r.2.StructuralValid) (fun r => r.2.BindingFailure)

/-- The unit specialization, not the stronger all-registries headline, must
recover today's actual concrete family. System equality binds read, transition
and evidence semantics; unit observations supply the weighted iff bridges. -/
def GoldilocksUnitBridge (I : GoldilocksImplementation) : Prop :=
  ∀ (S : Goldilocks.AsChainShape.Setup) (V : Type) [Fintype V] [DecidableEq V],
    ((I.family S unitRegistries).system V).toSystem =
      Shape.Sys (Goldilocks.AsChainShape.goldilocks S) V ∧
    UnitStake ((I.family S unitRegistries).system V)

end Consensus.Draft.Dynasty

end
