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

/-- `readSnapshots` is the current read's authenticated snapshot history.
`uses` is ONLY pairs consumed at this cut, including a historical certificate
or late cache entry when it is actually validated/used here. It is not a
cumulative set: old uses must not be recharged after validators exit. -/
structure Observations (V Id : Type) where
  readSnapshots : Id → Set (Snapshot V) := fun _ => {unitSnapshot V}
  uses : Set (Snapshot V × Snapshot V) := {(unitSnapshot V, unitSnapshot V)}

/-- L0 has one added observable. Authentication and completeness are defined
in the concrete trusted observe, not additional arbitrary L0 predicates. -/
structure System (V : Type) extends Consensus.System V where
  weights : Run → V → Nat → Observations V schema.Id := fun _ _ _ => {}

namespace System

variable {V : Type} (S : System V)

/-- No added monotonicity laws: restart and branch changes can replace reads
and only the uses actually consumed at each cut are observed. -/
structure Laws : Prop where
  base : S.toSystem.Laws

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

/-- Both members of every honest-use pair, including pre-GST use,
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

/-- Prefix preservation is equality at every retained cut for both observables;
merely preserving the final current vector is not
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
      ∀ v i, i ≤ (S.trace r').cuts → S.weights r' v i = S.weights r v i

end System

/-- Cut, previous state and current state. Reads use current state, exactly
as the read itself; uses must extract only this cut's consumption (empty at
cut zero). S-FG must retain enough transition metadata to define that extraction.
Compilation forwards these unchanged and reindexes through the PKI. -/
structure StateWeights (V Id State : Type) where
  observe : Nat → State → State → Observations V Id := fun _ _ _ => {}

/-- Default extension of a stock system; preserves reads, views and convictions
definitionally, including for ePBS's explicitly unit-pinned family. -/
def unitSystem {V : Type} (S : Consensus.System V) : System V := { S with }

/-- Unit weights preserve authentic genesis roots and rotating indices. The
seed may be any provenance-bearing all-one snapshot, not ⟨0,0,unit⟩. Its
membership makes the shared-history choice explicit for owner read-back. -/
def UnitWeights {V : Type} (S : System V) : Prop :=
  ∃ seed : Snapshot V, seed.weights = unit ∧
    ∀ r v i,
      (∀ g, seed ∈ (S.weights r v i).readSnapshots g) ∧
      (∀ g p, p ∈ (S.weights r v i).readSnapshots g → p.weights = unit) ∧
      (∀ p q, (p, q) ∈ (S.weights r v i).uses → p.weights = unit ∧ q.weights = unit)

theorem unitSystem_unitWeights {V : Type} (S : Consensus.System V) :
    UnitWeights (unitSystem S) :=
  ⟨unitSnapshot V, rfl, fun _ _ _ => ⟨fun _ => rfl,
    fun _ _ hp => by cases hp; rfl,
    fun _ _ hp => by cases hp; exact ⟨rfl, rfl⟩⟩⟩

/-- At an actual pair of reads the reader supplies nonemptiness, so this bridge
also covers the empty validator type without a global nonempty assumption. -/
theorem accountablySafe_unit {V : Type} [Fintype V]
    (S : System V) (hw : UnitWeights S) (r : S.Run) (α : ℚ) (g : S.schema.Id) (t₀ : Time) :
    S.AccountablySafe r α g t₀ ↔ S.toSystem.AccountablySafe r α g t₀ := by
  classical
  obtain ⟨seed, hs, hw⟩ := hw
  simp only [System.AccountablySafe, Consensus.System.AccountablySafe,
    Trace.AccountablySafe]
  constructor
  · intro h u v i j hi hj hu hv
    rcases h u v i j hi hj hu hv with hc | ⟨p, hp, _, _, hb⟩
    · exact Or.inl hc
    · have he := (hw r u i).2.1 g p hp
      right
      rw [he, total_unit, mass_unit] at hb
      simpa only [mul_comm] using hb
  · intro h u v i j hi hj hu hv
    rcases h u v i j hi hj hu hv with hc | hb
    · exact Or.inl hc
    · right
      refine ⟨seed, (hw r u i).1 g, (hw r v j).1 g, ?_, ?_⟩
      · simpa [hs, total_unit] using Fintype.card_pos_iff.mpr ⟨u⟩
      · rw [hs, total_unit, mass_unit]
        simpa only [mul_comm] using hb

/-! ## Concrete FG extension

No strategy callback is used. The registry fixes its application state and
operations; update sees the full block and post-core FG state. Pop precedes
capture; activation receives the installed weights and follows capture.
-/

structure FGBlock (n : Nat) extends Goldilocks.FG.FGBlock n where
  parent : Nat
  input : Nat := 0
  acPayload : Nat := 0

/-- Full block plus post-core update and activation with installed weights,
as in stage 0. These are deterministic functions, not strategy callbacks. -/
structure Registry (n : Nat) where
  App : Type
  seed : App
  update : App → FGBlock n → Goldilocks.FG.ChainState n → App
  pop : App → App
  capture : App → Weight (Fin n)
  activate : App → Weight (Fin n) → App

/-- Strong witness-friendly admissibility, NOT a safety premise. This closes
under all zero-input contexts and installed weights, including intermediate
states that actual replay need not sample. A weaker actual-path law can replace
it after the witness lane supplies its construction. Popped capture is essential. -/
inductive ZeroPath {n : Nat} (R : Registry n) : R.App → Prop
  | seed : ZeroPath R R.seed
  | update {a} : ZeroPath R a → ∀ B s, B.input = 0 →
      ZeroPath R (R.update a B s)
  | cycle {a} : ZeroPath R a → ∀ B s w, B.input = 0 →
      ZeroPath R (R.activate (R.pop (R.update a B s)) w)

def Registry.WitnessNoop {n : Nat} (R : Registry n) : Prop :=
  ∀ a, ZeroPath R a → ∀ B s w, B.input = 0 →
    R.capture (R.update a B s) = R.capture a ∧
    R.capture (R.pop (R.update a B s)) = R.capture a ∧
    R.capture (R.activate (R.pop (R.update a B s)) w) = R.capture a

def Registry.Admissible {n : Nat} (R : Registry n) : Prop :=
  ∀ a, 0 < total (R.capture a)

def Registry.unit (n : Nat) : Registry n :=
  ⟨Unit, (), fun _ _ _ => (), fun _ => (),
    fun _ => Consensus.Draft.Dynasty.unit, fun _ _ => ()⟩

theorem Registry.zeroPath_capture {n : Nat} (R : Registry n) (hn : R.WitnessNoop)
    {a : R.App} (h : ZeroPath R a) : R.capture a = R.capture R.seed := by
  induction h with
  | seed => rfl
  | update h B s hz ih => exact ((hn _ h B s Consensus.Draft.Dynasty.unit hz).1).trans ih
  | cycle h B s w hz ih => exact ((hn _ h B s w hz).2.2).trans ih

theorem Registry.unit_witnessNoop (n : Nat) : (Registry.unit n).WitnessNoop :=
  fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

/-- Registry families include the empty-population case, but positivity is
required only where the concrete FG can run (n ≥ 1). -/
structure Registries where
  registry : (n : Nat) → Registry n
  admissible : ∀ n, 0 < n → (registry n).Admissible
  witnessNoop : ∀ n, (registry n).WitnessNoop

def unitRegistries : Registries where
  registry := Registry.unit
  admissible n hn _ := by simpa [Registry.unit, total_unit] using hn
  witnessNoop := Registry.unit_witnessNoop

structure Cfg (n : Nat) (App : Type) where
  dynasty : Nat
  startSlot : Nat
  previous : Snapshot (Fin n)
  current : Snapshot (Fin n)
  next : Snapshot (Fin n)
  app : App

structure FGParams extends Goldilocks.FG.FGParams where
  registry : Registry n := Registry.unit n

structure ChainState (n : Nat) (App : Type) extends Goldilocks.FG.ChainState n where
  cfg : Cfg n App
  /-- Finalized slot is recovered from authenticated replay, not chosen by the
caller. Stock FG state stores only F's root and height. -/
  slots : Nat → Nat

def quorum {V : Type} [Fintype V] (p : Snapshot V) (A : Finset V) : Prop :=
  0 < total p.weights ∧ 2 * total p.weights ≤ 3 * mass p.weights A

def dualQuorum {n : Nat} {App : Type} (c : Cfg n App) (A : Finset (Fin n)) : Prop :=
  quorum c.previous A ∧ quorum c.current A

instance {n : Nat} {App : Type} (c : Cfg n App) (A : Finset (Fin n)) :
    Decidable (dualQuorum c A) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∧ (_ ∧ _)))

def bestFinal {n : Nat} {App : Type} (c : Cfg n App)
    (s : Goldilocks.FG.ChainState n) : Option (Nat × Nat) :=
  s.pending.foldl (fun acc p =>
    if dualQuorum c (s.fin p.1) then
      match acc with
      | none => some p
      | some r => if r.1 < p.1 then some p else some r
    else acc) none

def finalizedCountingState {n : Nat} {App : Type} (c : Cfg n App)
    (s : Goldilocks.FG.ChainState n) : Goldilocks.FG.ChainState n :=
  let t := match bestFinal c s with
    | some p => { s with F := p.2, hF := p.1 }
    | none => s
  { t with pending := t.pending.filter (fun p => t.hF < p.1) }

def JustificationGuard {n : Nat} {App : Type} (c : Cfg n App)
    (t : Goldilocks.FG.ChainState n) : Prop :=
  dualQuorum c t.target ∧ (¬ t.previousHeightJustified ∨ t.hF = t.hj)

instance {n : Nat} {App : Type} (c : Cfg n App) (t : Goldilocks.FG.ChainState n) :
    Decidable (JustificationGuard c t) := inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

def heightEvents {n : Nat} {App : Type} (gp : Goldilocks.FG.FGParams)
    (c : Cfg n App) (s : Goldilocks.FG.ChainState n) : Goldilocks.FG.ChainState n :=
  let t := finalizedCountingState c s
  if JustificationGuard c t then
    let ps := t.pending ++ [(t.h, t.Th)]
    Goldilocks.FG.ChainState.advance
      { t with J := t.Th, hj := t.h, pending := ps.drop (ps.length - 1),
                fin := Function.update t.fin t.h ∅ }
  else if dualQuorum c t.prog ∧ t.ThSlot + gp.δt ≤ t.s then
    Goldilocks.FG.ChainState.advance t
  else t

/-- Regression boundary: a target quorum barred by the previous-height guard
still takes the delayed-progress arm, not the justification arm. -/
theorem heightEvents_blocked_target {n : Nat} {App : Type}
    (gp : Goldilocks.FG.FGParams) (c : Cfg n App) (s : Goldilocks.FG.ChainState n)
    (hq : dualQuorum c (finalizedCountingState c s).target)
    (hj : (finalizedCountingState c s).previousHeightJustified)
    (hne : (finalizedCountingState c s).hF ≠ (finalizedCountingState c s).hj)
    (hp : dualQuorum c (finalizedCountingState c s).prog)
    (hd : (finalizedCountingState c s).ThSlot + gp.δt ≤ (finalizedCountingState c s).s) :
    heightEvents gp c s = Goldilocks.FG.ChainState.advance (finalizedCountingState c s) := by
  have hg : ¬ JustificationGuard c (finalizedCountingState c s) := by
    simp only [JustificationGuard, hq, hj, hne, not_true_eq_false, or_self, and_false,
      not_false_eq_true]
  simp only [heightEvents, hg, hp, hd, and_self, ite_false, ite_true]

/-- At most one rotation, after finalization/pruning. Capture is fork-local to
the popped application state and root of this handoff block. -/
def rotate {n : Nat} (R : Registry n) (old : ChainState n R.App)
    (s : Goldilocks.FG.ChainState n) (B : FGBlock n) (slots : Nat → Nat) : Cfg n R.App :=
  let a := R.update old.cfg.app B s
  if old.h < s.h ∧ 0 < s.hF ∧ old.cfg.startSlot ≤ slots s.F then
    let popped := R.pop a
    { dynasty := old.cfg.dynasty + 1, startSlot := B.slot,
      previous := old.cfg.current, current := old.cfg.next,
      next := ⟨old.cfg.dynasty + 2, B.root, R.capture popped⟩,
      app := R.activate popped old.cfg.next.weights }
  else { old.cfg with app := a }

def stateTransition (gp : FGParams) (s : ChainState gp.n gp.registry.App) (B : FGBlock gp.n) :
    Option (ChainState gp.n gp.registry.App) :=
  if s.s < B.slot ∧ ∀ a ∈ B.atts, a.WellFormed ∧ s.toChainState.validAtt a then
    let counted := { B.atts.foldl Goldilocks.FG.ChainState.processAtt
      { s.toChainState with s := B.slot } with L := B.root }
    let next := heightEvents gp.toFGParams s.cfg counted
    let slots := Function.update s.slots B.root B.slot
    some { next with cfg := rotate gp.registry s next B slots, slots := slots }
  else none

def initial (gp : FGParams) : ChainState gp.n gp.registry.App :=
  let p : Snapshot (Fin gp.n) := ⟨0, gp.genesis, gp.registry.capture gp.registry.seed⟩
  { Goldilocks.FG.ChainState.init gp.toFGParams with
    cfg := ⟨0, 0, p, p, ⟨1, gp.genesis, p.weights⟩, gp.registry.seed⟩,
    slots := fun _ => 0 }

/-- Transparency concerns quorum weights and the projected FG state, not
equality of dynasty indices: unit rotations still advance the index. -/
def UnitCfg {n : Nat} {App : Type} (c : Cfg n App) : Prop :=
  c.previous.weights = unit ∧ c.current.weights = unit ∧ c.next.weights = unit

/-- Exact threshold including the zero-population corner. The stock FG already
requires n ≥ 1; dropping positivity would make its n = 0 q-test true. -/
theorem unit_quorum_all_n (n k : Nat) :
    (0 < n ∧ 2 * n ≤ 3 * k) ↔ (0 < n ∧ (2 * n + 2) / 3 ≤ k) := by omega

theorem dualQuorum_unit {n : Nat} {App : Type} (c : Cfg n App) (hc : UnitCfg c)
    (hn : 0 < n) (A : Finset (Fin n)) :
    dualQuorum c A ↔ (2 * n + 2) / 3 ≤ A.card := by
  simp only [dualQuorum, quorum, hc.1, hc.2.1, total_unit, mass_unit, Fintype.card_fin]
  omega

theorem rotate_unit {n : Nat} (s : ChainState n Unit) (hs : UnitCfg s.cfg)
    (t : Goldilocks.FG.ChainState n) (B : FGBlock n) (slots : Nat → Nat) :
    UnitCfg (rotate (Registry.unit n) s t B slots) := by
  unfold rotate
  split
  · exact ⟨hs.2.1, hs.2.2, rfl⟩
  · exact hs

def replay (gp : FGParams) (blocks : List (FGBlock gp.n)) :
    Option (ChainState gp.n gp.registry.App) :=
  blocks.foldl (fun acc b => acc.bind (fun s => stateTransition gp s b)) (some (initial gp))

/-- Authentication concerns the parent-linked OUTER blocks, including the AC
payload and input. Digest equality alone is not an assumption of replay injectivity. -/
def ParentLinked {n : Nat} : Nat → List (FGBlock n) → Prop
  | _, [] => True
  | root, b :: bs => b.parent = root ∧ ParentLinked b.root bs

def OuterAuthenticated (gp : FGParams) (c d : List (FGBlock gp.n)) : Prop :=
  ParentLinked gp.genesis c ∧ ParentLinked gp.genesis d ∧
    (∀ a ∈ c ++ d, a.root ≠ gp.genesis) ∧
    ∀ a ∈ c ++ d, ∀ b ∈ c ++ d, a.root = b.root → a = b

/-- Root form of stage 0's Conflict: finalized targets occur only on their
own parent-linked outer histories. Genesis is implicit here, explicit there. -/
def Conflict {n : Nat} (c d : List (FGBlock n)) (x y : Nat) : Prop :=
  (∃ a ∈ c, a.root = x) ∧ (∃ b ∈ d, b.root = y) ∧
    (∀ b ∈ d, b.root ≠ x) ∧ (∀ a ∈ c, a.root ≠ y)

def E1 {n : Nat} (a b : Goldilocks.FG.Att n) : Prop :=
  ∃ p, a.fin = some p ∧ b.h = p.1 ∧ (b.timeout = true ∨ b.T ≠ p.2)

def E2 {n : Nat} (a b : Goldilocks.FG.Att n) : Prop :=
  a.h = b.h ∧ a.timeout = false ∧ b.timeout = false ∧ a.T ≠ b.T

/-- Literal stage-0 EvidenceAt, with signer authentication supplied by the
outer node binding. Both orientations of E1 and the indexed E2 are retained. -/
def EvidenceAt {n : Nat} (c d : List (FGBlock n)) (j : Nat) (v : Fin n) : Prop :=
  ∃ a ∈ c.flatMap (fun b => b.atts), ∃ b ∈ d.flatMap (fun b => b.atts),
    a.val = v ∧ b.val = v ∧
      ((E1 a b ∧ b.h = j) ∨ (E1 b a ∧ a.h = j) ∨ (E2 a b ∧ a.h = j))

/-- Capture provenance is reconstructed by replay at the handoff, after pop
and before activation; the root is the actual outer handoff block root. -/
def Captured (gp : FGParams) (chain : List (FGBlock gp.n))
    (p : Snapshot (Fin gp.n)) : Prop :=
  (p = (initial gp).cfg.previous ∨ p = (initial gp).cfg.next) ∨
    ∃ pre B suf s t, chain = pre ++ B :: suf ∧ replay gp pre = some s ∧
      stateTransition gp s B = some t ∧ s.cfg.dynasty < t.cfg.dynasty ∧ p = t.cfg.next

/-- Once outer authentication reconstructs the common parent prefix and
handoff block, deterministic replay proves the whole capture identity. The
chain port must prove those prefix equalities, or return earlier evidence. -/
theorem capture_replay_identity (gp : FGParams)
    {pre pre' : List (FGBlock gp.n)} {B B' : FGBlock gp.n}
    {s s' t t' : ChainState gp.n gp.registry.App}
    (hp : pre = pre') (hb : B = B')
    (hs : replay gp pre = some s) (hs' : replay gp pre' = some s')
    (ht : stateTransition gp s B = some t) (ht' : stateTransition gp s' B' = some t') :
    t.cfg.next = t'.cfg.next := by
  subst pre'
  subst B'
  have he : s = s' := Option.some.inj (hs.symm.trans hs')
  subst s'
  have he : t = t' := Option.some.inj (ht.symm.trans ht')
  subst t'
  rfl

/-- Certificate provenance is the pre-step cfg, including retained finality
bits consumed long after the target entry. No cfg.next is counted here. -/
def Uses {n : Nat} {App : Type} (c : Cfg n App) (p : Snapshot (Fin n)) : Prop :=
  p = c.previous ∨ p = c.current

def countingState {n : Nat} {App : Type} (s : ChainState n App) (B : FGBlock n) :
    Goldilocks.FG.ChainState n :=
  { B.atts.foldl Goldilocks.FG.ChainState.processAtt { s.toChainState with s := B.slot }
    with L := B.root }

/-- Classification shares heightEvents' post-finalize/prune state and full
guard. A target quorum does not by itself imply a justification was counted. -/
def Counted (gp : FGParams) (chain : List (FGBlock gp.n)) (j : Nat)
    (c : Cfg gp.n gp.registry.App) (votes : Finset (Fin gp.n)) : Prop :=
  ∃ pre B suf s t, chain = pre ++ B :: suf ∧ replay gp pre = some s ∧
    stateTransition gp s B = some t ∧ c = s.cfg ∧ dualQuorum c votes ∧
    ((∃ p, bestFinal c (countingState s B) = some p ∧ p.1 = j ∧
        votes = (countingState s B).fin j) ∨
      (j = s.h ∧ s.h < t.h ∧
        (let post := finalizedCountingState c (countingState s B)
         (JustificationGuard c post ∧ votes = post.target) ∨
          (¬ JustificationGuard c post ∧
            post.ThSlot + gp.δt ≤ post.s ∧ votes = post.prog))))

/-- Exact integer accountability target supplied by the critical proof lane.
Authentication reconstructs equal prefixes from block roots; it is not replay
injectivity assumed as a premise. The concrete instance binds read histories
and evidence to these counted certificates. -/
def ChainAccountability (gp : FGParams) : Prop :=
  ∀ c d s t, replay gp c = some s → replay gp d = some t → OuterAuthenticated gp c d →
    Conflict c d s.F t.F →
      ∃ j a b pa pb qa qb E, 1 ≤ j ∧ j ≤ min s.hF t.hF ∧
        Counted gp c j a qa ∧ Counted gp d j b qb ∧ Uses a pa ∧ Uses b pb ∧
        Captured gp c pa ∧ Captured gp d pb ∧ pa = pb ∧ 0 < total pa.weights ∧
        E ⊆ qa ∩ qb ∧ (∀ x ∈ E, EvidenceAt c d j x) ∧
        2 * ((2 * total pa.weights + 2) / 3) - total pa.weights ≤ mass pa.weights E

theorem bestFinal_unit {App : Type} (gp : Goldilocks.FG.FGParams)
    (c : Cfg gp.n App) (hc : UnitCfg c)
    (s : Goldilocks.FG.ChainState gp.n) : bestFinal c s = gp.bestFinal s := by
  unfold bestFinal Goldilocks.FG.FGParams.bestFinal
  simp_rw [dualQuorum_unit c hc (by have := gp.hn; omega)]
  rfl

theorem heightEvents_unit {App : Type} (gp : Goldilocks.FG.FGParams)
    (c : Cfg gp.n App) (hc : UnitCfg c)
    (s : Goldilocks.FG.ChainState gp.n) : heightEvents gp c s = gp.heightEvents s := by
  unfold heightEvents finalizedCountingState JustificationGuard
    Goldilocks.FG.FGParams.heightEvents Goldilocks.FG.FGParams.finalizePrune
  rw [bestFinal_unit gp c hc]
  simp_rw [dualQuorum_unit c hc (by have := gp.hn; omega)]
  rfl

theorem stateTransition_unit (gp : FGParams) (s : ChainState gp.n gp.registry.App)
    (hc : UnitCfg s.cfg)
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

def System.restrict (Q : S.Run → Prop) : System V :=
  { S with toSystem := S.toSystem.restrict Q }

structure CorrectProtocolOn (Q : EnvPoint V → Prop) : Prop where
  behaviour : Behaviour (System.restrict S (fun r => Q (S.trace r).point))
    (X.restrict (fun r => Q (S.trace r).point)) K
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
    ((W (Model.pubOf r.1)).observe i (r.2.stateBefore (i - 1) v).st
      (r.2.stateBefore i v).st).reindex r.2.key.symm
  { base with weights := obs }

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
  observe i pre st := (F.weights pub).observe i pre.1 st.1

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
    [Fintype V] [DecidableEq V] (K : Contract Blocks.ProgressReq)
    (Q : EnvPoint V → Prop := fun _ => True) : Prop :=
  let S := F.system V
  let X := Shape.shapeProgress F.shape V
  Rows (S.toSystem.restrict (fun r => Q (S.trace r).point))
    (X.restrict (fun r => Q (S.trace r).point)) K (ChainAccountable F V K)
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

structure ShapeObligationsOn (F : Family (O := O) (Info := Info))
    (K : Contract Blocks.ProgressReq) (Q : ∀ V : Type, EnvPoint V → Prop) : Prop where
  claims : ∀ (V : Type) [Fintype V] [DecidableEq V], ShapeRows F V K (Q V)
  outputValid : ∀ (V : Type) [Fintype V] [DecidableEq V],
    (F.system V).toSystem.HoldsAlways fun r => Q V ((F.system V).toSystem.pt r) →
      ∀ c g, O.output c = some g → Shape.OutputValid r.2 g
  laws : ∀ (V : Type) [Fintype V] [DecidableEq V], (F.system V).Laws
  admissible : K.params.Admissible
  serves : O.Serves
  progressFits : Shape.ProgressFits K F.shape
  progressTolerant : Shape.ProgressTolerant O K
  guardIdle : Shape.GuardIdleAlways F.shape
  realizable : ∀ (V : Type) [Fintype V] [DecidableEq V],
    K.params.Room (Fintype.card V) → RealizableActive F K V

def ObligationsSufficientOn : Prop :=
  ∀ {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    {F : Family (O := O) (Info := Info)} {K : Contract Blocks.ProgressReq}
    (Q : ∀ V : Type, EnvPoint V → Prop), ShapeObligationsOn F K Q →
    ∀ (V : Type) [Fintype V] [DecidableEq V],
      CorrectProtocolOn (F.system V) (Shape.shapeProgress F.shape V) K (Q V)

/-- The reusable witness theorem is unit-restricted, not the headline. -/
def RegimesRealizable : Prop :=
  ∀ {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    (F : Family (O := O) (Info := Info)) (K : Contract Blocks.ProgressReq),
    (∀ (V : Type) [Fintype V] [DecidableEq V], UnitWeights (F.system V)) →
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
  Authenticated : Run → V → Nat → Snapshot V → Prop
  EarlierEvidence : Run → V → Nat → V → Nat → Prop

def CoverageInduction {V Id Run : Type} (C : CoverageInterface (V := V) (Id := Id) (Run := Run)) :
    Prop :=
  (∀ r v i, C.Installed r v i C.seed) ∧
  (∀ r v i p q, C.Handoff r v i p q → C.Installed r v i p →
    C.CapturedBeforeInstall r v i q ∧ C.Installed r v i q) ∧
  (∀ r v i p q, C.LateAdoption r v i p q →
    C.CapturedBeforeInstall r v i p ∧ C.CapturedBeforeInstall r v i q) ∧
  (∀ r u i pa qa v j pb qb, C.FirstDivergence r u i v j →
    (pa, qa) ∈ (C.observed r u i).uses → (pb, qb) ∈ (C.observed r v j).uses →
    (∃ p, p ∈ [pa, qa] ∧ p ∈ [pb, qb] ∧
      C.Authenticated r u i p ∧ C.Authenticated r v j p) ∨
      C.EarlierEvidence r u i v j) ∧
  (∀ r g u i v j, C.FirstDivergence r u i v j →
    (∃ pa, pa ∈ (C.observed r u i).readSnapshots g) →
    (∃ pb, pb ∈ (C.observed r v j).readSnapshots g) →
    (∃ p, p ∈ (C.observed r u i).readSnapshots g ∧
      p ∈ (C.observed r v j).readSnapshots g ∧
      C.Authenticated r u i p ∧ C.Authenticated r v j p) ∨
      C.EarlierEvidence r u i v j) ∧
  (∀ r v i p q, C.LateAdoption r v i p q →
    (p, q) ∈ (C.observed r v i).uses ∧
      C.Authenticated r v i p ∧ C.Authenticated r v i q) ∧
  ∀ r v i p q, (p, q) ∈ (C.observed r v i).uses →
    C.Installed r v i p ∧ C.Installed r v i q ∧
      C.Authenticated r v i p ∧ C.Authenticated r v i q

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
    (S : System V) (hw : UnitWeights S) (X : External S.toSystem)
    (K : Contract Prog) (g : Time) (r : S.Run) :
    S.Healthy X K g r ↔ S.toSystem.Healthy X K g r := by
  obtain ⟨_, _, hw⟩ := hw
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    intro v i _ _ p q hp a ha
    obtain ⟨hpw, hqw⟩ := (hw r v i).2.2 p q hp
    have he : a.weights = unit := by
      have ha : a = p ∨ a = q := by simpa using ha
      rcases ha with rfl | rfl
      · exact hpw
      · exact hqw
    have hb := h.2.1.1
    rw [he, total_unit, mass_unit]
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
    (S : System V) (X : Progress S.toSystem Prog) (K : Contract Prog),
    UnitWeights S → 1 / 2 ≤ K.params.θ → K.params.Admissible → S.toSystem.Laws →
      (∀ r, S.Valid r →
        (S.Sleepy X.toExternal K r ↔ S.toSystem.Sleepy X.toExternal K r)) ∧
      (∀ g r, S.Healthy X.toExternal K g r ↔ S.toSystem.Healthy X.toExternal K g r) ∧
      (∀ T b₀ b₁ r, S.Valid r → (S.Outage X.toExternal K T b₀ b₁ r ↔
        S.toSystem.Outage X.toExternal K T b₀ b₁ r)) ∧
      (Realizable S X K ↔ Consensus.Realizable S.toSystem X K)

/-- Cheap default adapter only, not the concrete ePBS dynasty-family bridge.
That bridge uses UnitTransport and UnitEndpointParts below. -/
def UnitDefaultBridge {V : Type} (old : Consensus.System V) (new : System V) : Prop :=
  new.toSystem = old ∧ UnitWeights new

theorem epbs_unit_default {V : Type} (old : Consensus.System V) :
    UnitDefaultBridge old (unitSystem old) := ⟨rfl, unitSystem_unitWeights old⟩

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

/-- Run transport, not literal system equality: extended node states can have
different types. Evidence objects are related through their conviction meaning;
trace equality includes cuts, environment, reads and activity. -/
structure UnitTransport {V : Type} [Fintype V] [DecidableEq V] {Prog : Type}
    (new : System V) (old : Consensus.System V)
    (X : Progress new.toSystem Prog) (Y : Progress old Prog) where
  runs : new.Run ≃ old.Run
  objects : new.Obs ≃ old.Obs
  outputs : new.schema.Id ≃ old.schema.Id
  output_cap : ∀ cap, (new.schema.output cap).map outputs = old.schema.output cap
  valid : ∀ r, new.Valid r ↔ old.Valid (runs r)
  excuse : ∀ r, new.Excuse r ↔ old.Excuse (runs r)
  point : ∀ r, (new.trace r).point = (old.trace (runs r)).point
  cuts : ∀ r, (new.trace r).cuts = (old.trace (runs r)).cuts
  cutTime : ∀ r i, (new.trace r).cutTime i = (old.trace (runs r)).cutTime i
  reads : ∀ r g v i, (new.trace r).read g v i =
    (old.trace (runs r)).read (outputs g) v i
  view : ∀ r v i o, o ∈ new.view r v i ↔ objects o ∈ old.view (runs r) v i
  convicts : ∀ r A x, new.convicts r A x ↔ old.convicts (runs r) (objects '' A) x
  sent : ∀ r v o t, (new.log r).sent v o t ↔ (old.log (runs r)).sent v (objects o) t
  recv : ∀ r v o t, (new.log r).recv v o t ↔ (old.log (runs r)).recv v (objects o) t
  inbox : ∀ r, (new.log r).inbox = (old.log (runs r)).inbox
  fgAtt : ∀ r o, (new.log r).fgAtt o ↔ (old.log (runs r)).fgAtt (objects o)
  ext : ∀ r, HEq (X.ext r) (Y.ext (runs r))
  evidence : ∀ r u i v j x,
    new.convicts r (new.view r u i ∪ new.view r v j) x ↔
      old.convicts (runs r) (old.view (runs r) u i ∪ old.view (runs r) v j) x
  progress : ∀ r π c s t,
    X.holds π c s t (new.trace r).point (X.ext r) ↔
      Y.holds π c s t (old.trace (runs r)).point (Y.ext (runs r))
  selected : ∀ r t, X.selected (new.trace r).point.env (X.ext r) t =
    Y.selected (old.trace (runs r)).point.env (Y.ext (runs r)) t
  allOne : UnitWeights new

/-- Full generic unit-correspondence theorem target. Plain trace correspondence
and all-one vectors do not imply observation-prefix adequacy: this property
must be supplied by the concrete stateBefore/prefix construction too. The
theta range and admissibility are necessary for the sleepy/outage bridge. -/
def UnitCorrespondenceSufficient : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {Prog : Type}
    (new : System V) (old : Consensus.System V)
    (X : Progress new.toSystem Prog) (Y : Progress old Prog) (K : Contract Prog),
    Nonempty (UnitTransport new old X Y) →
    (new.Adequate X ↔ old.Adequate Y) →
    1 / 2 ≤ K.params.θ → K.params.Admissible →
    (CorrectProtocol new X K ↔ Consensus.CorrectProtocol old Y K)

/-- Proof outputs of the unit lane, derived from transport, authenticated
coverage and regime/activity bridges. They are NOT supplied by allOne alone. -/
structure UnitEndpointParts {V : Type} [Fintype V] [DecidableEq V] {Prog : Type}
    (new : System V) (old : Consensus.System V)
    (X : Progress new.toSystem Prog) (Y : Progress old Prog) (K : Contract Prog) : Prop where
  behaviour : Behaviour new X K ↔ Consensus.Behaviour old Y K
  adequate : new.Adequate X ↔ old.Adequate Y
  realizable : Realizable new X K ↔ Consensus.Realizable old Y K

def EpbsUnitBridge {V : Type} [Fintype V] [DecidableEq V] {Prog : Type}
    (old : Consensus.System V) (new : System V)
    (X : Progress new.toSystem Prog) (Y : Progress old Prog) (K : Contract Prog) : Prop :=
  Nonempty (UnitTransport new old X Y) ∧ UnitEndpointParts new old X Y K

theorem unit_endpoint_iff {V : Type} [Fintype V] [DecidableEq V] {Prog : Type}
    {new : System V} {old : Consensus.System V}
    {X : Progress new.toSystem Prog} {Y : Progress old Prog} {K : Contract Prog}
    (h : UnitEndpointParts new old X Y K) :
    CorrectProtocol new X K ↔ Consensus.CorrectProtocol old Y K := by
  constructor
  · intro p
    exact ⟨h.behaviour.mp p.behaviour, h.adequate.mp p.adequate,
      fun room => h.realizable.mp (p.realizable room)⟩
  · intro p
    exact ⟨h.behaviour.mpr p.behaviour, h.adequate.mpr p.adequate,
      fun room => h.realizable.mpr (p.realizable room)⟩

/-- Unit specialization only. Concrete transport and its component proof
outputs remain the unit lane's obligation; no all-registry iff is asserted. -/
def GoldilocksUnitBridge (I : GoldilocksImplementation) : Prop :=
  ∀ (S : Goldilocks.AsChainShape.Setup) (A : Goldilocks.ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V],
    Nonempty (UnitTransport ((I.family S unitRegistries).system V)
      (Shape.Sys (Goldilocks.AsChainShape.goldilocks S) V)
      (Shape.shapeProgress (I.family S unitRegistries).shape V)
      (Shape.shapeProgress (Goldilocks.AsChainShape.goldilocks S) V)) ∧
    UnitEndpointParts ((I.family S unitRegistries).system V)
      (Shape.Sys (Goldilocks.AsChainShape.goldilocks S) V)
      (Shape.shapeProgress (I.family S unitRegistries).shape V)
      (Shape.shapeProgress (Goldilocks.AsChainShape.goldilocks S) V)
      (Goldilocks.goldilocksContract A (Goldilocks.contract_coefficients S A))

theorem goldilocks_unit_endpoint_iff (I : GoldilocksImplementation)
    (h : GoldilocksUnitBridge I) (S : Goldilocks.AsChainShape.Setup)
    (A : Goldilocks.ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V] :
    CorrectProtocol ((I.family S unitRegistries).system V)
      (Shape.shapeProgress (I.family S unitRegistries).shape V)
      (Goldilocks.goldilocksContract A (Goldilocks.contract_coefficients S A)) ↔
    Consensus.CorrectProtocol (Shape.Sys (Goldilocks.AsChainShape.goldilocks S) V)
      (Shape.shapeProgress (Goldilocks.AsChainShape.goldilocks S) V)
      (Goldilocks.goldilocksContract A (Goldilocks.contract_coefficients S A)) :=
  unit_endpoint_iff (h S A V).2

end Consensus.Draft.Dynasty

end
