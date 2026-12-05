module
public import Mathlib.Data.Fintype.Card
public import ConsensusLean.Spec.Problem.Basic
public import ConsensusLean.Spec.Problem.Valset.Policy
public import ConsensusLean.Spec.Blocks.Payload
public import ConsensusLean.Init

@[expose] public section

/-! # Goldilocks FG: attestations, chain state and the state transition

The finality gadget of the Goldilocks spec as pure functions of a chain
(`specs/goldilocks/tex/shared/fg.tex` §"Attestations and chain state",
Figure "FG: state transition"; loose BJ). Blocks are seen through
`FGBlock`: their root, slot, proposer and attestations; the instance computes the
root as the digest of the block, and a chain lists the blocks from genesis, so the
parent links are implicit. Validators are `Fin n`, every weight is `1`, and the quorum
is `q = ⌈2n/3⌉`.

A chain is a list of blocks, oldest first, genesis implicit before the first.

This module holds only what the Challenge statements reach; the chain state of a whole chain
(`FGParams.chainState`) and its roots and attestations are in `Milestones/Spec/FG/State`
(`docs/decisions.md` §"Trusted surface and Challenge scope"). -/

namespace Consensus.Goldilocks.FG

/-- The FG parameters: `n ≥ 1` validators, the timeout delay `δt` in slots, the
genesis root. The proposer schedule is not runtime data.
The FG window is `K_W = 1` (`KW`). -/
structure FGParams where
  /-- The number of validators. -/
  n : Nat
  hn : 1 ≤ n
  /-- The timeout delay in slots. -/
  δt : Nat
  /-- The root of genesis. -/
  genesis : Nat

namespace FGParams

variable (gp : FGParams)

/-- The quorum `q = ⌈2n/3⌉`. -/
def q : Nat := (2 * gp.n + 2) / 3

/-- The FG window `K_W = 1`: keep only the newest pending pair. -/
def KW : Nat := 1

end FGParams

/-- An attestation `(val_index, h, T, τ, h_f, T_f)`: its height pair names the block
`T` (by root) at height `h`, a timeout when `timeout`; its finality pair is
`fin = some (h_f, T_f)` or empty. -/
structure Att (n : Nat) where
  /-- The signer. -/
  val : Fin n
  /-- The height of the height pair. -/
  h : Nat
  /-- The root that the height pair names. -/
  T : Nat
  /-- Whether the height pair is a timeout. -/
  timeout : Bool
  /-- The finality pair `(h_f, T_f)`, or none. -/
  fin : Option (Nat × Nat)
  deriving DecidableEq

/-- The forms of an attestation (fg.tex): `h ≥ 1`, and a finality pair is below the
height pair. A block's attestations pass the wire checks (composition.tex §Blocks). -/
def Att.WellFormed {n : Nat} (a : Att n) : Prop := 1 ≤ a.h ∧ ∀ p ∈ a.fin.toList, p.1 < a.h

instance {n : Nat} (a : Att n) : Decidable a.WellFormed :=
  inferInstanceAs (Decidable (1 ≤ a.h ∧ ∀ p ∈ a.fin.toList, p.1 < a.h))

/-- What the FG sees of a block: root, slot, proposer and the attestation list
(order and repeats are content). The proposer is carried but read by no FG function: the paper's
`state_transition` proposer assertion is the run's credential (`stateTransition`,
`docs/decisions.md` §"Goldilocks model choices"). -/
structure FGBlock (n : Nat) where
  /-- The root of the block. -/
  root : Nat
  /-- The slot of the block. -/
  slot : Nat
  /-- The proposer index. -/
  proposer : Fin n
  /-- The attestations that the block carries. -/
  atts : List (Att n)

/-- The chain state `σ = (L, s, h, T_h, target, progress, pending, fin, J, h_j, F, h_F)`
of fg.tex, with blocks named by root; `ThSlot` is the slot of `T_h` (the timeout arm
reads it). -/
structure ChainState (n : Nat) where
  /-- The latest block. -/
  L : Nat
  /-- The slot of `L`. -/
  s : Nat
  /-- The current height. -/
  h : Nat
  /-- The block that brought the chain into height `h`. -/
  Th : Nat
  /-- The slot of `Th`. -/
  ThSlot : Nat
  /-- `Q_target`. -/
  target : Finset (Fin n)
  /-- `Q_prog`. -/
  prog : Finset (Fin n)
  /-- `pending_finality`: pairs `(j, T)`, oldest first. -/
  pending : List (Nat × Nat)
  /-- `Q_fin(σ, j)`. -/
  fin : Nat → Finset (Fin n)
  /-- The latest justification. -/
  J : Nat
  /-- Its height. -/
  hj : Nat
  /-- The latest finalization. -/
  F : Nat
  /-- Its height. -/
  hF : Nat

namespace ChainState

variable {n : Nat}

/-- The initial chain state (genesis): height `1`, everything at genesis, no bits. -/
def init (gp : FGParams) : ChainState gp.n where
  L := gp.genesis
  s := 0
  h := 1
  Th := gp.genesis
  ThSlot := 0
  target := ∅
  prog := ∅
  pending := []
  fin := fun _ => ∅
  J := gp.genesis
  hj := 0
  F := gp.genesis
  hF := 0

/-- The height has its *previous height justified* (`previous_height_justified`): the chain
entered it by justifying its predecessor. -/
def previousHeightJustified (σ : ChainState n) : Prop := 0 < σ.hj ∧ σ.hj + 1 = σ.h

instance (σ : ChainState n) : Decidable σ.previousHeightJustified :=
  inferInstanceAs (Decidable (0 < σ.hj ∧ σ.hj + 1 = σ.h))

/-- `valid_attestation`: the attestation names the chain's own entry, or it is an
older vote whose finality pair is pending. -/
def validAtt (σ : ChainState n) (a : Att n) : Prop :=
  (a.h = σ.h ∧ a.T = σ.Th) ∨ ∃ p ∈ a.fin.toList, p ∈ σ.pending ∧ p.1 < a.h ∧ a.h < σ.h

instance (σ : ChainState n) (a : Att n) : Decidable (σ.validAtt a) :=
  inferInstanceAs (Decidable ((a.h = σ.h ∧ a.T = σ.Th) ∨
    ∃ p ∈ a.fin.toList, p ∈ σ.pending ∧ p.1 < a.h ∧ a.h < σ.h))

/-- `process_attestation`: set the finality bit for a pending finality pair, and the
progress and target bits for the chain's own entry. -/
def processAtt (σ : ChainState n) (a : Att n) : ChainState n :=
  let σ₁ : ChainState n :=
    match a.fin with
    | some p =>
        if p ∈ σ.pending then
          { σ with fin := Function.update σ.fin p.1 (insert a.val (σ.fin p.1)) }
        else σ
    | none => σ
  if a.h = σ.h ∧ a.T = σ.Th then
    { σ₁ with prog := insert a.val σ₁.prog,
              target := if a.timeout then σ₁.target else insert a.val σ₁.target }
  else σ₁

/-- `advance_height`: the next height, entered by the latest block. -/
def advance (σ : ChainState n) : ChainState n :=
  { σ with h := σ.h + 1, Th := σ.L, ThSlot := σ.s, target := ∅, prog := ∅ }

end ChainState

namespace FGParams

variable (gp : FGParams)

/-- The pending pair with the greatest height among those with a finality quorum
(the first of equal heights). -/
def bestFinal (σ : ChainState gp.n) : Option (Nat × Nat) :=
  σ.pending.foldl (fun acc p =>
    if gp.q ≤ (σ.fin p.1).card then
      match acc with
      | none => some p
      | some r => if r.1 < p.1 then some p else some r
    else acc) none

/-- The finality step and the prune of `process_height_events`. -/
def finalizePrune (σ : ChainState gp.n) : ChainState gp.n :=
  let σ₁ : ChainState gp.n :=
    match gp.bestFinal σ with
    | some p => { σ with F := p.2, hF := p.1 }
    | none => σ
  { σ₁ with pending := σ₁.pending.filter (fun p => σ₁.hF < p.1) }

/-- The loose-BJ justification test, read after the finality step: a target quorum,
and at a height whose previous height is justified a finalized predecessor. -/
def justifies (σ : ChainState gp.n) : Prop :=
  gp.q ≤ σ.target.card ∧ (¬ σ.previousHeightJustified ∨ σ.hF = σ.hj)

instance (σ : ChainState gp.n) : Decidable (gp.justifies σ) :=
  inferInstanceAs (Decidable (gp.q ≤ σ.target.card ∧ (¬ σ.previousHeightJustified ∨ σ.hF = σ.hj)))

/-- The timeout test: a progress quorum and an entry at least `δt` slots old. -/
def timesOut (σ : ChainState gp.n) : Prop :=
  gp.q ≤ σ.prog.card ∧ σ.ThSlot + gp.δt ≤ σ.s

instance (σ : ChainState gp.n) : Decidable (gp.timesOut σ) :=
  inferInstanceAs (Decidable (gp.q ≤ σ.prog.card ∧ σ.ThSlot + gp.δt ≤ σ.s))

/-- `process_height_events`: finalize, prune, then justify (and append the entry,
keeping the newest `K_W` pairs) or time out. -/
def heightEvents (σ : ChainState gp.n) : ChainState gp.n :=
  let σ₁ := gp.finalizePrune σ
  if gp.justifies σ₁ then
    let ps := σ₁.pending ++ [(σ₁.h, σ₁.Th)]
    ChainState.advance
      { σ₁ with J := σ₁.Th, hj := σ₁.h, pending := ps.drop (ps.length - KW),
                fin := Function.update σ₁.fin σ₁.h ∅ }
  else if gp.timesOut σ₁ then ChainState.advance σ₁
  else σ₁

/-- `state_transition`: the assertions (increasing slot, every
attestation well formed and valid against the parent's state), then count the
attestations in order, set the latest block, and run the height events. `none`:
refused. Proposer-role syntax is checked when decoding the wire block; membership
in the run's selected proposer role is supplied by the execution's credentials. -/
def stateTransition (σ : ChainState gp.n) (B : FGBlock gp.n) : Option (ChainState gp.n) :=
  if σ.s < B.slot ∧
      ∀ a ∈ B.atts, a.WellFormed ∧ σ.validAtt a then
    some (gp.heightEvents
      { B.atts.foldl ChainState.processAtt { σ with s := B.slot } with L := B.root })
  else none

end FGParams

end Consensus.Goldilocks.FG

namespace Consensus.Goldilocks.Dynasty

/-- Full outer block data supplied to deterministic registry replay. Payloads are encoded
as natural numbers; the node uses its canonical AC encoding. -/
structure FGBlock (n : Nat) extends FG.FGBlock n where
  parent : Nat
  input : Nat := 0
  acPayload : Nat := 0

/-- Deterministic application operations. Capture reads the popped, post-update state;
activation receives the frozen weights installed in this handoff. -/
structure Registry (n : Nat) where
  App : Type
  seed : App
  update : App → FGBlock n → FG.ChainState n → App
  pop : App → App
  capture : App → Weight (Fin n)
  activate : App → Weight (Fin n) → App

/-- Policy execution state and its committed inputs. The pending epochs are filled from
the actual block and finalized root, and consumed only when that block triggers a handoff. -/
structure PolicyApp {n : Nat} (P : Valset.FGPolicy n) where
  state : P.policy.State × List (Option (Fin n) × Nat)
  log : Valset.CommittedLog
  epoch : Nat
  finalizedEpoch : Nat
  slots : Nat → Nat

/-- Build the registry from committed policy operations, not arbitrary block callbacks.
Requests precede the marker of their block. Pop performs policy handoff/capture; the FG
freezes that vector before policy rotation and activation. -/
noncomputable def policyRegistry {n : Nat} (P : Valset.FGPolicy n) : Registry n where
  App := PolicyApp P
  seed := ⟨(P.policy.init, []), [], 0, 0, fun _ => 0⟩
  update a B s :=
    let entries := (P.decode B.input).map (fun x => Valset.Entry.request x (P.epochOf B.slot))
    let slots := Function.update a.slots B.root B.slot
    ⟨entries.foldl P.policy.step a.state, a.log ++ entries,
      P.epochOf B.slot, P.epochOf (slots s.F), slots⟩
  pop a :=
    { a with
      state := (P.policy.handoff a.state.1 a.epoch a.finalizedEpoch, a.state.2)
      log := a.log ++ [.handoff a.epoch a.finalizedEpoch] }
  capture a := P.policy.captured a.state.1
  activate a _ :=
    { a with state :=
      (P.policy.activate (P.policy.rotate a.state.1 a.epoch a.finalizedEpoch)
        a.epoch a.finalizedEpoch, a.state.2) }

/-- Committed replay agrees at observable boundaries (not between pop and activation). -/
def PolicyApp.Consistent {n : Nat} {P : Valset.FGPolicy n} (a : PolicyApp P) : Prop :=
  a.state = P.policy.replay a.log

theorem policyRegistry_seed_consistent {n : Nat} (P : Valset.FGPolicy n) :
    PolicyApp.Consistent (P := P) (policyRegistry P).seed := by
  rfl

theorem policyRegistry_update_consistent {n : Nat} (P : Valset.FGPolicy n)
    (a : PolicyApp P) (ha : a.Consistent) (B : FGBlock n) (s : FG.ChainState n) :
    PolicyApp.Consistent (P := P) ((policyRegistry P).update a B s) := by
  simpa [PolicyApp.Consistent, policyRegistry, Valset.Policy.replay, List.foldl_append]
    using congrArg
      (fun state => ((P.decode B.input).map
        (fun x => Valset.Entry.request x (P.epochOf B.slot))).foldl P.policy.step state) ha

theorem policyRegistry_handoff_consistent {n : Nat} (P : Valset.FGPolicy n)
    (a : PolicyApp P) (ha : a.Consistent) (w : Weight (Fin n)) :
    PolicyApp.Consistent (P := P) ((policyRegistry P).activate ((policyRegistry P).pop a) w) := by
  simp only [PolicyApp.Consistent] at ha ⊢
  simp only [Valset.Policy.replay] at ha
  simp [policyRegistry, Valset.Policy.replay, List.foldl_append, Valset.Policy.step, ← ha]

/-- Capture before activation agrees with the snapshot of the completed committed marker;
the only semantic laws needed are the public microstep capture-preservation laws. -/
theorem policyRegistry_capture_eq {n : Nat} (P : Valset.FGPolicy n)
    (rotation : ∀ s h f, P.policy.captured (P.policy.rotate s h f) = P.policy.captured s)
    (activation : ∀ s h f, P.policy.captured (P.policy.activate s h f) = P.policy.captured s)
    (a : PolicyApp P) (ha : a.Consistent) :
    (policyRegistry P).capture ((policyRegistry P).pop a) =
      (P.policy.snapshot (a.log ++ [.handoff a.epoch a.finalizedEpoch])).2 := by
  simp only [PolicyApp.Consistent] at ha
  simp only [Valset.Policy.replay] at ha
  simp [policyRegistry, Valset.Policy.snapshot, Valset.Policy.replay, List.foldl_append,
    Valset.Policy.step, ← ha, activation, rotation]

/-- The instance-level decoder join. FGPolicy remains the frozen generic interface;
the concrete node's input decoder must be exactly the engine's transaction decoder. -/
structure PolicyConfig (n : Nat) extends Valset.FGPolicy n where
  decode_approved : ∀ input, decode input = Blocks.decodeTxs input

/-- Zero-input contexts, including unsampled intermediate update and activation states. -/
inductive ZeroPath {n : Nat} (R : Registry n) : R.App → Prop
  | seed : ZeroPath R R.seed
  | update {a} : ZeroPath R a → ∀ B s, B.input = 0 → ZeroPath R (R.update a B s)
  | cycle {a} : ZeroPath R a → ∀ B s w, B.input = 0 →
      ZeroPath R (R.activate (R.pop (R.update a B s)) w)

/-- Pending owner decision: stronger witness-friendly admissibility, not a safety premise.
All three zero-input phases preserve capture, for every installed vector. -/
def Registry.WitnessNoop {n : Nat} (R : Registry n) : Prop :=
  ∀ a, ZeroPath R a → ∀ B s w, B.input = 0 →
    R.capture (R.update a B s) = R.capture a ∧
    R.capture (R.pop (R.update a B s)) = R.capture a ∧
    R.capture (R.activate (R.pop (R.update a B s)) w) = R.capture a

/-- Every captured vector has positive total weight. -/
def Registry.Admissible {n : Nat} (R : Registry n) : Prop :=
  ∀ a, 0 < total (R.capture a)

/-- The stock, all-one application, with no mutable registry state. -/
def Registry.unit (n : Nat) : Registry n :=
  ⟨Unit, (), fun _ _ _ => (), fun _ => (), fun _ => Consensus.unit, fun _ _ => ()⟩

/-- A registry for every population. Positivity is required only for nonempty populations;
the pending witness-noop class still includes the empty-population registry. -/
structure Registries where
  registry : (n : Nat) → Registry n
  admissible : ∀ n, 0 < n → (registry n).Admissible
  witnessNoop : ∀ n, (registry n).WitnessNoop

/-- Fork-local configuration. Snapshot identities include capture roots as well as indices;
equal weight vectors alone do not authenticate a handoff. -/
structure Cfg (n : Nat) (App : Type) where
  dynasty : Nat
  startSlot : Nat
  previous : Snapshot (Fin n)
  current : Snapshot (Fin n)
  next : Snapshot (Fin n)
  app : App

/-- FG parameters with an explicit deterministic registry; stock parameters are unchanged. -/
structure FGParams extends FG.FGParams where
  registry : Registry n := Registry.unit n

/-- Extended replay state and the authenticated root-to-slot table used by the trigger. -/
structure ChainState (n : Nat) (App : Type) extends FG.ChainState n where
  cfg : Cfg n App
  slots : Nat → Nat

/-- Positive-total, undiscounted two-thirds quorum. -/
def quorum {V : Type} [Fintype V] (p : Snapshot V) (A : Finset V) : Prop :=
  0 < total p.weights ∧ 2 * total p.weights ≤ 3 * mass p.weights A

/-- Every certificate is checked against both pre-step installed snapshots, never `next`. -/
def dualQuorum {n : Nat} {App : Type} (c : Cfg n App) (A : Finset (Fin n)) : Prop :=
  quorum c.previous A ∧ quorum c.current A

instance {n : Nat} {App : Type} (c : Cfg n App) (A : Finset (Fin n)) :
    Decidable (dualQuorum c A) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∧ (_ ∧ _)))

/-- Highest pending finality pair with a dual quorum, keeping the first tie. -/
def bestFinal {n : Nat} {App : Type} (c : Cfg n App)
    (s : FG.ChainState n) : Option (Nat × Nat) :=
  s.pending.foldl (fun acc p =>
    if dualQuorum c (s.fin p.1) then
      match acc with
      | none => some p
      | some r => if r.1 < p.1 then some p else some r
    else acc) none

/-- Finalize and prune before testing the stock loose-BJ justification guard. -/
def finalizedCountingState {n : Nat} {App : Type} (c : Cfg n App)
    (s : FG.ChainState n) : FG.ChainState n :=
  let t := match bestFinal c s with
    | some p => { s with F := p.2, hF := p.1 }
    | none => s
  { t with pending := t.pending.filter (fun p => t.hF < p.1) }

/-- The complete stock justification guard with dual quorum substituted for the q-test. -/
def JustificationGuard {n : Nat} {App : Type} (c : Cfg n App)
    (s : FG.ChainState n) : Prop :=
  dualQuorum c s.target ∧ (¬ s.previousHeightJustified ∨ s.hF = s.hj)

instance {n : Nat} {App : Type} (c : Cfg n App) (s : FG.ChainState n) :
    Decidable (JustificationGuard c s) := inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

/-- Finalize, prune, then justify or time out, with the stock window of one.
A barred target quorum may still take the delayed progress arm. -/
def heightEvents {n : Nat} {App : Type} (gp : FG.FGParams)
    (c : Cfg n App) (s : FG.ChainState n) : FG.ChainState n :=
  let t := finalizedCountingState c s
  if JustificationGuard c t then
    let ps := t.pending ++ [(t.h, t.Th)]
    FG.ChainState.advance
      { t with J := t.Th, hj := t.h, pending := ps.drop (ps.length - 1),
                fin := Function.update t.fin t.h ∅ }
  else if dualQuorum c t.prog ∧ t.ThSlot + gp.δt ≤ t.s then FG.ChainState.advance t
  else t

/-- Update → pop → capture → activate, at most once per block. The trigger reads the
finalized block's slot. Pending owner decision: the AC rollover-readiness gate is omitted,
as in the dynasty reference model, not claimed literally equivalent to that extra spec gate. -/
def rotate {n : Nat} (R : Registry n) (old : ChainState n R.App)
    (s : FG.ChainState n) (B : FGBlock n) (slots : Nat → Nat) : Cfg n R.App :=
  let a := R.update old.cfg.app B s
  if old.h < s.h ∧ 0 < s.hF ∧ old.cfg.startSlot ≤ slots s.F then
    let popped := R.pop a
    { dynasty := old.cfg.dynasty + 1, startSlot := B.slot,
      previous := old.cfg.current, current := old.cfg.next,
      next := ⟨old.cfg.dynasty + 2, B.root, R.capture popped⟩,
      app := R.activate popped old.cfg.next.weights }
  else { old.cfg with app := a }

/-- Bits immediately before finalize-and-prune, counting this block's attestations. -/
def countingState {n : Nat} {App : Type} (s : ChainState n App) (B : FGBlock n) :
    FG.ChainState n :=
  { B.atts.foldl FG.ChainState.processAtt { s.toChainState with s := B.slot }
    with L := B.root }

/-- An authenticated dual-quorum test. Failed tests are retained, and the installed
pair is the pre-transition pair even when the tested block triggers rotation. -/
structure QuorumTest (n : Nat) where
  height : Nat
  previous : Snapshot (Fin n)
  current : Snapshot (Fin n)
  signers : Finset (Fin n)
  passed : Bool

/-- The quorum checks evaluated by `heightEvents`, in evaluation order. Admission
failures consume no snapshots. Every pending finality test is kept, including failures;
the progress test is evaluated only when the complete loose-BJ justification guard fails.
Passing a quorum test alone does not certify finalization or a height advance. -/
def transitionTests (gp : FGParams) (s : ChainState gp.n gp.registry.App)
    (B : FGBlock gp.n) : List (QuorumTest gp.n) :=
  if s.s < B.slot ∧ ∀ a ∈ B.atts, a.WellFormed ∧ s.toChainState.validAtt a then
    let mid := countingState s B
    let test := fun j votes =>
      QuorumTest.mk j s.cfg.previous s.cfg.current votes (decide (dualQuorum s.cfg votes))
    let finality := mid.pending.map (fun p => test p.1 (mid.fin p.1))
    let post := finalizedCountingState s.cfg mid
    finality ++ [test post.h post.target] ++
      if JustificationGuard s.cfg post then [] else [test post.h post.prog]
  else []

/-- Stock admission and height events, followed by deterministic registry rotation.
Parent linkage is checked by the store and by `ParentLinked`, not changed in the stock core. -/
def stateTransition (gp : FGParams) (s : ChainState gp.n gp.registry.App) (B : FGBlock gp.n) :
    Option (ChainState gp.n gp.registry.App) :=
  if s.s < B.slot ∧ ∀ a ∈ B.atts, a.WellFormed ∧ s.toChainState.validAtt a then
    let next := heightEvents gp.toFGParams s.cfg (countingState s B)
    let slots := Function.update s.slots B.root B.slot
    some { next with cfg := rotate gp.registry s next B slots, slots := slots }
  else none

/-- Authentic seed configuration. The pre-captured next snapshot has index one at genesis. -/
def initial (gp : FGParams) : ChainState gp.n gp.registry.App :=
  let p : Snapshot (Fin gp.n) := ⟨0, gp.genesis, gp.registry.capture gp.registry.seed⟩
  { FG.ChainState.init gp.toFGParams with
    cfg := ⟨0, 0, p, p, ⟨1, gp.genesis, p.weights⟩, gp.registry.seed⟩,
    slots := fun _ => 0 }

/-- Replay omits genesis from the list; its state is the fold's initial value. -/
def replay (gp : FGParams) (blocks : List (FGBlock gp.n)) :
    Option (ChainState gp.n gp.registry.App) :=
  blocks.foldl (fun acc b => acc.bind (fun s => stateTransition gp s b)) (some (initial gp))

/-- Every admitted block preserves committed-policy replay, including a rotating block. -/
theorem stateTransition_policy_consistent (base : FG.FGParams) (P : Valset.FGPolicy base.n)
    (s t : ChainState base.n (PolicyApp P)) (B : FGBlock base.n)
    (hs : s.cfg.app.Consistent)
    (ht : stateTransition ({ base with registry := policyRegistry P } : FGParams)
      s B = some t) : t.cfg.app.Consistent := by
  unfold stateTransition at ht
  split at ht
  · cases Option.some.inj ht
    dsimp only
    unfold rotate
    split
    · exact policyRegistry_handoff_consistent P _
        (policyRegistry_update_consistent P _ hs _ _) s.cfg.next.weights
    · exact policyRegistry_update_consistent P _ hs _ _
  · cases ht

/-- Successful chain replay computes the policy's committed-log replay by construction. -/
theorem replay_policy_consistent (base : FG.FGParams) (P : Valset.FGPolicy base.n)
    (blocks : List (FGBlock base.n)) (s : ChainState base.n (PolicyApp P))
    (hs : replay ({ base with registry := policyRegistry P } : FGParams) blocks = some s) :
    s.cfg.app.Consistent := by
  let gp : FGParams := { base with registry := policyRegistry P }
  change replay gp blocks = some s at hs
  induction blocks using List.reverseRecOn generalizing s with
  | nil =>
      simp only [replay, List.foldl_nil] at hs
      cases hs
      exact policyRegistry_seed_consistent P
  | append_singleton blocks B ih =>
      have snoc : replay gp (blocks ++ [B]) =
          (replay gp blocks).bind (fun t => stateTransition gp t B) := by
        simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [snoc] at hs
      cases pre : replay gp blocks with
      | none => simp [pre] at hs
      | some t =>
          simp only [pre, Option.bind_some] at hs
          exact stateTransition_policy_consistent base P t s B (ih t pre) hs

/-- Full outer parent linkage, beginning at genesis. -/
def ParentLinked {n : Nat} : Nat → List (FGBlock n) → Prop
  | _, [] => True
  | root, b :: bs => b.parent = root ∧ ParentLinked b.root bs

/-- Root authentication within and across chains, including input and encoded AC payload. -/
def OuterAuthenticated (gp : FGParams) (c d : List (FGBlock gp.n)) : Prop :=
  ParentLinked gp.genesis c ∧ ParentLinked gp.genesis d ∧
    (∀ a ∈ c ++ d, a.root ≠ gp.genesis) ∧
    ∀ a ∈ c ++ d, ∀ b ∈ c ++ d, a.root = b.root → a = b

/-- Opposite finalized roots occur only on their own outer histories. -/
def Conflict {n : Nat} (c d : List (FGBlock n)) (x y : Nat) : Prop :=
  (∃ a ∈ c, a.root = x) ∧ (∃ b ∈ d, b.root = y) ∧
    (∀ b ∈ d, b.root ≠ x) ∧ (∀ a ∈ c, a.root ≠ y)

/-- Snapshots actually used by a pre-step certificate. -/
def Uses {n : Nat} {App : Type} (c : Cfg n App) (p : Snapshot (Fin n)) : Prop :=
  p = c.previous ∨ p = c.current

/-- Capture reconstructed from the seed or a replayed handoff, after pop and before activation. -/
def Captured (gp : FGParams) (chain : List (FGBlock gp.n))
    (p : Snapshot (Fin gp.n)) : Prop :=
  (p = (initial gp).cfg.previous ∨ p = (initial gp).cfg.next) ∨
    ∃ pre B suf s t, chain = pre ++ B :: suf ∧ replay gp pre = some s ∧
      stateTransition gp s B = some t ∧ s.cfg.dynasty < t.cfg.dynasty ∧ p = t.cfg.next

/-- The exact counting candidate, including its last block. Its pre-state may be shared
with another chain even when the candidate itself is not. Counted certificates use the
same post-finalize state and full justification guard as `heightEvents`; a target quorum
barred by loose BJ is not a justification. -/
def CountedAt (gp : FGParams) (chain : List (FGBlock gp.n)) (j : Nat)
    (c : Cfg gp.n gp.registry.App) (votes : Finset (Fin gp.n))
    (candidate : List (FGBlock gp.n)) : Prop :=
  ∃ pre B suf s t, chain = pre ++ B :: suf ∧ candidate = pre ++ [B] ∧
    replay gp pre = some s ∧
    stateTransition gp s B = some t ∧ c = s.cfg ∧ dualQuorum c votes ∧
    ((∃ p, bestFinal c (countingState s B) = some p ∧ p.1 = j ∧
        votes = (countingState s B).fin j) ∨
      (j = s.h ∧ s.h < t.h ∧
        (let post := finalizedCountingState c (countingState s B)
         (JustificationGuard c post ∧ votes = post.target) ∨
          (¬ JustificationGuard c post ∧
            post.ThSlot + gp.δt ≤ post.s ∧ votes = post.prog))))

/-- A certificate counted somewhere on this chain, forgetting only its exact candidate. -/
def Counted (gp : FGParams) (chain : List (FGBlock gp.n)) (j : Nat)
    (c : Cfg gp.n gp.registry.App) (votes : Finset (Fin gp.n)) : Prop :=
  ∃ candidate, CountedAt gp chain j c votes candidate

/-- All three frozen vectors are unit; their indices and capture roots may rotate. -/
def UnitCfg {n : Nat} {App : Type} (c : Cfg n App) : Prop :=
  c.previous.weights = unit ∧ c.current.weights = unit ∧ c.next.weights = unit

/-- Zero inputs keep the seed capture throughout the admitted witness contexts. -/
theorem Registry.zeroPath_capture {n : Nat} (R : Registry n) (hn : R.WitnessNoop)
    {a : R.App} (h : ZeroPath R a) : R.capture a = R.capture R.seed := by
  induction h with
  | seed => rfl
  | update h B s hz ih => exact ((hn _ h B s Consensus.unit hz).1).trans ih
  | cycle h B s w hz ih => exact ((hn _ h B s w hz).2.2).trans ih

/-- Unit registry operations satisfy the stronger pending witness law. -/
theorem Registry.unit_witnessNoop (n : Nat) : (Registry.unit n).WitnessNoop :=
  fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

/-- All-one registry family, with positivity only at nonempty populations. -/
def unitRegistries : Registries where
  registry := Registry.unit
  admissible n hn _ := by simpa [Registry.unit, total_unit] using hn
  witnessNoop := Registry.unit_witnessNoop

/-- Exact rounded unit threshold, including the zero-population corner. -/
theorem unit_quorum_all_n (n k : Nat) :
    (0 < n ∧ 2 * n ≤ 3 * k) ↔ (0 < n ∧ (2 * n + 2) / 3 ≤ k) := by omega

/-- Dual quorum agrees with the stock q-test under unit weights and nonempty population. -/
theorem dualQuorum_unit {n : Nat} {App : Type} (c : Cfg n App) (hc : UnitCfg c)
    (hn : 0 < n) (A : Finset (Fin n)) :
    dualQuorum c A ↔ (2 * n + 2) / 3 ≤ A.card := by
  simp only [dualQuorum, quorum, hc.1, hc.2.1, total_unit, mass_unit, Fintype.card_fin]
  omega

/-- Unit rotations preserve vectors, without collapsing their provenance. -/
theorem rotate_unit {n : Nat} (s : ChainState n Unit) (hs : UnitCfg s.cfg)
    (t : FG.ChainState n) (B : FGBlock n) (slots : Nat → Nat) :
    UnitCfg (rotate (Registry.unit n) s t B slots) := by
  unfold rotate
  split
  · exact ⟨hs.2.1, hs.2.2, rfl⟩
  · exact hs

/-- Unit finality selection is the actual stock finality fold. -/
theorem bestFinal_unit {App : Type} (gp : FG.FGParams)
    (c : Cfg gp.n App) (hc : UnitCfg c)
    (s : FG.ChainState gp.n) : bestFinal c s = gp.bestFinal s := by
  unfold bestFinal FG.FGParams.bestFinal
  simp_rw [dualQuorum_unit c hc (by have := gp.hn; omega)]
  rfl

/-- Unit height events agree with stock, including loose BJ and the timeout fallback. -/
theorem heightEvents_unit {App : Type} (gp : FG.FGParams)
    (c : Cfg gp.n App) (hc : UnitCfg c)
    (s : FG.ChainState gp.n) : heightEvents gp c s = gp.heightEvents s := by
  unfold heightEvents finalizedCountingState JustificationGuard
    FG.FGParams.heightEvents FG.FGParams.finalizePrune
  rw [bestFinal_unit gp c hc]
  simp_rw [dualQuorum_unit c hc (by have := gp.hn; omega)]
  rfl

/-- Projection of the extended unit transition equals the actual stock transition. -/
theorem stateTransition_unit (gp : FGParams) (s : ChainState gp.n gp.registry.App)
    (hc : UnitCfg s.cfg) (B : FGBlock gp.n) :
    (stateTransition gp s B).map ChainState.toChainState =
      gp.toFGParams.stateTransition s.toChainState B.toFGBlock := by
  unfold stateTransition FG.FGParams.stateTransition
  split
  · simp only [Option.map_some]
    exact congrArg some (heightEvents_unit gp.toFGParams s.cfg hc _)
  · rfl

end Consensus.Goldilocks.Dynasty

end
