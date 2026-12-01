module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Interface
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Frame

@[expose] public section

/-! # Goldilocks milestone vocabulary: reachable AC states and the interface requirements

The part of `Spec/AC/Interface` that no Challenge statement reaches (`docs/decisions.md`
§"Trusted surface and Challenge scope"): the milestone statements use it; it is not on the trusted
surface.

`ReachableAt` is the claims' reachability (goldilocks-claims.tex §"How to read the DAG"):
the states reached from the initial state and frame by calls at nondecreasing
times that obey the call law `CallOK`, inside one coherent set `U` (at a node, the accepted tree
`Σ.T`, which only grows). That an honest node's AC states are reachable is claims C0.5. The
restart stamping is inside the restart call. Reachability is indexed by its start:
`ReachableAtFrom s₀` is the same from a given start state `s₀`, and `ReachableAt` is it at
`A.initial`.

`Requirements` is requirements 1–3 of composition.tex §"The available chain" (claims A0.6) and
requirement 5, the proposal payload (claims A0.9), each at every reachable state and every
later time. (A well-formed frame is finite, `FrameOK.finite`: the AC's "deepest" choices and
head walks are functions on finite trees.) -/

namespace Consensus.Goldilocks

/-- Protocol-specific viability at proposal and emission reads. The types, not the initial
state of the AC, determine the parameter so it also applies at personalized starts. -/
structure HeadViability (n : Nat) (FGP ACP S M : Type) where
  proposal : S → Frame n FGP ACP → Time → DutyHead n FGP ACP → ACP → Prop
  emission : S → Frame n FGP ACP → Time → Emission n FGP ACP S M → DutyHead n FGP ACP → Prop

/-- The beacon contract: a walk from the viable tree must end at a viable head. -/
def HeadViability.beacon {n : Nat} {FGP ACP S M : Type} : HeadViability n FGP ACP S M :=
  let viable := fun (Φ : Frame n FGP ACP) (d : DutyHead n FGP ACP) =>
    d.start ∈ Φ.viableTree d.dom → d.head ∈ Φ.viableHeads
  ⟨fun _ Φ _ d _ => viable Φ d, fun _ Φ _ _ d => viable Φ d⟩

namespace ACInterface

variable {P : Params} {FGP : Type} (A : ACInterface P FGP)

/-- The initial frame: the tree is `{genesis}`, the block of slot `0` with the genesis root, no
parent, and the AC's genesis payload. -/
def InitialFrame (Φ : A.Frm) : Prop :=
  Φ.tree = {Φ.F} ∧ Φ.F.root = P.genesisRoot ∧ Φ.F.slot = 0 ∧ Φ.F.parent = none ∧
    Φ.F.acPayload = A.genesisPayload

/-- A frame the AC may be called with inside `U`: well formed (so finite) and in `U`. -/
def FrameIn (U : Set A.Blk) (Φ : A.Frm) : Prop := FrameOK Φ ∧ Φ.tree ⊆ U

/-- The call law (claims C0.5 (a), (b)) for the call `c` at time `t` with frame `Φ'`, after a
call with frame `Φ`: the frame is well formed and in `U`; it is the previous frame,
except that `ac_on_block(Φ', B)` is called exactly with `Φ ⊑_B Φ'`; a message passes the AC's
wire checks; a block passes `ac_valid_payload` and is not of a future slot. (A block passed to
`ac_on_block` is in `Φ'.tree ⊆ U` by the frame step.) -/
def CallOK (U : Set A.Blk) (Φ : A.Frm) (t : Time) (c : A.Call) (Φ' : A.Frm) : Prop :=
  A.FrameIn U Φ' ∧
    match c with
    | .block B => FrameStep Φ B Φ' ∧ A.validPayload B ∧ B.slot ≤ P.slotOf t
    | .message m => Φ' = Φ ∧ A.validMsg m
    | _ => Φ' = Φ

/-- `s` is reachable at validator `self` inside `U`, with `Φ` the frame of the last call (the
initial frame before any call) and `t` the time of the last call (`0` before any call). -/
inductive ReachableAtFrom (s₀ : A.State) (self : Fin P.n) (U : Set A.Blk) :
    A.State → A.Frm → Time → Prop
  /-- The initial state, with the initial frame, at time `0`. -/
  | init (Φ : A.Frm) : A.InitialFrame Φ → A.FrameIn U Φ → ReachableAtFrom s₀ self U s₀ Φ 0
  /-- One more call, at a time not before the last one, obeying the call law. -/
  | step {s : A.State} {Φ Φ' : A.Frm} {t t' : Time} (c : A.Call) :
      ReachableAtFrom s₀ self U s Φ t → t ≤ t' → A.CallOK U Φ t' c Φ' →
      ReachableAtFrom s₀ self U (A.step self s Φ' t' c).1 Φ' t'

/-- Stock reachability starts at the interface's common initial state. A separate start-indexed
predicate keeps the existing argument positions before the state, frame and time indices. -/
abbrev ReachableAt := A.ReachableAtFrom A.initial

/-- One lawful call `c` of validator `self` inside `U`, from the state `p.1` whose last call had
frame `p.2.1` at time `p.2.2`, to the state `q.1` it leaves, with the call's frame `q.2.1` and
time `q.2.2`. -/
def CallStep (self : Fin P.n) (U : Set A.Blk) (p : A.State × A.Frm × Time) (c : A.Call)
    (q : A.State × A.Frm × Time) : Prop :=
  p.2.2 ≤ q.2.2 ∧ A.CallOK U p.2.1 q.2.2 c q.2.1 ∧ q.1 = (A.step self p.1 q.2.1 q.2.2 c).1

/-- A duty head extends `Φ.F` and satisfies the viability condition at its read point.
The default is the beacon condition. -/
def HeadOK (Φ : A.Frm) (d : DutyHead P.n FGP A.Payload)
    (viable : Prop := d.start ∈ Φ.viableTree d.dom → d.head ∈ Φ.viableHeads) : Prop :=
  Φ.Anc Φ.F d.head ∧ viable

/-- `Q` holds at every reachable state (with the frame and time of its last call) of every
validator, inside every coherent set. -/
def AtReachable (Q : Fin P.n → Set A.Blk → A.State → A.Frm → Time → Prop) : Prop :=
  ∀ (self : Fin P.n) (U : Set A.Blk), Coherent U →
    ∀ s Φ t₀, A.ReachableAt self U s Φ t₀ → Q self U s Φ t₀

/-- **Requirement 1.** Every duty head extends `Φ.F` and satisfies the protocol's viability
condition: the parent of a proposal at a slot start and the head of every emitted vote of a
lawful next call, at that call's frame. Compose uses only ancestry and `FrameOK`; the viability
parameter places no proof burden on Compose. -/
def ReqHeads (V : HeadViability P.n FGP A.Payload A.State A.Msg := .beacon) : Prop :=
  A.AtReachable fun self U s Φ t₀ =>
    (∀ σ : Nat, t₀ ≤ P.slotTime σ → ∀ d p,
      (A.proposal s Φ (P.slotTime σ)).2 = some (d, p) →
        A.HeadOK Φ d (V.proposal s Φ (P.slotTime σ) d p)) ∧
    (∀ t (c : A.Call) Φ', t₀ ≤ t → A.CallOK U Φ t c Φ' →
      ∀ e ∈ (A.step self s Φ' t c).2, ∀ d, e.head = some d →
        A.HeadOK Φ' d (V.emission s Φ' t e d))

/-- **Requirement 2.** A block `fg_confirmed ≠ ⊥` is in `viable_tree(Φ, Φ.tree)`. -/
def ReqSource : Prop :=
  A.AtReachable fun _ _ s Φ t₀ => ∀ t, t₀ ≤ t → ∀ C,
    (A.toFG s Φ t).2 = some C → C ∈ Φ.viableTree Φ.tree

/-- **Requirement 3.** The output of `ac_head` extends `Φ.F`, and the confirmed tip extends
`Φ.F` and is an ancestor of that output. -/
def ReqOutputs : Prop :=
  A.AtReachable fun _ _ s Φ t₀ => ∀ t, t₀ ≤ t →
    Φ.Anc Φ.F (A.head s Φ t) ∧ Φ.Anc Φ.F (A.confirmed s Φ t) ∧
      Φ.Anc (A.confirmed s Φ t) (A.head s Φ t)

/-- **Requirement 5** (claims A0.9). The payload of a proposal at the start of slot `σ` passes
`ac_valid_payload` in every block of slot `σ` that carries it. -/
def ReqPayload : Prop :=
  A.AtReachable fun _ _ s Φ t₀ => ∀ σ : Nat, t₀ ≤ P.slotTime σ → ∀ d p,
    (A.proposal s Φ (P.slotTime σ)).2 = some (d, p) →
      ∀ B : A.Blk, B.slot = σ → B.acPayload = p → A.validPayload B

/-- **Requirement 5 from the start `s₀`** at validator `self`: requirement 5 at the states of
`self` reachable from `s₀` (`ReachableAtFrom s₀`). At `s₀ = A.initial` it is requirement 5 at
`self`. -/
def ReqPayloadFrom (s₀ : A.State) (self : Fin P.n) : Prop :=
  ∀ U : Set A.Blk, Coherent U → ∀ s Φ t₀, A.ReachableAtFrom s₀ self U s Φ t₀ →
    ∀ σ : Nat, t₀ ≤ P.slotTime σ → ∀ d p, (A.proposal s Φ (P.slotTime σ)).2 = some (d, p) →
      ∀ B : A.Blk, B.slot = σ → B.acPayload = p → A.validPayload B

/-- The interface requirements 1–3 and 5 (claims A0.6 with A0.9): what the FG and the node may
assume of an AC. -/
structure Requirements (V : HeadViability P.n FGP A.Payload A.State A.Msg := .beacon) : Prop where
  heads : A.ReqHeads V
  source : A.ReqSource
  outputs : A.ReqOutputs
  payload : A.ReqPayload

end ACInterface

end Consensus.Goldilocks

end
