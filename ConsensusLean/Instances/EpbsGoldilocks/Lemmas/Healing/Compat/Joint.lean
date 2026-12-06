module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay

/-! # Fast locks are carried, jointly with the FG viability of their lines

Honest voters enter the beacon subtree of a fast lock only if it is FG-viable in their walk
domain, and the FG viability of a line needs every honest FG attestation above the reset height
to name a block on it, which in turn needs the fast locks that source those attestations to be on
it. The two are proved together (`ballotAbove_of_joint`), following stock's
`fast_source_votes_of_domain_before_at` (Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:43):
for a fixed lock `L`, by strong induction on the emission index of a later honest ballot, with an
outer strong induction on `L`'s slot.

At a ballot emitted at event `j`, `L`'s line is FG-viable in every store honest at cut `j`
(`fg_line_viable_step` with `P` the beacon of `L`), once every honest attestation released before
`j` names a block comparable with `L` (`HonestTargetsOnLineBefore`). Such an attestation sits
below a fast lock `l'` held by the end of its event (`AttSourcedByLock`), and `l'` is comparable
with `L`:

* same slot: `SameSlotComparable`;
* `l'` later than `L`: an honest counted ballot of `l'`, emitted before `l'` is held, is a later
  ballot than `L` emitted before `j`, so by the inner induction it is above `L`; it is also above
  `l'`, and two ancestors of one block are comparable;
* `l'` earlier than `L`: an honest counted ballot of `L` is above `l'` by the outer induction.

The step itself, from viability of `L`'s line to a ballot above `L`, is the AC carry
(`LockCarryStep`: unlock against the counted ballots, then the head walk's majority into the
lock's subtree). Comparisons are made among `HeldBlocks`, which holds every store, so that
`HonestTargetsOnLineBefore`, which quantifies over every store, follows.

Inputs, over a lock family `Q`: `CountedBefore`, `SameSlotComparable`, `AttSourcedByLock`,
`ResolvedRelay`, `LockLineSampled`, `VoterFinalizedOnLine` and `LockCarryStep`.

The family used is `HighLock`: the joint locks (`JointLock`, with the locks of the state the
`.attest` duty reads) whose target names a block above the reset height, as stock's high origins.
Below the reset height a later voter's finalized block need not be on the lock's line (a withheld
fork finalized before the reset). Every attestation source above the reset height is high, so
`AttSourcedByLock` is proved (`attSourcedByLock_high`) from the attest-time provenance
(`attest_source_lock`), from store growth to the end of the tick (`tickPre_store_sub`), and from
the slot floor of sources above the reset height (`HighSourceFloor`), whose reset part is
`resetCut_lt_of_high`.

The later ballots are those emitted by `z`, the end of the synchrony `NetService` grants, as
stock bounds its votes (`tr.time i ≤ b`, Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:43);
an earlier ballot, or one of an earlier slot, is emitted no later (`cutTime_le`,
`emittedAt_time_lt`). -/

public section

namespace Consensus.EpbsGoldilocks

open FGProjection.RunCuts (HeldBlocks)

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- `l` is a fast lock of slot at least `σ₀`, held at cut `i` (within the execution) by a node
honest at the cut. -/
def HonestFastLock (r : (epbsSystem ep V).Run) (σ₀ : Nat) (l : Lock) (i : Nat) : Prop :=
  i ≤ r.2.events.length ∧ ∃ v, r.2.point.HonestAt v (r.2.cutTime i) ∧
    l ∈ (Reads.atCut r v i).node.ac.locks ∧ l.fast = true ∧ σ₀ ≤ l.slot

theorem honestFastLock_iff {r : (epbsSystem ep V).Run} {σ₀ : Nat} {l : Lock} {i : Nat} :
    HonestFastLock r σ₀ l i ↔ i ≤ r.2.events.length ∧ ∃ v, r.2.point.HonestAt v (r.2.cutTime i) ∧
      l ∈ (Reads.atCut r v i).node.ac.locks ∧ l.fast = true ∧ σ₀ ≤ l.slot := Iff.rfl

/-- Blocks with roots `ρ₁` and `ρ₂` are comparable among the held blocks. -/
def RootsComparable (r : (epbsSystem ep V).Run) (ρ₁ ρ₂ : Nat) : Prop :=
  ∀ X ∈ HeldBlocks r, X.root = ρ₁ → ∀ Y ∈ HeldBlocks r, Y.root = ρ₂ →
    Goldilocks.Anc (HeldBlocks r) X Y ∨ Goldilocks.Anc (HeldBlocks r) Y X

theorem rootsComparable_iff {r : (epbsSystem ep V).Run} {ρ₁ ρ₂ : Nat} :
    RootsComparable r ρ₁ ρ₂ ↔ ∀ X ∈ HeldBlocks r, X.root = ρ₁ → ∀ Y ∈ HeldBlocks r, Y.root = ρ₂ →
      Goldilocks.Anc (HeldBlocks r) X Y ∨ Goldilocks.Anc (HeldBlocks r) Y X := Iff.rfl

/-! ### Named inputs

They are stated over a family `Q l n` of fast locks, read "`l` is a fast lock that an honest node
holds by event `n`": at cut `n` (`HonestFastLock`), or, for an FG attestation released at event
`j`, in the state at which event `j`'s `.attest` duty reads the AC (`n = j + 1`). The attest duty
runs after the event's tick and receive duties, which can write a fast lock, so `AttSourcedByLock`
cannot in general name a lock of the cut before the event. -/

/-- **Named input: indexed provenance.** A fast lock held by `n` has an honest counted ballot of
its slot, emitted at an event before `n`, whose target descends from the lock's beacon
(`fastLockCounted_of_run` with `CommitteeHonestHalf`, the counted ballot emitted no later than the
lock's write). -/
def CountedBefore (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∃ a j, j < n ∧ EmittedAt r a j ∧ a.slot = l.slot ∧
    BallotAbove r l.target.root a

theorem countedBefore_iff {r : (epbsSystem ep V).Run} {Q : Lock → Nat → Prop} :
    CountedBefore r Q ↔ ∀ l n, Q l n → ∃ a j, j < n ∧ EmittedAt r a j ∧ a.slot = l.slot ∧
      BallotAbove r l.target.root a := Iff.rfl

/-- **Horizon-honest counted provenance**: `CountedBefore` with the counted ballot's signer
honest through the horizon (`countedBallot_joint`), as an early carrier's row argument needs the
signer honest at a later cast. -/
def CountedHonest (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∃ a j, j < n ∧ EmittedAt r a j ∧ a.slot = l.slot ∧
    BallotAbove r l.target.root a ∧ r.2.point.HonestAt (r.2.key a.signer) r.2.horizon

theorem countedHonest_iff {r : (epbsSystem ep V).Run} {Q : Lock → Nat → Prop} :
    CountedHonest r Q ↔ ∀ l n, Q l n → ∃ a j, j < n ∧ EmittedAt r a j ∧ a.slot = l.slot ∧
      BallotAbove r l.target.root a ∧ r.2.point.HonestAt (r.2.key a.signer) r.2.horizon :=
  Iff.rfl

theorem CountedHonest.countedBefore {r : (epbsSystem ep V).Run} {Q : Lock → Nat → Prop}
    (h : CountedHonest r Q) : CountedBefore r Q := fun l n hl =>
  let ⟨a, j, hj, ha, hs, hab, _⟩ := h l n hl
  ⟨a, j, hj, ha, hs, hab⟩

/-- **Named input: fast locks of one slot are comparable** (stock
Goldilocks/Lemmas/AC/Steps/Compatible/Same.lean), for a slot whose relay window ends by `z`
(`ts s + 3Δ ≤ z`): the writes read supporters admitted before `ts s + 2Δ`. -/
def SameSlotComparable (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ l₁ n₁ l₂ n₂, Q l₁ n₁ → Q l₂ n₂ → l₁.slot = l₂.slot →
    4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z →
    RootsComparable r l₁.target.root l₂.target.root

theorem sameSlotComparable_iff {r : (epbsSystem ep V).Run} {Q : Lock → Nat → Prop}
    {z : Time} :
    SameSlotComparable r Q z ↔ ∀ l₁ n₁ l₂ n₂, Q l₁ n₁ → Q l₂ n₂ → l₁.slot = l₂.slot →
      4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z →
      RootsComparable r l₁.target.root l₂.target.root := Iff.rfl

/-- **Named input: an honest FG attestation above height `H` is sourced by a fast lock** held by
the end of its event. Its target is the entry ancestor of the `toFG` source
(`entry_of_createAtt`), a domain ancestor of a live fast lock's target, below the anchor of the
attest-time AC state (`AC.toFG_le_anchor`). -/
def AttSourcedByLock (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (H : Nat) : Prop :=
  ∀ j w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
    r.2.point.HonestAt w r.2.horizon →
    ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → H < a.h →
      ∃ l, Q l (j + 1) ∧ ∃ T ∈ HeldBlocks r, T.root = a.T ∧
        ∃ L ∈ HeldBlocks r, L.root = l.target.root ∧ Goldilocks.Anc (HeldBlocks r) T L

/-- At cut `k`, node `y` holds every honest slot-`s` ballot, received before the slot-`(s+1)`
freeze `ts s + 3Δ`, or two other distinct slot-`s` ballots of its signer so received (stock
`CarryAt.holds`, Goldilocks/Milestones/Spec/AC/Premises.lean:107-111; an equivocator counts as an
opponent in `unlock` either way). -/
def RelayedHeads (r : (epbsSystem ep V).Run) (s : Nat) (y : V) (k : Nat) : Prop :=
  ∀ c j, EmittedAt r c j → c.slot = s →
    (∃ u, u < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧ (c, u) ∈ (Reads.atCut r y k).node.ac.heads) ∨
    ∃ c₁ c₂ : HeadVote (Fintype.card V), c₁ ≠ c₂ ∧ c₁ ≠ c ∧ c₂ ≠ c ∧
      c₁.signer = c.signer ∧ c₂.signer = c.signer ∧ c₁.slot = s ∧ c₂.slot = s ∧
      (∃ u, u < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧ (c₁, u) ∈ (Reads.atCut r y k).node.ac.heads) ∧
      ∃ u, u < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧ (c₂, u) ∈ (Reads.atCut r y k).node.ac.heads

theorem relayedHeads_iff {r : (epbsSystem ep V).Run} {s : Nat} {y : V} {k : Nat} :
    RelayedHeads r s y k ↔ ∀ c j, EmittedAt r c j → c.slot = s →
      (∃ u, u < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧ (c, u) ∈ (Reads.atCut r y k).node.ac.heads) ∨
      ∃ c₁ c₂ : HeadVote (Fintype.card V), c₁ ≠ c₂ ∧ c₁ ≠ c ∧ c₂ ≠ c ∧
        c₁.signer = c.signer ∧ c₂.signer = c.signer ∧ c₁.slot = s ∧ c₂.slot = s ∧
        (∃ u, u < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧ (c₁, u) ∈ (Reads.atCut r y k).node.ac.heads) ∧
        ∃ u, u < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧ (c₂, u) ∈ (Reads.atCut r y k).node.ac.heads :=
  Iff.rfl

/-- At cut `k`, node `y` has resolved, before the slot-`(s+1)` freeze `ts s + 3Δ`, the target of
every honest slot-`s` ballot above its finalized block (as `NetService.block` relays, stock
S5Carry.lean:41-52): a received block of the target's root, and for a FULL target a
received envelope binding such a block (the stamps `AC.State.targetStamp` reads,
Spec/AC.lean:95-98). The resolution half of the unlock and walk counts, which read the
resolved support of the voter's merged view (Spec/AC.lean:162-171). -/
def RelayedResolved (r : (epbsSystem ep V).Run) (s : Nat) (y : V) (k : Nat) : Prop :=
  ∀ c j, EmittedAt r c j → c.slot = s → ∀ Bc ∈ HonestBlocks r, Bc.root = c.target.root →
    Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F Bc →
    (∃ B u, (B, u) ∈ (Reads.atCut r y k).node.ac.blocks ∧ B.root = c.target.root ∧
      u < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC) ∧
    (c.target.status = .full → ∃ B e u, (B, u) ∈ (Reads.atCut r y k).node.ac.blocks ∧
      B.root = c.target.root ∧ e.Binds B id ∧
      ∃ u', u' < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧ (e, u') ∈ (Reads.atCut r y k).node.ac.envelopes)

theorem relayedResolved_iff {r : (epbsSystem ep V).Run} {s : Nat} {y : V} {k : Nat} :
    RelayedResolved r s y k ↔ ∀ c j, EmittedAt r c j → c.slot = s →
      ∀ Bc ∈ HonestBlocks r, Bc.root = c.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F Bc →
      (∃ B u, (B, u) ∈ (Reads.atCut r y k).node.ac.blocks ∧ B.root = c.target.root ∧
        u < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC) ∧
      (c.target.status = .full → ∃ B e u, (B, u) ∈ (Reads.atCut r y k).node.ac.blocks ∧
        B.root = c.target.root ∧ e.Binds B id ∧
        ∃ u', u' < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧
          (e, u') ∈ (Reads.atCut r y k).node.ac.envelopes) :=
  Iff.rfl

/-- **Resolution relay** (the block and envelope halves of the relay timing, from `NetService`'s
block and message rows; `resolvedRelay_of_drained`). At the cut of an honest ballot's emission,
under the same premises as `HeadRelay`, its signer's node has resolved the targets of the honest
ballots of the previous slot before the freeze (`RelayedResolved`). -/
def ResolvedRelay (r : (epbsSystem ep V).Run) (g z : Time) : Prop :=
  ∀ a j, EmittedAt r a j → 1 ≤ a.slot → g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) →
    r.2.cutTime (j + 1) ≤ z → RelayedResolved r (a.slot - 1) (r.2.key a.signer) j

theorem resolvedRelay_iff {r : (epbsSystem ep V).Run} {g z : Time} : ResolvedRelay r g z ↔
    ∀ a j, EmittedAt r a j → 1 ≤ a.slot → g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) →
      r.2.cutTime (j + 1) ≤ z → RelayedResolved r (a.slot - 1) (r.2.key a.signer) j := Iff.rfl

/-- At cut `k`, node `y` has sampled, before the slot-`s` HEAD deadline `ts s + Δ`, the payload of
every block on `P`'s line whose child towards `P` binds it FULL: a held envelope binding the block
and a local observation of it (the `ready` test of `AC.tryHead`, Spec/AC.lean:283-286). -/
def LineSampled (r : (epbsSystem ep V).Run) (P : Beacon (Fintype.card V)) (s : Nat) (y : V)
    (k : Nat) : Prop :=
  let st := (Reads.atCut r y k).node.fg
  ∀ C ∈ st.tree, ∀ D ∈ st.tree, D.parent = some C.root →
    D.acPayload.parentPayload = some C.acPayload.bid.digest → st.Anc D P →
    ∃ e : Envelope (Fintype.card V), (∃ u, (e, u) ∈ (Reads.atCut r y k).node.ac.envelopes) ∧
      e.Binds C id ∧ ∃ u', u' < 4 * r.1.ΔAC * s + r.1.ΔAC ∧
        (⟨e.slot, e.root, e.payload⟩, u') ∈ (Reads.atCut r y k).node.ac.observations

theorem lineSampled_iff {r : (epbsSystem ep V).Run} {P : Beacon (Fintype.card V)} {s : Nat}
    {y : V} {k : Nat} : LineSampled r P s y k ↔
  let st := (Reads.atCut r y k).node.fg
  ∀ C ∈ st.tree, ∀ D ∈ st.tree, D.parent = some C.root →
    D.acPayload.parentPayload = some C.acPayload.bid.digest → st.Anc D P →
    ∃ e : Envelope (Fintype.card V), (∃ u, (e, u) ∈ (Reads.atCut r y k).node.ac.envelopes) ∧
      e.Binds C id ∧ ∃ u', u' < 4 * r.1.ΔAC * s + r.1.ΔAC ∧
        (⟨e.slot, e.root, e.payload⟩, u') ∈ (Reads.atCut r y k).node.ac.observations := Iff.rfl

/-- **`P`'s line is held and ready at the cast** of `a` by `y` at event `j`: `P` is older than
`a`, `y` holds `P` at cut `j`, and at every pre-cast state `A` keeping the cut's envelopes and
observations, every FULL ancestor edge of `P` in the cast frame was sampled before the voter's
deadline (`AC.tryHead`'s readiness, at `P`). -/
def CastLineReady (r : (epbsSystem ep V).Run) (P : Beacon (Fintype.card V))
    (a : HeadVote (Fintype.card V)) (y : V) (j : Nat) : Prop :=
  P.slot < a.slot ∧ P ∈ (Reads.atCut r y j).node.fg.tree ∧
    ∀ q ∈ Reads.talliesAt r y j, q.emittedHead = some a → ∀ A : State (Fintype.card V),
      (∀ x ∈ (Reads.atCut r y j).node.ac.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ (Reads.atCut r y j).node.ac.observations, x ∈ A.observations) →
      let sp := Family.params (Reads.atCut r y j)
      ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨P.root, .pending⟩ →
        ReadyPayload B A.holds (fun p => ∃ τ < sp.ts (sp.slot q.time) + sp.Δ,
          (⟨p.slot, p.root, p.payload⟩, τ) ∈ A.observations) id

theorem castLineReady_iff {r : (epbsSystem ep V).Run} {P : Beacon (Fintype.card V)}
    {a : HeadVote (Fintype.card V)} {y : V} {j : Nat} : CastLineReady r P a y j ↔
    P.slot < a.slot ∧ P ∈ (Reads.atCut r y j).node.fg.tree ∧
      ∀ q ∈ Reads.talliesAt r y j, q.emittedHead = some a → ∀ A : State (Fintype.card V),
        (∀ x ∈ (Reads.atCut r y j).node.ac.envelopes, x ∈ A.envelopes) →
        (∀ x ∈ (Reads.atCut r y j).node.ac.observations, x ∈ A.observations) →
        let sp := Family.params (Reads.atCut r y j)
        ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨P.root, .pending⟩ →
          ReadyPayload B A.holds (fun p => ∃ τ < sp.ts (sp.slot q.time) + sp.Δ,
            (⟨p.slot, p.root, p.payload⟩, τ) ∈ A.observations) id := Iff.rfl

/-- **Line sampling** (the sample half of the relay timing; `lockLineSampled_of_drained`). For a
fast lock of `Q` with beacon `P`, every later honest ballot of a slot whose previous slot starts
after `g`, emitted by `z`, is cast by a node that holds `P` and sampled `P`'s line before its
deadline (`CastLineReady`), so its readiness retreat (`AC.tryHead`) stays at or above `P`. `P`
is held by an honest node by `ts l.slot + Δ` (a counted ballot's caster) and lies above the
voter's finalized block, so it reaches the voter before its freeze
(`line_stored_before_cast_freeze`); its FULL-bound edges were then sampled on admission
(`cast_full_line_ready_of_relay`). -/
def LockLineSampled (r : (epbsSystem ep V).Run) (g z : Time) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → l.slot < a.slot → g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) →
      r.2.cutTime (j + 1) ≤ z →
      (∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
        P ∈ (Reads.atCut r x i).node.fg.tree ∧
        r.2.cutTime i ≤ 4 * r.1.ΔAC * l.slot + r.1.ΔAC) →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P →
      CastLineReady r P a (r.2.key a.signer) j

theorem lockLineSampled_iff {r : (epbsSystem ep V).Run} {g z : Time} {Q : Lock → Nat → Prop} :
    LockLineSampled r g z Q ↔
    ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → l.slot < a.slot → g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) →
        r.2.cutTime (j + 1) ≤ z →
        (∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
          P ∈ (Reads.atCut r x i).node.fg.tree ∧
          r.2.cutTime i ≤ 4 * r.1.ΔAC * l.slot + r.1.ΔAC) →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P →
        CastLineReady r P a (r.2.key a.signer) j := Iff.rfl

/-- **Head relay** (the head half of the relay timing). At the cut of an honest ballot's
emission, its signer's node holds the honest ballots of the previous slot as `RelayedHeads`
says, for ballots of a slot after `0` whose previous slot starts after `g` and that are emitted
by `z`, the end of the synchrony `NetService` grants (stock bounds the votes by `b`,
`tr.time i ≤ b`, Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:43). Proved from
`NetService` by `headRelay_of_drained`. -/
def HeadRelay (r : (epbsSystem ep V).Run) (g z : Time) : Prop :=
  ∀ a j, EmittedAt r a j → 1 ≤ a.slot → g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) →
    r.2.cutTime (j + 1) ≤ z → RelayedHeads r (a.slot - 1) (r.2.key a.signer) j

theorem headRelay_iff {r : (epbsSystem ep V).Run} {g z : Time} : HeadRelay r g z ↔
    ∀ a j, EmittedAt r a j → 1 ≤ a.slot → g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) →
      r.2.cutTime (j + 1) ≤ z → RelayedHeads r (a.slot - 1) (r.2.key a.signer) j := Iff.rfl

/-- A block with root `ρ` above height `H` in the store of a node honest at a cut. -/
def HighAt (r : (epbsSystem ep V).Run) (H : Nat) (ρ : Nat) : Prop :=
  ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
    ∃ X ∈ (Reads.atCut r x i).node.fg.tree, X.root = ρ ∧
      H < ((Reads.atCut r x i).node.fg.σ X.root).h

/-- **Named input: the AC carry step** (stock `first_transfer_stored` and `next_transfer_from`,
Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:96,121). A ballot emitted at event `j`, of
a later slot than a fast lock of `Q`, descends from the lock's beacon `P`, given:
* honest attestations above `H` released before `j` name blocks on `P`'s line
  (`HonestTargetsOnLineBefore`), which makes `P`'s line FG-viable in the store the cast reads
  (`castLine_viable`); stock reads the cast frame (`ell.frame`, FastVotes.lean:43), and in ePBS
  that store can differ from the voter's store at the cut;
* honest attestations above `H` are sourced by locks of a family comparable with `P` up to cut
  `j`, and `P` is above `H`, which makes the cast store's finalized block comparable with `P`
  (`castFinalized_comparable`; stock's vote-domain disjunction `hdomain`);
* every honest ballot emitted before `j`, of a slot after the lock's, descends from `P` (stock's
  `hprior`, used by the next transfer through the previous slot's ballots);
* the voter holds the previous slot's honest ballots before its freeze (`RelayedHeads`; for the
  first successor these are the lock's counted ballots, which the unlock counts), and has resolved
  their targets (`RelayedResolved`), holds `P` and sampled its line (`CastLineReady`).
Ballots are those emitted by `z`. -/
def LockCarryStep (r : (epbsSystem ep V).Run) (H : Nat) (z : Time) (Q : Lock → Nat → Prop) :
    Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      HonestTargetsOnLineBefore r H P j →
      (∃ Q₀ : Lock → Nat → Prop, AttSourcedByLock r Q₀ H ∧ CountedHonest r Q₀ ∧
        ∀ l' n', n' ≤ j → Q₀ l' n' → RootsComparable r l'.target.root P.root) →
      HighAt r H P.root →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
      RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
      (Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P →
        CastLineReady r P a (r.2.key a.signer) j) →
      BallotAbove r l.target.root a

theorem lockCarryStep_iff {r : (epbsSystem ep V).Run} {H : Nat} {z : Time}
    {Q : Lock → Nat → Prop} : LockCarryStep r H z Q ↔
    ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
        HonestTargetsOnLineBefore r H P j →
        (∃ Q₀ : Lock → Nat → Prop, AttSourcedByLock r Q₀ H ∧ CountedHonest r Q₀ ∧
          ∀ l' n', n' ≤ j → Q₀ l' n' → RootsComparable r l'.target.root P.root) →
        HighAt r H P.root →
        (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
        RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
        RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
        (Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P →
          CastLineReady r P a (r.2.key a.signer) j) →
        BallotAbove r l.target.root a :=
  Iff.rfl

/-- **Named input: the AC carry step from the induction's facts alone** (the FG-free form of
`LockCarryStep`). The same conclusion from what the joint induction itself provides at cut `j`:
the locks of `Q` held by `j` are comparable with `P`, the earlier honest ballots of later slots
are above `P`, the relayed and resolved ballots, and the line readiness. The FG facts at the cast
(`P` FG-viable there, its finalized block comparable with `P`) are the instance's business: after
the reset from `LockCarryStep` and the attestation sources (`lockCarryCore_of_step`), in a frame
window from the window (`fgAtCast_of_frameWindow`, D1). -/
def LockCarryCore (r : (epbsSystem ep V).Run) (z : Time) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
      RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
      (Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P →
        CastLineReady r P a (r.2.key a.signer) j) →
      BallotAbove r l.target.root a

theorem lockCarryCore_iff {r : (epbsSystem ep V).Run} {z : Time} {Q : Lock → Nat → Prop} :
    LockCarryCore r z Q ↔ ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
        (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
        (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
        RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
        RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
        (Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P →
          CastLineReady r P a (r.2.key a.signer) j) →
        BallotAbove r l.target.root a := Iff.rfl

/-- **Named input (FG): the voter's finalized block is on the lock's line** (stock's `hdomain`,
FastVotes.lean:43). For a lock of `Q` whose beacon `P` is above `H` in an honest store, the
finalized block of every later honest voter by `z` is comparable with `P`, given that honest
attestations above `H` are sourced by locks of `Q` and that every lock of `Q` held by the voter's
cut is comparable with `P` (which the joint induction supplies at that cut). -/
def VoterFinalizedOnLine (r : (epbsSystem ep V).Run) (H : Nat) (z : Time)
    (Q : Lock → Nat → Prop) : Prop :=
  AttSourcedByLock r Q H →
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root → HighAt r H P.root →
    ∀ a j, EmittedAt r a j → l.slot < a.slot → r.2.cutTime (j + 1) ≤ z →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      Goldilocks.Anc (HonestBlocks r) P (Reads.atCut r (r.2.key a.signer) j).node.fg.F ∨
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P

variable {r : (epbsSystem ep V).Run}

/-! ### The held-block universe -/

theorem honestBlocks_subset_held : HonestBlocks r ⊆ HeldBlocks r :=
  fun _ ⟨y, j, _, _, _, _, _, hB⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, j, hB⟩

theorem heldBlocks_coherent (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) : Goldilocks.Coherent (HeldBlocks r) :=
  FGProjection.RunCuts.held_coherent r hv hnc fun _ h => h

/-- Ancestry among the held blocks, down to a block of a store, is store ancestry. -/
theorem store_anc_of_held_anc (hcoh : Goldilocks.Coherent (HeldBlocks r)) {z : V} {k : Nat}
    {X Y : Beacon (Fintype.card V)} (h : Goldilocks.Anc (HeldBlocks r) X Y)
    (hY : Y ∈ (Reads.atCut r z k).node.fg.tree) : (Reads.atCut r z k).node.fg.Anc X Y := by
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r z k)).1
  induction h with
  | refl => exact .refl
  | tail _ hYC ih =>
    rcases ((Goldilocks.Store.accepted_tree _ _ _ _ hreach).2.2.2 _ hY).cases_tail with
      hg | ⟨Z, -, hZ⟩
    · exact absurd hYC.2.2 (by rw [hg]; simp [Goldilocks.Params.genesisBlock])
    · obtain rfl : Z = _ := hcoh.1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨z, k, hZ.1⟩)
        hYC.1 (Option.some.inj (hZ.2.2.symm.trans hYC.2.2))
      exact (ih hZ.1).tail hZ

/-! ### Ballots -/

/-- An emitted ballot is emitted at an event of the execution. -/
theorem emittedAt_lt_length (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (h : EmittedAt r a j) : j < r.2.events.length := by
  obtain ⟨q, hq, he, -⟩ := emittedAt_iff.mp h
  obtain ⟨e, hev, -⟩ := cast_event r hv hq he
  exact (List.getElem?_eq_some_iff.mp hev).1

/-- A ballot above a root names a held block with that root. -/
theorem exists_of_ballotAbove {ρ : Nat} {a : HeadVote (Fintype.card V)}
    (h : BallotAbove r ρ a) : ∃ R ∈ HonestBlocks r, R.root = ρ := by
  obtain ⟨R, hR, hRr, -⟩ := ballotAbove_iff.mp h
  exact ⟨R, hR, hRr⟩

/-- Two roots below one ballot are comparable. -/
theorem rootsComparable_of_common_ballot (hcoh : Goldilocks.Coherent (HeldBlocks r))
    {ρ₁ ρ₂ : Nat} {a : HeadVote (Fintype.card V)} (h₁ : BallotAbove r ρ₁ a)
    (h₂ : BallotAbove r ρ₂ a) : RootsComparable r ρ₁ ρ₂ := by
  obtain ⟨R₁, hR₁, hR₁r, T₁, hT₁, hT₁r, h₁⟩ := ballotAbove_iff.mp h₁
  obtain ⟨R₂, hR₂, hR₂r, T₂, hT₂, hT₂r, h₂⟩ := ballotAbove_iff.mp h₂
  have hsub := honestBlocks_subset_held (r := r)
  obtain rfl : T₁ = T₂ := hcoh.1 (hsub hT₁) (hsub hT₂) (hT₁r.trans hT₂r.symm)
  intro X hX hXr Y hY hYr
  obtain rfl : R₁ = X := hcoh.1 (hsub hR₁) hX (hR₁r.trans hXr.symm)
  obtain rfl : R₂ = Y := hcoh.1 (hsub hR₂) hY (hR₂r.trans hYr.symm)
  exact anc_comparable_of_common hcoh.1 (h₁.mono hsub) (h₂.mono hsub)

/-! ### The reset height bounds what honest nodes held by the reset cut -/

/-- **A block held by the reset cut is at most the reset height.** A node honest at
`resetCut g` that holds `W` at a cut no later than `resetCut g` still holds it, with the same
state, at the cut that `resetHeight` reads, where its height is at most the node's `h_max`. -/
theorem height_le_resetHeight (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g : Time} {w : V}
    (hw : r.2.point.HonestAt w (resetCut r g)) {i : Nat} (hi : i ≤ r.2.events.length)
    (ht : r.2.cutTime i ≤ resetCut r g) {W : Beacon (Fintype.card V)}
    (hW : W ∈ (Reads.atCut r w i).node.fg.tree) :
    ((Reads.atCut r w i).node.fg.σ W.root).h ≤ resetHeight r g := by
  have hcoh := heldBlocks_coherent hv hnc
  set k := ((epbsSystem ep V).trace r).endCut (resetCut r g) with hk
  have hik : i ≤ k := Nat.le_findGreatest hi ht
  have hkl : k ≤ r.2.events.length := Nat.findGreatest_le _
  have hmono : ∀ m, i ≤ m → m ≤ r.2.events.length → W ∈ (Reads.atCut r w m).node.fg.tree := by
    intro m him
    induction m, him using Nat.le_induction with
    | base => exact fun _ => hW
    | succ m _ ih => exact fun hm => store_tree_mono_atCut r w (by omega) (ih (by omega))
  have hWk := hmono k hik hkl
  have hreach (m : Nat) := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w m)).1
  have hheld (m : Nat) : (Reads.atCut r w m).node.fg.tree ⊆ HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, m, h⟩
  rw [ProtocolBlocks.σ_eq_of_mem (hreach i) (hreach k) hcoh.1 (hheld i) (hheld k) hW hWk]
  refine ((Goldilocks.Store.cache_invariants _ _ _ _ (hreach k)).2.2.2.2.1 W hWk).trans ?_
  have hmem : (Reads.atCut r w k).node.fg.hmax ∈ {h | ∃ y, r.2.point.HonestAt y (resetCut r g) ∧
      (Reads.atCut r y k).node.fg.hmax = h} := ⟨w, hw, rfl⟩
  have hbdd : BddAbove {h | ∃ y, r.2.point.HonestAt y (resetCut r g) ∧
      (Reads.atCut r y k).node.fg.hmax = h} :=
    ((Set.finite_range fun y => (Reads.atCut r y k).node.fg.hmax).subset (by
      rintro _ ⟨y, -, hy⟩
      exact ⟨y, hy⟩)).bddAbove
  exact le_csSup hbdd hmem

/-- **A block above the reset height, held by a node honest at the reset cut, is held only
after it.** -/
theorem resetCut_lt_of_high (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g : Time} {w : V}
    (hw : r.2.point.HonestAt w (resetCut r g)) {i : Nat} (hi : i ≤ r.2.events.length)
    {W : Beacon (Fintype.card V)} (hW : W ∈ (Reads.atCut r w i).node.fg.tree)
    (hh : resetHeight r g < ((Reads.atCut r w i).node.fg.σ W.root).h) :
    resetCut r g < r.2.cutTime i :=
  lt_of_not_ge fun ht => absurd (height_le_resetHeight hv hnc hw hi ht hW) (not_le.mpr hh)

/-! ### The lock behind an honest FG attestation -/

/-- **An FG attestation is sourced by a fast lock of the attest-time state.** An FG attestation
that `w` releases at event `j` is signed at `w`'s tick at `t`, after the duties `pre` before
`.attest` (`released_fg_attest`). In the AC state `L` after those duties, its target is the entry
`E` of the `toFG` source (`entry_of_createAtt`), at the attestation's height. The source is the
beacon of a domain node below a live fast lock's target, of slot at least `slot t − 2`, and the
live lock moved a stored fast lock of `L` down (`mem_live`), so `E` is below the stored lock's
target in `L`'s store. -/
theorem attest_source_lock (r : (epbsSystem ep V).Run) {w : V} {j : Nat} {t : Time}
    (hs : r.2.SendsAt w j t) {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (ho : o ∈ r.2.releasesAt j) {a : Goldilocks.FG.Att (Fintype.card V)}
    (hm : o.msg = .data (.fg a)) :
    ∃ pre post, (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post ∧
      r.2.events[j]? = some (.tick w t) ∧ r.1.awake w t = true ∧
      let L := (Family.tickPre r w j t pre).1.st
      ∃ l ∈ L.node.ac.locks, l.fast = true ∧ (Family.params L).slot t ≤ l.slot + 2 ∧
        ∃ E ∈ L.node.fg.tree, E.root = a.T ∧ (L.node.fg.σ E.root).h = a.h ∧
          ∃ X ∈ L.node.fg.tree, X.root = l.target.root ∧ L.node.fg.Anc E X := by
  obtain ⟨he, -, hw, -, pre, post, hds, hA⟩ := FGProjection.RunCuts.released_fg_attest r.2 hs ho hm
  refine ⟨pre, post, hds, he, hw, ?_⟩
  intro L
  obtain ⟨-, hNC, hLt⟩ := Family.nodeStepOn_tickPre r
    ((Family.nodeLift_true _).on fun _ => True).toStep w he hw trivial hds trivial
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hNC
  have hA' : FGProjection.Calls.AttestsAt L a := by
    rw [show L = _ from congrArg (fun x => x.1.st) (Family.tickPre_eq r w j t pre)]
    exact hA
  classical
  obtain ⟨-, B, Λ, hB, hatt⟩ := FGProjection.Calls.attestsAt_iff.mp hA'
  change (if AC.joined _ _ _ then _ else none) = some B at hB
  have hite : ∀ {α : Type} {p : Prop} [Decidable p] {y : Option α} {b : α},
      (if p then y else none) = some b → y = some b := by
    intro α p _ y b h
    split at h
    · exact h
    · cases h
  replace hB := hite hB
  obtain ⟨x, hx, hxB⟩ := Option.map_eq_some_iff.mp hB
  obtain ⟨⟨⟨Bx, hBx, hBxr, -⟩, l, hl, hlf, hls, hxl⟩, -⟩ := Confirmation.deepest_spec hx
  obtain ⟨l₀, hl₀, -, -, hs₀, hf₀, -, -, hl₀e⟩ := AC.mem_live hl
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1
  have hRoot := AC.erase_injOn hr
  obtain ⟨hbm, hbr⟩ := AC.beacon_spec (sp := Family.params L) ⟨Bx, hBx.1, hBxr⟩
  have hxe : x = ⟨(AC.beacon (Family.params L) (eraseFrame (Goldilocks.Node.frame L.node)) x).root,
      x.status⟩ := by rw [hbr]
  have hext := hxl.trans hl₀e
  rw [hxe] at hext
  obtain ⟨C, hC, hCr, hbC⟩ := anc_of_extends hRoot hbm hext
  obtain ⟨X₀, hX₀, hX₀e⟩ := hbm
  rw [← hX₀e] at hbC
  obtain ⟨C₀, hC₀, rfl, hXC⟩ := anc_of_anc_erase
    (Set.InjOn.mono (fun _ (h : _ ∈ (Goldilocks.Node.frame L.node).tree) => h.1) hinj) hX₀ hbC
  have hX₀r : X₀.root = B.root := by
    rw [← hxB, ← hX₀e]
    rfl
  have hatt' : (Goldilocks.Node.acToFG L.node L.time).1.record.createAtt L.key
      (L.node.fg.σ (L.node.fg.σ X₀.root).Th) = some (a, Λ) := by
    rw [hX₀r]
    exact hatt
  obtain ⟨E, hE, hEr, hEX, -, -, hEh, hXh⟩ := ProtocolBlocks.entry_of_createAtt hr hX₀.1 hatt'
  refine ⟨l₀, hl₀, hf₀ ▸ hlf, hLt ▸ hs₀ ▸ hls, E, hE, hEr, hEh.trans hXh, C₀, hC₀.1, hCr,
    hEX.trans (Goldilocks.Anc.mono (fun _ h => h.1) hXC)⟩

/-! ### The target of an emitted ballot names a frame block -/

section Target

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- The walk's head names a block of the frame when the frame holds its root `F`. -/
theorem walk_root_mem (A : State sp.n) (Φ : Frame sp.n) (t : Time) (hF : Φ.F ∈ Φ.tree)
    (proposer : Bool) : ∃ B ∈ Φ.tree, B.root = (AC.walk sp A Φ t proposer).2.1.root := by
  classical
  unfold AC.walk
  dsimp only
  have hb := fun x => (AC.beacon_mem (sp := sp) (Φ := Φ) x).elim id (fun h => h ▸ hF)
  exact root_of_extends ⟨_, hb _, rfl⟩ (headWalk_extends _ _ _ _ _ _ _ _ _ _ (hb _))

/-- **An emitted HEAD's target names a block of the frame** when the frame holds its root `F`:
the target presents the walk's head, a deepest ready ancestor of it, or `⟨F, PENDING⟩`. -/
theorem tryHead_target_root (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hF : Φ.F ∈ Φ.tree) : ∀ e ∈ (AC.tryHead sp A Φ t self).2, ∀ h : HeadVote sp.n,
      e.msg = .head h → ∃ B ∈ Φ.tree, B.root = h.target.root := by
  classical
  have hW := walk_root_mem A Φ t hF false
  intro e he h hm
  unfold AC.tryHead at he
  dsimp only at he
  generalize AC.walk sp A Φ t false = w at hW he
  obtain ⟨U, H, d⟩ := w
  dsimp only at hW he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  rw [List.mem_singleton] at he
  subst he
  cases hm
  rw [relabel_root]
  split_ifs
  · obtain ⟨B, hB, hr⟩ := hW
    exact ⟨B, hB, hr⟩
  · generalize hy : Confirmation.deepest Φ _ = y
    cases y with
    | none => exact ⟨Φ.F, hF, rfl⟩
    | some y =>
      obtain ⟨B, hB, hr⟩ := root_of_extends ⟨Φ.F, hF, rfl⟩ (Confirmation.deepest_spec hy).1.1
      exact ⟨B, hB, hr⟩
end Target

/-- **An emitted HEAD's target is held by the voter after the event**: the target names a block
of the cast frame (`tryHead_target_root`, `cast_frame_F_mem`), held in the AC block list after
the event (`cast_frame_blocks`), which mirrors the FG store (`blockCorrespondence_atCut`). -/
theorem emitted_target_held (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    ∃ T ∈ (Reads.atCut r v (j + 1)).node.fg.tree, T.root = h.target.root := by
  have hF := cast_frame_F_mem r hv hq hh
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hh
  obtain ⟨B, hB, hBr⟩ := tryHead_target_root A q.frame q.time self hF e he h hm
  obtain ⟨u, hu⟩ := cast_frame_blocks r hv hq hh B hB
  have hc := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v (j + 1))).2.1
  rcases hu with hu | hu
  · obtain ⟨D, hD, hDe⟩ := hc _ _ hu
    exact ⟨D, hD, (congrArg (fun X : Beacon (Fintype.card V) => X.root) hDe).trans hBr⟩
  · obtain ⟨D, hD, hDe⟩ := hc _ _ hu
    exact ⟨D, hD, (root_of_erase hDe).trans hBr⟩

/-! ### The lock family of the joint induction -/

/-- **The lock family `JointLock r σ`**: fast locks of slot at least `σ` that an honest node holds
at a cut (`HonestFastLock`), or that a node honest at the tick time holds in the AC state its
`.attest` duty reads at its tick at event `j` (indexed `j + 1`). -/
def JointLock (r : (epbsSystem ep V).Run) (σ : Nat) (l : Lock) (n : Nat) : Prop :=
  HonestFastLock r σ l n ∨
    ∃ v j t pre post, n = j + 1 ∧ r.2.events[j]? = some (.tick v t) ∧ r.1.awake v t = true ∧
      (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post ∧
      r.2.point.HonestAt v t ∧
      l ∈ (Family.tickPre r v j t pre).1.st.node.ac.locks ∧ l.fast = true ∧ σ ≤ l.slot

theorem jointLock_iff {r : (epbsSystem ep V).Run} {σ : Nat} {l : Lock} {n : Nat} :
    JointLock r σ l n ↔ HonestFastLock r σ l n ∨
      ∃ v j t pre post, n = j + 1 ∧ r.2.events[j]? = some (.tick v t) ∧ r.1.awake v t = true ∧
        (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post ∧
        r.2.point.HonestAt v t ∧
        l ∈ (Family.tickPre r v j t pre).1.st.node.ac.locks ∧ l.fast = true ∧ σ ≤ l.slot :=
  Iff.rfl

theorem attSourcedByLock_iff {r : (epbsSystem ep V).Run} {Q : Lock → Nat → Prop} {H : Nat} :
    AttSourcedByLock r Q H ↔ ∀ j w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → H < a.h →
        ∃ l, Q l (j + 1) ∧ ∃ T ∈ HeldBlocks r, T.root = a.T ∧
          ∃ L ∈ HeldBlocks r, L.root = l.target.root ∧ Goldilocks.Anc (HeldBlocks r) T L :=
  Iff.rfl

theorem highAt_iff {r : (epbsSystem ep V).Run} {H ρ : Nat} : HighAt r H ρ ↔
    ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      ∃ X ∈ (Reads.atCut r x i).node.fg.tree, X.root = ρ ∧
        H < ((Reads.atCut r x i).node.fg.σ X.root).h := Iff.rfl

theorem voterFinalizedOnLine_iff {r : (epbsSystem ep V).Run} {H : Nat} {z : Time}
    {Q : Lock → Nat → Prop} : VoterFinalizedOnLine r H z Q ↔
    (AttSourcedByLock r Q H →
    ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root → HighAt r H P.root →
      ∀ a j, EmittedAt r a j → l.slot < a.slot → r.2.cutTime (j + 1) ≤ z →
        (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
        Goldilocks.Anc (HonestBlocks r) P (Reads.atCut r (r.2.key a.signer) j).node.fg.F ∨
          Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P) :=
  Iff.rfl

/-- A lock of `JointLock r σ` is of slot at least `σ`. -/
theorem jointLock_slot_ge {σ : Nat} {l : Lock} {n : Nat} (h : JointLock r σ l n) : σ ≤ l.slot := by
  rcases h with ⟨-, -, -, -, -, h⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩ <;> exact h

/-- **The high joint locks**: joint locks whose target names a block above height `H` in some
store (stock's high origins, above the reset height `H_Z`). Every source of an honest attestation
above `H` is one (`attSourcedByLock_high`), and the joint induction runs over them. -/
def HighLock (r : (epbsSystem ep V).Run) (σ H : Nat) (l : Lock) (n : Nat) : Prop :=
  JointLock r σ l n ∧ HighAt r H l.target.root

theorem highLock_iff {σ H : Nat} {l : Lock} {n : Nat} : HighLock r σ H l n ↔
    JointLock r σ l n ∧ HighAt r H l.target.root := Iff.rfl

/-- The carry step passes to a smaller lock family. -/
theorem lockCarryStep_mono {H : Nat} {z : Time} {Q Q' : Lock → Nat → Prop}
    (hQ : ∀ l n, Q' l n → Q l n) (h : LockCarryStep r H z Q) : LockCarryStep r H z Q' :=
  fun l n hl => h l n (hQ l n hl)

/-- **Named input: the AC carry step for the high joint locks** (`jointCarryStep_of_voterCover`),
in the FG-free form `LockCarryCore`, under the fault bounds stock's transfers take
(Goldilocks/Lemmas/Growing/AC/Transfer.lean:112-125, Next.lean:18-34): fewer than half of each
HEAD committee from `σ` on faulty by the horizon (stock's `CS`, `hhalf`), and a drain to `z` from
`g ≤ ts σ` on (the healthy regime, so honest seats cast, and the network service, so ballots and
lines are relayed), for locks held and ballots emitted by `z`. -/
def JointCarryStep (r : (epbsSystem ep V).Run) (H σ : Nat) (g : Time) : Prop :=
  ∀ aR u z, DrainedAt ep r g aR u z → CommitteeHonestHalf r σ →
    g ≤ 4 * r.1.ΔAC * σ → LockCarryCore r z
      (fun l n => HighLock r σ H l n ∧ n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)

theorem jointCarryStep_iff {r : (epbsSystem ep V).Run} {H σ : Nat} {g : Time} :
    JointCarryStep r H σ g ↔ ∀ aR u z, DrainedAt ep r g aR u z → CommitteeHonestHalf r σ →
      g ≤ 4 * r.1.ΔAC * σ → LockCarryCore r z
        (fun l n => HighLock r σ H l n ∧ n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z) := Iff.rfl

/-- Same-slot comparability passes to a smaller lock family. -/
theorem sameSlotComparable_mono {z : Time} {Q Q' : Lock → Nat → Prop}
    (hQ : ∀ l n, Q' l n → Q l n) (h : SameSlotComparable r Q z) : SameSlotComparable r Q' z :=
  fun l₁ n₁ l₂ n₂ h₁ h₂ => h l₁ n₁ l₂ n₂ (hQ _ _ h₁) (hQ _ _ h₂)

/-- **Named input: the slot floor of high sources.** A fast lock of the attest-time state of a
node honest at the later of the reset cut and the tick time, whose target names a held block
above the reset height, is of slot at least `σ = slot(g) + 3`. Its written target is at least
as high, so the node, honest at `resetCut g`, wrote it after `resetCut g = ts σ`
(`resetCut_lt_of_high`): an optimistic lock then has slot at least `σ`, a regular one batch at
least `σ − 1`, and a regular lock of batch `σ − 1` needs an honest-at-horizon supporter holding
the target by `ts (σ − 1) + Δ`, which the same bound excludes. -/
def HighSourceFloor (r : (epbsSystem ep V).Run) (g : Time) : Prop :=
  ∀ v j t pre post, r.2.events[j]? = some (.tick v t) → r.1.awake v t = true →
    (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post →
    r.2.point.HonestAt v (max (resetCut r g) t) →
    let L := (Family.tickPre r v j t pre).1.st
    ∀ l ∈ L.node.ac.locks, l.fast = true → (Family.params L).slot t ≤ l.slot + 2 →
      ∀ X ∈ L.node.fg.tree, X.root = l.target.root →
      resetHeight r g < (L.node.fg.σ X.root).h → (g / (4 * r.1.ΔAC)).toNat + 3 ≤ l.slot

/-- **`CountedBefore` for the joint lock family** from the committee fault bound
(`countedBallot_atCut`, `countedBallot_tickPre`). -/
theorem countedBefore_joint (hv : (epbsSystem ep V).Valid r) {σ : Nat}
    (hF : CommitteeHonestHalf r σ) : CountedBefore r (JointLock r σ) := by
  rintro l n (⟨hi, v, hvi, hl, hf, hσ⟩ | ⟨v, j, t, pre, post, rfl, he, hw, hds, hvH, hl, hf, hσ⟩)
  · obtain ⟨a, j', hj', ha, has, hab, -⟩ := countedBallot_atCut hv hF hi hvi hl hf hσ
    exact ⟨a, j', hj', ha, has, hab⟩
  · obtain ⟨a, j', hj', ha, has, hab, -⟩ := countedBallot_tickPre hv hF he hw
      (pre := pre) (post := .attest :: post) hds hvH hl hf hσ
    exact ⟨a, j', hj', ha, has, hab⟩

/-- **A horizon-honest counted ballot of a joint lock** (`countedBallot_atCut`,
`countedBallot_tickPre`): `countedBefore_joint` keeping the signer's honesty through the
horizon. -/
theorem countedBallot_joint (hv : (epbsSystem ep V).Valid r) {σ : Nat}
    (hF : CommitteeHonestHalf r σ) {l : Lock} {n : Nat} (h : JointLock r σ l n) :
    ∃ a j, j < n ∧ EmittedAt r a j ∧ a.slot = l.slot ∧ BallotAbove r l.target.root a ∧
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := by
  rcases h with ⟨hi, v, hvi, hl, hf, hσ⟩ | ⟨v, j, t, pre, post, rfl, he, hw, hds, hvH, hl, hf, hσ⟩
  · exact countedBallot_atCut hv hF hi hvi hl hf hσ
  · exact countedBallot_tickPre hv hF he hw (pre := pre) (post := .attest :: post) hds hvH hl hf hσ

/-- `CountedHonest` for the high joint locks (`countedBallot_joint`). -/
theorem countedHonest_high (hv : (epbsSystem ep V).Valid r) {σ H : Nat}
    (hF : CommitteeHonestHalf r σ) : CountedHonest r (HighLock r σ H) :=
  fun _ _ hl => countedBallot_joint hv hF hl.1

/-- `CountedBefore` for the high joint locks. -/
theorem countedBefore_high (hv : (epbsSystem ep V).Valid r) {σ H : Nat}
    (hF : CommitteeHonestHalf r σ) : CountedBefore r (HighLock r σ H) :=
  fun l n hl => countedBefore_joint hv hF l n hl.1

/-- **A high release is sourced by a high joint lock of its attest-time state**, when the
signer is honest at the later of the reset cut and the tick time: the provenance
(`attest_source_lock`), store growth (`tickPre_store_sub`) and the slot floor. -/
theorem highLock_of_release (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g : Time} (hfloor : HighSourceFloor r g)
    {j : Nat} {w : V} {t : Time} (hs : r.2.SendsAt w j t)
    {o : (Model.protoOf (epbsFamily ep) r.1).Object} (ho : o ∈ r.2.releasesAt j)
    {a : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg a))
    (hH : resetHeight r g < a.h)
    (hwm : r.2.events[j]? = some (.tick w t) → r.2.point.HonestAt w (max (resetCut r g) t)) :
    ∃ pre post, (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post ∧
      r.2.events[j]? = some (.tick w t) ∧ r.1.awake w t = true ∧
      ∃ l ∈ (Family.tickPre r w j t pre).1.st.node.ac.locks,
        HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l (j + 1) ∧
        ∃ T ∈ HeldBlocks r, T.root = a.T ∧
          ∃ L ∈ HeldBlocks r, L.root = l.target.root ∧ Goldilocks.Anc (HeldBlocks r) T L := by
  obtain ⟨pre, post, hds, he, hw, l, hl, hf, hls, E, hE, hEr, hEh, X, hX, hXr, hEX⟩ :=
    attest_source_lock r hs ho hm
  have hr := (AC.nodeChain_iff.mp (Family.nodeStepOn_tickPre r
    ((Family.nodeLift_true _).on fun _ => True).toStep w he hw trivial hds trivial).2.1).1
  have hXh : resetHeight r g < ((Family.tickPre r w j t pre).1.st.node.fg.σ X.root).h :=
    lt_of_lt_of_le (hEh ▸ hH) (Goldilocks.Healing.h_le_of_store_anc hr hEX)
  have hsub : (Family.tickPre r w j t pre).1.st.node.fg.tree ⊆ HeldBlocks r := fun _ h =>
    FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, j + 1, tickPre_store_sub hv he hw hds h⟩
  have hXj := tickPre_store_sub hv he hw hds hX
  have hσ := ProtocolBlocks.σ_eq_of_mem hr
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w (j + 1))).1 (heldBlocks_coherent hv hnc).1
    hsub (fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, j + 1, h⟩) hX hXj
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hwm := hwm he
  have hwt : r.2.point.HonestAt w t :=
    fun hft => hwm (r.2.point.faultyAt_mono (le_max_right _ _) hft)
  have hwj : r.2.point.HonestAt w (r.2.cutTime (j + 1)) := by
    have hc : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
    rw [hc]; exact hwt
  exact ⟨pre, post, hds, he, hw, l, hl, ⟨Or.inr ⟨w, j, t, pre, post, rfl, he, hw, hds, hwt, hl, hf,
    hfloor w j t pre post he hw hds hwm l hl hf hls X hX hXr hXh⟩,
    w, j + 1, hjl, hwj, X, hXj, hXr, hσ ▸ hXh⟩, E, hsub hE, hEr, X, hsub hX, hXr,
    Goldilocks.Anc.mono hsub hEX⟩

/-- **`AttSourcedByLock` for the high joint locks** (`highLock_of_release`): a signer honest
through the horizon is honest at the reset cut and at its tick. -/
theorem attSourcedByLock_high (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g : Time} (hRC : resetCut r g ≤ r.2.horizon)
    (hfloor : HighSourceFloor r g) :
    AttSourcedByLock r (HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g))
      (resetHeight r g) := by
  intro j w t o hs ho hwH a hm hH
  obtain ⟨-, -, -, -, -, l, -, hl, hT⟩ := highLock_of_release hv hnc hfloor hs ho hm hH
    fun he hft => hwH (r.2.point.faultyAt_mono (max_le hRC (by
      have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
      have h := (show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)
      rw [show r.2.events[j] = .tick w t from Option.some.inj
        ((List.getElem?_eq_getElem hjl).symm.trans he)] at h
      exact h.2)) hft)
  exact ⟨l, hl, hT⟩

/-! ### Emission times -/

/-- Cut times are monotone within the execution. -/
theorem cutTime_le (hv : (epbsSystem ep V).Valid r) {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ r.2.events.length) : r.2.cutTime a ≤ r.2.cutTime b :=
  ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono a b hab hb

/-- **An honest ballot is emitted in its slot's first `Δ`**: at a time in
`[ts slot, ts slot + Δ]`. -/
theorem emittedAt_time (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)} {j : Nat}
    (h : EmittedAt r a j) :
    4 * r.1.ΔAC * a.slot ≤ r.2.cutTime (j + 1) ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * a.slot + r.1.ΔAC := by
  obtain ⟨q, hq, he, -⟩ := emittedAt_iff.mp h
  obtain ⟨e, hev, het⟩ := cast_event r hv hq he
  obtain ⟨A, -, hs, ht, -⟩ := walkInput_of_head_cast r hv hq he
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hcut : r.2.cutTime (j + 1) = q.time := by
    simp only [Model.Run.cutTime, hev]; exact het
  have h0 : 0 ≤ q.time := by
    have h := (show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hj)
    rw [show r.2.events[j] = e from Option.some.inj
      ((List.getElem?_eq_getElem hj).symm.trans hev), het] at h
    exact h.1
  rw [hcut]
  set sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
  have hts := (ProtocolBlocks.ts_le_iff_le_slot sp h0 (sp.slot q.time)).mpr le_rfl
  rw [← hs] at hts ht
  exact ⟨hts, ht⟩

/-- An honest ballot of an earlier slot is emitted at an earlier time. -/
theorem emittedAt_time_lt (hv : (epbsSystem ep V).Valid r) {a b : HeadVote (Fintype.card V)}
    {i j : Nat} (ha : EmittedAt r a i) (hb : EmittedAt r b j) (hab : a.slot < b.slot) :
    r.2.cutTime (i + 1) < r.2.cutTime (j + 1) := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have h1 := (emittedAt_time hv ha).2
  have h2 := (emittedAt_time hv hb).1
  have h3 : (a.slot : Int) + 1 ≤ b.slot := by exact_mod_cast hab
  have h4 : 4 * r.1.ΔAC * ((a.slot : Int) + 1) ≤ 4 * r.1.ΔAC * b.slot :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  linarith

/-! ### The slot floor of high sources -/

open Classical in
/-- **Fewer than half of slot `s`'s HEAD committee is faulty by the horizon**, when it is
nonempty (Healthy's committee clause at the committee's observation time,
`seatHonestMajority_of_healthy`). -/
def SeatHonestMajority (r : (epbsSystem ep V).Run) (s : Nat) : Prop :=
  (r.2.sel (.c1 s)).Nonempty →
    2 * ((r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card <
      (r.2.sel (.c1 s)).card

open Classical in
theorem seatHonestMajority_iff {r : (epbsSystem ep V).Run} {s : Nat} : SeatHonestMajority r s ↔
    ((r.2.sel (.c1 s)).Nonempty →
      2 * ((r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card <
        (r.2.sel (.c1 s)).card) := Iff.rfl

open Classical in
/-- **Healthy bounds each HEAD committee observed in its window**: the committee of slot `s` is
observed at `ts s + Δ` (`participationRole`), and Healthy's committee clause (`βK = 1/2`) counts
its seats faulty by the horizon. -/
theorem seatHonestMajority_of_healthy {g : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {s : Nat} (hg : max g 0 ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (hz : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon) : SeatHonestMajority r s := by
  intro hne
  have hK := hH.2.2.2 (4 * r.1.ΔAC * s + r.1.ΔAC) hg hz
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hd : ((4 * r.1.ΔAC * s + r.1.ΔAC) / (4 * r.1.ΔAC)).toNat = s := by
    rw [add_comm, Int.add_mul_ediv_left _ _ (by linarith),
      Int.ediv_eq_zero_of_lt hΔ.le (by linarith)]
    simp
  have hsel : (epbsProgress ep V).selected ((epbsSystem ep V).pt r).env ((epbsProgress ep V).ext r)
      (4 * r.1.ΔAC * s + r.1.ΔAC) = (r.2.sel (.c1 s)).map r.2.key.toEmbedding := by
    change (Model.sysExternal epbsSchema (epbsFamily ep) V).selected r.1 (r.2.key, r.2.sel) _ = _
    simp only [Model.sysExternal]
    have hp : (Model.protoOf (epbsFamily ep) r.1).participationRole
        (4 * r.1.ΔAC * s + r.1.ΔAC) = some (Role.c1 s) := by
      change some (Role.c1 ((4 * r.1.ΔAC * s + r.1.ΔAC) / (4 * (Model.pubOf r.1).ΔAC)).toNat) = _
      rw [hd]
    rw [hp]
  have hβ : (epbsContract ep).params.βK = 1 / 2 := rfl
  rw [hsel, hβ] at hK
  change (_ → ((r.2.point.faultyAt r.2.horizon ∩ _).card : ℚ) < _) at hK
  have hK := hK hne.map
  have hcard : (r.2.point.faultyAt r.2.horizon ∩ (r.2.sel (.c1 s)).map r.2.key.toEmbedding).card =
      ((r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_map, Finset.card_map]
    congr 1
    apply Finset.filter_congr
    intro k _
    simp [EnvPoint.HonestAt]
  rw [hcard, Finset.card_map] at hK
  have hK' : (2 : ℚ) * ((r.2.sel (.c1 s)).filter
      fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < (r.2.sel (.c1 s)).card := by
    linarith
  exact_mod_cast hK'

/-- A node's store grows along cuts within the execution. -/
theorem store_tree_mono_le {v : V} {i m : Nat} (him : i ≤ m) (hm : m ≤ r.2.events.length)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v i).node.fg.tree) :
    B ∈ (Reads.atCut r v m).node.fg.tree := by
  induction m, him using Nat.le_induction with
  | base => exact hB
  | succ m _ ih => exact store_tree_mono_atCut r v (by omega) (ih (by omega))

/-- A negative time and `0` lie in the same slot `0`. -/
theorem toNat_max_ediv (g d : Time) (hΔ : 0 < d) : ((max g 0) / d).toNat = (g / d).toNat := by
  rcases le_total 0 g with hg | hg
  · rw [max_eq_left hg]
  · rw [max_eq_right hg, Int.zero_ediv]
    have : g / d ≤ 0 := by
      have h := Int.ediv_le_ediv hΔ hg
      rwa [Int.zero_ediv] at h
    rw [Int.toNat_eq_zero.mpr this]
    rfl

/-- The reset cut is the start of the floor slot `slot(g) + 3`. -/
theorem resetCut_eq (g : Time) :
    resetCut r g = 4 * r.1.ΔAC * ((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) := by
  unfold resetCut
  rw [toNat_max_ediv _ _ (by have h := r.1.ΔAC_pos; linarith)]

/-- In a drained run the reset cut is before the horizon: some event after it is no later than
`z ≤ horizon`. -/
theorem resetCut_le_horizon {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z) :
    resetCut r g ≤ r.2.horizon := by
  obtain ⟨-, -, -, ⟨-, -, -, ⟨k, -, hk, hkz⟩, -⟩, -, hz⟩ := hD
  exact (hk.trans_le hkz).le.trans hz

/-- `g` is before the start of slot `slot(g) + 1`. -/
theorem g_lt_slot_start (g d : Time) (h4 : 0 < d) : g < d * ((g / d).toNat + 1 : Nat) := by
  have hlt := Int.lt_ediv_add_one_mul_self (max g 0) h4
  have hm0 : 0 ≤ max g 0 / d := Int.ediv_nonneg (le_max_right _ _) h4.le
  have hq : ((max g 0 / d).toNat : Int) = max g 0 / d := Int.toNat_of_nonneg hm0
  have hgq := toNat_max_ediv g _ h4
  have hgm := le_max_left g 0
  push_cast
  rw [← hgq, hq]
  nlinarith

/-- `g` is before the start of the floor slot `slot(g) + 3`, in time units. -/
theorem g_le_floor (g d : Time) (hd : 0 < d) : g ≤ d * ((g / d).toNat + 3 : Nat) := by
  have h := g_lt_slot_start g d hd
  push_cast at h ⊢
  linarith

/-- **The committee bound reaches the two slots before the floor.** The committees of slots
`slot(g) + 1` and `slot(g) + 2` are observed at `ts s + Δ`, after `g` and before the reset cut,
so Healthy's committee clause bounds them (`seatHonestMajority_of_healthy`); each is of size
`min n headSeats` (`SelValid`). -/
theorem committeeHonestHalf_low (hv : (epbsSystem ep V).Valid r) [Nonempty V] {g aR : Time}
    {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3)) :
    CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 1) := by
  rw [committeeHonestHalf_iff] at hF ⊢
  intro s hs hsh
  by_cases h3 : (g / (4 * r.1.ΔAC)).toNat + 3 ≤ s
  · exact hF s h3 hsh
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hcard]; exact lt_min Fintype.card_pos ep.headSeats_pos)
  have hgs := g_lt_slot_start g _ (show 0 < 4 * r.1.ΔAC by linarith)
  have hRC := resetCut_le_horizon hD
  rw [resetCut_eq] at hRC
  have hs1 : (((g / (4 * r.1.ΔAC)).toNat + 1 : Nat) : Int) ≤ (s : Int) := by exact_mod_cast hs
  have hs2 : (s : Int) + 1 ≤ (((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Int) := by
    exact_mod_cast (by omega)
  have hM := seatHonestMajority_of_healthy hD.2.2.1 (s := s)
    (max_le (by nlinarith) (by positivity)) (by nlinarith) hne
  rw [hcard] at hM
  exact hM

/-- **The slot floor of high sources.** The attestation is signed after the reset cut
`ts σ`: its source lock's block is above the reset height, and the signer, honest at the reset
cut, held it only after it (`resetCut_lt_of_high`). So the source lock, of slot at least
`slot(t) − 2`, is of slot at least `σ − 2`. Below `σ`, it has an honest counted ballot
(`countedBallot_tickPre`, with the committee bound down to `σ − 2`) whose target is above the
lock's block, so above the reset height; that ballot was cast by `ts (σ − 1) + Δ`, before the
reset cut, by a seat honest through the horizon that held its target then
(`emitted_target_held`), against `height_le_resetHeight`. -/
theorem highSourceFloor_of (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3)) : HighSourceFloor r g := by
  intro v j t pre post he hw hds hvH L l hl hf hls X hX hXr hH
  have : Nonempty V := ⟨v⟩
  have hF1 := committeeHonestHalf_low hv hD hF
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hin := (show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hj)
  rw [show r.2.events[j] = .tick v t from Option.some.inj
    ((List.getElem?_eq_getElem hj).symm.trans he)] at hin
  have htj : r.2.cutTime (j + 1) = t := by
    simp only [Model.Run.cutTime, he]; rfl
  have hvt : r.2.point.HonestAt v t :=
    fun hft => hvH (r.2.point.faultyAt_mono (le_max_right _ _) hft)
  have hRC := resetCut_le_horizon hD
  have honestRC {w : V} (hw : r.2.point.HonestAt w r.2.horizon) :
      r.2.point.HonestAt w (resetCut r g) := fun hft => hw (r.2.point.faultyAt_mono hRC hft)
  have hreach (w : V) (m : Nat) := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w m)).1
  have hheld (w : V) (m : Nat) : (Reads.atCut r w m).node.fg.tree ⊆ HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, m, h⟩
  have hsub := tickPre_store_sub hv he hw hds
  have hrPre := (AC.nodeChain_iff.mp (Family.nodeStepOn_tickPre r
    ((Family.nodeLift_true _).on fun _ => True).toStep v he hw trivial hds trivial).2.1).1
  have hXj := hsub hX
  have hHj : resetHeight r g < ((Reads.atCut r v (j + 1)).node.fg.σ X.root).h := by
    rw [← ProtocolBlocks.σ_eq_of_mem hrPre (hreach v (j + 1)) hcoh.1
      (fun _ h => hheld v (j + 1) (hsub h)) (hheld v (j + 1)) hX hXj]
    exact hH
  -- the attestation is signed after the reset cut, so its source lock is of slot at least `σ − 2`
  have hτ := resetCut_lt_of_high hv hnc
    (fun hft => hvH (r.2.point.faultyAt_mono (le_max_left _ _) hft)) (by omega) hXj hHj
  rw [htj, resetCut_eq] at hτ
  have hσt : (g / (4 * r.1.ΔAC)).toNat + 3 ≤ (Family.params L).slot t := by
    have h := (ProtocolBlocks.ts_le_iff_le_slot (Family.params L) hin.1
      (((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Int)).mp (by
        change 4 * r.1.ΔAC * (((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Int) ≤ t
        exact hτ.le)
    exact_mod_cast h
  by_contra hlt
  -- an honest counted ballot of the lock's slot, cast before the reset cut
  obtain ⟨a, j', hj', ha, has, hab, haH⟩ := countedBallot_tickPre hv hF1 he hw
    (pre := pre) (post := .attest :: post) hds hvt hl hf (by omega)
  obtain ⟨q, hq, hqe, -⟩ := emittedAt_iff.mp ha
  obtain ⟨T', hT', hT'r⟩ := emitted_target_held hv hq hqe
  have htime : r.2.cutTime (j' + 1) ≤ resetCut r g := by
    have h1 := (emittedAt_time hv ha).2
    rw [has] at h1
    have h2 : ((l.slot : Nat) : Int) + 1 ≤ (((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Int) := by
      exact_mod_cast (by omega)
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : Int) ≤ 4 * r.1.ΔAC by linarith)
    rw [resetCut_eq]
    linarith
  have hlow := height_le_resetHeight hv hnc (honestRC haH) (by omega) htime hT'
  -- the ballot's target is above the lock's block, in the signer's store
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hab
  have hsubH := honestBlocks_subset_held (r := r)
  obtain rfl : R = X := hcoh.1 (hsubH hR) (hheld v (j + 1) hXj) (hRr.trans hXr.symm)
  obtain rfl : T = T' := hcoh.1 (hsubH hT) (hheld _ _ hT') (hTr.trans hT'r.symm)
  have hanc := store_anc_of_held_anc hcoh (hRT.mono hsubH) hT'
  have hRs : R ∈ (Reads.atCut r (r.2.key a.signer) (j' + 1)).node.fg.tree := by
    by_cases hRT' : R = T
    · exact hRT' ▸ hT'
    · exact (Goldilocks.Anc.mem hanc hRT').1
  have hle := Goldilocks.Healing.h_le_of_store_anc (hreach _ (j' + 1)) hanc
  rw [ProtocolBlocks.σ_eq_of_mem (hreach _ (j' + 1)) (hreach v (j + 1)) hcoh.1
    (hheld _ _) (hheld v (j + 1)) hRs hXj] at hle
  omega

/-! ### Honest attestation targets from lock comparability -/

/-- **Honest targets are on `P`'s line before cut `k`** when every honest fast lock held at a cut
before `k` is comparable with `P`. -/
theorem honestTargetsOnLineBefore_of_lines (hcoh : Goldilocks.Coherent (HeldBlocks r))
    {Q : Lock → Nat → Prop} {H : Nat} (hA : AttSourcedByLock r Q H)
    {P : Beacon (Fintype.card V)} {k : Nat}
    (hlines : ∀ l n, n ≤ k → Q l n → RootsComparable r l.target.root P.root) :
    HonestTargetsOnLineBefore r H P k := by
  rw [honestTargetsOnLineBefore_iff]
  intro j hj w t o hs ho hw a hm hH z i _ st X hX hXr Y hY hYr
  obtain ⟨l, hl, T, hT, hTr, L, hL, hLr, hTL⟩ := hA j w t o hs ho hw a hm hH
  have hXh : X ∈ HeldBlocks r := FGProjection.RunCuts.mem_heldBlocks.mpr ⟨z, i, hX⟩
  have hYh : Y ∈ HeldBlocks r := FGProjection.RunCuts.mem_heldBlocks.mpr ⟨z, i, hY⟩
  obtain rfl : T = X := hcoh.1 hT hXh (hTr.trans hXr.symm)
  rcases comparable_of_anc_comparable hcoh.1 hTL (hlines l (j + 1) hj hl L hL hLr Y hYh hYr) with
    h | h
  · exact Or.inl (store_anc_of_held_anc hcoh h hY)
  · exact Or.inr (store_anc_of_held_anc hcoh h hX)

/-- **Head relay from network service** (`heads_relayed_at_cast`). -/
theorem headRelay_of_netService (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) : HeadRelay r g z := by
  intro a j ha h1 hg hz c jc hc hcs
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  obtain ⟨qc, hqc, hqcc, hqch⟩ := emittedAt_iff.mp hc
  exact heads_relayed_at_cast hv hnet hq hqa hqh h1 hg hz _ c jc qc hqc hqcc hqch hcs

theorem headRelay_of_drained (hv : (epbsSystem ep V).Valid r) {g aR : Time} {u : Nat}
    {z : Time} (hD : DrainedAt ep r g aR u z) : HeadRelay r g z :=
  headRelay_of_netService hv hD.2.2.2.1.1

/-- **Line sampling from network service** (`line_stored_before_cast_freeze`). -/
theorem lockLineSampled_of_netService (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) (Q : Lock → Nat → Prop) :
    LockLineSampled r g z Q := by
  intro l n _ P _ _ a j ha hl hg hz hx hanc
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  have hjl := emittedAt_lt_length hv ha
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hvh : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := by
    change r.2.point.HonestAt _ (r.2.cutTime (j + 1)); rw [hcut]; exact hqh
  obtain ⟨k, hkj, hPk, -⟩ := line_stored_before_cast_freeze hv hnet hvh hz hq hqa hg hl hx hanc
  refine castLineReady_iff.mpr ⟨?_, ?_, fun q' hq' hq'a A hE hO => ?_⟩
  · -- `P` is held by `ts l + Δ`, before slot `l + 1` starts
    obtain ⟨x, i, hi, -, hPx, hit⟩ := hx
    have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
    have hLS := Family.lockSlot_atCut r hv x hi l.slot fun j' hj' e he _ _ => by
      have hte : e.time = r.2.cutTime (j' + 1) := by simp [Model.Run.cutTime, he]
      rw [hte]
      have h1 := cutTime_le hv (show j' + 1 ≤ i by omega) hi
      push_cast
      linarith
    have := (AC.lockSlot_iff.mp hLS).1 P hPx
    omega
  · have hmono : ∀ m, k + m ≤ j →
        P ∈ (Reads.atCut r (r.2.key a.signer) (k + m)).node.fg.tree := by
      intro m
      induction m with
      | zero => exact fun _ => hPk
      | succ m ih => exact fun hm =>
        store_tree_mono_atCut r _ (lt_of_lt_of_le (show k + m < j by omega) hjl.le) (ih (by omega))
    have := hmono (j - k) (by omega)
    rwa [show k + (j - k) = j by omega] at this
  · exact cast_full_line_ready_of_relay hv hnet hvh hz hq' hq'a hg hl hx hanc hE hO

theorem lockLineSampled_of_drained (hv : (epbsSystem ep V).Valid r) {g aR : Time} {u : Nat}
    {z : Time} (hD : DrainedAt ep r g aR u z) (Q : Lock → Nat → Prop) :
    LockLineSampled r g z Q :=
  lockLineSampled_of_netService hv hD.2.2.2.1.1 Q

/-- **Resolution relay from network service** (`resolved_relayed`): the
relayed ballot's target block is the one its caster held at its cast (`emitted_target_held`). -/
theorem resolvedRelay_of_netService (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hnet : NetService r g z) : ResolvedRelay r g z := by
  intro a j ha h1 hg hz c jc hc hcs Bc hBcH hBr hanc
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  obtain ⟨qc, hqc, hqcc, hqch⟩ := emittedAt_iff.mp hc
  obtain ⟨T', hT', hT'r⟩ := emitted_target_held hv hqc hqcc
  have hcoh := heldBlocks_coherent hv hnc
  obtain rfl : Bc = T' := hcoh.1 (honestBlocks_subset_held hBcH)
    (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hT'⟩) (hBr.trans hT'r.symm)
  exact resolved_relayed hv hnet hq hqa hqh h1 hg hz hqc hqcc hqch hcs hT' hBr hanc

theorem resolvedRelay_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) : ResolvedRelay r g z :=
  resolvedRelay_of_netService hv hnc hD.2.2.2.1.1

/-! ### The joint induction -/

/-- **`LockCarryCore` after the reset** from `LockCarryStep` and a horizon-honest counted family
`Qs` of attestation sources above `H` whose locks held by `z` are in `Q`, with `Q`'s beacons high:
the lines of `Q` up to the cast give those of `Qs`, hence honest targets on `P`'s line
(`honestTargetsOnLineBefore_of_lines`). -/
theorem lockCarryCore_of_step (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {H : Nat} {z : Time} {Q Qs : Lock → Nat → Prop}
    (hA : AttSourcedByLock r Qs H) (hCH : CountedHonest r Qs)
    (hQs : ∀ l n, Qs l n → n ≤ r.2.events.length → r.2.cutTime n ≤ z → Q l n)
    (hQh : ∀ l n, Q l n → HighAt r H l.target.root) (hK : LockCarryStep r H z Q) :
    LockCarryCore r z Q := by
  intro l n hl P hP hPr a j ha hjz hlt hlinesQ hprior hRH hRR hLR
  have hjl := emittedAt_lt_length hv ha
  have hlines : ∀ l' n', n' ≤ j → Qs l' n' → RootsComparable r l'.target.root P.root :=
    fun l' n' hn' h => hlinesQ l' n' hn' (hQs l' n' h (by omega)
      ((cutTime_le hv (by omega) (by omega)).trans hjz))
  exact hK l n hl P hP hPr a j ha hjz hlt
    (honestTargetsOnLineBefore_of_lines (heldBlocks_coherent hv hnc) hA hlines)
    ⟨Qs, hA, hCH, hlines⟩ (hPr ▸ hQh l n hl) hprior hRH hRR hLR

/-- **Honest fast locks are carried by every later honest ballot**, from the FG-free carry step
(`LockCarryCore`): the induction on slot and event index supplies the step's lock lines and
earlier ballots. The network enters only through `HeadRelay`, `ResolvedRelay` and
`LockLineSampled`; the FG facts only through the step. -/
theorem ballotAbove_of_joint_sources (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hR : HeadRelay r g z) {Q : Lock → Nat → Prop} (hC : CountedBefore r Q)
    (hQg : ∀ l n, Q l n → g ≤ 4 * r.1.ΔAC * l.slot)
    (hS : SameSlotComparable r Q z)
    (hRR : ResolvedRelay r g z) (hLS : LockLineSampled r g z Q) (hK : LockCarryCore r z Q) :
    ∀ l n, Q l n → ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → l.slot < b.slot →
      BallotAbove r l.target.root b := by
  have hcoh := heldBlocks_coherent hv hnc
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  suffices h : ∀ s, ∀ L i, Q L i → L.slot = s → ∀ j b, EmittedAt r b j →
      r.2.cutTime (j + 1) ≤ z → s < b.slot → BallotAbove r L.target.root b from
    fun l i hl b j hb hz hlt => h _ l i hl rfl j b hb hz hlt
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ihs =>
  intro L i hL hLs j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
  intro b hb hbz hsb
  have hjl := emittedAt_lt_length hv hb
  -- an earlier emission is no later than `z`
  have hbefore {j' : Nat} (hj' : j' < j) : r.2.cutTime (j' + 1) ≤ z :=
    (cutTime_le hv (by omega) hjl).trans hbz
  have hbg : g ≤ 4 * r.1.ΔAC * (b.slot - 1 : Nat) := (hQg L i hL).trans (by
    have h : ((L.slot : Nat) : Int) ≤ ((b.slot - 1 : Nat) : Int) := by exact_mod_cast (by omega)
    exact mul_le_mul_of_nonneg_left h (by linarith))
  obtain ⟨c, jc, -, hc, hcs, hcL⟩ := hC L i hL
  obtain ⟨P, hP, hPr⟩ := exists_of_ballotAbove hcL
  -- `P` is held by the counted ballot's caster at its cast, by `ts L.slot + Δ`
  have hPheld : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      P ∈ (Reads.atCut r x i).node.fg.tree ∧
      r.2.cutTime i ≤ 4 * r.1.ΔAC * L.slot + r.1.ΔAC := by
    obtain ⟨q, hq, hqe, hqh⟩ := emittedAt_iff.mp hc
    obtain ⟨T', hT', hT'r⟩ := emitted_target_held hv hq hqe
    obtain ⟨e, hev, het⟩ := cast_event r hv hq hqe
    have hcut : r.2.cutTime (jc + 1) = q.time := by
      simp only [Model.Run.cutTime, hev]; exact het
    obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hcL
    have hsubH := honestBlocks_subset_held (r := r)
    have hheld' : (Reads.atCut r (r.2.key c.signer) (jc + 1)).node.fg.tree ⊆ HeldBlocks r :=
      fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, h⟩
    obtain rfl : T = T' := hcoh.1 (hsubH hT) (hheld' hT') (hTr.trans hT'r.symm)
    obtain rfl : R = P := hcoh.1 (hsubH hR) (hsubH hP) (hRr.trans hPr.symm)
    have hanc := store_anc_of_held_anc hcoh (hRT.mono hsubH) hT'
    refine ⟨r.2.key c.signer, jc + 1, emittedAt_lt_length hv hc, hcut ▸ hqh, ?_, ?_⟩
    · by_cases hRT' : R = T
      · exact hRT' ▸ hT'
      · exact (Goldilocks.Anc.mem hanc hRT').1
    · have := (emittedAt_time hv hc).2
      rw [hcs] at this
      exact this
  have hlines : ∀ l' j', j' ≤ j → Q l' j' → RootsComparable r l'.target.root P.root := by
    intro l' j' hj' hl'
    rw [hPr]
    rcases lt_trichotomy l'.slot s with hlt | heq | hgt
    · -- `l'` is older: `L`'s counted ballot, of a slot before `b`'s, is above it
      have hcz : r.2.cutTime (jc + 1) ≤ z :=
        (emittedAt_time_lt hv hc hb (by omega)).le.trans hbz
      exact rootsComparable_of_common_ballot hcoh
        (ihs l'.slot hlt l' j' hl' rfl jc c hc hcz (by omega)) hcL
    · -- the common slot's relay ends by `ts s + 3Δ < ts b.slot ≤ z`
      refine hS l' j' L i hl' hL (heq.trans hLs.symm) ?_
      have h1 := (emittedAt_time hv hb).1
      have h2 : ((l'.slot : Nat) : Int) + 1 ≤ (b.slot : Int) := by exact_mod_cast (by omega)
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : Int) ≤ 4 * r.1.ΔAC by linarith)
      linarith
    · -- `l'` is newer: its counted ballot, emitted before `j`, is above `L`
      obtain ⟨c', jc', hjc', hc', hcs', hc'l⟩ := hC l' j' hl'
      exact rootsComparable_of_common_ballot hcoh hc'l
        (ihj jc' (lt_of_lt_of_le hjc' hj') c' hc' (hbefore (lt_of_lt_of_le hjc' hj')) (by omega))
  exact hK L i hL P hP hPr b j hb hbz (hLs ▸ hsb) hlines
    (fun b' j' hj' hb' hs' => ihj j' hj' b' hb' (hbefore hj') (hLs ▸ hs'))
    (hR b j hb (by omega) hbg hbz) (hRR b j hb (by omega) hbg hbz)
    (hLS L i hL P hP hPr b j hb (hLs ▸ hsb) hbg hbz hPheld)

/-- **Honest fast locks are carried by every later honest ballot**, jointly with the FG
viability of their lines, from the named inputs. -/
theorem ballotAbove_of_joint (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop} (hC : CountedBefore r Q)
    (hQg : ∀ l n, Q l n → g ≤ 4 * r.1.ΔAC * l.slot)
    (hS : SameSlotComparable r Q z) (hA : AttSourcedByLock r Q (resetHeight r g))
    (hCH : CountedHonest r Q) (hRR : ResolvedRelay r g z) (hLS : LockLineSampled r g z Q)
    (hQh : ∀ l n, Q l n → HighAt r (resetHeight r g) l.target.root)
    (hK : LockCarryStep r (resetHeight r g) z Q) :
    ∀ l n, Q l n → ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → l.slot < b.slot →
      BallotAbove r l.target.root b :=
  ballotAbove_of_joint_sources hv hnc (headRelay_of_drained hv hD) hC hQg hS hRR hLS
    (lockCarryCore_of_step hv hnc hA hCH (fun _ _ h _ _ => h) hQh hK)

end Consensus.EpbsGoldilocks

end
