module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance

/-! # Post-reset fast locks lie on a protected line (beacon level)

Let `σ = slot(g) + 3` and let `P` be the protected beacon (G1: the revealed block `B`; G3: the
honest carrier `C`). `PostResetFastOnCarrier r g P` says that the beacon of every honest fast lock
of a slot at least `σ` is ancestry-comparable with `P` in every honest store that holds both.

Route (`postResetFastOnCarrier_of`), in the honest block universe `U = HonestBlocks r`:

* **Provenance** (`FastLockCounted`): a fast lock of slot `s` has at least half of the slot-`s`
  committee as counted signers, and each counted signer whose key is honest at the lock's writing
  time released a slot-`s` ballot whose target beacon descends from the lock's beacon.
* **Fault bound** (`CommitteeHonestHalf`): strictly fewer than half of each such committee's
  seats are faulty, so a counted signer is honest (`Compat.half_quorum_honest`).
* **Lock slot at or after `P`'s slot**: that honest ballot is comparable with `P`
  (`BallotsOnLine`, the AC persistence of `P`'s line), so the lock's beacon, an ancestor of the
  ballot's target, is comparable with `P`.
* **Lock slot before `P`'s slot**: an honest ballot of a slot at least `P`'s slot descends from
  `P` (`CarriedBallot`) and, being later than the lock, from the lock's beacon (`FastCarried`, the
  AC carry of an honest fast lock). Two ancestors of one block are comparable.
* **Coherence** (`Coherent U`, from `held_coherent` without a hash collision): roots are injective
  on `U`, and each store holds the parent chain of its blocks, so ancestry in `U` is ancestry in
  the store (`store_anc_of_honest_anc`).

`FastCarried` is where the optimistic count must meet `unlock` (`ActualResolved`). It is stated
at the beacon level: status disagreements between honest readers (a payload one camp sampled and
the other did not) do not move a beacon off the line. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **The beacon-level form consumed by G1 (with `B`) and G3 (with the carrier `C`).** Cuts are
within the execution: a cut index past the last event repeats the final state at time `0`. -/
def PostResetFastOnCarrier (r : (epbsSystem ep V).Run) (g : Time) (C : Beacon (Fintype.card V)) :
    Prop :=
  ∀ v i z k, i ≤ r.2.events.length → k ≤ r.2.events.length →
    r.2.point.HonestAt v (r.2.cutTime i) → r.2.point.HonestAt z (r.2.cutTime k) →
    ∀ l ∈ (Reads.atCut r v i).node.ac.locks, l.fast = true →
    (g / (4 * r.1.ΔAC)).toNat + 3 ≤ l.slot →
    let st := (Reads.atCut r z k).node.fg
    ∀ X ∈ st.tree, X.root = l.target.root → ∀ Y ∈ st.tree, Y.root = C.root →
      st.Anc X Y ∨ st.Anc Y X

theorem postResetFastOnCarrier_iff {r : (epbsSystem ep V).Run} {g : Time}
    {C : Beacon (Fintype.card V)} : PostResetFastOnCarrier r g C ↔
    ∀ v i z k, i ≤ r.2.events.length → k ≤ r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime i) → r.2.point.HonestAt z (r.2.cutTime k) →
      ∀ l ∈ (Reads.atCut r v i).node.ac.locks, l.fast = true →
      (g / (4 * r.1.ΔAC)).toNat + 3 ≤ l.slot →
      let st := (Reads.atCut r z k).node.fg
      ∀ X ∈ st.tree, X.root = l.target.root → ∀ Y ∈ st.tree, Y.root = C.root →
        st.Anc X Y ∨ st.Anc Y X := Iff.rfl

/-- **A HEAD ballot emitted by its honest signer** (stock `VoteAt`,
`Goldilocks/Milestones/Spec/AC/Premises.lean:67-69`): a tally of the signer's node, at an event
where that node is honest, records `a` as its emitted HEAD. `walkInput_of_head_cast` gives the
walk that chose it. -/
def HonestBallot (r : (epbsSystem ep V).Run) (a : HeadVote (Fintype.card V)) : Prop :=
  ∃ j, ∃ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a ∧
    r.2.point.HonestAt (r.2.key a.signer) q.time

theorem honestBallot_iff {r : (epbsSystem ep V).Run} {a : HeadVote (Fintype.card V)} :
    HonestBallot r a ↔ ∃ j, ∃ q ∈ Reads.talliesAt r (r.2.key a.signer) j,
      q.emittedHead = some a ∧ r.2.point.HonestAt (r.2.key a.signer) q.time := Iff.rfl

/-- A HEAD ballot released by its signer's key while honest, or held in its own signer's pool at
a cut where the signer is honest. -/
def ReleasedOrOwn (r : (epbsSystem ep V).Run) (a : HeadVote (Fintype.card V)) : Prop :=
  (∃ o τ, r.2.point.HonestAt (r.2.key a.signer) τ ∧ r.2.releases (r.2.key a.signer) o τ ∧
    Family.backed o.parts (.head a)) ∨
  ∃ j u, j ≤ r.2.events.length ∧ r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime j) ∧
    (a, u) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.heads

/- Plan for `honestBallot_of_releasedOrOwn` and `fast_lock_step` (both on LockRun's
`nodeStepOn_succ`, the one-event lift).

Refinement first: drop the `restart` field from `NodeStepOn` (LockRun.lean). `nodeStepOn_succ`
takes the hypothesis that event `i` is not a restart of `v`; private `inv_succ` takes the restart
preservation as a separate argument (`∀ t, events[i]? = some (.restart v t) → ...`), supplied by
`nodeLiftOn_atCut` from `H.restart` and vacuous in `nodeStepOn_succ`. A restart clears the pool,
so relations below that mention the pool cannot hold across it; a restart event changes no lock
(`eraseState` keeps `locks`, `tallies`, the store) and is handled directly.

`honestBallot_of_releasedOrOwn`. With `P0` the state at cut `j` of `v`, prove by
`nodeStepOn_succ` (guard `True`) the relation `E P0 L`: tallies of `L` extend those of `P0`
(`castAppend`-style append), and every own HEAD `a` (`a.signer = L.key`) in `L`'s pool or
outbox that is not in `P0`'s is the `emittedHead` of a tally of `L` not in `P0`. Cases: `tryHead`
emits `a` and records it in the head tally (`AC.tryHead`: `modifyHead ... emittedHead := some
ballot`, then `receive` puts it in the pool and `transition` in the outbox); `receive` of a
message adds a foreign ballot or an own ballot already released earlier; nothing else touches
pool or outbox heads. Then at cut level: (a) own pool ballot at cut `j` ⇒ induction on cuts
(own heads at cut `j+1` new w.r.t. cut `j` come from a tally in `talliesAt r v j`); (b) released
HEAD at event `j` ⇒ it was in the outbox at `releaseAll` (Model `releasesAt`), so case (a)'s
outbox clause. `q.time` is the event time; honesty there from `honest_only`. -/

/-- **A released or own-pool HEAD of an honest node was emitted** by one of its tallies (stock
`HonestObjects.pool_vote`, `Goldilocks/Milestones/Spec/AC/Events.lean:135-136`, an obligation
there): an own HEAD enters the pool, the outbox and the wire only from `tryHead`'s emission, whose
tally is appended in the same event and kept (tallies only grow, restarts included). -/
theorem honestBallot_of_releasedOrOwn {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)} (h : ReleasedOrOwn r a) :
    HonestBallot r a := by
  sorry

/-- The target beacon of `a` descends, among the honest blocks, from a block with root `ρ`. -/
def BallotAbove (r : (epbsSystem ep V).Run) (ρ : Nat) (a : HeadVote (Fintype.card V)) : Prop :=
  ∃ R ∈ HonestBlocks r, R.root = ρ ∧ ∃ T ∈ HonestBlocks r, T.root = a.target.root ∧
    Goldilocks.Anc (HonestBlocks r) R T

theorem ballotAbove_iff {r : (epbsSystem ep V).Run} {ρ : Nat} {a : HeadVote (Fintype.card V)} :
    BallotAbove r ρ a ↔ ∃ R ∈ HonestBlocks r, R.root = ρ ∧ ∃ T ∈ HonestBlocks r,
      T.root = a.target.root ∧ Goldilocks.Anc (HonestBlocks r) R T := Iff.rfl

/-- **Provenance of a fast lock.** At least half of its slot's committee are counted signers,
and each counted signer whose key is honest at the lock's writing time `τ` released a ballot of
the lock's slot whose target beacon descends from the lock's beacon. -/
def FastLockCounted (r : (epbsSystem ep V).Run) (l : Lock) : Prop :=
  ∃ τ, ∃ S : Finset (Fin (Fintype.card V)), S ⊆ r.2.sel (.c1 l.slot) ∧
    min (Fintype.card V) ep.headSeats ≤ 2 * S.card ∧
    ∀ k ∈ S, r.2.point.HonestAt (r.2.key k) τ →
      ∃ a : HeadVote (Fintype.card V), a.signer = k ∧ a.slot = l.slot ∧ HonestBallot r a ∧
        BallotAbove r l.target.root a

open Classical in
/-- **Named hypothesis: committee fault bound.** From slot `σ` on, strictly fewer than half of
each HEAD committee's seats are held by keys faulty at the time considered. -/
def CommitteeHonestHalf (r : (epbsSystem ep V).Run) (σ : Nat) : Prop :=
  ∀ s, σ ≤ s → ∀ t,
    2 * ((r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) t).card <
      min (Fintype.card V) ep.headSeats

open Classical in
theorem committeeHonestHalf_iff {r : (epbsSystem ep V).Run} {σ : Nat} :
    CommitteeHonestHalf r σ ↔ ∀ s, σ ≤ s → ∀ t,
      2 * ((r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) t).card <
        min (Fintype.card V) ep.headSeats := Iff.rfl

/-- **Named hypothesis: honest fast locks are carried (beacon level).** Every honest ballot of a
later slot than an honest fast lock of slot at least `σ` targets a beacon descending from the
lock's beacon. This is the AC carry step: unlock against the lock's counted ballots (needing
`ActualResolved`), then the head walk's majority into the lock's subtree. -/
def FastCarried (r : (epbsSystem ep V).Run) (σ : Nat) : Prop :=
  ∀ v i, i ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime i) →
    ∀ l ∈ (Reads.atCut r v i).node.ac.locks,
    l.fast = true → σ ≤ l.slot → ∀ a, HonestBallot r a → l.slot < a.slot →
      BallotAbove r l.target.root a

theorem fastCarried_iff {r : (epbsSystem ep V).Run} {σ : Nat} : FastCarried r σ ↔
    ∀ v i, i ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime i) →
      ∀ l ∈ (Reads.atCut r v i).node.ac.locks,
      l.fast = true → σ ≤ l.slot → ∀ a, HonestBallot r a → l.slot < a.slot →
        BallotAbove r l.target.root a := Iff.rfl

/-- **Named hypothesis: `P` is voted.** Some honest ballot of a slot at least `P`'s targets a
descendant of `P`. -/
def CarriedBallot (r : (epbsSystem ep V).Run) (P : Beacon (Fintype.card V)) : Prop :=
  ∃ a, HonestBallot r a ∧ P.slot ≤ a.slot ∧ ∃ T ∈ HonestBlocks r, T.root = a.target.root ∧
    Goldilocks.Anc (HonestBlocks r) P T

/-- **Named hypothesis: AC persistence of `P`'s line.** Every honest ballot of a slot at least
`P`'s targets a beacon comparable with `P`. -/
def BallotsOnLine (r : (epbsSystem ep V).Run) (P : Beacon (Fintype.card V)) : Prop :=
  ∀ a, HonestBallot r a → P.slot ≤ a.slot → ∀ T ∈ HonestBlocks r, T.root = a.target.root →
    Goldilocks.Anc (HonestBlocks r) T P ∨ Goldilocks.Anc (HonestBlocks r) P T

/-- Two ancestors of one block are comparable in a root-injective set. -/
theorem anc_comparable_of_common {n : Nat} {FGP ACP : Type} {S : Set (Goldilocks.Block n FGP ACP)}
    (hS : Set.InjOn Goldilocks.Block.root S) {A B C : Goldilocks.Block n FGP ACP}
    (hA : Goldilocks.Anc S A C) (hB : Goldilocks.Anc S B C) :
    Goldilocks.Anc S A B ∨ Goldilocks.Anc S B A := by
  have unique : Relator.RightUnique (Function.swap (Goldilocks.ParentIn S)) := by
    intro x a b ha hb
    exact hS ha.1 hb.1 (Option.some.inj (ha.2.2.symm.trans hb.2.2))
  have h := (Relation.reflTransGen_swap.mpr hA).total_of_right_unique unique
    (Relation.reflTransGen_swap.mpr hB)
  exact h.elim (fun h => Or.inr (Relation.reflTransGen_swap.mp h))
    (fun h => Or.inl (Relation.reflTransGen_swap.mp h))

/-- Comparability with `P` passes down to an ancestor. -/
theorem comparable_of_anc_comparable {n : Nat} {FGP ACP : Type}
    {S : Set (Goldilocks.Block n FGP ACP)} (hS : Set.InjOn Goldilocks.Block.root S)
    {X T P : Goldilocks.Block n FGP ACP} (hXT : Goldilocks.Anc S X T)
    (hTP : Goldilocks.Anc S T P ∨ Goldilocks.Anc S P T) :
    Goldilocks.Anc S X P ∨ Goldilocks.Anc S P X := by
  rcases hTP with h | h
  · exact Or.inl (hXT.trans h)
  · exact anc_comparable_of_common hS hXT h

/-! ### Honest stores in the honest block universe -/

/-- An honest node's store at a cut within the execution holds honest blocks. -/
theorem store_subset_honestBlocks {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {z : V} {k : Nat} (hk : k ≤ r.2.events.length) (hz : r.2.point.HonestAt z (r.2.cutTime k)) :
    (Reads.atCut r z k).node.fg.tree ⊆ HonestBlocks r := by
  intro B hB
  refine ⟨z, k, r.2.cutTime k, hk, ?_, fun j hj =>
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (j + 1) k (by omega) hk, hz, hB⟩
  change r.2.ExecutionValid at hv
  cases k with
  | zero => exact le_rfl
  | succ m =>
    have hm : m < r.2.events.length := by omega
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hm]
    exact (hv.in_horizon _ (List.getElem_mem hm)).1

/-- **Ancestry among coherent honest blocks, down to a block of a store holding only honest
blocks, is store ancestry:** the store holds the parent chain of each of its blocks. -/
theorem store_anc_of_honest_anc {r : (epbsSystem ep V).Run}
    (hcoh : Goldilocks.Coherent (HonestBlocks r)) {z : V} {k : Nat}
    (hsub : (Reads.atCut r z k).node.fg.tree ⊆ HonestBlocks r) {X Y : Beacon (Fintype.card V)}
    (h : Goldilocks.Anc (HonestBlocks r) X Y) (hY : Y ∈ (Reads.atCut r z k).node.fg.tree) :
    (Reads.atCut r z k).node.fg.Anc X Y := by
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r z k)).1
  induction h with
  | refl => exact .refl
  | tail _ hYC ih =>
    rcases ((Goldilocks.Store.accepted_tree _ _ _ _ hreach).2.2.2 _ hY).cases_tail with
      hg | ⟨Z, -, hZ⟩
    · exact absurd hYC.2.2 (by rw [hg]; simp [Goldilocks.Params.genesisBlock])
    · obtain rfl : Z = _ :=
        hcoh.1 (hsub hZ.1) hYC.1 (Option.some.inj (hZ.2.2.symm.trans hYC.2.2))
      exact (ih hZ.1).tail hZ

/-! ### Provenance -/

/- `fast_lock_step` plan. With `P0 := Reads.atCut r v j`, prove `Q L` for the post-event state
by `nodeStepOn_succ` (guard `True`), where `Q L` says: `P0`'s store tree ⊆ `L`'s; `P0`'s heads ⊆
`L`'s heads; and every fast lock `l` of `L` is either (i) an old lock `l₀` of `P0` (fast, same
slot) with a store block for `l.target` below one for `l₀.target`, or (ii) new, with a counted
set `S ⊆ sel (.c1 l.slot)`, `c ≤ 2|S|`, each `k ∈ S` holding a slot-`l.slot` ballot in `L`'s
pool whose target's store block descends from `l.target`'s. Node-level cases (erased frame →
store ancestry by `AC.anc_of_anc_erase` (LockFrame) and refined `Extends` ⇒ beacon ancestry):
* `live`, `unlock` (`Batch/Locks.unlock_locks`, fallback ⟨F, PENDING⟩ is a frame ancestor of a
  live target), `record`: case (i) is preserved, targets only move down;
* `optimistic` (`Batch/Locks.optimistic_locks`): the new lock's `S` is
  `Confirmation.actual Φ V x` with `V = headView` ⊆ pool (`Compat.mem_actual`), 3c ≤ 4|S|;
* `regular`: the `f` lock's `S` from `Compat.exists_score_set` on the early view, c ≤ 2|S|;
* `tryHead`, `tick` (`tryHead_locks`, `tick_locks`), `receive` (locks unchanged, pool grows),
  block call (store grows by `Store.tree_grows`), attestation (locks unchanged);
* participants ⊆ seats via `Batch/Votes.participants_subset_seats` (needs `Observed` backing of
  the pool; `head_pool_backed_atCut` at cut `j + 1`), or carry `S ⊆ sel` from `AC.receive`'s
  `verifiedAssigned` check if available. -/

/-- **One event's fast locks.** After event `j`, a fast lock of `v` is a fast lock of the same
slot before the event moved down to a store ancestor (`live`, `unlock`, the fallback
`⟨F, PENDING⟩` included), or a new write: an optimistic or regular fast test whose counted
signers are half of the slot's committee, each with a held ballot of that slot, kept in the pool
through the event, whose target beacon descends from the lock's. -/
theorem fast_lock_step {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (v : V)
    {j : Nat} (hj : j < r.2.events.length) {l : Lock}
    (hl : l ∈ (Reads.atCut r v (j + 1)).node.ac.locks) (hf : l.fast = true) :
    let st := (Reads.atCut r v (j + 1)).node.fg
    (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.fast = true ∧ l₀.slot = l.slot ∧
      ∃ R ∈ st.tree, R.root = l.target.root ∧ ∃ R₀ ∈ st.tree, R₀.root = l₀.target.root ∧
        st.Anc R R₀) ∨
    ∃ S : Finset (Fin (Fintype.card V)), S ⊆ r.2.sel (.c1 l.slot) ∧
      min (Fintype.card V) ep.headSeats ≤ 2 * S.card ∧
      ∀ k ∈ S, ∃ a : HeadVote (Fintype.card V), ∃ u, a.signer = k ∧ a.slot = l.slot ∧
        (a, u) ∈ (Reads.atCut r v (j + 1)).node.ac.heads ∧
        ∃ R ∈ st.tree, R.root = l.target.root ∧ ∃ T ∈ st.tree, T.root = a.target.root ∧
          st.Anc R T := by
  sorry

open FGProjection FGProjection.RunCuts in
/-- A node's store only grows across an event (F2's `fg_tree_mono` through `state_offs`). -/
theorem store_tree_mono_atCut (r : (epbsSystem ep V).Run) (v : V) {j : Nat}
    (hj : j < r.2.events.length) :
    (Reads.atCut r v j).node.fg.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree := by
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hk : r.2.key (r.2.ownKey v) = v := r.2.key.apply_symm_apply v
  have off {i : Nat} (hi : i ≤ r.2.events.length) :
      ((runTrace r.2 hn).projFG.store (r.2.ownKey v) (offs r.2 hn i)) =
        (Reads.atCut r v i).node.fg := by
    have h := congrArg Prod.fst (state_offs r.2 hn hi (r.2.ownKey v))
    rw [hk] at h
    exact h
  have sub := fg_tree_mono r.2 hn (r.2.ownKey v) (offs_mono r.2 hn (Nat.le_succ j))
  rw [off hj.le, off hj] at sub
  exact sub

/-- **A pool ballot of an honest signer is an honest ballot**: it is backed by a seen object
signed by the signer, released by that key while honest (`signed_seen_released`), or it is the
node's own ballot. -/
theorem pool_ballot_honest {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V}
    {j : Nat} (hj : j ≤ r.2.events.length) {a : HeadVote (Fintype.card V)} {u : Time}
    (ha : (a, u) ∈ (Reads.atCut r v j).node.ac.heads)
    (hk : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime j)) : HonestBallot r a := by
  refine honestBallot_of_releasedOrOwn hv ?_
  have hv' : r.2.ExecutionValid := hv
  rcases head_pool_backed_atCut r v j ha with ⟨x, hx, hm, hauth⟩ | hown
  · have hauth' : x.auth = .signed a.signer (.c1 a.slot) := hauth
    have hsrc := (FGProjection.Calls.held_iff.mp
      (FGProjection.RunCuts.held_stateBefore r.2 j v)).1 x hx |>.self
    -- the event that brought `x` to `v`, at a time at most the cut's
    obtain ⟨j', hj', τ, O, hc, hxO⟩ : ∃ j' < j, ∃ τ, ∃ O : Wire.Object (Fintype.card V),
        ((r.2.SendsAt v j' τ ∧ O ∈ r.2.releasesAt j') ∨
          r.2.events[j']? = some (.deliver v O τ)) ∧ x ∈ O.parts := by
      rcases (FGProjection.RunCuts.src_iff r.2).mp hsrc with
        ⟨j', hj', O, τ, hd, hxO⟩ | ⟨j', hj', τ, hs, hr⟩
      · exact ⟨j', hj', τ, O, Or.inr hd, hxO⟩
      · exact ⟨j', hj', τ, x, Or.inl ⟨hs, hr⟩, Model.Obj.Contains.refl x⟩
    have hjl : j' < r.2.events.length := by omega
    have hτ : τ ≤ r.2.cutTime j := by
      have hev : r.2.events[j']? = some r.2.events[j'] := List.getElem?_eq_getElem hjl
      have hτ' : τ = r.2.events[j'].time := by
        rcases hc with ⟨hs, -⟩ | hd
        · rcases hs with h | ⟨_, h⟩ <;> rw [← Option.some.inj (h.symm.trans hev)] <;> rfl
        · rw [← Option.some.inj (hd.symm.trans hev)]; rfl
      have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
        (j' + 1) j (by omega) hj
      change r.2.cutTime (j' + 1) ≤ r.2.cutTime j at hmono
      simp only [Model.Run.cutTime, hev] at hmono
      rw [hτ']
      exact hmono
    have hk' : r.2.key a.signer ∉ r.2.faultyAt τ := fun hf => hk (r.2.faultyAt_mono hτ hf)
    obtain ⟨j'', -, τ', hs', hr'⟩ :=
      FGProjection.RunCuts.signed_part_released r.2 hv' hc hxO hauth' hk'
    refine Or.inl ⟨x, τ', ?_, ⟨j'', hs', hr'⟩, x, Model.Obj.Contains.refl x, hm, hauth⟩
    have hjl'' : j'' < r.2.events.length := by
      rcases hs' with h | ⟨_, h⟩ <;> exact (List.getElem?_eq_some_iff.mp h).1
    have honly := hv'.honest_only _ (List.getElem_mem hjl'')
    have hev'' : r.2.events[j'']? = some r.2.events[j''] := List.getElem?_eq_getElem hjl''
    rcases hs' with h | ⟨_, h⟩ <;> rw [← Option.some.inj (h.symm.trans hev'')] at honly <;>
      exact honly
  · have hkey := (Family.key_time_queuedHeads r hv v hj).1
    have hkv : r.2.key a.signer = v := by
      rw [hown]
      change r.2.key (r.2.stateBefore j v).st.key = v
      rw [hkey]
      exact r.2.key.apply_symm_apply v
    refine Or.inr ⟨j, u, hj, hk, ?_⟩
    rw [hkv]
    exact ha

/-- Store-level provenance of a lock at cut `i`. -/
private def CountedAt (r : (epbsSystem ep V).Run) (v : V) (i : Nat) (l : Lock) : Prop :=
  ∃ τ, ∃ S : Finset (Fin (Fintype.card V)), S ⊆ r.2.sel (.c1 l.slot) ∧
    min (Fintype.card V) ep.headSeats ≤ 2 * S.card ∧
    ∀ k ∈ S, r.2.point.HonestAt (r.2.key k) τ →
      ∃ a : HeadVote (Fintype.card V), a.signer = k ∧ a.slot = l.slot ∧ HonestBallot r a ∧
        ∃ R ∈ (Reads.atCut r v i).node.fg.tree, R.root = l.target.root ∧
          ∃ T ∈ (Reads.atCut r v i).node.fg.tree, T.root = a.target.root ∧
            (Reads.atCut r v i).node.fg.Anc R T

private theorem atCut_zero_locks (r : (epbsSystem ep V).Run) (v : V) :
    (Reads.atCut r v 0).node.ac.locks = [] := by
  rfl

private theorem countedAt_atCut {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (v : V) : ∀ i, i ≤ r.2.events.length → ∀ l ∈ (Reads.atCut r v i).node.ac.locks,
      l.fast = true → CountedAt r v i l := by
  intro i
  induction i with
  | zero =>
    intro _ l hl
    rw [atCut_zero_locks] at hl
    cases hl
  | succ j ih =>
    intro hj l hl hf
    have hjl : j < r.2.events.length := hj
    have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1
    have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hreach).2.1.1
    have hmono := store_tree_mono_atCut r v hjl
    rcases fast_lock_step hv v hjl hl hf with
      ⟨l₀, hl₀, hf₀, hs₀, R, hR, hRr, R₀, hR₀, hR₀r, hRR₀⟩ | ⟨S, hSK, hc, hS⟩
    · obtain ⟨τ, S, hSK, hc, hS⟩ := ih hjl.le l₀ hl₀ hf₀
      refine ⟨τ, S, hs₀ ▸ hSK, hc, fun k hk hkh => ?_⟩
      obtain ⟨a, has, hasl, ha, R', hR', hR'r, T, hT, hTr, hR'T⟩ := hS k hk hkh
      obtain rfl : R' = R₀ := hinj (hmono hR') hR₀ (hR'r.trans hR₀r.symm)
      exact ⟨a, has, hasl.trans hs₀, ha, R, hR, hRr, T, hmono hT, hTr,
        hRR₀.trans (Goldilocks.Anc.mono hmono hR'T)⟩
    · refine ⟨r.2.cutTime (j + 1), S, hSK, hc, fun k hk hkh => ?_⟩
      obtain ⟨a, u, rfl, has, ha, hRT⟩ := hS k hk
      exact ⟨a, rfl, has, pool_ballot_honest hv hj ha hkh, hRT⟩

/-- **Every honest fast lock is counted.** The optimistic step counts three quarters and the
regular fast test half of the committee; `live` and `unlock` only move a target to a frame
ancestor (the fallback `⟨F, PENDING⟩` included, since unlock moves live locks only, whose
targets lie in the frame above `F`). -/
theorem fastLockCounted_of_run {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hvi : r.2.point.HonestAt v (r.2.cutTime i))
    {l : Lock} (hl : l ∈ (Reads.atCut r v i).node.ac.locks) (hfast : l.fast = true) :
    FastLockCounted r l := by
  obtain ⟨τ, S, hSK, hc, hS⟩ := countedAt_atCut hv v i hi l hl hfast
  have hsub := store_subset_honestBlocks hv hi hvi
  refine ⟨τ, S, hSK, hc, fun k hk hkh => ?_⟩
  obtain ⟨a, has, hasl, ha, R, hR, hRr, T, hT, hTr, hRT⟩ := hS k hk hkh
  exact ⟨a, has, hasl, ha, R, hsub hR, hRr, T, hsub hT, hTr, Goldilocks.Anc.mono hsub hRT⟩

/-! ### Assembly -/

/-- **Post-reset fast locks lie on `P`'s line** from provenance, the committee fault bound, the
carry of honest fast locks, a vote for `P` and the persistence of `P`'s line. -/
theorem postResetFastOnCarrier_of {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g : Time} {P : Beacon (Fintype.card V)}
    (hP : P ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hCarry : FastCarried r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hVoted : CarriedBallot r P) (hLine : BallotsOnLine r P) :
    PostResetFastOnCarrier r g P := by
  intro v i z k hi hk hvi hzk l hl hfast hσ st X hX hXr Y hY hYr
  have hcoh : Goldilocks.Coherent (HonestBlocks r) :=
    FGProjection.RunCuts.held_coherent r hv hnc fun _ ⟨y, j, _, _, _, _, _, hB⟩ =>
      FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, j, hB⟩
  have hU := hcoh.1
  have hsub := store_subset_honestBlocks hv hk hzk
  obtain rfl : Y = P := hU (hsub hY) hP hYr
  -- comparability among the honest blocks, then in the store
  suffices h : Goldilocks.Anc (HonestBlocks r) X Y ∨ Goldilocks.Anc (HonestBlocks r) Y X by
    rcases h with h | h
    · exact Or.inl (store_anc_of_honest_anc hcoh hsub h hY)
    · exact Or.inr (store_anc_of_honest_anc hcoh hsub h hX)
  by_cases hs : Y.slot ≤ l.slot
  · obtain ⟨τ, S, hSK, hc, hS⟩ := fastLockCounted_of_run hv hi hvi hl hfast
    classical
    have hF' : 2 * (r.2.sel (.c1 l.slot) ∩ (r.2.sel (.c1 l.slot)).filter
        (fun k => ¬ r.2.point.HonestAt (r.2.key k) τ)).card <
        min (Fintype.card V) ep.headSeats := by
      rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      exact hF l.slot hσ _
    obtain ⟨k₀, hk₀, hk₀F⟩ := Compat.half_quorum_honest hSK hc hF'
    have hkh : r.2.point.HonestAt (r.2.key k₀) τ := by
      by_contra h
      exact hk₀F (Finset.mem_filter.mpr ⟨hSK hk₀, h⟩)
    obtain ⟨a, -, has, ha, R, hR, hRr, T, hT, hTr, hRT⟩ := hS k₀ hk₀ hkh
    obtain rfl : R = X := hU hR (hsub hX) (hRr.trans hXr.symm)
    exact comparable_of_anc_comparable hU hRT (hLine a ha (has ▸ hs) T hT hTr)
  · obtain ⟨a, ha, haP, T, hT, hTr, hPT⟩ := hVoted
    obtain ⟨R, hR, hRr, T', hT', hT'r, hRT⟩ :=
      hCarry v i hi hvi l hl hfast hσ a ha (lt_of_lt_of_le (not_le.mp hs) haP)
    obtain rfl : R = X := hU hR (hsub hX) (hRr.trans hXr.symm)
    obtain rfl : T' = T := hU hT' hT (hT'r.trans hTr.symm)
    exact anc_comparable_of_common hU hRT hPT

end Consensus.EpbsGoldilocks

end
