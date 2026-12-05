module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OwnEmission
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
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

/-- **`a` is emitted at event `j`** by a tally of its signer's node, honest at the tally's
time: `HonestBallot` with the event index exposed. -/
def EmittedAt (r : (epbsSystem ep V).Run) (a : HeadVote (Fintype.card V)) (j : Nat) : Prop :=
  ∃ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a ∧
    r.2.point.HonestAt (r.2.key a.signer) q.time

theorem emittedAt_iff {r : (epbsSystem ep V).Run} {a : HeadVote (Fintype.card V)} {j : Nat} :
    EmittedAt r a j ↔ ∃ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a ∧
      r.2.point.HonestAt (r.2.key a.signer) q.time := Iff.rfl

theorem honestBallot_iff_emittedAt {r : (epbsSystem ep V).Run} {a : HeadVote (Fintype.card V)} :
    HonestBallot r a ↔ ∃ j, EmittedAt r a j := Iff.rfl

/-- A tally appended at event `j` with an emitted HEAD is `v`'s, at the time of that event,
where `v` is honest. -/
private theorem talliesAt_honest {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) :
    r.2.point.HonestAt v q.time := by
  have hv' : r.2.ExecutionValid := hv
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hh
  have hw : e.node = v := by
    by_contra hw
    have hsame : Reads.atCut r v (j + 1) = Reads.atCut r v j := by
      unfold Reads.atCut
      rw [r.2.stateBefore_succ he]
      congr 1
      cases e <;> exact Function.update_of_ne (Ne.symm hw) ..
    unfold Reads.talliesAt at hq
    dsimp only at hq
    rw [hsame, Nat.sub_self, List.take_zero, List.reverse_nil] at hq
    exact List.not_mem_nil hq
  have hmem : e ∈ r.2.events := List.mem_of_getElem? he
  rw [← ht, ← hw]
  exact hv'.honest_only e hmem

/-- **An emitted HEAD's signer is seated** in its slot's HEAD committee: the emitting `tryHead`
needs the HEAD permission for the slot, which the pre-cast state keeps from the cut
(`walkInput_of_head_cast_locks`), where permissions are only for seats (`seated_atCut`). -/
theorem emittedAt_seated {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j) :
    a.signer ∈ r.2.sel (.c1 a.slot) := by
  obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.mp ha
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hm⟩, -, -, -, -, -, -, hmay⟩ :=
    walkInput_of_head_cast_locks r hv hq hqa
  obtain ⟨a', hm', -, hmh⟩ := Compat.tryHead_emits A q.frame q.time self e he
  have haa : a' = a := by
    rw [hm] at hm'
    exact (Message.head.inj hm').symm
  rw [haa] at hmh
  have hjl : j ≤ r.2.events.length := by
    obtain ⟨ev, hev, -⟩ := cast_event r hv hq hqa
    exact (List.getElem?_eq_some_iff.mp hev).1.le
  have hkey : (Reads.atCut r (r.2.key a.signer) j).key = a.signer := by
    change (r.2.stateBefore j (r.2.key a.signer)).st.key = a.signer
    rw [(Family.key_time_queuedHeads r hv (r.2.key a.signer) hjl).1]
    exact r.2.key.symm_apply_apply a.signer
  rw [hmay] at hmh
  have h := (Compat.seated_iff.mp (Compat.seated_atCut hv (r.2.key a.signer) j)).1 _ hmh
  rwa [hkey] at h

/-- **A HEAD released at the top level was emitted** at that event or before (stock
`HonestObjects.pool_vote`, `Goldilocks/Milestones/Spec/AC/Events.lean:135-136`, an obligation
there; here `Compat.recorded_of_release`). -/
theorem emittedAt_of_release {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} {τ : Time} {x : Wire.Object (Fintype.card V)}
    (hs : r.2.SendsAt (r.2.key a.signer) j τ) (hx : x ∈ r.2.releasesAt j)
    (hm : x.msg = .data (.ac (.head a))) : ∃ j' ≤ j, EmittedAt r a j' := by
  obtain ⟨j', hj', q, hq, hqe⟩ := Compat.recorded_of_release r hs hx hm
  exact ⟨j', hj', q, hq, hqe, talliesAt_honest hv hq hqe⟩

/-- **An own pool HEAD was emitted before the cut** or is backed by a seen object
(`Compat.recorded_or_backed_of_own`). -/
theorem emittedAt_or_backed_of_own {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (v : V) {i : Nat} (hi : i ≤ r.2.events.length) {a : HeadVote (Fintype.card V)} {u : Time}
    (ha : (a, u) ∈ (Reads.atCut r v i).node.ac.heads) (hk : a.signer = (Reads.atCut r v i).key) :
    (∃ j' < i, EmittedAt r a j') ∨ Wire.backed (Reads.atCut r v i).seen (.head a) := by
  have hkv : r.2.key a.signer = v := by
    rw [hk]
    change r.2.key (r.2.stateBefore i v).st.key = v
    rw [(Family.key_time_queuedHeads r hv v hi).1]
    exact r.2.key.apply_symm_apply v
  rcases Compat.recorded_or_backed_of_own r v i ha hk with ⟨j, hj, q, hq, hqe⟩ | hb
  · rw [← hkv] at hq
    exact Or.inl ⟨j, hj, q, hq, hqe, talliesAt_honest hv hq hqe⟩
  · exact Or.inr hb

/-- **A seen HEAD of a signer honest at the cut was released at the top level** by the signer's
key, at an earlier event. -/
theorem released_of_backed {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V}
    {i : Nat} (hi : i ≤ r.2.events.length) {a : HeadVote (Fintype.card V)}
    (hb : Wire.backed (Reads.atCut r v i).seen (.head a))
    (hk : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime i)) :
    ∃ j < i, ∃ τ, ∃ x : Wire.Object (Fintype.card V), r.2.SendsAt (r.2.key a.signer) j τ ∧
      x ∈ r.2.releasesAt j ∧ x.msg = .data (.ac (.head a)) := by
  have hv' : r.2.ExecutionValid := hv
  obtain ⟨x, hx, hm, hauth⟩ := hb
  have hauth' : x.auth = .signed a.signer (.c1 a.slot) := hauth
  have hsrc := (FGProjection.Calls.held_iff.mp
    (FGProjection.RunCuts.held_stateBefore r.2 i v)).1 x hx |>.self
  obtain ⟨j', hj', τ, O, hc, hxO⟩ : ∃ j' < i, ∃ τ, ∃ O : Wire.Object (Fintype.card V),
      ((r.2.SendsAt v j' τ ∧ O ∈ r.2.releasesAt j') ∨
        r.2.events[j']? = some (.deliver v O τ)) ∧ x ∈ O.parts := by
    rcases (FGProjection.RunCuts.src_iff r.2).mp hsrc with
      ⟨j', hj', O, τ, hd, hxO⟩ | ⟨j', hj', τ, hs, hr⟩
    · exact ⟨j', hj', τ, O, Or.inr hd, hxO⟩
    · exact ⟨j', hj', τ, x, Or.inl ⟨hs, hr⟩, Model.Obj.Contains.refl x⟩
  have hjl : j' < r.2.events.length := by omega
  have hτ : τ ≤ r.2.cutTime i := by
    have hev : r.2.events[j']? = some r.2.events[j'] := List.getElem?_eq_getElem hjl
    have hτ' : τ = r.2.events[j'].time := by
      rcases hc with ⟨hs, -⟩ | hd
      · rcases hs with h | ⟨_, h⟩ <;> rw [← Option.some.inj (h.symm.trans hev)] <;> rfl
      · rw [← Option.some.inj (hd.symm.trans hev)]; rfl
    have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (j' + 1) i (by omega) hi
    change r.2.cutTime (j' + 1) ≤ r.2.cutTime i at hmono
    simp only [Model.Run.cutTime, hev] at hmono
    rw [hτ']
    exact hmono
  have hk' : r.2.key a.signer ∉ r.2.faultyAt τ := fun hf => hk (r.2.faultyAt_mono hτ hf)
  obtain ⟨j'', hj'', τ', hs', hr'⟩ :=
    FGProjection.RunCuts.signed_part_released r.2 hv' hc hxO hauth' hk'
  exact ⟨j'', by omega, τ', x, hs', hr', hm⟩

/-- **A pool ballot of a signer honest at the cut was emitted before the cut.** -/
theorem pool_ballot_emitted {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V}
    {i : Nat} (hi : i ≤ r.2.events.length) {a : HeadVote (Fintype.card V)} {u : Time}
    (ha : (a, u) ∈ (Reads.atCut r v i).node.ac.heads)
    (hk : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime i)) :
    ∃ j' < i, EmittedAt r a j' := by
  have backed : Wire.backed (Reads.atCut r v i).seen (.head a) → ∃ j' < i, EmittedAt r a j' := by
    intro hb
    obtain ⟨j, hj, τ, x, hs, hx, hm⟩ := released_of_backed hv hi hb hk
    obtain ⟨j', hj', he⟩ := emittedAt_of_release hv hs hx hm
    exact ⟨j', by omega, he⟩
  rcases head_pool_backed_atCut r v i ha with hb | hown
  · exact backed hb
  · rcases emittedAt_or_backed_of_own hv v hi ha hown with h | hb
    · exact h
    · exact backed hb

/-- **A released or own-pool HEAD of an honest node was emitted** by one of its tallies (stock
`HonestObjects.pool_vote`, `Goldilocks/Milestones/Spec/AC/Events.lean:135-136`, an obligation
there). -/
theorem honestBallot_of_releasedOrOwn {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)} (h : ReleasedOrOwn r a) :
    HonestBallot r a := by
  have hv' : r.2.ExecutionValid := hv
  rcases h with ⟨o, τ, hτ, ⟨j, hs, ho⟩, x, hxo, hm, hauth⟩ | ⟨j, u, hj, hk, ha⟩
  · have hauth' : x.auth = .signed a.signer (.c1 a.slot) := hauth
    obtain ⟨j', -, τ', hs', hr'⟩ :=
      FGProjection.RunCuts.signed_part_released r.2 hv' (Or.inl ⟨hs, ho⟩) hxo hauth' hτ
    obtain ⟨j'', -, he⟩ := emittedAt_of_release hv hs' hr' hm
    exact ⟨j'', he⟩
  · obtain ⟨j', -, he⟩ := pool_ballot_emitted hv hj ha hk
    exact ⟨j', he⟩

/-- The target beacon of `a` descends, among the honest blocks, from a block with root `ρ`. -/
def BallotAbove (r : (epbsSystem ep V).Run) (ρ : Nat) (a : HeadVote (Fintype.card V)) : Prop :=
  ∃ R ∈ HonestBlocks r, R.root = ρ ∧ ∃ T ∈ HonestBlocks r, T.root = a.target.root ∧
    Goldilocks.Anc (HonestBlocks r) R T

theorem ballotAbove_iff {r : (epbsSystem ep V).Run} {ρ : Nat} {a : HeadVote (Fintype.card V)} :
    BallotAbove r ρ a ↔ ∃ R ∈ HonestBlocks r, R.root = ρ ∧ ∃ T ∈ HonestBlocks r,
      T.root = a.target.root ∧ Goldilocks.Anc (HonestBlocks r) R T := Iff.rfl

/-- **Provenance of a fast lock.** At least half of its slot's committee are counted signers,
and each counted signer whose key is honest at the lock's writing time `τ` (within the horizon,
at or after the start of the lock's slot) released a ballot of the lock's slot whose target
beacon descends from the lock's beacon. -/
def FastLockCounted (r : (epbsSystem ep V).Run) (l : Lock) : Prop :=
  ∃ τ, 4 * r.1.ΔAC * l.slot ≤ τ ∧ τ ≤ r.2.horizon ∧
    ∃ S : Finset (Fin (Fintype.card V)), S ⊆ r.2.sel (.c1 l.slot) ∧
    min (Fintype.card V) ep.headSeats ≤ 2 * S.card ∧
    ∀ k ∈ S, r.2.point.HonestAt (r.2.key k) τ →
      ∃ a : HeadVote (Fintype.card V), a.signer = k ∧ a.slot = l.slot ∧ HonestBallot r a ∧
        BallotAbove r l.target.root a

open Classical in
/-- **Named hypothesis: committee fault bound.** For every slot from `σ` on that starts within
the horizon, strictly fewer than half of its HEAD committee's seats are held by keys faulty at
the horizon (faults only grow, so this bounds them at every earlier time). -/
def CommitteeHonestHalf (r : (epbsSystem ep V).Run) (σ : Nat) : Prop :=
  ∀ s, σ ≤ s → 4 * r.1.ΔAC * s ≤ r.2.horizon →
    2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats

open Classical in
theorem committeeHonestHalf_iff {r : (epbsSystem ep V).Run} {σ : Nat} :
    CommitteeHonestHalf r σ ↔ ∀ s, σ ≤ s → 4 * r.1.ΔAC * s ≤ r.2.horizon →
      2 * ((r.2.sel (.c1 s)).filter fun k =>
        ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats :=
  Iff.rfl

/-- **Named hypothesis: honest fast locks are carried (beacon level).** Every honest ballot,
emitted at an event by time `z`, of a later slot than an honest fast lock of slot at least `σ`
targets a beacon descending from the lock's beacon. This is the AC carry step: unlock against
the lock's counted ballots (needing `ActualResolved`), then the head walk's majority into the
lock's subtree. The bound mirrors stock's `tr.time i ≤ b`
(`Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:43`), with `z` the NetService
horizon. -/
def FastCarried (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time) : Prop :=
  ∀ v i, i ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime i) →
    ∀ l ∈ (Reads.atCut r v i).node.ac.locks,
    l.fast = true → σ ≤ l.slot → ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z →
      l.slot < a.slot → BallotAbove r l.target.root a

theorem fastCarried_iff {r : (epbsSystem ep V).Run} {σ : Nat} {z : Time} : FastCarried r σ z ↔
    ∀ v i, i ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime i) →
      ∀ l ∈ (Reads.atCut r v i).node.ac.locks,
      l.fast = true → σ ≤ l.slot → ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z →
        l.slot < a.slot → BallotAbove r l.target.root a := Iff.rfl

/-- **Named hypothesis: `P` is voted.** Some honest ballot, emitted at an event by time `z`, of a
slot at least `P`'s targets a descendant of `P`. The bound mirrors stock's `tr.time i ≤ b`
(`Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:43`), with `z` the NetService
horizon. -/
def CarriedBallot (r : (epbsSystem ep V).Run) (P : Beacon (Fintype.card V)) (z : Time) : Prop :=
  ∃ a j, EmittedAt r a j ∧ r.2.cutTime (j + 1) ≤ z ∧ P.slot ≤ a.slot ∧
    ∃ T ∈ HonestBlocks r, T.root = a.target.root ∧ Goldilocks.Anc (HonestBlocks r) P T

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

/-- The time of an event cut within the execution is within `[0, horizon]`. -/
private theorem cutTime_succ_mem {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {j : Nat} (hj : j < r.2.events.length) :
    0 ≤ r.2.cutTime (j + 1) ∧ r.2.cutTime (j + 1) ≤ r.2.horizon := by
  have hv' : r.2.ExecutionValid := hv
  simp only [Model.Run.cutTime, List.getElem?_eq_getElem hj]
  exact hv'.in_horizon _ (List.getElem_mem hj)

/-- One event's fast locks against the state before it, at node level. -/
private theorem moved_atCut_succ {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (v : V) {j : Nat} (hj : j < r.2.events.length) :
    Compat.Moved r (Reads.atCut r v j) (r.2.cutTime (j + 1)) (Reads.atCut r v (j + 1)) ∧
      Compat.Stamp (Reads.atCut r v j) (r.2.cutTime (j + 1)) (Reads.atCut r v (j + 1)) := by
  have hc0 := Family.nodeChain_atCut r v j
  by_cases hr : ∃ t, r.2.events[j]? = some (.restart v t)
  · obtain ⟨t, he⟩ := hr
    obtain ⟨-, hn⟩ := Compat.atCut_succ_restart he
    refine ⟨Compat.moved_iff.mpr fun l hl hf => ?_, Compat.stamp_iff.mpr fun e he' => ?_⟩
    · rw [hn] at hl ⊢
      obtain ⟨X, hX, hXr⟩ := (AC.nodeChain_iff.mp hc0).2.2.1 l hl
      exact Or.inl ⟨l, hl, hf, rfl, X, hX, hXr, X, hX, hXr, .refl⟩
    · rw [hn] at he'
      change e ∈ ([] : List _) at he'
      cases he'
  · have h := Family.nodeStepOn_succ_exact r hv
      (Compat.moved_step r _ (cutTime_succ_mem hv hj).1 _) v j ?_ (fun t h => hr ⟨t, h⟩)
      ⟨Compat.moved_refl hc0, Compat.grows_refl _, Compat.stamp_iff.mpr fun e he => Or.inl he⟩
    · exact ⟨h.1, h.2.2⟩
    · intro e he _
      simp only [Model.Run.cutTime, he]

/-- **One event's fast locks.** After event `j`, a fast lock of `v` is a fast lock of the same
slot before the event moved down to a store ancestor (`live`, `unlock`, the fallback
`⟨F, PENDING⟩` included), or a new write of a slot starting by the event's time: an optimistic or
regular fast test whose counted signers are half of the slot's committee, each with a held ballot
of that slot, kept in the pool through the event, whose target beacon descends from the lock's. -/
theorem fast_lock_step {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (v : V)
    {j : Nat} (hj : j < r.2.events.length) {l : Lock}
    (hl : l ∈ (Reads.atCut r v (j + 1)).node.ac.locks) (hf : l.fast = true) :
    let st := (Reads.atCut r v (j + 1)).node.fg
    (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.fast = true ∧ l₀.slot = l.slot ∧
      ∃ R ∈ st.tree, R.root = l.target.root ∧ ∃ R₀ ∈ st.tree, R₀.root = l₀.target.root ∧
        st.Anc R R₀) ∨
    ∃ S : Finset (Fin (Fintype.card V)), S ⊆ r.2.sel (.c1 l.slot) ∧
      min (Fintype.card V) ep.headSeats ≤ 2 * S.card ∧
      4 * r.1.ΔAC * l.slot ≤ r.2.cutTime (j + 1) ∧
      ∀ k ∈ S, ∃ a : HeadVote (Fintype.card V), ∃ u, a.signer = k ∧ a.slot = l.slot ∧
        (a, u) ∈ (Reads.atCut r v (j + 1)).node.ac.heads ∧
        ∃ R ∈ st.tree, R.root = l.target.root ∧ ∃ T ∈ st.tree, T.root = a.target.root ∧
          st.Anc R T := by
  rcases Compat.moved_iff.mp (moved_atCut_succ hv v hj).1 l hl hf with h | ⟨⟨hT, S, hc, hS⟩, -⟩
  · exact Or.inl h
  · refine Or.inr ⟨S, fun k hk => ?_, hc, hT, hS⟩
    obtain ⟨a, u, rfl, has, ha, -⟩ := hS k hk
    exact has ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv v (j + 1))).2 _ ha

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

/-- **A pool ballot of an honest signer is an honest ballot.** -/
theorem pool_ballot_honest {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V}
    {j : Nat} (hj : j ≤ r.2.events.length) {a : HeadVote (Fintype.card V)} {u : Time}
    (ha : (a, u) ∈ (Reads.atCut r v j).node.ac.heads)
    (hk : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime j)) : HonestBallot r a := by
  obtain ⟨j', -, he⟩ := pool_ballot_emitted hv hj ha hk
  exact ⟨j', he⟩

/-- Provenance of a fast lock of the node state `L`, with emission events before `i`. -/
private def CountedIn (r : (epbsSystem ep V).Run) (L : Family.Local ep (Model.pubOf r.1))
    (i : Nat) (l : Lock) : Prop :=
  ∃ τ, 4 * r.1.ΔAC * l.slot ≤ τ ∧ τ ≤ r.2.horizon ∧
    ∃ S : Finset (Fin (Fintype.card V)), S ⊆ r.2.sel (.c1 l.slot) ∧
      min (Fintype.card V) ep.headSeats ≤ 2 * S.card ∧
      ∀ k ∈ S, r.2.point.HonestAt (r.2.key k) τ →
        ∃ a : HeadVote (Fintype.card V), ∃ j', j' < i ∧ a.signer = k ∧ a.slot = l.slot ∧
          EmittedAt r a j' ∧ ∃ R ∈ L.node.fg.tree, R.root = l.target.root ∧
            ∃ T ∈ L.node.fg.tree, T.root = a.target.root ∧ L.node.fg.Anc R T

/-- **The counted step.** A node state `L` within event `j` whose fast locks are moved from the
cut before (`Moved`), with seated pool, the store of the cut before, and pool kept to the cut
after, counts every fast lock with emissions before `j + 1`. -/
private theorem counted_step {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V}
    {j : Nat} (hj : j < r.2.events.length) {L : Family.Local ep (Model.pubOf r.1)}
    (hM : Compat.Moved r (Reads.atCut r v j) (r.2.cutTime (j + 1)) L) (hS : Compat.Seated r L)
    (hinj : Set.InjOn Goldilocks.Block.root L.node.fg.tree)
    (htree : (Reads.atCut r v j).node.fg.tree ⊆ L.node.fg.tree)
    (hheads : L.node.ac.heads ⊆ (Reads.atCut r v (j + 1)).node.ac.heads)
    (ih : ∀ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.fast = true →
      CountedIn r (Reads.atCut r v j) j l₀) :
    ∀ l ∈ L.node.ac.locks, l.fast = true → CountedIn r L (j + 1) l := by
  intro l hl hf
  rcases Compat.moved_iff.mp hM l hl hf with
    ⟨l₀, hl₀, hf₀, hs₀, R, hR, hRr, R₀, hR₀, hR₀r, hRR₀⟩ | ⟨⟨hT, S, hc, hS'⟩, -⟩
  · obtain ⟨τ, hτs, hτH, S, hSK, hc, hS'⟩ := ih l₀ hl₀ hf₀
    refine ⟨τ, hs₀ ▸ hτs, hτH, S, hs₀ ▸ hSK, hc, fun k hk hkh => ?_⟩
    obtain ⟨a, j', hj', has, hasl, ha, R', hR', hR'r, T, hT, hTr, hR'T⟩ := hS' k hk hkh
    obtain rfl : R' = R₀ := hinj (htree hR') hR₀ (hR'r.trans hR₀r.symm)
    exact ⟨a, j', by omega, has, hasl.trans hs₀, ha, R, hR, hRr, T, htree hT, hTr,
      hRR₀.trans (Goldilocks.Anc.mono htree hR'T)⟩
  · refine ⟨r.2.cutTime (j + 1), hT, (cutTime_succ_mem hv hj).2, S, fun k hk => ?_, hc,
      fun k hk hkh => ?_⟩
    · obtain ⟨a, u, rfl, has, ha, -⟩ := hS' k hk
      exact has ▸ (Compat.seated_iff.mp hS).2 _ ha
    · obtain ⟨a, u, rfl, has, ha, hRT⟩ := hS' k hk
      obtain ⟨j', hj', he⟩ := pool_ballot_emitted hv hj (hheads ha) hkh
      exact ⟨a, j', hj', rfl, has, he, hRT⟩

private theorem countedIn_atCut {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (v : V) : ∀ i, i ≤ r.2.events.length → ∀ l ∈ (Reads.atCut r v i).node.ac.locks,
      l.fast = true → CountedIn r (Reads.atCut r v i) i l := by
  intro i
  induction i with
  | zero =>
    intro _ l hl
    change l ∈ ([] : List Lock) at hl
    cases hl
  | succ j ih =>
    intro hj
    have hjl : j < r.2.events.length := hj
    have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1
    exact counted_step hv hjl (moved_atCut_succ hv v hjl).1 (Compat.seated_atCut hv v (j + 1))
      (Goldilocks.Store.accepted_tree _ _ _ _ hreach).2.1.1 (store_tree_mono_atCut r v hjl)
      (fun _ h => h) (ih hjl.le)

/-- The node of `v` after the duty prefix `pre` of its awake tick at event `j` (`tickPre`). -/
private theorem tickPre_facts {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {t : Time} (he : r.2.events[j]? = some (.tick v t))
    (hw : r.1.awake v t = true) {pre post : List Duty}
    (hds : (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ post) :
    let L := (Family.tickPre r v j t pre).1.st
    j < r.2.events.length ∧ r.2.cutTime (j + 1) = t ∧
      AC.NodeChain (sp := Family.params L) L.node ∧
      Compat.Grows (Reads.atCut r v j) L ∧ Compat.Grows L (Reads.atCut r v (j + 1)) ∧
      Compat.Moved r (Reads.atCut r v j) t L := by
  intro L
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hte : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
  have h0 : 0 ≤ t := hte ▸ (cutTime_succ_mem hv hj).1
  obtain ⟨⟨hM, hg₁, -⟩, hc, -⟩ := Family.nodeStepOn_tickPre r (Compat.moved_step r _ h0 _) v
    he hw rfl hds ⟨Compat.moved_refl (Family.nodeChain_atCut r v j), Compat.grows_refl _,
      Compat.stamp_iff.mpr fun e he => Or.inl he⟩
  exact ⟨hj, hte, hc, hg₁,
    Family.nodeStepOn_tickPost r (Compat.grows_step _ _ fun _ => True) v he hw trivial hds
      (Compat.grows_refl _), hM⟩

private theorem countedIn_tickPre {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {t : Time} (he : r.2.events[j]? = some (.tick v t))
    (hw : r.1.awake v t = true) {pre post : List Duty}
    (hds : (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ post) :
    ∀ l ∈ (Family.tickPre r v j t pre).1.st.node.ac.locks, l.fast = true →
      CountedIn r (Family.tickPre r v j t pre).1.st (j + 1) l := by
  obtain ⟨hj, hte, hc, hg₁, hg₂, hM⟩ := tickPre_facts hv he hw hds
  exact counted_step hv hj (hte ▸ hM) (Compat.seated_tickPre hv v he hw hds)
    (Goldilocks.Store.accepted_tree _ _ _ _ (AC.nodeChain_iff.mp hc).1).2.1.1
    ((Compat.grows_iff.mp hg₁).2) ((Compat.grows_iff.mp hg₂).1)
    (countedIn_atCut hv v j hj.le)

/-- **The store at a duty prefix of a tick is in the store after the tick.** -/
theorem tickPre_store_sub {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V}
    {j : Nat} {t : Time} (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true)
    {pre post : List Duty} (hds : (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ post) :
    (Family.tickPre r v j t pre).1.st.node.fg.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree :=
  (Compat.grows_iff.mp (tickPre_facts hv he hw hds).2.2.2.2.1).2

/-- Counted provenance in the honest block universe. -/
private theorem fastLockCounted_of_countedIn {r : (epbsSystem ep V).Run} {L}
    {i : Nat} {l : Lock} (hsub : L.node.fg.tree ⊆ HonestBlocks r) (h : CountedIn r L i l) :
    ∃ τ, 4 * r.1.ΔAC * l.slot ≤ τ ∧ τ ≤ r.2.horizon ∧
      ∃ S : Finset (Fin (Fintype.card V)), S ⊆ r.2.sel (.c1 l.slot) ∧
      min (Fintype.card V) ep.headSeats ≤ 2 * S.card ∧
      ∀ k ∈ S, r.2.point.HonestAt (r.2.key k) τ →
        ∃ a : HeadVote (Fintype.card V), ∃ j', j' < i ∧ a.signer = k ∧ a.slot = l.slot ∧
          EmittedAt r a j' ∧ BallotAbove r l.target.root a := by
  obtain ⟨τ, hτs, hτH, S, hSK, hc, hS⟩ := h
  refine ⟨τ, hτs, hτH, S, hSK, hc, fun k hk hkh => ?_⟩
  obtain ⟨a, j', hj', has, hasl, ha, R, hR, hRr, T, hT, hTr, hRT⟩ := hS k hk hkh
  exact ⟨a, j', hj', has, hasl, ha, R, hsub hR, hRr, T, hsub hT, hTr,
    Goldilocks.Anc.mono hsub hRT⟩

/-- An honest counted signer under the committee fault bound. -/
private theorem counted_honest {r : (epbsSystem ep V).Run} {σ : Nat}
    (hF : CommitteeHonestHalf r σ) {l : Lock} (hσ : σ ≤ l.slot) {τ : Time}
    (hτs : 4 * r.1.ΔAC * l.slot ≤ τ) (hτH : τ ≤ r.2.horizon) {S : Finset (Fin (Fintype.card V))}
    (hSK : S ⊆ r.2.sel (.c1 l.slot)) (hc : min (Fintype.card V) ep.headSeats ≤ 2 * S.card) :
    ∃ k ∈ S, r.2.point.HonestAt (r.2.key k) r.2.horizon ∧ r.2.point.HonestAt (r.2.key k) τ := by
  classical
  have hF' : 2 * (r.2.sel (.c1 l.slot) ∩ (r.2.sel (.c1 l.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
      min (Fintype.card V) ep.headSeats := by
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    exact hF l.slot hσ (hτs.trans hτH)
  obtain ⟨k₀, hk₀, hk₀F⟩ := Compat.half_quorum_honest hSK hc hF'
  have hH : r.2.point.HonestAt (r.2.key k₀) r.2.horizon := by
    by_contra h
    exact hk₀F (Finset.mem_filter.mpr ⟨hSK hk₀, h⟩)
  exact ⟨k₀, hk₀, hH, fun hf => hH (r.2.faultyAt_mono hτH hf)⟩

/-- **Every honest fast lock is counted.** The optimistic step counts three quarters and the
regular fast test half of the committee; `live` and `unlock` only move a target to a frame
ancestor (the fallback `⟨F, PENDING⟩` included). -/
theorem fastLockCounted_of_run {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hvi : r.2.point.HonestAt v (r.2.cutTime i))
    {l : Lock} (hl : l ∈ (Reads.atCut r v i).node.ac.locks) (hfast : l.fast = true) :
    FastLockCounted r l := by
  obtain ⟨τ, hτs, hτH, S, hSK, hc, hS⟩ := fastLockCounted_of_countedIn
    (store_subset_honestBlocks hv hi hvi) (countedIn_atCut hv v i hi l hl hfast)
  refine ⟨τ, hτs, hτH, S, hSK, hc, fun k hk hkh => ?_⟩
  obtain ⟨a, j', -, has, hasl, ha, hab⟩ := hS k hk hkh
  exact ⟨a, has, hasl, ⟨j', ha⟩, hab⟩

/-- **An honest fast lock at a cut has an honest counted ballot emitted before the cut** (under
the committee fault bound): a ballot of the lock's slot whose target descends from the lock's
target among the honest blocks. -/
theorem countedBallot_atCut {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {σ : Nat} (hF : CommitteeHonestHalf r σ) {v : V} {i : Nat} (hi : i ≤ r.2.events.length)
    (hvi : r.2.point.HonestAt v (r.2.cutTime i)) {l : Lock}
    (hl : l ∈ (Reads.atCut r v i).node.ac.locks) (hfast : l.fast = true) (hσ : σ ≤ l.slot) :
    ∃ a : HeadVote (Fintype.card V), ∃ j', j' < i ∧ EmittedAt r a j' ∧ a.slot = l.slot ∧
      BallotAbove r l.target.root a ∧ r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := by
  obtain ⟨τ, hτs, hτH, S, hSK, hc, hS⟩ := fastLockCounted_of_countedIn
    (store_subset_honestBlocks hv hi hvi) (countedIn_atCut hv v i hi l hl hfast)
  obtain ⟨k, hk, hkH, hkh⟩ := counted_honest hF hσ hτs hτH hSK hc
  obtain ⟨a, j', hj', rfl, hasl, ha, hab⟩ := hS k hk hkh
  exact ⟨a, j', hj', ha, hasl, hab, hkH⟩

/-- **The same at the duty prefix of a tick** (the state an attestation reads,
`released_fg_attest`): an honest fast lock there has an honest counted ballot emitted at the
tick's event or before. -/
theorem countedBallot_tickPre {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {σ : Nat} (hF : CommitteeHonestHalf r σ) {v : V} {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true)
    {pre post : List Duty} (hds : (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ post)
    (hvt : r.2.point.HonestAt v t) {l : Lock}
    (hl : l ∈ (Family.tickPre r v j t pre).1.st.node.ac.locks) (hfast : l.fast = true)
    (hσ : σ ≤ l.slot) :
    ∃ a : HeadVote (Fintype.card V), ∃ j', j' < j + 1 ∧ EmittedAt r a j' ∧ a.slot = l.slot ∧
      BallotAbove r l.target.root a ∧ r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := by
  obtain ⟨hj, hte, -⟩ := tickPre_facts hv he hw hds
  have hsub := (tickPre_store_sub hv he hw hds).trans
    (store_subset_honestBlocks hv hj (hte ▸ hvt))
  obtain ⟨τ, hτs, hτH, S, hSK, hc, hS⟩ :=
    fastLockCounted_of_countedIn hsub (countedIn_tickPre hv he hw hds l hl hfast)
  obtain ⟨k, hk, hkH, hkh⟩ := counted_honest hF hσ hτs hτH hSK hc
  obtain ⟨a, j', hj', rfl, hasl, ha, hab⟩ := hS k hk hkh
  exact ⟨a, j', hj', ha, hasl, hab, hkH⟩

/-! ### Write record -/

/-- **How a fast lock was written.** At an event `j' < i` of `v`: a block `W` held at cut
`j' + 1` lies at or above the lock's target in `L`'s store; the write was optimistic (in the first
two deltas of the lock's slot) or regular (at `ts + 2Δ` of the next slot) with participants `P` in
the slot's committee, covering every ballot of the slot pooled at cut `j' + 1` before the
event's time, and supporters `M ⊆ P` of `W`, a strict majority, each with a pooled ballot of the
slot whose target descends from `W`. -/
def WriteRecord (r : (epbsSystem ep V).Run) (v : V) (L : Family.Local ep (Model.pubOf r.1))
    (i : Nat) (l : Lock) : Prop :=
  ∃ j' < i, ∃ W ∈ (Reads.atCut r v (j' + 1)).node.fg.tree,
    (∃ X ∈ L.node.fg.tree, X.root = l.target.root ∧ L.node.fg.Anc X W) ∧
    ((4 * r.1.ΔAC * l.slot ≤ r.2.cutTime (j' + 1) ∧
        r.2.cutTime (j' + 1) < 4 * r.1.ΔAC * l.slot + 2 * r.1.ΔAC) ∨
      (r.2.cutTime (j' + 1) = 4 * r.1.ΔAC * (l.slot + 1) + 2 * r.1.ΔAC ∧
        ∃ P M : Finset (Fin (Fintype.card V)), M ⊆ P ∧ P ⊆ r.2.sel (.c1 l.slot) ∧
          P.card < 2 * M.card ∧
          (∀ c u, (c, u) ∈ (Reads.atCut r v (j' + 1)).node.ac.heads → c.slot = l.slot →
            u < r.2.cutTime (j' + 1) → c.signer ∈ P) ∧
          ∀ k ∈ M, ∃ c u, (c, u) ∈ (Reads.atCut r v (j' + 1)).node.ac.heads ∧ c.signer = k ∧
            c.slot = l.slot ∧ ∃ T ∈ (Reads.atCut r v (j' + 1)).node.fg.tree,
              T.root = c.target.root ∧ (Reads.atCut r v (j' + 1)).node.fg.Anc W T))

theorem writeRecord_iff {r : (epbsSystem ep V).Run} {v : V} {L : Family.Local ep (Model.pubOf r.1)}
    {i : Nat} {l : Lock} : WriteRecord r v L i l ↔
    ∃ j' < i, ∃ W ∈ (Reads.atCut r v (j' + 1)).node.fg.tree,
      (∃ X ∈ L.node.fg.tree, X.root = l.target.root ∧ L.node.fg.Anc X W) ∧
      ((4 * r.1.ΔAC * l.slot ≤ r.2.cutTime (j' + 1) ∧
          r.2.cutTime (j' + 1) < 4 * r.1.ΔAC * l.slot + 2 * r.1.ΔAC) ∨
        (r.2.cutTime (j' + 1) = 4 * r.1.ΔAC * (l.slot + 1) + 2 * r.1.ΔAC ∧
          ∃ P M : Finset (Fin (Fintype.card V)), M ⊆ P ∧ P ⊆ r.2.sel (.c1 l.slot) ∧
            P.card < 2 * M.card ∧
            (∀ c u, (c, u) ∈ (Reads.atCut r v (j' + 1)).node.ac.heads → c.slot = l.slot →
              u < r.2.cutTime (j' + 1) → c.signer ∈ P) ∧
            ∀ k ∈ M, ∃ c u, (c, u) ∈ (Reads.atCut r v (j' + 1)).node.ac.heads ∧ c.signer = k ∧
              c.slot = l.slot ∧ ∃ T ∈ (Reads.atCut r v (j' + 1)).node.fg.tree,
                T.root = c.target.root ∧ (Reads.atCut r v (j' + 1)).node.fg.Anc W T)) := Iff.rfl

/-- **The write-record step**, as `counted_step`. -/
private theorem writeRecord_step {r : (epbsSystem ep V).Run}
    {v : V} {j : Nat} {L : Family.Local ep (Model.pubOf r.1)}
    (hM : Compat.Moved r (Reads.atCut r v j) (r.2.cutTime (j + 1)) L) (hS : Compat.Seated r L)
    (hinj : Set.InjOn Goldilocks.Block.root L.node.fg.tree)
    (hheld : ∀ l ∈ L.node.ac.locks, ∃ X ∈ L.node.fg.tree, X.root = l.target.root)
    (htree : (Reads.atCut r v j).node.fg.tree ⊆ L.node.fg.tree)
    (hLtree : L.node.fg.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree)
    (hheads : L.node.ac.heads ⊆ (Reads.atCut r v (j + 1)).node.ac.heads)
    (hstamp : Compat.Stamp (Reads.atCut r v j) (r.2.cutTime (j + 1)) (Reads.atCut r v (j + 1)))
    (ih : ∀ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.fast = true →
      WriteRecord r v (Reads.atCut r v j) j l₀) :
    ∀ l ∈ L.node.ac.locks, l.fast = true → WriteRecord r v L (j + 1) l := by
  intro l hl hf
  rcases Compat.moved_iff.mp hM l hl hf with
    ⟨l₀, hl₀, hf₀, hs₀, R, hR, hRr, R₀, hR₀, hR₀r, hRR₀⟩ | ⟨⟨hT, -⟩, hk⟩
  · obtain ⟨j', hj', W, hW, ⟨X₀, hX₀, hX₀r, hX₀W⟩, hkind⟩ := ih l₀ hl₀ hf₀
    obtain rfl : X₀ = R₀ := hinj (htree hX₀) hR₀ (hX₀r.trans hR₀r.symm)
    exact ⟨j', by omega, W, hW, ⟨R, hR, hRr, hRR₀.trans (Goldilocks.Anc.mono htree hX₀W)⟩,
      hs₀ ▸ hkind⟩
  · obtain ⟨X, hX, hXr⟩ := hheld l hl
    rcases Compat.writeKind_iff.mp hk with hopt |
      ⟨hreg, W, hW, ⟨X', hX', hX'r, hX'W⟩, P, M, hMP, hc, hcov, hP, hMm⟩
    · exact ⟨j, Nat.lt_succ_self j, X, hLtree hX, ⟨X, hX, hXr, .refl⟩, Or.inl ⟨hT, hopt⟩⟩
    · refine ⟨j, Nat.lt_succ_self j, W, hLtree hW, ⟨X', hX', hX'r, hX'W⟩, Or.inr ⟨hreg, P, M,
        hMP, fun k hk => ?_, hc, fun c u hcu hcs hu => ?_, fun k hk => ?_⟩⟩
      · obtain ⟨c, u, h1, rfl, h3⟩ := hP k hk
        exact h3 ▸ (Compat.seated_iff.mp hS).2 _ h1
      · rcases (Compat.stamp_iff.mp hstamp) _ hcu with h | h
        · exact hcov _ h hcs
        · exact absurd h (ne_of_lt hu)
      · obtain ⟨c, u, h1, h2, h3, T', hT', hT'r, hWT⟩ := hMm k hk
        exact ⟨c, u, hheads h1, h2, h3, T', hLtree hT', hT'r, Goldilocks.Anc.mono hLtree hWT⟩

/-- **Every fast lock at a cut has a write record.** -/
theorem writeRecord_atCut {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (v : V) :
    ∀ i, i ≤ r.2.events.length → ∀ l ∈ (Reads.atCut r v i).node.ac.locks, l.fast = true →
      WriteRecord r v (Reads.atCut r v i) i l := by
  intro i
  induction i with
  | zero =>
    intro _ l hl
    change l ∈ ([] : List Lock) at hl
    cases hl
  | succ j ih =>
    intro hj
    have hjl : j < r.2.events.length := hj
    obtain ⟨hreach, -, hheld, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))
    obtain ⟨hM, hst⟩ := moved_atCut_succ hv v hjl
    exact writeRecord_step hM (Compat.seated_atCut hv v (j + 1))
      (Goldilocks.Store.accepted_tree _ _ _ _ hreach).2.1.1 hheld (store_tree_mono_atCut r v hjl)
      (fun _ h => h) (fun _ h => h) hst (ih hjl.le)

/-- **Every fast lock at the duty prefix of a tick has a write record**, with the written-at event
at most the tick's, and its target held in the store after the tick. -/
theorem writeRecord_tickPre {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {t : Time} (he : r.2.events[j]? = some (.tick v t))
    (hw : r.1.awake v t = true) {pre post : List Duty}
    (hds : (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ post) :
    ∀ l ∈ (Family.tickPre r v j t pre).1.st.node.ac.locks, l.fast = true →
      WriteRecord r v (Reads.atCut r v (j + 1)) (j + 1) l := by
  intro l hl hf
  obtain ⟨hj, hte, hc, hg₁, hg₂, hM⟩ := tickPre_facts hv he hw hds
  obtain ⟨hreach, -, hheld, -⟩ := AC.nodeChain_iff.mp hc
  have hLtree := tickPre_store_sub hv he hw hds
  obtain ⟨j', hj', W, hW, ⟨X, hX, hXr, hXW⟩, hk⟩ :=
    writeRecord_step (hte ▸ hM) (Compat.seated_tickPre hv v he hw hds)
      (Goldilocks.Store.accepted_tree _ _ _ _ hreach).2.1.1 hheld ((Compat.grows_iff.mp hg₁).2)
      hLtree ((Compat.grows_iff.mp hg₂).1) (moved_atCut_succ hv v hj).2
      (writeRecord_atCut hv v j hj.le) l hl hf
  exact ⟨j', hj', W, hW, ⟨X, hLtree hX, hXr, Goldilocks.Anc.mono hLtree hXW⟩, hk⟩

/-! ### Assembly -/

/-- **Post-reset fast locks lie on `P`'s line** from provenance, the committee fault bound, the
carry of honest fast locks, a vote for `P` and the persistence of `P`'s line. -/
theorem postResetFastOnCarrier_of {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g z : Time} {P : Beacon (Fintype.card V)}
    (hP : P ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hCarry : FastCarried r ((g / (4 * r.1.ΔAC)).toNat + 3) z)
    (hVoted : CarriedBallot r P z) (hLine : BallotsOnLine r P) :
    PostResetFastOnCarrier r g P := by
  intro v i w k hi hk hvi hzk l hl hfast hσ st X hX hXr Y hY hYr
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
  · obtain ⟨τ, hτs, hτH, S, hSK, hc, hS⟩ := fastLockCounted_of_run hv hi hvi hl hfast
    obtain ⟨k₀, hk₀, -, hkh⟩ := counted_honest hF hσ hτs hτH hSK hc
    obtain ⟨a, -, has, ha, R, hR, hRr, T, hT, hTr, hRT⟩ := hS k₀ hk₀ hkh
    obtain rfl : R = X := hU hR (hsub hX) (hRr.trans hXr.symm)
    exact comparable_of_anc_comparable hU hRT (hLine a ha (has ▸ hs) T hT hTr)
  · obtain ⟨a, j, ha, hz, haP, T, hT, hTr, hPT⟩ := hVoted
    obtain ⟨R, hR, hRr, T', hT', hT'r, hRT⟩ :=
      hCarry v i hi hvi l hl hfast hσ a j ha hz (lt_of_lt_of_le (not_le.mp hs) haP)
    obtain rfl : R = X := hU hR (hsub hX) (hRr.trans hXr.symm)
    obtain rfl : T' = T := hU hT' hT (hT'r.trans hTr.symm)
    exact anc_comparable_of_common hU hRT hPT

end Consensus.EpbsGoldilocks

end
