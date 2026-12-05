module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined

/-! # The status of a FULL or EMPTY source is carried (`StatusCarried`)

The refined form of the carry of a fast source (stock
Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:136-138, `fast_source_votes_before_at`):
every honest ballot of a later slot whose beacon is above the beacon `B` of a FULL or EMPTY source
`⟨B, st⟩` extends `⟨B, st⟩`, not only `⟨B, PENDING⟩`. As in stock, the carry is an induction over
the emission index of the ballot, each step assuming the carry for the honest ballots emitted
before it (stock's `hprior`).

The step (`StatusCarryStep`) is the AC argument at the voter's walk: the walk passes `B` (its target
beacon is above `B`); at `B`'s split the earlier ballots above `B`, all extending `⟨B, st⟩` by the
induction, and the source's resolved supporters, relayed before the freeze, are a majority for
`st` (`olderStatus`), so the walk takes `⟨B, st⟩`. It needs `⟨B, st⟩` in the walk domain: for
FULL, the payload sample (`ReadyPayload`, from sample service, `Admissible`) and the FULL line
FG-viable (the FG half). Without sample service it fails: an honest voter without the sample
leaves FULL out of its domain and votes EMPTY above a FULL lock (X4). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The carry before event `j`**: for every FULL or EMPTY source of `Q`, every honest ballot
emitted before `j`, of a later slot and above the source's beacon, extends the source's target.
-/
def StatusPrior (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) (j : Nat) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ b j', j' < j → EmittedAt r b j' →
    r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b →
    RunExtends r L.target b.target

theorem statusPrior_iff {Q : Lock → Nat → Prop} {z : Time} {j : Nat} : StatusPrior r Q z j ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ b j', j' < j → EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b →
      RunExtends r L.target b.target := Iff.rfl

/-- **Named input: the status carry step.** An honest ballot emitted at event `j`, of a later
slot than a FULL or EMPTY source `L` of `Q` and above `L`'s beacon, extends `L`'s target, given
the carry of every source of `Q` before `j` (`StatusPrior`). -/
def StatusCarryStep (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
    L.slot < c.slot →
    BallotAbove r L.target.root c →
    StatusPrior r Q z j →
    RunExtends r L.target c.target

theorem statusCarryStep_iff {Q : Lock → Nat → Prop} {z : Time} : StatusCarryStep r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
      L.slot < c.slot →
      BallotAbove r L.target.root c →
      StatusPrior r Q z j →
      RunExtends r L.target c.target := Iff.rfl

/-- **Every later honest ballot above a FULL or EMPTY source's beacon extends the source**, by
strong induction on the ballot's emission index. -/
theorem statusCarry_all {Q : Lock → Nat → Prop} {z : Time} (h : StatusCarryStep r Q z) :
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot < c.slot →
      BallotAbove r L.target.root c → RunExtends r L.target c.target := by
  intro L n hL hst c j
  induction j using Nat.strong_induction_on generalizing L n c with
  | _ j ih =>
    intro hc hjz hlt hab
    exact statusCarryStep_iff.mp h L n hL hst c j hc hjz hlt hab
      (statusPrior_iff.mpr fun L' n' hL' hst' b j' hj' hb hbz hbl hbab =>
        ih j' hj' L' n' hL' hst' b hb hbz hbl hbab)

/-- **`StatusCarried` from the status carry step.** -/
theorem statusCarried_of_step {Q : Lock → Nat → Prop} {z : Time} (h : StatusCarryStep r Q z) :
    StatusCarried r Q z := by
  rw [statusCarried_iff]
  intro L n L' n' hL _ hlt hst c j hc hjz hcs _ hab
  exact statusCarry_all h L n hL hst c j hc hjz (hcs ▸ hlt) hab

end Consensus.EpbsGoldilocks

end
