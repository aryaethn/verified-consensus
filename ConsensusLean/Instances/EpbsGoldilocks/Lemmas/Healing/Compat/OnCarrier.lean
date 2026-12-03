module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Model.Laws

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
* **Coherence** (`Coherent U`, F2's `fg_coherent` without a hash collision): roots are injective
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

/-- A HEAD ballot released by its signer's key while honest. -/
def HonestBallot (r : (epbsSystem ep V).Run) (a : HeadVote (Fintype.card V)) : Prop :=
  ∃ o τ, r.2.point.HonestAt (r.2.key a.signer) τ ∧ r.2.releases (r.2.key a.signer) o τ ∧
    Family.backed o.parts (.head a)

/-- The target beacon of `a` descends, among the honest blocks, from a block with root `ρ`. -/
def BallotAbove (r : (epbsSystem ep V).Run) (ρ : Nat) (a : HeadVote (Fintype.card V)) : Prop :=
  ∃ R ∈ HonestBlocks r, R.root = ρ ∧ ∃ T ∈ HonestBlocks r, T.root = a.target.root ∧
    Goldilocks.Anc (HonestBlocks r) R T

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

/-- **Named hypothesis: honest fast locks are carried (beacon level).** Every honest ballot of a
later slot than an honest fast lock of slot at least `σ` targets a beacon descending from the
lock's beacon. This is the AC carry step: unlock against the lock's counted ballots (needing
`ActualResolved`), then the head walk's majority into the lock's subtree. -/
def FastCarried (r : (epbsSystem ep V).Run) (σ : Nat) : Prop :=
  ∀ v i, r.2.point.HonestAt v (r.2.cutTime i) → ∀ l ∈ (Reads.atCut r v i).node.ac.locks,
    l.fast = true → σ ≤ l.slot → ∀ a, HonestBallot r a → l.slot < a.slot →
      BallotAbove r l.target.root a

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

/-- **Every honest fast lock is counted.** The optimistic step counts three quarters and the
regular fast test half of the committee; `live` and `unlock` only move a target to a frame
ancestor (the fallback `⟨F, PENDING⟩` included, since unlock moves live locks only, whose
targets lie in the frame above `F`). -/
theorem fastLockCounted_of_run {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hvi : r.2.point.HonestAt v (r.2.cutTime i))
    {l : Lock} (hl : l ∈ (Reads.atCut r v i).node.ac.locks) (hfast : l.fast = true) :
    FastLockCounted r l := by
  sorry

/-! ### Assembly -/

/-- **Post-reset fast locks lie on `P`'s line** from provenance, the committee fault bound, the
carry of honest fast locks, a vote for `P` and the persistence of `P`'s line. -/
theorem postResetFastOnCarrier_of {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hcoh : Goldilocks.Coherent (HonestBlocks r))
    {g : Time} {P : Beacon (Fintype.card V)}
    (hP : P ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hCarry : FastCarried r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hVoted : CarriedBallot r P) (hLine : BallotsOnLine r P) :
    PostResetFastOnCarrier r g P := by
  intro v i z k hi hk hvi hzk l hl hfast hσ st X hX hXr Y hY hYr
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
      hCarry v i hvi l hl hfast hσ a ha (lt_of_lt_of_le (not_le.mp hs) haP)
    obtain rfl : R = X := hU hR (hsub hX) (hRr.trans hXr.symm)
    obtain rfl : T' = T := hU hT' hT (hT'r.trans hTr.symm)
    exact anc_comparable_of_common hU hRT hPT

end Consensus.EpbsGoldilocks

end
