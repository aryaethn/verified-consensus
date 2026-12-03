module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Client
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View

@[expose] public section

/-! # adv2: the FG withholding mechanism inside an outage run (scratch)

Question: inside a run that satisfies `OutagePolicy` and the other `OutageReadPoint.protection`
premises, can a withheld faulty FG share complete a competing entry later, raise `hmax` and move
`J` so that the persisting refined node `a = ⟨B, FULL⟩` leaves every viable path?

The FG states below use the stock state transition, as in `G4aRejection/FGWithhold`. Four
validators, `q = 3`, timeout `6` slots, genesis root `0`. Validator `3` is faulty, so `2f < n`,
which is what θ = 1/2 η-sleepy participation gives at every run time. `A` (root 11, slot 1)
enters height 2; `B` (root 13, slot 2) is the block of the protected node `a`. Honest `0, 1` sign
the height-2 target `A` (an entry at or below `B`, so on `a`'s line); faulty `3` signs `A` and
withholds it.

* `d_justifies_online_entry`: the withheld share completes the quorum on a faulty block `D`
  (root 31, slot 5) off `a`'s line (a child of `A`; the same holds for an EMPTY child of `B`,
  `dEmpty_justifies_online_entry`). `hmax` rises to 3, but the entry it justifies is `A`, which is
  on the line, so `J = A`.
* `b_viable_after_d`: at that store `B` (height 2) is still viable, through `Anc J B`.
* `d_rejects_online_rows`, `d_faulty_only`, `d_one_honest`, `d_two_honest`: `D`'s chain only
  accepts rows that name `D` itself, and it needs two honest rows naming `D` to rise further.
  The timeout arm is the same (`d_timeout_faulty_only`).
* `createAtt_names_source_entry`: every honest row, target or timeout, names the entry of its own
  source. So the mechanism needs an honest *source* on `D`'s line, which is excluded by the
  refined source invariant (see `README.md`).
* `quorum_has_honest`: a quorum has a signer outside any set of fewer than `n/2` validators.
* `line_keeps_viable`: the store geometry. If the floor entry of an `hmax` carrier and `Σ.J` each
  lie at or below `B` or on the FULL side above `B`, then `B` is viable or some block on the FULL
  side above `B` is viable. -/

namespace Consensus.EpbsGoldilocks.Test.Adv2.PersistsFG

open Goldilocks Goldilocks.FG

abbrev gp : FGParams := ⟨4, by decide, 6, 0⟩

theorem q_eq : gp.q = 3 := rfl

/-- A height-1 target on genesis. -/
def a1 (i : Fin 4) : Att 4 := ⟨i, 1, 0, false, none⟩

/-- A height-2 row naming `T`, with the finality pair `(1, genesis)`. -/
def a2 (i : Fin 4) (T : Nat) (timeout : Bool) : Att 4 := ⟨i, 2, T, timeout, some (1, 0)⟩

/-- A height-3 row naming `T`, with the finality pair `(2, A)`. -/
def a3 (i : Fin 4) (T : Nat) (timeout : Bool) : Att 4 := ⟨i, 3, T, timeout, some (2, 11)⟩

def summary (σ : ChainState 4) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (σ.h, σ.Th, σ.ThSlot, σ.J, σ.hj, σ.hF)

/-- `A`: the height-1 quorum on genesis; `A` enters height 2. -/
def σA : Option (ChainState 4) :=
  gp.stateTransition (ChainState.init gp) ⟨11, 1, (1 : Fin 4), [a1 0, a1 1, a1 2, a1 3]⟩

theorem a_state : σA.map summary = some (2, 11, 1, 0, 1, 0) := by decide

/-- `B`, the block of `a`, carries the two honest `A` rows: short of a quorum, still height 2
with entry `A`. -/
def σB : Option (ChainState 4) :=
  σA.bind fun σ => gp.stateTransition σ ⟨13, 2, (2 : Fin 4), [a2 0 11 false, a2 1 11 false]⟩

theorem b_state : σB.map summary = some (2, 11, 1, 0, 1, 0) := by decide

/-- **The withheld share completes the quorum off the line.** `D`, a faulty child of `A` and a
sibling of `B`, carries the two honest `A` rows and the withheld faulty one: height 1 is
finalized, `A` is justified at height 2, and `D` enters height 3. The justified entry is `A`. -/
def σD : Option (ChainState 4) :=
  σA.bind fun σ => gp.stateTransition σ
    ⟨31, 5, (3 : Fin 4), [a2 0 11 false, a2 1 11 false, a2 3 11 false]⟩

theorem d_justifies_online_entry : σD.map summary = some (3, 31, 5, 11, 2, 1) := by decide

/-- The same with `D` an EMPTY child of `B` (the FG does not see the status): `B`'s chain already
carries the honest rows; the faulty share completes them. -/
theorem dEmpty_justifies_online_entry :
    (σB.bind fun σ => gp.stateTransition σ ⟨31, 5, (3 : Fin 4), [a2 3 11 false]⟩).map summary =
      some (3, 31, 5, 11, 2, 1) := by decide

/-- On `D`'s chain, a height-3 row naming the on-line entry `C` (root 41) is not valid: the block
is refused. -/
theorem d_rejects_online_rows :
    σD.bind (fun σ => gp.stateTransition σ ⟨32, 6, (3 : Fin 4), [a3 0 41 false]⟩) = none := by
  decide

/-- The faulty row naming `D` alone does not move `D`'s chain. -/
theorem d_faulty_only :
    (σD.bind fun σ => gp.stateTransition σ ⟨32, 6, (3 : Fin 4), [a3 3 31 false]⟩).map summary =
      some (3, 31, 5, 11, 2, 1) := by decide

/-- One honest row naming `D` is still short. -/
theorem d_one_honest :
    (σD.bind fun σ => gp.stateTransition σ
      ⟨32, 6, (3 : Fin 4), [a3 3 31 false, a3 0 31 false]⟩).map summary =
      some (3, 31, 5, 11, 2, 1) := by decide

/-- Two honest rows naming `D` justify it and lift `D`'s chain to height 4 (with `J = D`). This
is the only way the off-line chain rises, and it needs honest sources on `D`'s line. -/
theorem d_two_honest :
    (σD.bind fun σ => gp.stateTransition σ
      ⟨32, 6, (3 : Fin 4), [a3 3 31 false, a3 0 31 false, a3 1 31 false]⟩).map summary =
      some (4, 32, 6, 31, 3, 2) := by decide

/-- The timeout arm (`D` old enough, slot `5 + 6`): the faulty timeout naming `D` alone is short. -/
theorem d_timeout_faulty_only :
    (σD.bind fun σ => gp.stateTransition σ ⟨32, 11, (3 : Fin 4), [a3 3 31 true]⟩).map summary =
      some (3, 31, 5, 11, 2, 1) := by decide

/-- **Every honest row names its source's entry.** `create_attestation` signs a target or a
timeout only for the height pair `(σe.h, σe.Th)` of the source's entry state. -/
theorem createAtt_names_source_entry {n : Nat} {Λ Λ' : Record} {v : Fin n} {σe : ChainState n}
    {a : Att n} (h : Λ.createAtt v σe = some (a, Λ')) : a.h = σe.h ∧ a.T = σe.Th := by
  unfold Record.createAtt Record.heightPair at h
  split_ifs at h <;> simp at h <;> obtain ⟨rfl, -⟩ := h <;> exact ⟨rfl, rfl⟩

/-- **A quorum has a signer outside any minority.** With `2·|F| < n`, a set of at least
`q = ⌈2n/3⌉` signers meets the complement of `F`. -/
theorem quorum_has_honest {n : Nat} (Q F : Finset (Fin n)) (hQ : (2 * n + 2) / 3 ≤ Q.card)
    (hF : 2 * F.card < n) : ∃ v ∈ Q, v ∉ F := by
  by_contra h
  have hQF : Q ⊆ F := fun v hv => by
    by_contra hn
    exact h ⟨v, hv, hn⟩
  have := Finset.card_le_card hQF
  omega

variable {P : Params} {ACP : Type} (st : Store P ACP)

/-- **The store geometry of the persisting line.** `Full X`: `X` is on the FULL side strictly
above `B` (closed upward). `Good X`: `X ⪯ B` or `Full X`. Suppose `B`'s height reaches
`h_max`, or an `h_max` carrier `W` has its floor entry `E` (height `h_max − 1`, `E ⪯ W`) good,
and `Σ.J` is good with height `h_j < h_max`. Then `B` is viable, or a block on the FULL side
above `B` is viable. The two `Good` premises are what honest rows supply: a quorum has an honest
row (`quorum_has_honest`), it names its source's entry (`createAtt_names_source_entry`), and the
source is refined-compatible with `a` (the refined source invariant). -/
theorem line_keeps_viable (B : NodeBlock P ACP) (Full : NodeBlock P ACP → Prop)
    (hup : ∀ X Y, Full X → st.Anc X Y → Full Y)
    (hmono : ∀ X Y, st.Anc X Y → (st.σ X.root).h ≤ (st.σ Y.root).h)
    (hcar : st.hmax ≤ (st.σ B.root).h ∨ ∃ W ∈ st.tree, ∃ E, st.Anc E W ∧
      st.hmax ≤ (st.σ W.root).h ∧ (st.σ E.root).h + 1 = st.hmax ∧ (st.Anc E B ∨ Full E))
    (hJ : st.J ∈ st.tree ∧ (st.σ st.J.root).h = st.hj ∧ (st.Anc st.J B ∨ Full st.J))
    (hjm : st.hj < st.hmax) :
    st.IsViable B ∨ ∃ X ∈ st.tree, Full X ∧ st.IsViable X := by
  rcases hcar with hB | ⟨W, hW, E, hEW, hWh, hEh, hE | hE⟩
  · exact Or.inl (Or.inl hB)
  · -- the carrier's floor entry is at or below `B`, so `B` is at height `h_max − 1` at least
    have hBh := hmono E B hE
    by_cases hB : st.hmax ≤ (st.σ B.root).h
    · exact Or.inl (Or.inl hB)
    by_cases hj : st.hj + 1 < st.hmax
    · exact Or.inl (Or.inr ⟨by omega, Or.inl hj⟩)
    rcases hJ with ⟨hJt, hJh, hJB | hJF⟩
    · exact Or.inl (Or.inr ⟨by omega, Or.inr hJB⟩)
    · -- `Σ.J` is on the FULL side, at height `h_max − 1`, and viable through itself
      exact Or.inr ⟨st.J, hJt, hJF, Or.inr ⟨by omega, Or.inr Relation.ReflTransGen.refl⟩⟩
  · -- the carrier itself is on the FULL side and at height `h_max`
    exact Or.inr ⟨W, hW, hup E W hE hEW, Or.inl hWh⟩

/-- At the store after `D` (`h_max = 3`, `J = A` at height 2, `B` at height 2 above `A`), `B` is
viable; the `J` clause is what carries it, since `h_j + 1 = h_max`. -/
theorem b_viable_after_d (B : NodeBlock P ACP) (hmax : st.hmax = 3)
    (h : (st.σ B.root).h = 2) (hJ : st.Anc st.J B) : st.IsViable B :=
  Or.inr ⟨by omega, Or.inr hJ⟩

end Consensus.EpbsGoldilocks.Test.Adv2.PersistsFG

end
