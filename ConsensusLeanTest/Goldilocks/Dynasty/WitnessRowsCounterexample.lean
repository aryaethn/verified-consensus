module
public import ConsensusLeanTest.Goldilocks.Dynasty.ChangesCounterexample
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Witness
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Bind
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # The budgeted healthy witness clause fails at a skewed seed with a fixed vote pair

The FG budget charges the policy's captured weights, while the AC vote committee is a fixed set
of key indices chosen by the setup. With five validators, a vote committee fixed to keys `0`
and `1`, and a flat policy whose seed gives those two slots zero weight and one to the other
three, no healthy witness meets `FGObservationBudget`:

* the governing snapshot of an honest node carries the seed (`Binding.bind_clean` and
  `governing_clean`), so every faulty validator must have zero weight, i.e. key `0` or `1`;
* the selected vote committee is exactly keys `0` and `1` (a `.fixed` selection), so it contains
  a faulty validator, which `CommitteeHealthyOn` at `βK = 1/2` forbids for a two-member
  committee.

Every field instantiated is legal: the setup is `setupSmall` with only its vote binding replaced
by a committee binding (`committee`, nonempty at every nonempty population), the assumptions are
`assumptionsSmall`'s fields verbatim, and the class meets every `DynamicPremises` field
(`flat_premises_with`) with room on five validators (`room_of_five`).

* `pair_no_budgeted_healthy`: no clean witness run is healthy with the FG observation budget;
* `not_witnessRowsAll`: the budgeted activity statement `WitnessRowsAll` is false. -/

namespace Consensus.Goldilocks.Dynasty.Test.WitnessRows
noncomputable section
open Valset.Flat Shape
open Goldilocks.AsChainShape (Setup VoteBinding committee)
open Consensus.Goldilocks.Dynasty.Test.Changes

/-- Keys `0` and `1` at populations of at least two, otherwise one sized seat. -/
def pairSel (pub : Model.Public) : Model.SelSpec pub.n :=
  if h : 2 ≤ pub.n then .fixed {⟨0, by omega⟩, ⟨1, by omega⟩} else .sized 1

theorem pairSel_pos (pub : Model.Public) (_ : 0 < pub.n) :
    match pairSel pub with
    | .sized m => 1 ≤ m
    | .fixed keys => keys.Nonempty := by
  unfold pairSel
  by_cases h : 2 ≤ pub.n
  · simp only [h, ↓reduceDIte]
    exact ⟨_, Finset.mem_insert_self _ _⟩
  · simp only [h, ↓reduceDIte, le_refl]

/-- `setupSmall` with the vote committee fixed to keys `0` and `1`. -/
def setupPair : Setup :=
  { Obligations.Test.Contract.setupSmall with vote := committee pairSel pairSel_pos }

/-- `assumptionsSmall`, field for field. -/
def assumptionsPair : ContractAssumptions setupPair where
  fgSlots := Obligations.Test.Contract.assumptionsSmall.fgSlots
  two_le_fgSlots := Obligations.Test.Contract.assumptionsSmall.two_le_fgSlots
  sign_liveness := Obligations.Test.Contract.assumptionsSmall.sign_liveness
  release_liveness := Obligations.Test.Contract.assumptionsSmall.release_liveness
  timeout := Obligations.Test.Contract.assumptionsSmall.timeout

/-- Zero weight on slots `0` and `1` at populations of at least five, one elsewhere. -/
def skew : Seed where
  w n i := if 5 ≤ n ∧ i.val < 2 then 0 else 1
  pos n hn := ⟨⟨n - 1, by omega⟩, by
    simp only
    split
    · rename_i h; omega
    · exact Nat.one_pos⟩
  ne_two n hn := by split <;> omega

theorem card_five : 0 < Fintype.card (Fin 5) := by simp

/-- The skewed flat class on five validators. -/
abbrev pairAd : Valset.Advertisement (Fin 5) := flatAdWith skew (Fin 5) card_five

/-- Its configuration. -/
abbrev pairCfg : AsChainShape.AdapterConfig (Fin 5) := flatCfgWith skew (Fin 5)

/-- Its contract, at the pair setup. -/
abbrev pairContract : DynamicContract setupPair assumptionsPair :=
  flatContractWith skew setupPair assumptionsPair

/-- Its only policy. -/
abbrev pairPolicy : Valset.Policy (Valset.Slot (Fin 5)) :=
  policyWith (skew.w (Fintype.card (Fin 5)))

/-- The compiled weighted system at the skewed policy. -/
abbrev pairSys : WSystem (Fin 5) :=
  WSys ((AsChainShape.dynamicAdapter setupPair pairCfg pairAd).shape pairPolicy) (Fin 5)

/-- Its progress reader. -/
abbrev pairProgress :=
  shapeProgress (unweighted ((AsChainShape.dynamicAdapter setupPair pairCfg pairAd).shape
    pairPolicy)) (Fin 5)

/-- The premises hold at the pair setup, with room. -/
theorem pair_premises :
    DynamicPremises setupPair assumptionsPair (Fin 5) pairCfg pairAd pairContract :=
  flat_premises_with skew setupPair assumptionsPair card_five

theorem pair_room :
    pairContract.toCapabilityContract.base.params.Room (Fintype.card (Fin 5)) :=
  room_of_five setupPair assumptionsPair (by simp)

/-- Every governing snapshot of an honest node on a clean run carries the skewed seed. -/
theorem pair_governing_weights (r : pairSys.Run) (hv : r.2.ExecutionValid)
    (hcol : ¬ r.2.HashCollision) {u : Fin 5} {i : Nat} (hi : i ≤ (pairSys.trace r).cuts)
    (hu : (pairSys.pt r).HonestAt u ((pairSys.trace r).cutTime i)) {s : Valset.Source (Fin 5)}
    (hs : s ∈ ((AsChainShape.dynamicAdapter setupPair pairCfg pairAd).interface
      pairPolicy).governing r u i) :
    s.snapshot.weights = Valset.pull r.2.key (skew.w 5) := by
  have hbind := Binding.bind_clean setupPair assumptionsPair (Fin 5) pairCfg pairAd pairContract
    pair_premises.advertisement pairPolicy rfl r hv hcol
  obtain ⟨-, hgov, -⟩ := hbind u i hi hu
  obtain ⟨⟨-, -, -⟩, -, hw, -⟩ := (hgov s hs).1
  rcases hw with ⟨-, -, -, h⟩ | ⟨-, h⟩
  · exact h
  · rw [h]
    have hc := governing_clean setupPair (pairCfg.policies pairPolicy) (fun _ => flat_monotone _ _)
      r u i s hs
    rw [flat_snapshot_clean _ hc]
    rfl

/-- The selected vote committee of an admissible run is keys `0` and `1`, at every time. -/
theorem pair_selected (r : pairSys.Run) (hv : r.2.ExecutionValid) (t : Time) :
    pairProgress.selected (pairSys.pt r).env (pairProgress.ext r) t =
      ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 5)).map r.2.key.toEmbedding := by
  have hsel := hv.selValid
  simp only [pairProgress, shapeProgress, Model.sysExternal] at hsel ⊢
  obtain ⟨s, k, hp⟩ : ∃ s k, (Model.protoOf (compiled (unweighted
      ((AsChainShape.dynamicAdapter setupPair pairCfg pairAd).shape pairPolicy)))
      (pairSys.pt r).env).participationRole t = some (.duty s k) := ⟨_, _, rfl⟩
  rw [hp]
  have ha := hsel (.duty s k)
  change Model.SelSpec.Admits (pairSel (Model.pubOf r.fst)) _ at ha
  simp only [pairSel, show 2 ≤ Fintype.card (Fin 5) by decide, ↓reduceDIte] at ha
  exact congrArg (Finset.map r.snd.key.toEmbedding) ha

/-- **No clean witness is healthy under the FG observation budget** at the skewed pair class. -/
theorem pair_no_budgeted_healthy (r : pairSys.Run) (hw : pairSys.Witness r) {g : Time}
    (hh : pairSys.Healthy pairProgress.toExternal pairContract.toCapabilityContract.base g r)
    (hg : max g 0 ≤ (pairSys.pt r).horizon)
    (hb : Valset.FGObservationBudget pairSys
      ((AsChainShape.dynamicAdapter setupPair pairCfg pairAd).interface pairPolicy) r) :
    False := by
  obtain ⟨hv, hcol, hconst, ⟨f, hf⟩, ⟨u, hu⟩⟩ := hw
  have honest : ∀ t, (pairSys.pt r).HonestAt u t := fun t => by
    have := (Finset.mem_sdiff.mp hu).2
    change u ∉ (pairSys.pt r).faultyAt t
    rw [hconst t]
    exact this
  obtain ⟨s, hs⟩ := Binding.governing_nonempty setupPair (pairCfg.policies pairPolicy) r u 0
  have hbelow := hb.2 u 0 (Nat.zero_le _) (honest _) s (Or.inl hs)
  rw [pair_governing_weights r hv hcol (Nat.zero_le _) (honest _) hs] at hbelow
  have hfH : f ∈ (pairSys.pt r).faultyAt (pairSys.pt r).horizon := by rw [hconst]; exact hf
  -- the budget leaves the faulty validator no weight, so its key is `0` or `1`
  have htot : Consensus.total (Valset.pull r.2.key (skew.w 5)) = 3 := by
    unfold Consensus.total Consensus.mass Valset.pull
    rw [Equiv.sum_comp r.2.key.symm (skew.w 5)]
    decide
  have hle : skew.w 5 (r.2.key.symm f) ≤
      Consensus.mass (Valset.pull r.2.key (skew.w 5))
        ((pairSys.pt r).faultyAt (pairSys.pt r).horizon) :=
    Finset.single_le_sum (f := Valset.pull r.2.key (skew.w 5)) (fun _ _ => Nat.zero_le _) hfH
  have hlt := hbelow.2
  rw [htot] at hlt
  have hzero : skew.w 5 (r.2.key.symm f) = 0 := by
    have : (Consensus.mass (Valset.pull r.2.key (skew.w 5))
        ((pairSys.pt r).faultyAt (pairSys.pt r).horizon) : ℚ) < 1 := by
      norm_num at hlt ⊢; linarith
    have : Consensus.mass (Valset.pull r.2.key (skew.w 5))
        ((pairSys.pt r).faultyAt (pairSys.pt r).horizon) < 1 := by exact_mod_cast this
    omega
  have hidx : (r.2.key.symm f).val < 2 := by
    by_contra hge
    have : skew.w 5 (r.2.key.symm f) = 1 := by
      simp only [skew]; split <;> omega
    omega
  -- the selected committee is keys `0` and `1`, so it holds the faulty validator
  have hmem : f ∈ ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 5)).map r.2.key.toEmbedding := by
    refine Finset.mem_map.mpr ⟨r.2.key.symm f, ?_, by simp⟩
    have : r.2.key.symm f = ⟨0, by decide⟩ ∨ r.2.key.symm f = ⟨1, by decide⟩ := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with h | h
      · exact Or.inl (Fin.ext (by simpa using h))
      · exact Or.inr (Fin.ext h)
    rcases this with h | h <;> rw [h]
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hc := hh.2.2.2 (max g 0) le_rfl hg
  rw [pair_selected r hv] at hc
  have hβ : pairContract.toCapabilityContract.base.params.βK = 1 / 2 :=
    (Obligations.meetsObligations_optimalFaultTolerance setupPair assumptionsPair).βK_eq
  have hcard : (({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 5)).map
      r.2.key.toEmbedding).card = 2 := by
    exact (Finset.card_map _).trans (by decide)
  have hpos : 1 ≤ ((pairSys.pt r).faultyAt (pairSys.pt r).horizon ∩
      ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 5)).map r.2.key.toEmbedding).card :=
    Finset.card_pos.mpr ⟨f, Finset.mem_inter.mpr ⟨hfH, hmem⟩⟩
  have h := hc ⟨f, hmem⟩
  rw [hβ, hcard] at h
  have h1 : (1 : ℚ) ≤ (((pairSys.pt r).faultyAt (pairSys.pt r).horizon ∩
      ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 5)).map r.2.key.toEmbedding).card : ℚ) := by
    exact_mod_cast hpos
  have h2 : (1 / 2 : ℚ) * ((2 : ℕ) : ℚ) = 1 := by norm_num
  linarith

/-- **The budgeted witness rows fail at the skewed pair class**, for every pair budget and
activity predicate: their healthy clause has no witness. -/
theorem pair_not_witnessRows (PB : pairSys.Run → Prop)
    (act : Capability → pairContract.toCapabilityContract.base.Idx → Time → pairSys.Run → Prop) :
    ¬ Valset.WitnessRows pairSys pairProgress pairContract.toCapabilityContract.base
      (Valset.FGObservationBudget pairSys
        ((AsChainShape.dynamicAdapter setupPair pairCfg pairAd).interface pairPolicy)) PB act := by
  intro h
  obtain ⟨i⟩ := pairContract.toCapabilityContract.base.idx_nonempty
  have hfg : (2 : Time) ≤ (pairContract.toCapabilityContract.base.params.fgDelay : Time) * 2 := by
    change (2 : Time) ≤ ((⟨4 * 2 - 6, _⟩ : ℕ+) : Time) * 2
    norm_num
  obtain ⟨r, ⟨hw, -, -⟩, ⟨-, hh, -, -⟩, hb, -⟩ :=
    h.healthy .final i 2 2 0 (by norm_num) (by norm_num) hfg le_rfl
  exact pair_no_budgeted_healthy r hw hh (by rw [max_self]; exact hw.1.horizon_nonneg) hb

/-- **The budgeted activity clause fails at the skewed pair class.** -/
theorem pair_not_dynamicActive :
    ¬ Valset.DynamicActive Goldilocks.AsChainShape.schema
      ((AsChainShape.dynamicAdapter setupPair pairCfg pairAd).shape pairPolicy)
      ((AsChainShape.dynamicAdapter setupPair pairCfg pairAd).interface pairPolicy)
      pairContract.toCapabilityContract.base :=
  fun h => pair_not_witnessRows _ _ h.rows

/-- **`WitnessRowsAll` is false**: the skewed flat class with the fixed vote pair on five
validators meets every dynamic premise with room, and has no budgeted healthy witness. -/
theorem not_witnessRowsAll : ¬ WitnessRowsAll := fun h =>
  pair_not_dynamicActive (h setupPair assumptionsPair (Fin 5) pairCfg pairAd pairContract
    pair_premises pair_room pairPolicy rfl)

/-- The dynamic headline also fails at this class through its realizability field alone,
independently of its same-run change field. -/
theorem pair_not_dynamicGoldilocksCorrectAt :
    ¬ DynamicGoldilocksCorrectAt setupPair assumptionsPair (Fin 5) pairCfg pairAd pairContract :=
  fun h => pair_not_witnessRows _ _ ((h.2.2 pairPolicy rfl).realizable pair_room)

end
end Consensus.Goldilocks.Dynasty.Test.WitnessRows

end
