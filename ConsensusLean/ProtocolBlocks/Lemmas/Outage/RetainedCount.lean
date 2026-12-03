module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.CorrectLocal
import ConsensusLean.Lemmas.Tactic.Linarith

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Growing/Sleepy/Node/Layer1Proofs.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks
open Goldilocks.Generic

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- **The retained count over any node's run**: a strict half of the ready validators against the
faults charged at `d` gives fewer faults at `d` than validators honest at `d` and awake and
joined at `t ≤ d`, from antitone honesty and a joining law at `t` (a validator honest at `t` and
awake through the catch-up window before `t` is awake and joined at `t`). -/
theorem retained_count_of_join {A : NodeAC sp.toParams} {tr : RunTrace A}
    {H : Time → Set (Fin sp.n)} (hanti : Antitone H)
    {p : EnvPoint (Fin sp.n)} (hbind : RunPointBinding tr H p)
    {c t d : Time} (htd : t ≤ d)
    (hjoin : ∀ y, y ∈ H t → (∀ u, max 0 (t - c - 1) ≤ u → u ≤ t → tr.awake y u) →
      tr.awake y t ∧ tr.JoinedAt y t)
    (S : Finset (Fin sp.n))
    (h : (1 / 2 : ℚ) * ((((p.retain d).readyAt c t ∩ S).card +
      (p.faultyAt d ∩ S).card : Nat) : ℚ) < ((p.retain d).readyAt c t ∩ S).card) :
    ((S : Set (Fin sp.n)) ∩ (H d)ᶜ).ncard <
      ((S : Set (Fin sp.n)) ∩ {y | y ∈ H d ∧ tr.awake y t ∧ tr.JoinedAt y t}).ncard := by
  classical
  have hlt : (p.faultyAt d ∩ S).card < ((p.retain d).readyAt c t ∩ S).card := by
    have : ((p.faultyAt d ∩ S).card : ℚ) < ((p.retain d).readyAt c t ∩ S).card := by
      push_cast at h
      linarith
    exact_mod_cast this
  have hf : (S : Set (Fin sp.n)) ∩ (H d)ᶜ = ↑(p.faultyAt d ∩ S) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_inter]
    rw [hbind.2.1 y d]
    simp only [EnvPoint.HonestAt, not_not, and_comm]
  rw [hf, Set.ncard_coe_finset]
  apply hlt.trans_le
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard (ht := Set.toFinite _)
  intro y hy
  obtain ⟨hyr, hyS⟩ := Finset.mem_inter.mp hy
  have hyr := (Finset.mem_filter.mp hyr).2
  have hyd : y ∈ H d := (hbind.2.1 y d).mpr hyr.1
  obtain ⟨hw, hj⟩ := hjoin y (hanti htd hyd)
    fun u hu hut => (hbind.2.2.1 y u).mpr (hyr.2 u hu hut)
  exact ⟨hyS, hyd, hw, hj⟩

end Consensus.ProtocolBlocks

end
