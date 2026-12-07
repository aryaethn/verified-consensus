module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Healed

public section

namespace Consensus.Goldilocks.Compose.Growing

/-- High held rows inherit member provenance by following strictly earlier
cache rows. Source transport is independent of source classification. -/
theorem high_row_member_of_sources
    {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {g d : Time} {rL rO h₀ : Nat}
    (held_sign : ∀ y i, (∀ q < i, tr.time q ≤ d) → y ∈ H d →
      ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload, a.val ∈ H d →
      ∃ m < i, tr.AcceptAt y m X ∧ ∃ k < m, tr.SignAt a.val k a) :
    let Src := fun v k root D => ∃ q ≤ k, D ∈ (tr.state v q).fg.tree ∧
      ((tr.state v q).fg.σ D.root).Th = root
    let Mem := fun k D => ∃ c < k, ∃ C l O OV,
      HealedOrigin tr H g rL rO C l (tr.time c) ∧
      (∃ z, z ∈ H d ∧ z ∈ H (tr.time c) ∧
        (AC.ResultAt tr.projAC z c l O OV ∨ AC.OptimisticLockAt tr.projAC z c l O OV)) ∧
      Anc (tr.HonestBlocksAt H) D C ∧ Anc (tr.HonestBlocksAt H) C O
    (∀ v k a, v = a.val → v ∈ H d → tr.time k ≤ d → tr.SignAt v k a → h₀ ≤ a.h →
      ∃ D, Src v k a.T D ∧ (Mem k D ∨ ∃ j < k,
        ∃ Z ∈ (tr.state v j).fg.tree, ∃ b ∈ Z.fgPayload,
          b.val ∈ H d ∧ b.T = D.root ∧ h₀ ≤ b.h)) →
    (∀ v k a D j Z b k' D', v ∈ H d → tr.time k ≤ d →
      tr.SignAt v k a → Src v k a.T D → j < k →
      Z ∈ (tr.state v j).fg.tree → b ∈ Z.fgPayload → b.val ∈ H d →
      b.T = D.root → k' < j → Src b.val k' b.T D' →
      Anc (tr.HonestBlocksAt H) D D') →
    ∀ y i, (∀ q < i, tr.time q ≤ d) → y ∈ H d →
      ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload, a.val ∈ H d → h₀ ≤ a.h →
      ∃ m < i, tr.AcceptAt y m X ∧ ∃ k < m, tr.SignAt a.val k a ∧
        ∃ D, Src a.val k a.T D ∧ Mem k D := by
  intro Src Mem classify source_link y i
  induction i using Nat.strong_induction_on generalizing y with
  | h i ih =>
    intro hi hy X hX a ha hav hah
    obtain ⟨m, hmi, hA, k, hkm, hS⟩ := held_sign y i hi hy X hX a ha hav
    have hkd := hi k (hkm.trans hmi)
    obtain ⟨D, hD, direct | ⟨j, hjk, Z, hZ, b, hb, hbv, hbT, hbh⟩⟩ :=
      classify a.val k a rfl hav hkd hS hah
    · exact ⟨m, hmi, hA, k, hkm, hS, D, hD, direct⟩
    · obtain ⟨m', hm'j, _, k', hk'm', _, D', hD', c, hck', C, l, O, OV,
          hC, hO, hD'C, hCO⟩ :=
        ih j (by omega) a.val (fun q hq => hi q (by omega)) hav Z hZ b hb hbv hbh
      have hDD' := source_link a.val k a D j Z b k' D' hav hkd hS hD hjk
        hZ hb hbv hbT (hk'm'.trans hm'j) hD'
      exact ⟨m, hmi, hA, k, hkm, hS, D, hD,
        c, by omega, C, l, O, OV, hC, hO, hDD'.trans hD'C, hCO⟩

end Consensus.Goldilocks.Compose.Growing

end
