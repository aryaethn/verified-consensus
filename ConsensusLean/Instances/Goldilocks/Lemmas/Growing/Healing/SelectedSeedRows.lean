module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Healed

public section

/-! # High signed rows on the selected hand-over seed

Inside quarantine, the actual signing entry is below an earlier high origin.
Its heldness transports to the signing cut without changing the historical
block universe or requiring honesty at the hand-over horizon.
-/

namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {horizon : Time} {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- The seed's signed rows retain the earlier origin cut and the writer's
identity. Observation-time honesty can therefore be retained by consumers. -/
theorem selected_seed_causal_rows_of_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (pairing : Compose.EventPairing labels)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : Growing.ACLocalRun (goldilocksNode sp) H (tr.HonestBlocksAt H) tr.projAC acIni)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (acIni y))
    {g T : Time} {c : Nat}
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (hTb : T ≤ horizon)
    (hquarantine : ∀ k, tr.time k ≤ T →
      Healing.Growing.ResetPremisesUpTo.InQuarantine sp g (tr.time k)) :
    ∀ y k att, y ∈ H (max (Healing.cutZ sp.toParams g) (tr.time k)) →
      tr.SignAt y k att → tr.time k ≤ T → Healing.Growing.HZ tr H g + 1 ≤ att.h →
      ∃ q < k, ∃ C s, Healing.Growing.HighOrigin tr H g y q s C ∧
        ∃ E ∈ (tr.state y q).fg.tree, E.root = att.T ∧
          Anc (tr.HonestBlocksAt H) E C := by
  intro y k att hy hs hkT hh
  obtain ⟨q, hqk, s, C, ho, E, hE, hEr, hEC, _⟩ :=
    selected_high_signed_entry_origin_of_geometry G S pairing hrun hac hini
      hz0 hzb hsnap hy hs (hkT.trans hTb) hh (hquarantine k hkT)
  exact ⟨q, hqk, C, s, ho, E, hE, hEr, hEC⟩

/-- High rows signed during the quarantined seed interval lie below actual
healed members, with their named entries held at the signing cut. -/
theorem selected_seed_rows_of_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (pairing : Compose.EventPairing labels)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : Growing.ACLocalRun (goldilocksNode sp) H (tr.HonestBlocksAt H) tr.projAC acIni)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (acIni y))
    {g T : Time} {c rL rO : Nat}
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (hTb : T ≤ horizon)
    (hquarantine : ∀ k, tr.time k ≤ T →
      Healing.Growing.ResetPremisesUpTo.InQuarantine sp g (tr.time k)) :
    ∀ y k att, y ∈ H (max (Healing.cutZ sp.toParams g) (tr.time k)) →
      tr.SignAt y k att → tr.time k ≤ T → Healing.Growing.HZ tr H g + 1 ≤ att.h →
      ∃ C s, Compose.Growing.HealedOrigin tr H g rL rO C s T ∧
        ∃ E ∈ (tr.state y k).fg.tree, E.root = att.T ∧ Anc (tr.HonestBlocksAt H) E C := by
  intro y k att hy hs hkT hh
  obtain ⟨q, hqk, C, s, ho, E, hE, hEr, hEC⟩ :=
    selected_seed_causal_rows_of_geometry G S pairing hrun hac hini
      hz0 hzb hsnap hTb hquarantine y k att hy hs hkT hh
  exact ⟨C, s, .of_high ((hrun.time_mono hqk.le).trans hkT) ho, E,
    G.tree_mono y k (tr.time k) (hrun.time_nonneg k) (hkT.trans hTb)
      (fun _ h => hrun.time_mono h.le) (hrun.antitone (le_max_right _ _) hy) q hqk.le hE,
    hEr, hEC⟩

end Consensus.Goldilocks.Generic
end
