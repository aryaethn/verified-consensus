module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Accountability
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Accountability

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

/-- Conflicting non-timeout target votes at one height are stock E2 evidence.
No finality vote or stronger timeout slashing rule is used. -/
theorem evidenceAt_of_target_target {n : Nat} {c d : List (FGBlock n)}
    {j x y : Nat} {v : Fin n} {a b : FG.Att n}
    (ha : a ∈ c.flatMap (·.atts)) (hb : b ∈ d.flatMap (·.atts))
    (hav : a.val = v) (hbv : b.val = v)
    (hah : a.h = j) (hbh : b.h = j)
    (hat : a.timeout = false) (hbt : b.timeout = false)
    (haT : a.T = x) (hbT : b.T = y) (hne : x ≠ y) : EvidenceAt c d j v := by
  have he : FG.e2 a b := ⟨hah.trans hbh.symm, hat, hbt, by simpa only [haT, hbT] using hne⟩
  exact ⟨a, ha, b, hb, hav, hbv,
    ⟨hav.trans hbv.symm, Or.inr (Or.inr he)⟩, Or.inr (Or.inr ⟨he, hah⟩)⟩

/-- At a shared captured snapshot, conflicting target certificates carry the
same integer accountability margin as finality-versus-crossing certificates. -/
theorem badAt_of_shared_snapshot_targets (gp : FGParams) {c d : List (FGBlock gp.n)}
    {j x y : Nat} {a b : Cfg gp.n gp.registry.App} {qa qb : Finset (Fin gp.n)}
    {cc cd : List (FGBlock gp.n)} {p : Snapshot (Fin gp.n)}
    (hc : CountedAt gp c j a qa cc) (hd : CountedAt gp d j b qb cd)
    (nc : ¬ cc.IsPrefix d) (nd : ¬ cd.IsPrefix c)
    (ua : Uses a p) (ub : Uses b p) (pc : Captured gp c p) (pd : Captured gp d p)
    (ne : x ≠ y)
    (sa : ∀ v ∈ qa, ∃ att ∈ c.flatMap (·.atts),
      att.val = v ∧ att.h = j ∧ att.timeout = false ∧ att.T = x)
    (sb : ∀ v ∈ qb, ∃ att ∈ d.flatMap (·.atts),
      att.val = v ∧ att.h = j ∧ att.timeout = false ∧ att.T = y) :
    BadAt gp c d j := by
  have hqa := dualQuorum_uses (countedAt_snapshots gp hc).2.2.2.2 ua
  have hqb := dualQuorum_uses (countedAt_snapshots gp hd).2.2.2.2 ub
  apply (badAt_iff gp c d j).mpr
  refine ⟨a, b, p, p, qa, qb, qa ∩ qb, cc, cd, hc, hd, nc, nd, ua, ub, pc, pd,
    rfl, hqa.1, Finset.Subset.refl _, ?_, quorum_intersection p qa qb hqa hqb⟩
  intro v hv
  obtain ⟨att, hat, hav, hah, hant, haT⟩ := sa v (Finset.mem_inter.mp hv).1
  obtain ⟨bt, hbt, hbv, hbh, hbnt, hbT⟩ := sb v (Finset.mem_inter.mp hv).2
  exact evidenceAt_of_target_target hat hbt hav hbv hah hbh hant hbnt haT hbT ne

/-- Actual counted certificates on bounded honest-held chains use a common
snapshot under the observation budget. Both tip bounds are retained because
the dynasty ordering determines which orientation of the accessor is used. -/
theorem compat_of_budget {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Shape.Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (u v : V) (i k : Nat)
    (hi : i ≤ run.2.events.length) (hk : k ≤ run.2.events.length)
    (hv : run.2.ExecutionValid)
    (hu : run.2.point.HonestAt u (run.2.cutTime i))
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    : let gp : FGParams := { (S.params (Model.pubOf run.1) hn).toParams.fg with
        registry := policyRegistry (P _).toFGPolicy }
    ∀ {c d : List (FGBlock gp.n)} {sc td : ChainState gp.n gp.registry.App}
    {j : Nat} {a b : Cfg gp.n gp.registry.App} {qa qb : Finset (Fin gp.n)} {cc cd}
    (_hc : replay gp c = some sc) (_hd : replay gp d = some td)
    (_ha : OuterAuthenticated gp c d)
    (_countC : CountedAt gp c j a qa cc) (_countD : CountedAt gp d j b qb cd)
    (_tipC : j < sc.h) (_tipD : j < td.h)
    (_heldC : ∀ block ∈ c, ∃ B ∈
      (Simulation.stateAt S (fun n => (P n).toFGPolicy) run.2 hn u i).fg.tree,
      Store.blockView AsChainShape.encodeAC B = block)
    (_heldD : ∀ block ∈ d, ∃ B ∈
      (Simulation.stateAt S (fun n => (P n).toFGPolicy) run.2 hn v k).fg.tree,
      Store.blockView AsChainShape.encodeAC B = block),
    ∃ p, Uses a p ∧ Uses b p := by
  intro gp c d sc td j a b qa qb cc cd hc hd ha countC countD tipC tipD heldC heldD
  have no : ∀ l, ¬ BadAt _ c d l := fun l =>
    held_badAt_excluded S P run hn u v i k hi hk hv hu hb ha.1 heldC heldD
  by_cases order : b.dynasty ≤ a.dynasty
  · obtain ⟨p, ua, ub, _, _⟩ := common_snapshot_of_countedAt _ hc hd ha countC countD
      tipD (by rintro ⟨l, _, _, bad⟩; exact no l bad) order
    exact ⟨p, ua, ub⟩
  · obtain ⟨p, ub, ua, _, _⟩ := common_snapshot_of_countedAt _ hd hc
      (outerAuthenticated_symm _ ha) countD countC tipC
      (by rintro ⟨l, _, _, bad⟩; exact no l (badAt_symm _ bad)) (by omega)
    exact ⟨p, ua, ub⟩

end Consensus.Goldilocks.Dynasty
end
