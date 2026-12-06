module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Targets

public section
namespace Consensus.Goldilocks.Dynasty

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

end Consensus.Goldilocks.Dynasty
end
