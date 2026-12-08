module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedQuorum
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Execution
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingRounds

public section

namespace Consensus.Goldilocks.Generic

/-- A seed above the snapshot floor raises a mature later proposal another
height. Reports either expose an already higher parent or supply target-only
rows for its actual selected step. Growth after a higher report is needed only
for reporters in `Hon`: the higher-report witness and the reporters honest at
`d`. No predecessor finality field is needed. -/
theorem selected_seed_height_of_reporters
    {P : Params} {A : NodeAC P} {ι : Type} {K : QuorumFamily ι P.n}
    {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
    (G : HeldStoreGeometry b tr H) (facts : SelectedQuorumFacts K tr H)
    (E : FGExecution P.fg K) {s s' : E.State} {X : E.Block}
    (hstep : E.step s X = some s') {c d : Time} (hcb : c ≤ b)
    (hbudget : facts.LiveBudget (E.index s) d)
    {p : Fin P.n} {k : Nat} {t : Time} {Q Pr : A.Blk} {h : Nat}
    (ht : 0 ≤ t) (htb : t ≤ b) (hk : ∀ q < k, tr.time q ≤ t) (hp : p ∈ H t)
    (hQ : Q ∈ (tr.state p k).fg.tree)
    (hQPr : (tr.state p k).fg.Anc Q Pr)
    (hhigh : h + 1 ≤ ((tr.state p k).fg.σ Q.root).h)
    (hparent : (E.view s).h = ((tr.state p k).fg.σ Pr.root).h)
    (Hon : Fin P.n → Nat → Prop)
    (hlate : ∀ z ∈ H d, ∀ r, tr.time r ≤ c → z ∈ H (tr.time r) → Hon z r)
    (hcover :
      (∀ z ∈ H d, ∃ r R, ReportAt tr z r R ∧ tr.time r ≤ c ∧
        z ∈ H (tr.time r) ∧ R ∈ (tr.state z r).fg.tree ∧
        Anc (tr.HonestBlocksAt H) Q R) ∨
      ∃ z r R, ReportAt tr z r R ∧ tr.time r ≤ c ∧ Hon z r ∧
        R ∈ (tr.state z r).fg.tree ∧ Anc (tr.HonestBlocksAt H) Q R ∧
        ((tr.state z r).fg.σ Q.root).h < ((tr.state z r).fg.σ R.root).h)
    (htime : ∀ r, 0 ≤ tr.time r)
    (hmono : ∀ r, ∀ q < r, tr.time q ≤ tr.time r)
    (hcross : ∀ z r R, ReportAt tr z r R → tr.time r ≤ c → Hon z r →
      R ∈ (tr.state z r).fg.tree → Anc (tr.HonestBlocksAt H) Q R →
      ((tr.state z r).fg.σ Q.root).h < ((tr.state z r).fg.σ R.root).h →
      ((tr.state p k).fg.σ Q.root).h < ((tr.state p k).fg.σ Pr.root).h)
    (hrows : ∀ T ∈ (tr.state p k).fg.tree,
      T.root = ((tr.state p k).fg.σ Q.root).Th → (tr.state p k).fg.Anc T Q →
      ((tr.state p k).fg.σ T.root).h = ((tr.state p k).fg.σ Q.root).h →
      ((tr.state p k).fg.σ T.root).Th = T.root →
      ((tr.state p k).fg.σ Pr.root).h = ((tr.state p k).fg.σ Q.root).h →
      ∀ z ∈ H d, ∀ r R, ReportAt tr z r R → tr.time r ≤ c → z ∈ H (tr.time r) →
      R ∈ (tr.state z r).fg.tree → Anc (tr.HonestBlocksAt H) T R →
      ((tr.state z r).fg.σ R.root).h = ((tr.state p k).fg.σ T.root).h →
      z ∈ (E.view s).prog ∨ ∃ a ∈ (E.block X).atts,
        a.val = z ∧ a.h = (E.view s).h ∧ a.T = (E.view s).Th)
    (hage : ((tr.state p k).fg.σ Pr.root).h = ((tr.state p k).fg.σ Q.root).h →
      (E.view s).ThSlot + P.fg.δt ≤ (E.block X).slot) :
    h + 2 ≤ (E.view s').h := by
  have hle := (G.height p k t ht htb hk hp Q Pr hQPr).1
  apply Nat.le_trans (m := ((tr.state p k).fg.σ Q.root).h + 1) (by omega)
  apply round_cross_at_with facts E hstep hbudget (hparent ▸ hle) ?_ ?_
  · intro he z hz
    have heq : ((tr.state p k).fg.σ Pr.root).h = ((tr.state p k).fg.σ Q.root).h :=
      hparent.symm.trans he.symm
    have reportHeight z r R (hrb : tr.time r ≤ c) (hzr : z ∈ H (tr.time r))
        (hR : R ∈ (tr.state z r).fg.tree) (hQR : Anc (tr.HonestBlocksAt H) Q R) :
        ((tr.state p k).fg.σ Q.root).h ≤ ((tr.state z r).fg.σ R.root).h := by
      have ha := G.lift_anc z r (tr.time r) (htime r) (hrb.trans hcb) (hmono r) hzr Q R hQR hR
      have hQr : Q ∈ (tr.state z r).fg.tree := by
        by_cases he : Q = R
        · exact he ▸ hR
        · exact (Anc.mem ha he).1
      have shared := G.shared_state p k t z r (tr.time r) ht htb hk hp
        (htime r) (hrb.trans hcb) (hmono r) hzr Q hQ hQr
      rw [congrArg FG.ChainState.h shared]
      exact (G.height z r (tr.time r) (htime r) (hrb.trans hcb) (hmono r) hzr Q R ha).1
    have noCross z r R (hr : ReportAt tr z r R) (hrb : tr.time r ≤ c)
        (hzr : Hon z r) (hR : R ∈ (tr.state z r).fg.tree)
        (hQR : Anc (tr.HonestBlocksAt H) Q R)
        (hlt : ((tr.state z r).fg.σ Q.root).h < ((tr.state z r).fg.σ R.root).h) : False := by
      have := hcross z r R hr hrb hzr hR hQR hlt
      omega
    rcases hcover with hall | ⟨z, r, R, hr, hrb, hzr, hR, hQR, hlt⟩
    · obtain ⟨r, R, hr, hrb, hzr, hR, hQR⟩ := hall z hz
      obtain ⟨⟨T, hT, hTr, hTQ, hTh, hTe⟩, _⟩ := G.entry p k t ht htb hk hp Q hQ
      have hsub : (tr.state p k).fg.tree ⊆ tr.HonestBlocksAt H :=
        fun W hW => ⟨p, k, t, ht, hk, hp, hW⟩
      have hTR : Anc (tr.HonestBlocksAt H) T R :=
        (hTQ.mono hsub).trans hQR
      apply hrows T hT hTr hTQ hTh (hTe.trans hTr.symm) heq z hz r R hr hrb hzr hR hTR
      have ha := G.lift_anc z r (tr.time r) (htime r) (hrb.trans hcb) (hmono r) hzr Q R hQR hR
      have hQr : Q ∈ (tr.state z r).fg.tree := by
        by_cases he : Q = R
        · exact he ▸ hR
        · exact (Anc.mem ha he).1
      have shared := G.shared_state p k t z r (tr.time r) ht htb hk hp
        (htime r) (hrb.trans hcb) (hmono r) hzr Q hQ hQr
      have lower := reportHeight z r R hrb hzr hR hQR
      have upper : ((tr.state z r).fg.σ R.root).h ≤ ((tr.state p k).fg.σ Q.root).h := by
        by_contra hn
        apply noCross z r R hr hrb (hlate z hz r hrb hzr) hR hQR
        rw [← congrArg FG.ChainState.h shared]
        omega
      omega
    · exact (noCross z r R hr hrb hzr hR hQR hlt).elim
  · intro he
    exact hage (hparent.symm.trans he.symm)

/-- `selected_seed_height_of_reporters` for reporters honest at their report. -/
theorem selected_seed_height_of_reports
    {P : Params} {A : NodeAC P} {ι : Type} {K : QuorumFamily ι P.n}
    {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
    (G : HeldStoreGeometry b tr H) (facts : SelectedQuorumFacts K tr H)
    (E : FGExecution P.fg K) {s s' : E.State} {X : E.Block}
    (hstep : E.step s X = some s') {c d : Time} (hcb : c ≤ b)
    (hbudget : facts.LiveBudget (E.index s) d)
    {p : Fin P.n} {k : Nat} {t : Time} {Q Pr : A.Blk} {h : Nat}
    (ht : 0 ≤ t) (htb : t ≤ b) (hk : ∀ q < k, tr.time q ≤ t) (hp : p ∈ H t)
    (hQ : Q ∈ (tr.state p k).fg.tree)
    (hQPr : (tr.state p k).fg.Anc Q Pr)
    (hhigh : h + 1 ≤ ((tr.state p k).fg.σ Q.root).h)
    (hparent : (E.view s).h = ((tr.state p k).fg.σ Pr.root).h)
    (hcover :
      (∀ z ∈ H d, ∃ r R, ReportAt tr z r R ∧ tr.time r ≤ c ∧
        z ∈ H (tr.time r) ∧ R ∈ (tr.state z r).fg.tree ∧
        Anc (tr.HonestBlocksAt H) Q R) ∨
      ∃ z r R, ReportAt tr z r R ∧ tr.time r ≤ c ∧ z ∈ H (tr.time r) ∧
        R ∈ (tr.state z r).fg.tree ∧ Anc (tr.HonestBlocksAt H) Q R ∧
        ((tr.state z r).fg.σ Q.root).h < ((tr.state z r).fg.σ R.root).h)
    (htime : ∀ r, 0 ≤ tr.time r)
    (hmono : ∀ r, ∀ q < r, tr.time q ≤ tr.time r)
    (hcross : ∀ z r R, ReportAt tr z r R → tr.time r ≤ c → z ∈ H (tr.time r) →
      R ∈ (tr.state z r).fg.tree → Anc (tr.HonestBlocksAt H) Q R →
      ((tr.state z r).fg.σ Q.root).h < ((tr.state z r).fg.σ R.root).h →
      ((tr.state p k).fg.σ Q.root).h < ((tr.state p k).fg.σ Pr.root).h)
    (hrows : ∀ T ∈ (tr.state p k).fg.tree,
      T.root = ((tr.state p k).fg.σ Q.root).Th → (tr.state p k).fg.Anc T Q →
      ((tr.state p k).fg.σ T.root).h = ((tr.state p k).fg.σ Q.root).h →
      ((tr.state p k).fg.σ T.root).Th = T.root →
      ((tr.state p k).fg.σ Pr.root).h = ((tr.state p k).fg.σ Q.root).h →
      ∀ z ∈ H d, ∀ r R, ReportAt tr z r R → tr.time r ≤ c → z ∈ H (tr.time r) →
      R ∈ (tr.state z r).fg.tree → Anc (tr.HonestBlocksAt H) T R →
      ((tr.state z r).fg.σ R.root).h = ((tr.state p k).fg.σ T.root).h →
      z ∈ (E.view s).prog ∨ ∃ a ∈ (E.block X).atts,
        a.val = z ∧ a.h = (E.view s).h ∧ a.T = (E.view s).Th)
    (hage : ((tr.state p k).fg.σ Pr.root).h = ((tr.state p k).fg.σ Q.root).h →
      (E.view s).ThSlot + P.fg.δt ≤ (E.block X).slot) :
    h + 2 ≤ (E.view s').h :=
  selected_seed_height_of_reporters G facts E hstep hcb hbudget ht htb hk hp hQ hQPr hhigh
    hparent (fun z r => z ∈ H (tr.time r)) (fun _ _ _ _ h => h) hcover
    htime hmono hcross hrows hage

end Consensus.Goldilocks.Generic
end
