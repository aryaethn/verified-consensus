module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Viability
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SourceLabels
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.CommitteeBounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Frontier
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Service

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

section Native

variable {V : Type} [Fintype V] [DecidableEq V]
  (S : Setup) (P : ∀ n, PolicyConfig n)
  (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
  (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
  (hcol : ¬ run.2.HashCollision)
  (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
  (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)

include hv hcol hobs hb

/-- Native primitive and committee facts close the sleepy invariant while
retaining the independent service and committee-bound suppliers. -/
theorem sleepy_invariant_of_native
    {ΔF : Time}
    (hsync : Compose.Growing.SleepyServiceBefore
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) ΔF run.2.horizon)
    (hBK : Compose.Growing.CommitteeBoundsFrom
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      (voteK S (fun n => (P n).toFGPolicy) run.2) 0 run.2.horizon) :
    Compose.Growing.SleepyInvariantUpTo
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon := by
  exact native_sleepy_invariant_at S P run hn hv hb _ _ _ _
    (native_sleepy_facts S P run hn hv hcol hobs)
    (native_committeeFacts S (fun n => (P n).toFGPolicy) run.2 hn hv hcol) hsync hBK

/-- Native synchrony and committee participation close both service and slot
bounds on the original projected history. -/
theorem sleepy_invariant_of_native_regime
    (hnet : run.2.log.PSync run.2.point 0)
    {θ : ℚ} {c W : Time} (hθ : 1 / 2 ≤ θ)
    (hc : 8 * (S.params (Model.pubOf run.1) hn).Δ ≤ c + 1)
    (hW : 5 * (S.params (Model.pubOf run.1) hn).Δ ≤ W)
    (hsl : run.2.point.CommitteeSleepyOn
      (fun t => (run.2.sel (S.vote.voteRole
        ((S.params (Model.pubOf run.1) hn).slot t))).map run.2.key.toEmbedding)
      θ 0 c W 0 run.2.horizon) :
    Compose.Growing.SleepyInvariantUpTo
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon := by
  exact sleepy_invariant_of_native S P run hn hv hcol hobs hb
    (native_sleepyServiceBefore S (fun n => (P n).toFGPolicy) run.2 hn hv hcol hnet)
    (native_sleepy_committee_bounds S (fun n => (P n).toFGPolicy) run.2 hn hv hcol
      hθ hc hW hsl)

/-- Full held-read viability consumes the native primitive producer. -/
theorem held_origin_viable_read_of_native :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ {y i t}, 0 ≤ t → t ≤ run.2.horizon →
      (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    ∀ {B}, (∀ C s, Compose.Growing.OriginBefore tr H C s i →
      Compatible (tr.HonestBlocksAt H) B C) →
      B ∈ (Goldilocks.Node.frame (tr.state y i)).tree →
      (Goldilocks.Node.frame (tr.state y i)).Anc B (Goldilocks.Node.frame (tr.state y i)).F ∨
        B ∈ (Goldilocks.Node.frame (tr.state y i)).viableTree
          (Goldilocks.Node.frame (tr.state y i)).tree := by
  intro tr H y i t ht htb hi hy B hBc hBt
  exact native_held_origin_viable_read S P run hn hv hb _ _ _ _ _
    (native_sleepy_facts S P run hn hv hcol hobs) ht htb hi hy hBc hBt

/-- The native five-arm assembly needs only the two frontier induction outputs. -/
theorem sleepy_invariant_of_native_frontier :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    (∀ C s C' s', Compose.Growing.OriginWithin tr H C s run.2.horizon →
      Compose.Growing.OriginWithin tr H C' s' run.2.horizon →
      Compatible (tr.HonestBlocksAt H) C C') →
    (∀ C s, Compose.Growing.OriginWithin tr H C s run.2.horizon →
      ∀ y i e, Compose.Growing.HVoteAt tr H y i e → tr.time i ≤ run.2.horizon →
        s < e.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e.msg C) →
    Compose.Growing.SleepyInvariantUpTo tr H run.2.horizon := by
  intro tr H hcomp hvote
  exact native_sleepy_invariant_of_frontier S P run hn hv hb _ _ _ _ _
    (native_sleepy_facts S P run hn hv hcol hobs) hcomp hvote

/-- A crossing row retains its actual bounded signer source without a Facts premise. -/
theorem crossing_source_of_native :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ {y i t}, 0 ≤ t → t ≤ run.2.horizon →
      (∀ q < i, tr.time q ≤ t) → y ∈ H t →
    ∀ {E W}, W ∈ (tr.state y i).fg.tree → (tr.state y i).fg.Anc E W →
      ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ W.root).h →
      ∃ (a : FG.Att (Fintype.card V)), ∃ k D, a.val ∈ H t ∧ k < i ∧
        D ∈ (tr.state a.val k).fg.tree ∧
        ((tr.state a.val k).fg.σ D.root).Th = ((tr.state y i).fg.σ E.root).Th ∧
        (D.root = (S.params (Model.pubOf run.1) hn).genesisRoot ∨
          ∃ C s, Compose.Growing.OriginBefore tr H C s i ∧
            Anc (tr.HonestBlocksAt H) D C) := by
  intro tr H y i t ht htb hi hy E W hW hEW hlt
  exact native_crossing_source S P run hn hv hb _ _ _ _ _
    (native_sleepy_facts S P run hn hv hcol hobs) ht htb hi hy hW hEW hlt

omit hb in
/-- The native justified cache is genesis or retains a bounded actual source. -/
theorem justified_source_of_native :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ {y i t}, 0 ≤ t → t ≤ run.2.horizon →
      (∀ q < i, tr.time q ≤ t) → y ∈ H t →
      (tr.state y i).fg.J.root = (S.params (Model.pubOf run.1) hn).genesisRoot ∨
      ∃ (a : FG.Att (Fintype.card V)), ∃ k D, a.val ∈ H t ∧ k < i ∧
        D ∈ (tr.state a.val k).fg.tree ∧
        ((tr.state a.val k).fg.σ D.root).Th = (tr.state y i).fg.J.root ∧
        (D.root = (S.params (Model.pubOf run.1) hn).genesisRoot ∨
          ∃ C s, Compose.Growing.OriginBefore tr H C s i ∧
            Anc (tr.HonestBlocksAt H) D C) := by
  intro tr H y i t ht htb hi hy
  exact native_justified_source S P run hn _ _ _ _ _
    (native_sleepy_facts S P run hn hv hcol hobs) ht htb hi hy

omit hb in
/-- Native vote rows retain their historical source and its original slot bound. -/
theorem vote_row_source_of_native
    (K : AC.CommitteeDict (Fintype.card V)) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    Compose.Growing.CommitteeFacts tr H K →
    (∀ (s : Nat) (d : Time), 0 ≤ s → (S.params (Model.pubOf run.1) hn).ts s ≤ d →
      d ≤ run.2.horizon →
      d ≤ (S.params (Model.pubOf run.1) hn).ts s + 2 * (S.params (Model.pubOf run.1) hn).Δ →
      2 * (K.committee s ∩ (H d)ᶜ).ncard < (K.committee s).ncard) →
    ∀ {y i s ℓ e}, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ℓ e →
      e.msg.slot = s + 1 → tr.time i ≤ run.2.horizon →
    ∀ {X}, X ∈ (tr.state y i).fg.tree → ∀ {a : FG.Att (Fintype.card V)},
      a ∈ X.fgPayload → a.val ∈ H (tr.time i) →
      ∃ k < i, ∃ D E', D ∈ (tr.state a.val k).fg.tree ∧
        E' ∈ (tr.state a.val k).fg.tree ∧ E'.root = a.T ∧
        (tr.state a.val k).fg.Anc E' D ∧
        ((tr.state a.val k).fg.σ E'.root).h = ((tr.state a.val k).fg.σ D.root).h ∧
        ((tr.state a.val k).fg.σ D.root).Th = a.T ∧
        (D.root = (S.params (Model.pubOf run.1) hn).genesisRoot ∨
          ∃ C j, Compose.Growing.OriginBefore tr H C j i ∧ j ≤ s ∧
            Anc (tr.HonestBlocksAt H) D C) := by
  intro tr H hKB hBK
  exact native_vote_row_source S (fun n => (P n).toFGPolicy) run.2 hn hv _ _ _ _ _ _
    (native_sleepy_facts S P run hn hv hcol hobs) K hKB hBK

omit hb in
/-- Native vote-frame sources use the native primitive producer, not assumed Facts. -/
theorem vote_frame_sources_of_native
    (K : AC.CommitteeDict (Fintype.card V)) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    Compose.Growing.CommitteeFacts tr H K →
    (∀ (s : Nat) (d : Time), 0 ≤ s → (S.params (Model.pubOf run.1) hn).ts s ≤ d →
      d ≤ run.2.horizon →
      d ≤ (S.params (Model.pubOf run.1) hn).ts s + 2 * (S.params (Model.pubOf run.1) hn).Δ →
      2 * (K.committee s ∩ (H d)ᶜ).ncard < (K.committee s).ncard) →
    ∀ {y i s ℓ e}, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ℓ e →
      e.msg.slot = s + 1 → tr.time i ≤ run.2.horizon →
    ∀ Z ∈ (tr.state y i).fg.tree, ∀ a ∈ Z.fgPayload, a.val ∈ H (tr.time i) →
    ∀ B ∈ (tr.state y i).fg.tree, B.root = a.T →
      ∃ D ∈ tr.HonestBlocksAt H, Anc (tr.HonestBlocksAt H) B D ∧
        (D.root = (S.params (Model.pubOf run.1) hn).genesisRoot ∨
          ∃ C j, Compose.Growing.OriginBefore tr H C j i ∧ j ≤ s ∧
            Anc (tr.HonestBlocksAt H) D C) := by
  intro tr H hKB hBK
  exact native_vote_frame_sources S (fun n => (P n).toFGPolicy) run.2 hn hv _ _ _ _ _ _
    (native_sleepy_facts S P run hn hv hcol hobs) K hKB hBK

end Native

end Consensus.Goldilocks.Dynasty
end
