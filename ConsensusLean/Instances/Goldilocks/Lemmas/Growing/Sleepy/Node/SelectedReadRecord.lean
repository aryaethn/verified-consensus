module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadSupport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Regimes
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Record
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Head
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Served

public section

/-! # Selected-law whole-record read equality -/

namespace Consensus.Goldilocks.Generic

open AC (ACParams Payload)

/-- Whole-record equality follows from the unchanged per-record source arms.
The selected head's support is proved from actual votes, not assumed. -/
theorem selected_read_eq_record_of_current_votes_at
    {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {horizon : Time} {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (hcal : Compose.TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {i : Nat} {t a : Time}
    (ht0 : 0 ≤ t) (htb : t ≤ horizon) (hy : y ∈ H t)
    (hrp : Regimes.ReadPoint tr i t) (hw : tr.awake y t) (hj : tr.JoinedAt y t)
    (hfirst : ∀ j, tr.TickAtWith labels y j t →
      (∃ ell, tr.projAC.CallAt y j ell ∧ ell.call = .tick ∧ tr.time j = t) ∧
      ∀ q < j, tr.time q = t → ¬ tr.IsCall y q)
    (hsync : SyncACWindowBefore (H t) ((tr.upTo t).HonestBlocks (H t)) a t (tr.projAC.upTo t))
    (hcatch : CatchACWindowBefore (tr.projAC.upTo t) (H t)
      ((tr.upTo t).HonestBlocks (H t)) a (2 * sp.Δ) t)
    {L : Nat} (hL : (L : Int) =
      (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2)
    (ha : a ≤ sp.ts L)
    (hrecord : ∀ R, AC.lookup (Node.frame (tr.state y i))
        (tr.state y i).ac.latestConfirmed = some R →
      (∀ X ∈ AC.liveLockBlocks sp (tr.state y i).ac.locks (Node.frame (tr.state y i)) t ∪
          {(Node.frame (tr.state y i)).F},
        Goldilocks.Compatible (Node.frame (tr.state y i)).tree X R) ∧
      ((Node.frame (tr.state y i)).Anc R
          (AC.getAnchor sp (tr.state y i).ac (Node.frame (tr.state y i)) t) ∨
        (R ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree ∧
          ∀ z q e, Compose.Growing.HVoteAt tr H z q e → tr.time q ≤ t → e.msg.slot = L →
            AC.VoteExtends (tr.HonestBlocksAt H) e.msg R)))
    {K : AC.CommitteeDict sp.n} (hKB : Compose.Growing.CommitteeFacts tr H K)
    (hLt : sp.ts L + sp.Δ ≤ t)
    (hfb : AC.FaultBoundK K L tr.projAC (H t) (sp.ts L + sp.Δ)) :
    Regimes.readAfter tr y i t =
      (AC.lookup (Node.frame (tr.state y i))
        (tr.state y i).ac.latestConfirmed).getD (tr.state y i).fg.F := by
  have hPhi := G.frameOK y i t ht0 htb hrp.1 hy
  cases hl : AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed with
  | none => exact AC.acConfirmed_eq_F hPhi (AC.lookup_eq_none hl)
  | some R =>
    obtain ⟨hR, hRr⟩ := AC.lookup_eq_some hl
    obtain ⟨hcomp, hsource⟩ := hrecord R hl
    have hanchor := Compose.anchor_compatible_of_live_candidates hPhi hcomp
    apply AC.acConfirmed_eq hPhi hR hRr
    apply AC.anc_acHead hPhi hR hanchor
    rcases hsource with hsource | ⟨hviable, hvotes⟩
    · exact Or.inl hsource
    · exact Or.inr ⟨hviable, selected_read_majority_of_target_votes G S hrun hcal hac
        ht0 htb hy hrp.1 hrp.2 hw hj hL hfirst hsync hcatch ha hR hvotes hKB hLt hfb⟩

end Consensus.Goldilocks.Generic

end
