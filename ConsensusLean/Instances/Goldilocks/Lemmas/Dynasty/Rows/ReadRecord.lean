module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadRecord
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTickPrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Joined
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls

public section

/-! # Native whole-record read equality -/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Native event ordering supplies the first-call premise of selected read
equality. Only the unchanged per-lookup record sources remain semantic inputs. -/
theorem projectedTrace_read_eq_record_of_current_votes_at
    (hv : rho.ExecutionValid)
    {H : Time → Set (Fin (Fintype.card V))} {horizon : Time}
    {proposer : Nat → Fin (Fintype.card V)}
    {dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))}
    {law : OnBlockLaw (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    {ini : Fin (Fintype.card V) → (goldilocksNode (S.params (pubOf E) hn)).State}
    {ownOrigin : Fin (Fintype.card V) → Nat →
      AC.Blk (Fintype.card V) (List (FG.Att (Fintype.card V))) → Prop}
    (G : Generic.HeldStoreGeometry horizon (projectedTrace S epochOf rho hn) H)
    (hrun : Growing.LocalRunWith law
      (Simulation.nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg)
      proposer dg H (fun v => v.val) (projectedTrace S epochOf rho hn) ini ownOrigin)
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC H
      ((projectedTrace S epochOf rho hn).HonestBlocksAt H) ini)
    {y : Fin (Fintype.card V)} {i : Nat} {t a : Time}
    (ht0 : 0 ≤ t) (htb : t ≤ horizon) (hy : y ∈ H t)
    (hrp : Regimes.ReadPoint (projectedTrace S epochOf rho hn) i t)
    (hw : (projectedTrace S epochOf rho hn).awake y t)
    (hj : (projectedTrace S epochOf rho hn).JoinedAt y t)
    (hsync : SyncACWindowBefore (H t)
      (((projectedTrace S epochOf rho hn).upTo t).HonestBlocks (H t)) a t
      ((projectedTrace S epochOf rho hn).projAC.upTo t))
    (hcatch : CatchACWindowBefore ((projectedTrace S epochOf rho hn).projAC.upTo t) (H t)
      (((projectedTrace S epochOf rho hn).upTo t).HonestBlocks (H t)) a
      (2 * (S.params (pubOf E) hn).Δ) t)
    {L : Nat} (hL : (L : Int) =
      (AC.latestView (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).state y i).ac
        (Node.frame ((projectedTrace S epochOf rho hn).state y i)) t).2)
    (ha : a ≤ (S.params (pubOf E) hn).ts L)
    (hrecord : ∀ R, AC.lookup (Node.frame ((projectedTrace S epochOf rho hn).state y i))
        ((projectedTrace S epochOf rho hn).state y i).ac.latestConfirmed = some R →
      (∀ X ∈ AC.liveLockBlocks (S.params (pubOf E) hn)
          ((projectedTrace S epochOf rho hn).state y i).ac.locks
          (Node.frame ((projectedTrace S epochOf rho hn).state y i)) t ∪
          {(Node.frame ((projectedTrace S epochOf rho hn).state y i)).F},
        Goldilocks.Compatible (Node.frame ((projectedTrace S epochOf rho hn).state y i)).tree X R) ∧
      ((Node.frame ((projectedTrace S epochOf rho hn).state y i)).Anc R
          (AC.getAnchor (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).state y i).ac
            (Node.frame ((projectedTrace S epochOf rho hn).state y i)) t) ∨
        (R ∈ (Node.frame ((projectedTrace S epochOf rho hn).state y i)).viableTree
            (Node.frame ((projectedTrace S epochOf rho hn).state y i)).tree ∧
          ∀ z q e, Compose.Growing.HVoteAt (projectedTrace S epochOf rho hn) H z q e →
            (projectedTrace S epochOf rho hn).time q ≤ t → e.msg.slot = L →
            AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt H) e.msg R)))
    {K : AC.CommitteeDict (Fintype.card V)}
    (hKB : Compose.Growing.CommitteeFacts (projectedTrace S epochOf rho hn) H K)
    (hLt : (S.params (pubOf E) hn).ts L + (S.params (pubOf E) hn).Δ ≤ t)
    (hfb : AC.FaultBoundK K L (projectedTrace S epochOf rho hn).projAC (H t)
      ((S.params (pubOf E) hn).ts L + (S.params (pubOf E) hn).Δ)) :
    Regimes.readAfter (projectedTrace S epochOf rho hn) y i t =
      (AC.lookup (Node.frame ((projectedTrace S epochOf rho hn).state y i))
        ((projectedTrace S epochOf rho hn).state y i).ac.latestConfirmed).getD
          ((projectedTrace S epochOf rho hn).state y i).fg.F := by
  apply Generic.selected_read_eq_record_of_current_votes_at G
    (Simulation.projectedTrace_sourceCalls S epochOf rho hn H horizon) hrun
    (Simulation.nativeEventLabels_tickCalendar S epochOf rho hn hv _ proposer dg) hac
    ht0 htb hy hrp hw hj ?_ hsync hcatch hL ha hrecord hKB hLt hfb
  rintro j ⟨x, due, hg⟩
  exact Simulation.projectedTrace_tick_first_call S epochOf rho hn hv proposer dg hg
    ((projectedTrace_joined_iff S epochOf rho hn hv y t).mp hj)

end Consensus.Goldilocks.Dynasty

end
