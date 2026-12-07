module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.RecordSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadRecord
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload)

/-- Whole-record equality from the record's two source arms at the read point,
whichever invariant supplies them. The latest-view count is charged at the
read time and the service windows retain the honest read-prefix universe. -/
theorem read_eq_record_at_with
    {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {b : Time} {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (store : Generic.HeldStoreGeometry b tr H)
    (sources : Generic.SelectedSourceCalls tr H b)
    {y : Fin sp.n} {i : Nat} {t a : Time}
    (ht : 0 ≤ t) (htb : t ≤ b) (hy : y ∈ H t)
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
    (arms : ∀ R, AC.lookup (Node.frame (tr.state y i))
        (tr.state y i).ac.latestConfirmed = some R →
      (∀ X ∈ AC.liveLockBlocks sp (tr.state y i).ac.locks (Node.frame (tr.state y i)) t ∪
          {(Node.frame (tr.state y i)).F},
        Compatible (Node.frame (tr.state y i)).tree X R) ∧
      ((Node.frame (tr.state y i)).Anc R
          (AC.getAnchor sp (tr.state y i).ac (Node.frame (tr.state y i)) t) ∨
        (R ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree ∧
          ∀ z q e, HVoteAt tr H z q e → tr.time q ≤ t → e.msg.slot = L →
            AC.VoteExtends (tr.HonestBlocksAt H) e.msg R)))
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K) {σ₀ : Nat} (hσ₀ : σ₀ ≤ L)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) :
    Regimes.readAfter tr y i t =
      (AC.lookup (Node.frame (tr.state y i))
        (tr.state y i).ac.latestConfirmed).getD (tr.state y i).fg.F := by
  have hwin := (AC.latestView_snd_eq_iff sp ht).mp hL.symm
  have hLt : sp.ts L + sp.Δ ≤ t := by linarith [sp.toParams.hΔ]
  exact Generic.selected_read_eq_record_of_current_votes_at store sources run.toLocalRun
    calendar hac ht htb hy hrp hw hj hfirst hsync hcatch hL ha
    arms
    hKB hLt (hBK.slotK L t hσ₀ hLt htb hwin.2.le)

/-- Whole-record equality uses the invariant's actual record sources, rather
than an additional per-record premise. The latest-view count is charged at the
read time and the service windows retain the honest read-prefix universe. -/
theorem read_eq_record_at
    {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {b : Time} {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (sources : Generic.SelectedSourceCalls tr H b)
    (hinv : SleepyInvariantUpTo tr H b)
    {y : Fin sp.n} {i : Nat} {t a : Time}
    (ht : 0 ≤ t) (htb : t ≤ b) (hy : y ∈ H t)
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
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    Regimes.readAfter tr y i t =
      (AC.lookup (Node.frame (tr.state y i))
        (tr.state y i).ac.latestConfirmed).getD (tr.state y i).fg.F :=
  read_eq_record_at_with run calendar hac store sources ht htb hy hrp hw hj hfirst hsync
    hcatch hL ha (fun _ hR => record_sources_at run hac hU store hinv ht htb hrp.1 hy hL hR)
    hKB (Nat.zero_le L) hBK

/-- Startup reads already equal the effective record: a negative latest label
has no older natural-labelled origin, so the record lies below the anchor. -/
theorem read_eq_record_of_latest_neg_at
    {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {b : Time} {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hinv : SleepyInvariantUpTo tr H b)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (hneg : (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2 < 0) :
    Regimes.readAfter tr y i t =
      (AC.lookup (Node.frame (tr.state y i))
        (tr.state y i).ac.latestConfirmed).getD (tr.state y i).fg.F := by
  have hPhi := store.frameOK y i t ht htb hi hy
  cases hl : AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed with
  | none => exact AC.acConfirmed_eq_F hPhi (AC.lookup_eq_none hl)
  | some R =>
    obtain ⟨_, hs⟩ := record_below_anchor_of_latest_neg_at run hac hU store hinv
      ht htb hi hy hneg hl
    obtain ⟨hR, hr⟩ := AC.lookup_eq_some hl
    exact AC.acConfirmed_eq hPhi hR hr (AC.anc_acHead hPhi hR (Or.inr hs) (Or.inl hs))

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
