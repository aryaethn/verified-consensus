module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry

public section

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload)

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

private theorem confirmed_below_record {y : Fin sp.n} {i : Nat}
    (hΦ : FrameOK (Node.frame (tr.state y i))) (u : Time) :
    let frame := Node.frame (tr.state y i)
    let R := (AC.lookup frame (tr.state y i).ac.latestConfirmed).getD frame.F
    R ∈ frame.tree →
      (goldilocksNode sp).confirmed (tr.state y i).ac frame u ∈ frame.tree ∧
        frame.Anc ((goldilocksNode sp).confirmed (tr.state y i).ac frame u) R := by
  intro frame R hR
  have read : ∀ X, X = (AC.deepest frame
      {X | X ∈ frame.tree ∧ frame.Anc X R ∧
        frame.Anc X (AC.acHead sp (tr.state y i).ac frame u)}).getD frame.F →
      X ∈ frame.tree ∧ frame.Anc X R := by
    rintro X rfl
    rcases hd : AC.deepest frame _ with _ | D
    · exact ⟨hΦ.rooted.1, hΦ.rooted.2 _ hR⟩
    · obtain ⟨⟨hDt, hDC, -⟩, -⟩ := AC.deepest_mem hd
      exact ⟨hDt, hDC⟩
  exact read _ rfl

/-- Confirmed-read provenance uses only bounded held geometry and the record
and cache arms of the invariant, independently of the execution law. -/
theorem confirmed_read_on_chain_at {b : Time}
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hinv : SleepyInvariantUpTo tr H b)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t)
    (hi : ∀ k < i, tr.time k ≤ t) (htb : t ≤ b) (hy : y ∈ H t) (u : Time) :
    (goldilocksNode sp).confirmed (tr.state y i).ac (Node.frame (tr.state y i)) u ∈
        tr.HonestBlocksAt H ∧
      OnOriginChainWithin tr H
        ((goldilocksNode sp).confirmed (tr.state y i).ac (Node.frame (tr.state y i)) u) b := by
  have hΦ := store.frameOK y i t ht htb hi hy
  have sub : (Node.frame (tr.state y i)).tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨y, i, t, ht, hi, hy, hX.1⟩
  have hrecord : (AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed).getD
        (Node.frame (tr.state y i)).F ∈ (Node.frame (tr.state y i)).tree ∧
      OnOriginChainWithin tr H ((AC.lookup (Node.frame (tr.state y i))
        (tr.state y i).ac.latestConfirmed).getD (Node.frame (tr.state y i)).F) b := by
    rcases hl : AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed with
      _ | R
    · exact ⟨hΦ.rooted.1, (hinv.caches y i t ht hi htb hy).1⟩
    · obtain ⟨hR, hRr⟩ := AC.lookup_eq_some hl
      obtain ⟨C, hC, hCr, hgo⟩ := hinv.record y i t ht hi htb hy
      obtain rfl : R = C := hU.1 (sub hR) ⟨y, i, t, ht, hi, hy, hC⟩
        (hRr.trans hCr.symm)
      exact ⟨hR, onOriginChainWithin_iff.2
        (hgo.imp_right fun ⟨s, hs⟩ => ⟨R, s, hs, .refl⟩)⟩
  have read := confirmed_below_record hΦ u hrecord.1
  have hg := store.genesis y i t ht htb hi hy
  exact ⟨sub read.1, onOriginChainWithin_of_anc hU
    ⟨y, i, t, ht, hi, hy, hg.1⟩ (sub read.1) (read.2.mono sub) hrecord.2⟩

/-- Two native or stock reads compare using their own bounded observations;
no common later-honest snapshot is required. -/
theorem read_compatible_at {b : Time}
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hinv : SleepyInvariantUpTo tr H b)
    {y y' : Fin sp.n} {i i' : Nat} {t t' : Time}
    (ht : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (htb : t ≤ b) (hy : y ∈ H t)
    (ht' : 0 ≤ t') (hi' : ∀ k < i', tr.time k ≤ t') (htb' : t' ≤ b) (hy' : y' ∈ H t')
    (u u' : Time) :
    Compatible (tr.HonestBlocksAt H)
      ((goldilocksNode sp).confirmed (tr.state y i).ac (Node.frame (tr.state y i)) u)
      ((goldilocksNode sp).confirmed (tr.state y' i').ac (Node.frame (tr.state y' i')) u') := by
  obtain ⟨hB, hc⟩ := confirmed_read_on_chain_at hU store hinv ht hi htb hy u
  obtain ⟨hB', hc'⟩ := confirmed_read_on_chain_at hU store hinv ht' hi' htb' hy' u'
  have hgen {z : Fin sp.n} {j : Nat} {d : Time} (hd : 0 ≤ d)
      (hj : ∀ k < j, tr.time k ≤ d) (hdb : d ≤ b) (hz : z ∈ H d) (v : Time) :
      Anc (tr.HonestBlocksAt H) (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload)
        ((goldilocksNode sp).confirmed (tr.state z j).ac (Node.frame (tr.state z j)) v) := by
    have hΦ := store.frameOK z j d hd hdb hj hz
    have hrecord : (AC.lookup (Node.frame (tr.state z j)) (tr.state z j).ac.latestConfirmed).getD
        (Node.frame (tr.state z j)).F ∈ (Node.frame (tr.state z j)).tree := by
      cases hl : AC.lookup (Node.frame (tr.state z j)) (tr.state z j).ac.latestConfirmed with
      | none => exact hΦ.rooted.1
      | some R => exact (AC.lookup_eq_some hl).1
    exact ((store.genesis z j d hd hdb hj hz).2.2.2.2 _
      (confirmed_below_record hΦ v hrecord).1.1).mono (fun X hX => ⟨z, j, d, hd, hj, hz, hX⟩)
  exact chain_compatible hU hinv.origins_compatible hB hB'
    ⟨y, i, t, ht, hi, hy, (store.genesis y i t ht htb hi hy).1⟩
    (hgen ht hi htb hy u) (hgen ht' hi' htb' hy' u')
    (onOriginChainWithin_iff.1 hc) (onOriginChainWithin_iff.1 hc')

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
