module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain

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

/-- Confirmed-read provenance over any family of origins: the confirmed read is below the
effective record, so it is on the family's chain when the record and the finalized block
are. Only bounded held geometry is used, independently of the execution law. -/
theorem confirmed_read_on_chain_with {b : Time}
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {O : (goldilocksNode sp).Blk → Nat → Prop}
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t)
    (hi : ∀ k < i, tr.time k ≤ t) (htb : t ≤ b) (hy : y ∈ H t)
    (hrecord : ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧
      (C.root = sp.genesisRoot ∨ ∃ s, O C s))
    (hF : (tr.state y i).fg.F.root = sp.genesisRoot ∨
      ∃ C s, O C s ∧ Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F C) (u : Time) :
    (goldilocksNode sp).confirmed (tr.state y i).ac (Node.frame (tr.state y i)) u ∈
        tr.HonestBlocksAt H ∧
      (((goldilocksNode sp).confirmed (tr.state y i).ac (Node.frame (tr.state y i)) u).root =
          sp.genesisRoot ∨
        ∃ C s, O C s ∧ Anc (tr.HonestBlocksAt H)
          ((goldilocksNode sp).confirmed (tr.state y i).ac (Node.frame (tr.state y i)) u) C) := by
  have hΦ := store.frameOK y i t ht htb hi hy
  have sub : (Node.frame (tr.state y i)).tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨y, i, t, ht, hi, hy, hX.1⟩
  have hrec : (AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed).getD
        (Node.frame (tr.state y i)).F ∈ (Node.frame (tr.state y i)).tree ∧
      (((AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed).getD
          (Node.frame (tr.state y i)).F).root = sp.genesisRoot ∨
        ∃ C s, O C s ∧ Anc (tr.HonestBlocksAt H) ((AC.lookup (Node.frame (tr.state y i))
          (tr.state y i).ac.latestConfirmed).getD (Node.frame (tr.state y i)).F) C) := by
    rcases hl : AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed with
      _ | R
    · exact ⟨hΦ.rooted.1, hF⟩
    · obtain ⟨hR, hRr⟩ := AC.lookup_eq_some hl
      obtain ⟨C, hC, hCr, hgo⟩ := hrecord
      obtain rfl : R = C := hU.1 (sub hR) ⟨y, i, t, ht, hi, hy, hC⟩
        (hRr.trans hCr.symm)
      exact ⟨hR, hgo.imp_right fun ⟨s, hs⟩ => ⟨R, s, hs, .refl⟩⟩
  have read := confirmed_below_record hΦ u hrec.1
  have hg := store.genesis y i t ht htb hi hy
  exact ⟨sub read.1, Compose.chain_of_anc hU ⟨y, i, t, ht, hi, hy, hg.1⟩ (sub read.1)
    (read.2.mono sub) hrec.2⟩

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
  have h := confirmed_read_on_chain_with hU store ht hi htb hy (hinv.record y i t ht hi htb hy)
    (onOriginChainWithin_iff.1 (hinv.caches y i t ht hi htb hy).1) u
  exact ⟨h.1, onOriginChainWithin_iff.2 h.2⟩

/-- Two reads compare over any family of mutually compatible origins on whose chain each
reader's record and finalized block lie, using their own bounded observations. -/
theorem read_compatible_with {b : Time}
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {O : (goldilocksNode sp).Blk → Nat → Prop}
    (hcomp : ∀ C s C' s', O C s → O C' s' → Compatible (tr.HonestBlocksAt H) C C')
    {y y' : Fin sp.n} {i i' : Nat} {t t' : Time}
    (ht : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (htb : t ≤ b) (hy : y ∈ H t)
    (ht' : 0 ≤ t') (hi' : ∀ k < i', tr.time k ≤ t') (htb' : t' ≤ b) (hy' : y' ∈ H t')
    (hrecord : ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧
      (C.root = sp.genesisRoot ∨ ∃ s, O C s))
    (hF : (tr.state y i).fg.F.root = sp.genesisRoot ∨
      ∃ C s, O C s ∧ Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F C)
    (hrecord' : ∃ C ∈ (tr.state y' i').fg.tree, C.root = (tr.state y' i').ac.latestConfirmed ∧
      (C.root = sp.genesisRoot ∨ ∃ s, O C s))
    (hF' : (tr.state y' i').fg.F.root = sp.genesisRoot ∨
      ∃ C s, O C s ∧ Anc (tr.HonestBlocksAt H) (tr.state y' i').fg.F C)
    (u u' : Time) :
    Compatible (tr.HonestBlocksAt H)
      ((goldilocksNode sp).confirmed (tr.state y i).ac (Node.frame (tr.state y i)) u)
      ((goldilocksNode sp).confirmed (tr.state y' i').ac (Node.frame (tr.state y' i')) u') := by
  obtain ⟨hB, hc⟩ := confirmed_read_on_chain_with hU store ht hi htb hy hrecord hF u
  obtain ⟨hB', hc'⟩ := confirmed_read_on_chain_with hU store ht' hi' htb' hy' hrecord' hF' u'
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
  exact chain_compatible hU hcomp hB hB'
    ⟨y, i, t, ht, hi, hy, (store.genesis y i t ht htb hi hy).1⟩
    (hgen ht hi htb hy u) (hgen ht' hi' htb' hy' u') hc hc'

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
      ((goldilocksNode sp).confirmed (tr.state y' i').ac (Node.frame (tr.state y' i')) u') :=
  read_compatible_with hU store hinv.origins_compatible ht hi htb hy ht' hi' htb' hy'
    (hinv.record y i t ht hi htb hy)
    (onOriginChainWithin_iff.1 (hinv.caches y i t ht hi htb hy).1)
    (hinv.record y' i' t' ht' hi' htb' hy')
    (onOriginChainWithin_iff.1 (hinv.caches y' i' t' ht' hi' htb' hy').1) u u'

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
