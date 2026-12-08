module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.OldLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier

/-! # The anchor of an honest cast, for any candidate node

`castAnchor_comparable` (Batch/CastAnchor) for a candidate `P` rooted at the held block `b`, of
any status, with the unlocking views' half-committee above `P` in the cast frame. Conjunct 4 uses
`P = ⟨b, FULL⟩` at the slot-`(b.slot + 2)` cast. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The recorded anchor of an honest next-slot cast is on the candidate's line.** Let `v`,
honest after event `j`, emit a HEAD with the tally `q`, reading the slot `s` views of the walk
input `A`. When those views hold a half-committee batch of held, resolved votes for
`⟨b, PENDING⟩`, `b` is a held honest block below the voter's finalized block after the event, and
every lock of `A` of slot `s` or later rooted in the cast frame is comparable with `b` in the
honest tree, the recorded walk anchor is comparable with `b` in the cast frame. -/
theorem castAnchor_comparable_node (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {j : Nat} (hjl : j < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {b : Beacon (Fintype.card V)} {P : Node} (hPb : P.root = b.root)
    (hb : b ∈ (Reads.atCut r v j).node.fg.tree)
    (hbF : (Reads.atCut r v (j + 1)).node.fg.Anc (Reads.atCut r v (j + 1)).node.fg.F b)
    {A : State (Fintype.card V)} (hWI : WalkInput (Family.params (Reads.atCut r v j)) q false A)
    (H : Finset (Fin (Fintype.card V)))
    (hH : (Family.params (Reads.atCut r v j)).committeeSize ≤ 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = k ∧
      Extends q.frame P c.target)
    (hRun : ∀ l ∈ A.locks,
      (Family.params (Reads.atCut r v j)).slot q.time - 1 ≤ l.slot →
      (∃ B ∈ q.frame.tree, B.root = l.target.root) →
      NodesComparable r P l.target) :
    ∀ x d, q.walkDomain = some (x, d) →
      Extends q.frame P x ∨ Extends q.frame x P := by
  obtain ⟨st, hr, hbt, hf, hlo, hhi, hFF, hanc, -⟩ := Family.castStore_in_cut hq ha
  have hsubL := store_subset_honestBlocks hv (by omega : j + 1 ≤ r.2.events.length) hvh
  have hsub : st.tree ⊆ HonestBlocks r := hhi.trans hsubL
  have hbst : b ∈ st.tree := hlo hb
  have hFb : st.Anc st.F b := hanc _ (Goldilocks.Store.cache_invariants _ _ _ st hr).1 _ hbst
    (hFF.trans hbF)
  have hbΦ : ∃ B ∈ (eraseFrame st.toFrame).tree, B.root = P.root :=
    ⟨eraseBlock b, ⟨b, ⟨hbst, hFb⟩, rfl⟩, hPb.symm⟩
  have hV : AC.views (Family.params (Reads.atCut r v j)) A q.frame q.time false = q.heads := by
    have := congrArg (fun l : List (Tally _) => l.head?.map Tally.heads) hWI
    simpa [AC.walk] using this
  have hwd : (AC.walk (Family.params (Reads.atCut r v j)) A q.frame q.time
      false).1.tallies.head?.bind Tally.walkDomain = q.walkDomain := by rw [hWI]; rfl
  rw [hf] at hV hwd hRun hVotes ⊢
  have key := AC.walk_anchor_comparable (t := q.time) (AC.erase_injOn hr) A
    (AC.erase_anchored hbt _ hbΦ) H hH
    (fun k hk => by
      obtain ⟨c, hcs, hch, hck, hct⟩ := hVotes k hk
      exact ⟨c, hV ▸ hcs, hV ▸ hch, hck, hct⟩)
    (fun l hl hs hr' => comparable_into_frame hv hnc hr hsub hbΦ hr' (hRun l hl hs hr'))
  intro x d hd
  exact key x d (hwd.trans hd)

end Consensus.EpbsGoldilocks

end
