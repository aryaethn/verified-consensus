module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.OldLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier

/-! # The anchor of an honest next-slot cast

The recorded walk anchor of an honest slot-`(s+1)` cast is on the candidate's line
(`castAnchor_comparable`), the premise `hAnchor` of `castBallot_above`. The walk unlocks against
views holding a half-committee batch for `b`; every lock of the pre-cast state of slot `s` or
later is comparable with `b` in the honest tree; both carry into the cast frame
(`runExtends_to_frame`), where `AC.walk_anchor_comparable` applies. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Refined comparability in the honest tree carries into a cast's frame. -/
private theorem comparable_into_frame (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {L : Family.Local ep (Model.pubOf r.1)}
    {st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V))}
    {acp₀ : Header (Fintype.card V)} (hr : st.Reachable acp₀) (hsub : st.tree ⊆ HonestBlocks r)
    {x y : Node} (hx : ∃ B ∈ (eraseFrame st.toFrame).tree, B.root = x.root)
    (hy : ∃ B ∈ (eraseFrame st.toFrame).tree, B.root = y.root) (h : NodesComparable r x y) :
    Extends (eraseFrame st.toFrame) x y ∨ Extends (eraseFrame st.toFrame) y x := by
  obtain ⟨_, ⟨X, hX, rfl⟩, hXr⟩ := hx
  obtain ⟨_, ⟨Y, hY, rfl⟩, hYr⟩ := hy
  rcases nodesComparable_iff.mp h with h | h
  · exact Or.inl (runExtends_to_frame hv hnc hr hsub ⟨X, hX, hXr⟩ ⟨Y, hY, hYr⟩ h)
  · exact Or.inr (runExtends_to_frame hv hnc hr hsub ⟨Y, hY, hYr⟩ ⟨X, hX, hXr⟩ h)

/-- **The recorded anchor of an honest next-slot cast is on the candidate's line.** Let `v`,
honest after event `j`, emit a HEAD with the tally `q`, reading the slot `s` views of the walk
input `A`. When those views hold a half-committee batch of held, resolved votes for
`⟨b, PENDING⟩`, `b` is a held honest block below the voter's finalized block after the event, and
every lock of `A` of slot `s` or later rooted in the cast frame is comparable with `b` in the
honest tree, the recorded walk anchor is comparable with `b` in the cast frame. -/
theorem castAnchor_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {j : Nat} (hjl : j < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {b : Beacon (Fintype.card V)} (hb : b ∈ (Reads.atCut r v j).node.fg.tree)
    (hbF : (Reads.atCut r v (j + 1)).node.fg.Anc (Reads.atCut r v (j + 1)).node.fg.F b)
    {A : State (Fintype.card V)} (hWI : WalkInput (Family.params (Reads.atCut r v j)) q false A)
    (H : Finset (Fin (Fintype.card V)))
    (hH : (Family.params (Reads.atCut r v j)).committeeSize ≤ 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = k ∧
      c.target = ⟨b.root, .pending⟩)
    (hRun : ∀ l ∈ A.locks,
      (Family.params (Reads.atCut r v j)).slot q.time - 1 ≤ l.slot →
      (∃ B ∈ q.frame.tree, B.root = l.target.root) →
      NodesComparable r ⟨b.root, .pending⟩ l.target) :
    ∀ x d, q.walkDomain = some (x, d) →
      Extends q.frame ⟨b.root, .pending⟩ x ∨ Extends q.frame x ⟨b.root, .pending⟩ := by
  obtain ⟨st, hr, hbt, hf, hlo, hhi, hFF, hanc, -⟩ := Family.castStore_in_cut hq ha
  have hsubL := store_subset_honestBlocks hv (by omega : j + 1 ≤ r.2.events.length) hvh
  have hsub : st.tree ⊆ HonestBlocks r := hhi.trans hsubL
  have hbst : b ∈ st.tree := hlo hb
  have hFb : st.Anc st.F b := hanc _ (Goldilocks.Store.cache_invariants _ _ _ st hr).1 _ hbst
    (hFF.trans hbF)
  have hbΦ : ∃ B ∈ (eraseFrame st.toFrame).tree, B.root = (⟨b.root, .pending⟩ : Node).root :=
    ⟨eraseBlock b, ⟨b, ⟨hbst, hFb⟩, rfl⟩, rfl⟩
  have hV : AC.views (Family.params (Reads.atCut r v j)) A q.frame q.time false = q.heads := by
    have := congrArg (fun l : List (Tally _) => l.head?.map Tally.heads) hWI
    simpa [AC.walk] using this
  have hwd : (AC.walk (Family.params (Reads.atCut r v j)) A q.frame q.time
      false).1.tallies.head?.bind Tally.walkDomain = q.walkDomain := by rw [hWI]; rfl
  rw [hf] at hV hwd hRun ⊢
  have key := AC.walk_anchor_comparable (t := q.time) (AC.erase_injOn hr) A
    (AC.erase_anchored hbt _ hbΦ) H hH
    (fun k hk => by
      obtain ⟨c, hcs, hch, hck, hct⟩ := hVotes k hk
      exact ⟨c, hV ▸ hcs, hV ▸ hch, hck, by rw [hct]⟩)
    (fun l hl hs hr' => comparable_into_frame hv hnc hr hsub hbΦ hr' (hRun l hl hs hr'))
  intro x d hd
  exact key x d (hwd.trans hd)

end Consensus.EpbsGoldilocks

end
