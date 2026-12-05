module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # The voter's walk domain holds a FULL candidate's line

`walkDomain_of_line_full`: the conjunct-4 form of `walkDomain_of_line`. Every node between `F` and
`⟨b, FULL⟩` is in the recorded walk domain when the line to `⟨b, PENDING⟩` is (the hypotheses of
`walkDomain_of_line`) and `⟨b, FULL⟩` itself is in the domain over the frozen tree and passes its
status checks (an early stamp or a current-slot descendant, and the frozen receipts of a fresh
FULL edge). -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- **The voter's walk domain holds the line to `⟨b, FULL⟩`.** -/
theorem walkDomain_of_line_full (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {b : Beacon sp.n} (hb : b ∈ Φ.tree)
    (hLine : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B → Φ.Anc B b → B ∈ Φ.viableTree
      {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ < ETime.of (Goldilocks.AC.freeze sp
        (sp.slot t)) ∨ ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C})
    (hFull : ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload B A.holds A.sampled id ∧
      (A.targetStamp ⟨B.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ ⟨B.root, .full⟩ ⟨C.root, .pending⟩) ∧
      freshFullReady sp A Φ (sp.slot t) ⟨B.root, .full⟩)
    (hTop : domain sp A Φ {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ <
        ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
          ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C} ⟨b.root, .full⟩)
    (hTopStamp : A.targetStamp ⟨b.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
      ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ ⟨b.root, .full⟩ ⟨C.root, .pending⟩)
    (hTopFresh : freshFullReady sp A Φ (sp.slot t) ⟨b.root, .full⟩) :
    ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .full⟩ → d x := by
  classical
  intro a d hd x hFx hxb
  rcases extends_full_cases hxb with rfl | hxp
  · unfold walk at hd
    simp only [List.head?_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨-, rfl⟩ := hd
    refine ⟨?_, Or.inr (Or.inr hTopStamp), Or.inr (Or.inr hTopFresh)⟩
    split
    · obtain ⟨B, hB, hBr, h⟩ := hTop
      exact ⟨B, viableTree_mono (fun _ h => h.1) hB, hBr, h.imp_right fun h =>
        ⟨h.1, h.2.imp_right fun ⟨C, hC, hbind⟩ => ⟨C, viableTree_mono (fun _ h => h.1) hC, hbind⟩⟩⟩
    · exact hTop
  · exact walkDomain_of_line hTree hRoot hF hb hLine hFull a d hd x hFx hxp

/-- **The walk domain holds `⟨b, FULL⟩`'s line once it holds `⟨b, PENDING⟩`'s.** -/
theorem walkDomain_full_of_pending
    {b : Beacon sp.n}
    (hPend : ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .pending⟩ → d x)
    (hTop : domain sp A Φ {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ <
        ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
          ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C} ⟨b.root, .full⟩)
    (hTopStamp : A.targetStamp ⟨b.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
      ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ ⟨b.root, .full⟩ ⟨C.root, .pending⟩)
    (hTopFresh : freshFullReady sp A Φ (sp.slot t) ⟨b.root, .full⟩) :
    ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .full⟩ → d x := by
  classical
  intro a d hd x hFx hxb
  rcases extends_full_cases hxb with rfl | hxp
  · have hd' := hd
    unfold walk at hd'
    simp only [List.head?_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hd'
    obtain ⟨-, rfl⟩ := hd'
    refine ⟨?_, Or.inr (Or.inr hTopStamp), Or.inr (Or.inr hTopFresh)⟩
    split
    · obtain ⟨B, hB, hBr, h⟩ := hTop
      exact ⟨B, viableTree_mono (fun _ h => h.1) hB, hBr, h.imp_right fun h =>
        ⟨h.1, h.2.imp_right fun ⟨C, hC, hbind⟩ => ⟨C, viableTree_mono (fun _ h => h.1) hC, hbind⟩⟩⟩
    · exact hTop
  · exact hPend a d hd x hFx hxp

/-- **The walk domain from `⟨b, FULL⟩`'s own domain membership.** When `⟨b, FULL⟩` is in the domain
over the frozen set `S`, `b` is in its viable tree; every beacon between `F` and `b` that is in `S`
is then in the viable tree too (the same viable head), so `walkDomain_of_line` applies. -/
theorem walkDomain_of_top_full (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {b : Beacon sp.n} (hb : b ∈ Φ.tree)
    (hLineS : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B → Φ.Anc B b →
      B ∈ {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ < ETime.of (Goldilocks.AC.freeze sp
        (sp.slot t)) ∨ ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C})
    (hFull : ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload B A.holds A.sampled id ∧
      (A.targetStamp ⟨B.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ ⟨B.root, .full⟩ ⟨C.root, .pending⟩) ∧
      freshFullReady sp A Φ (sp.slot t) ⟨B.root, .full⟩)
    (hTop : domain sp A Φ {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ <
        ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
          ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C} ⟨b.root, .full⟩)
    (hTopStamp : A.targetStamp ⟨b.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
      ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ ⟨b.root, .full⟩ ⟨C.root, .pending⟩)
    (hTopFresh : freshFullReady sp A Φ (sp.slot t) ⟨b.root, .full⟩) :
    ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .full⟩ → d x := by
  obtain ⟨B', hB', hB'r, -⟩ := id hTop
  obtain rfl : B' = b := hRoot hB'.1.1 hb hB'r
  obtain ⟨-, -, W, hW, hWv, hbW⟩ := hB'
  refine walkDomain_of_line_full hTree hRoot hF hb (fun B hB hFB hBb => ?_) hFull hTop hTopStamp
    hTopFresh
  exact ⟨hLineS B hB hFB hBb, hFB, W, hW, hWv, hBb.trans hbW⟩

end Consensus.EpbsGoldilocks.AC

end
