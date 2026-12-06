module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice

/-! # A FULL next-slot split at a read after the support cutoff

At a read whose anchor is the PENDING node of a beacon `X` of the frame, the raw walk splits `X`
first. When the read is in slot `X.slot + 1` at or after `ts + 2Δ`, its latest view is the
current slot's HEAD batch, and the split is decided by the scores of that batch: FULL wins when
`⟨X, FULL⟩` is in the walk domain, an envelope binding `X` is held, and FULL outscores EMPTY.
No PTC count is consulted (`outputHead_full_of_next_scores`). A cover of current-slot supporters
of `⟨X, FULL⟩` that outweighs the participants outside it and its own equivocations gives that
score (`outputHead_full_of_next_cover`); so does a unique-cast majority cover above `⟨X, FULL⟩`,
for this split and for an older one (`full_scores_of_unique_cover`). Before the cutoff the
latest view is the previous slot's batch, which scores FULL and EMPTY equally; a ready read
there keeps a stored lock target above `⟨X, FULL⟩` as its anchor instead. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

/-- **A next-slot split after the support cutoff, with FULL outscoring EMPTY in the current
batch, is crossed FULL by the raw read.** -/
theorem outputHead_full_of_next_scores {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hRoot : Set.InjOn (fun C : Beacon sp.n => C.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) {X : Beacon sp.n} (hX : X ∈ Φ.tree) (hnext : sp.slot t = X.slot + 1)
    (hcut : sp.ts (sp.slot t) + 2 * sp.Δ ≤ t)
    (ha : AC.anchor sp A Φ t = ⟨X.root, .pending⟩ ∨
      Extends Φ ⟨X.root, .full⟩ (AC.anchor sp A Φ t))
    (hdom : AC.domain sp A Φ Φ.tree ⟨X.root, .full⟩) (hheld : FullHeld A.holds id X)
    (hlt : (A.headView Φ (sp.slot t) ⊤).score (Extends Φ ⟨X.root, .empty⟩) true <
      (A.headView Φ (sp.slot t) ⊤).score (Extends Φ ⟨X.root, .full⟩) true) :
    Extends Φ ⟨X.root, .full⟩ (AC.outputHead sp A Φ t) := by
  classical
  rcases ha with ha | ha
  swap
  · exact ha.trans (outputHead_extends_anchor hF)
  set a := AC.anchor sp A Φ t with hadef
  let W := if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
    else AC.views sp A Φ t true
  have hW : W = A.headView Φ (sp.slot t) ⊤ := ite_eq_left_of_eq_true _ _ (eq_true hcut)
  have hb := AC.beacon_spec (sp := sp) (Φ := Φ) (x := a) (by rw [ha]; exact ⟨X, hX, rfl⟩)
  have hbX : AC.beacon sp Φ a = X :=
    hRoot hb.1 hX (show _ = _ from hb.2.trans (by rw [ha]))
  have hout : AC.outputHead sp A Φ t = headWalk Φ a (sp.slot t) (AC.views sp A Φ t false)
      (AC.splitCount sp A Φ (sp.slot t) false) W (AC.domain sp A Φ Φ.tree) A.holds id
      Φ.tree.ncard (AC.beacon sp Φ a) a.status := rfl
  have hw := headWalk_extends_status a (sp.slot t) (AC.views sp A Φ t false) W
    (AC.splitCount sp A Φ (sp.slot t) false) (AC.domain sp A Φ Φ.tree) A.holds Φ.tree.ncard X
    a.status hX
  have hstat : chooseStatus Φ a (sp.slot t) X (AC.views sp A Φ t false)
      (AC.splitCount sp A Φ (sp.slot t) false X) (AC.domain sp A Φ Φ.tree) A.holds id W
      = .full := by
    rw [hW]
    have h1 : ¬ sp.slot t ≤ X.slot := by omega
    unfold chooseStatus
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true hnext)]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hdom, hheld⟩),
      ite_eq_left_of_eq_true _ _ (eq_true (Or.inr (Or.inl hlt)))]
  have hpend : a.status = .pending := by rw [ha]
  rw [hpend] at hw
  simp only [↓reduceIte, hstat] at hw
  rw [hout, hbX, hpend]
  exact hw

/-- **A next-slot split after the support cutoff with a FULL cover is crossed FULL by the raw
read.** The cover `S` of the current batch: each member equivocates or holds a resolved ballot
extending `⟨X, FULL⟩`; the batch's participants lie in `K ⊇ S`; and `K` together with the
cover's equivocators is less than twice the cover. -/
theorem outputHead_full_of_next_cover {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hRoot : Set.InjOn (fun C : Beacon sp.n => C.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) {X : Beacon sp.n} (hX : X ∈ Φ.tree) (hnext : sp.slot t = X.slot + 1)
    (hcut : sp.ts (sp.slot t) + 2 * sp.Δ ≤ t)
    (ha : AC.anchor sp A Φ t = ⟨X.root, .pending⟩ ∨
      Extends Φ ⟨X.root, .full⟩ (AC.anchor sp A Φ t))
    (hdom : AC.domain sp A Φ Φ.tree ⟨X.root, .full⟩) (hheld : FullHeld A.holds id X)
    (S K : Finset (Fin sp.n)) (hSK : S ⊆ K)
    (hVK : (A.headView Φ (sp.slot t) ⊤).participants ⊆ K)
    (hCarry : ∀ i ∈ S,
      1 < ((A.headView Φ (sp.slot t) ⊤).held.filter fun v => v.signer = i).card ∨
      ∃ v ∈ (A.headView Φ (sp.slot t) ⊤).held, v.signer = i ∧
        v ∈ (A.headView Φ (sp.slot t) ⊤).support ∧ Extends Φ ⟨X.root, .full⟩ v.target)
    (hMargin : K.card + (S.filter fun i =>
      1 < ((A.headView Φ (sp.slot t) ⊤).held.filter fun v => v.signer = i).card).card
      < 2 * S.card) :
    Extends Φ ⟨X.root, .full⟩ (AC.outputHead sp A Φ t) :=
  outputHead_full_of_next_scores hRoot hF hX hnext hcut ha hdom hheld
    (score_of_count_cover _ _ _ S K hSK hVK hCarry
      (fun _ hf he => by simpa using split_exclusive hRoot hX (by simp) hf he (by simp))
      hMargin).2

open Classical in
/-- **The FULL scores of a unique-cast majority cover.** If a set `S` of a batch's participants
is a strict majority of them, and each member holds exactly one ballot of the batch, resolved and
above some `x ⪰ ⟨X, FULL⟩` (the cover of `headView_top_majority_of_tick`), then FULL has a
strict majority of the participants and outscores EMPTY, equivocators credited (`hmaj` of
`outputHead_full_of_older_scores`, `hlt` of `outputHead_full_of_next_scores`). -/
theorem full_scores_of_unique_cover {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun C : Beacon n => C.root) Φ.tree) {X : Beacon n} (hX : X ∈ Φ.tree)
    {x : Node} (hxF : Extends Φ ⟨X.root, .full⟩ x) (W : Declaration n Node)
    (hS : ∃ S : Finset (Fin n), S ⊆ W.participants ∧ W.participants.card < 2 * S.card ∧
      ∀ v ∈ S, ∃ a ∈ W.held, a.signer = v ∧ a ∈ W.support ∧ Extends Φ x a.target ∧
        ∀ c ∈ W.held, c.signer = v → c = a) :
    W.participants.card < 2 * W.score (Extends Φ ⟨X.root, .full⟩) true ∧
      W.score (Extends Φ ⟨X.root, .empty⟩) true < W.score (Extends Φ ⟨X.root, .full⟩) true := by
  obtain ⟨S, hSP, hmaj, hseat⟩ := hS
  have hEq : (S.filter fun i => 1 < (W.held.filter fun v => v.signer = i).card) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun v hv h => ?_
    obtain ⟨a, -, -, -, -, huniq⟩ := hseat v hv
    have : (W.held.filter fun c => c.signer = v).card ≤ 1 :=
      Finset.card_le_one.mpr fun c hc c' hc' => by
        rw [Finset.mem_filter] at hc hc'
        rw [huniq c hc.1 hc.2, huniq c' hc'.1 hc'.2]
    omega
  exact score_of_count_cover W _ _ S W.participants hSP subset_rfl
    (fun v hv => by
      obtain ⟨a, ha, hav, hsup, hxa, -⟩ := hseat v hv
      exact Or.inr ⟨a, ha, hav, hsup, hxF.trans hxa⟩)
    (fun _ hf he => by simpa using split_exclusive hRoot hX (by simp) hf he (by simp))
    (by rw [hEq, Finset.card_empty]; omega)

end Consensus.EpbsGoldilocks

end
