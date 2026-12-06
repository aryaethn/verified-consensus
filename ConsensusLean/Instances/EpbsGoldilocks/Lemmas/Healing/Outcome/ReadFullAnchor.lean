module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice

/-! # A FULL older split at a read anchored at its PENDING node

At a read whose anchor is the PENDING node of a beacon `X` of the frame, the raw walk splits
`X` first. When `X` is an older split (its slot at least two below the read's), the split is
`olderStatus` on the read's latest view, which takes FULL when FULL is in the walk domain, has a
strict majority of the view's participants (equivocators credited), and scores at least EMPTY
(`outputHead_full_of_older_scores`). A carried cover of the latest view, members equivocating
or holding a resolved ballot above `⟨X, FULL⟩` and outweighing the participants outside it with
its own equivocations, gives that majority (`outputHead_full_of_older_cover`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

/-- **An older split with a FULL majority is crossed FULL by the raw read.** -/
theorem outputHead_full_of_older_scores {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hRoot : Set.InjOn (fun C : Beacon sp.n => C.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) {X : Beacon sp.n} (hX : X ∈ Φ.tree) (hold : X.slot + 1 < sp.slot t)
    (ha : AC.anchor sp A Φ t = ⟨X.root, .pending⟩ ∨
      Extends Φ ⟨X.root, .full⟩ (AC.anchor sp A Φ t))
    (hdom : AC.domain sp A Φ Φ.tree ⟨X.root, .full⟩)
    (hmaj : let s := sp.slot t
      let W := if sp.ts s + 2 * sp.Δ ≤ t then A.headView Φ s ⊤ else AC.views sp A Φ t true
      W.participants.card < 2 * W.score (Extends Φ ⟨X.root, .full⟩) true ∧
        W.score (Extends Φ ⟨X.root, .empty⟩) true ≤ W.score (Extends Φ ⟨X.root, .full⟩) true) :
    Extends Φ ⟨X.root, .full⟩ (AC.outputHead sp A Φ t) := by
  classical
  rcases ha with ha | ha
  swap
  · exact ha.trans (outputHead_extends_anchor hF)
  obtain ⟨hmaj, hef⟩ := hmaj
  set a := AC.anchor sp A Φ t with hadef
  let W := if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
    else AC.views sp A Φ t true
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
    unfold chooseStatus ForkChoice.olderStatus
    simp only [show ¬ sp.slot t ≤ X.slot by omega, show ¬ sp.slot t = X.slot + 1 by omega,
      ↓reduceIte]
    split
    · rfl
    · rename_i h
      exact absurd ⟨⟨hdom, Or.inr hmaj⟩, Or.inr hef⟩ h
  have hpend : a.status = .pending := by rw [ha]
  rw [hpend] at hw
  simp only [↓reduceIte, hstat] at hw
  rw [hout, hbX, hpend]
  exact hw

/-- **An older split with a FULL cover of the latest view is crossed FULL by the raw read.** -/
theorem outputHead_full_of_older_cover {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hRoot : Set.InjOn (fun C : Beacon sp.n => C.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) {X : Beacon sp.n} (hX : X ∈ Φ.tree) (hold : X.slot + 1 < sp.slot t)
    (ha : AC.anchor sp A Φ t = ⟨X.root, .pending⟩ ∨
      Extends Φ ⟨X.root, .full⟩ (AC.anchor sp A Φ t))
    (hdom : AC.domain sp A Φ Φ.tree ⟨X.root, .full⟩)
    (S K : Finset (Fin sp.n)) (hSK : S ⊆ K)
    (hcov : let s := sp.slot t
      let W := if sp.ts s + 2 * sp.Δ ≤ t then A.headView Φ s ⊤ else AC.views sp A Φ t true
      W.participants ⊆ K ∧
      (∀ i ∈ S, 1 < (W.held.filter fun v => v.signer = i).card ∨
        ∃ v ∈ W.held, v.signer = i ∧ v ∈ W.support ∧ Extends Φ ⟨X.root, .full⟩ v.target) ∧
      K.card + (S.filter fun i => 1 < (W.held.filter fun v => v.signer = i).card).card <
        2 * S.card) :
    Extends Φ ⟨X.root, .full⟩ (AC.outputHead sp A Φ t) := by
  classical
  rcases ha with ha | ha
  swap
  · exact ha.trans (outputHead_extends_anchor hF)
  obtain ⟨hVK, hCarry, hMargin⟩ := hcov
  set a := AC.anchor sp A Φ t with hadef
  let W := if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
    else AC.views sp A Φ t true
  have hb := AC.beacon_spec (sp := sp) (Φ := Φ) (x := a) (by rw [ha]; exact ⟨X, hX, rfl⟩)
  have hbX : AC.beacon sp Φ a = X :=
    hRoot hb.1 hX (show _ = _ from hb.2.trans (by rw [ha]))
  have hout : AC.outputHead sp A Φ t = headWalk Φ a (sp.slot t) (AC.views sp A Φ t false)
      (AC.splitCount sp A Φ (sp.slot t) false) W (AC.domain sp A Φ Φ.tree) A.holds id
      Φ.tree.ncard (AC.beacon sp Φ a) a.status := rfl
  have hstat := chooseStatus_of_carried_cover (Φ := Φ) (a := a) (s := sp.slot t) (B := X)
    (H := AC.views sp A Φ t false)
    (ptc := AC.splitCount sp A Φ (sp.slot t) false X) (held := A.holds) (V := W)
    (by omega) true S K hSK hVK hCarry
    (fun _ hf he => by simpa using split_exclusive hRoot hX (by simp) hf he (by simp))
    hdom hMargin
  have hw := headWalk_status_at (P := AC.splitCount sp A Φ (sp.slot t) false) hX hstat
    Φ.tree.ncard
  have hpend : a.status = .pending := by rw [ha]
  rw [hout, hbX, hpend]
  exact hw

/-- **A split of an earlier slot with a FULL cover of the latest view is crossed FULL by the raw
read**, older or next-slot: at an older split `chooseStatus_of_carried_cover` elects FULL; at the
next slot the cover makes FULL outscore EMPTY (`score_of_count_cover`), so FULL wins with a held
binding envelope and no PTC count. -/
theorem outputHead_full_of_cover {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hRoot : Set.InjOn (fun C : Beacon sp.n => C.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) {X : Beacon sp.n} (hX : X ∈ Φ.tree) (hXs : X.slot < sp.slot t)
    (ha : AC.anchor sp A Φ t = ⟨X.root, .pending⟩ ∨
      Extends Φ ⟨X.root, .full⟩ (AC.anchor sp A Φ t))
    (hdom : AC.domain sp A Φ Φ.tree ⟨X.root, .full⟩) (hheld : FullHeld A.holds id X)
    (S K : Finset (Fin sp.n)) (hSK : S ⊆ K)
    (hcov : let s := sp.slot t
      let W := if sp.ts s + 2 * sp.Δ ≤ t then A.headView Φ s ⊤ else AC.views sp A Φ t true
      W.participants ⊆ K ∧
      (∀ i ∈ S, 1 < (W.held.filter fun v => v.signer = i).card ∨
        ∃ v ∈ W.held, v.signer = i ∧ v ∈ W.support ∧ Extends Φ ⟨X.root, .full⟩ v.target) ∧
      K.card + (S.filter fun i => 1 < (W.held.filter fun v => v.signer = i).card).card <
        2 * S.card) :
    Extends Φ ⟨X.root, .full⟩ (AC.outputHead sp A Φ t) := by
  classical
  by_cases hold : X.slot + 1 < sp.slot t
  · exact outputHead_full_of_older_cover hRoot hF hX hold ha hdom S K hSK hcov
  have hnext : sp.slot t = X.slot + 1 := by omega
  rcases ha with ha | ha
  swap
  · exact ha.trans (outputHead_extends_anchor hF)
  obtain ⟨hVK, hCarry, hMargin⟩ := hcov
  set a := AC.anchor sp A Φ t with hadef
  let W := if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
    else AC.views sp A Φ t true
  have hlt := (score_of_count_cover W (Extends Φ ⟨X.root, .full⟩) (Extends Φ ⟨X.root, .empty⟩)
    S K hSK hVK hCarry
    (fun _ hf he => by simpa using split_exclusive hRoot hX (by simp) hf he (by simp))
    hMargin).2
  have hb := AC.beacon_spec (sp := sp) (Φ := Φ) (x := a) (by rw [ha]; exact ⟨X, hX, rfl⟩)
  have hbX : AC.beacon sp Φ a = X :=
    hRoot hb.1 hX (show _ = _ from hb.2.trans (by rw [ha]))
  have hout : AC.outputHead sp A Φ t = headWalk Φ a (sp.slot t) (AC.views sp A Φ t false)
      (AC.splitCount sp A Φ (sp.slot t) false) W (AC.domain sp A Φ Φ.tree) A.holds id
      Φ.tree.ncard (AC.beacon sp Φ a) a.status := rfl
  have hstat : chooseStatus Φ a (sp.slot t) X (AC.views sp A Φ t false)
      (AC.splitCount sp A Φ (sp.slot t) false X) (AC.domain sp A Φ Φ.tree) A.holds id W
      = .full := by
    have h1 : ¬ sp.slot t ≤ X.slot := by omega
    unfold chooseStatus
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true hnext)]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hdom, hheld⟩),
      ite_eq_left_of_eq_true _ _ (eq_true (Or.inr (Or.inl hlt)))]
  have hw := headWalk_status_at (P := AC.splitCount sp A Φ (sp.slot t) false) hX hstat
    Φ.tree.ncard
  have hpend : a.status = .pending := by rw [ha]
  rw [hout, hbX, hpend]
  exact hw

end Consensus.EpbsGoldilocks

end
