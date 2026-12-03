module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

private theorem stamp_ne_top_source {α : Type} (entries : List (α × Time)) (ok : α → Prop)
    (h : State.stamp entries ok ≠ ⊤) : ∃ e ∈ entries, ok e.1 := by
  classical
  by_contra hn
  apply h
  unfold State.stamp
  refine List.foldlRecOn (motive := fun x => x = ⊤) _ _ rfl ?_
  intro u rfl e he
  exact ite_eq_right (fun ho => (hn ⟨e, he, ho⟩).elim)

/-- A resolved YES has a binding envelope, not merely a matching signed PTC message. -/
theorem ptc_yes_binds {A : State n} {Φ : Frame n} {v : PtcVote n} (hy : v.target.yes = true)
    (hs : A.ptcStamp Φ v < ⊤) : ∃ B ∈ Φ.tree, ∃ P, B.root = v.target.root ∧
      B.acPayload.bid.digest = v.target.digest ∧ A.holds P ∧ P.Binds B id := by
  unfold State.ptcStamp at hs
  simp only [hy, ↓reduceIte] at hs
  obtain ⟨⟨P, t⟩, hP, B, hB, hbind⟩ :=
    stamp_ne_top_source _ _ (ne_of_lt ((le_max_right ..).trans_lt hs))
  exact ⟨B, hB.1, P, hB.2.1, hB.2.2.2, ⟨t, hP⟩, hbind⟩

/-- A direct positive majority cannot come from unresolved or equivocal votes. -/
theorem ptc_yes_of_majority {d : PtcDeclaration n} {B : Beacon n}
    (h : d.participants.card < 2 * d.score (· = ⟨B.root, B.acPayload.bid.digest, true⟩)) :
    ∃ a ∈ d.support, a.target = ⟨B.root, B.acPayload.bid.digest, true⟩ := by
  classical
  have hs : 0 < d.score (· = ⟨B.root, B.acPayload.bid.digest, true⟩) := by omega
  have hn : 0 < (d.participants.filter fun i =>
      let own := d.held.filter fun v => v.signer = i
      if 1 < own.card then false = true else
        ∃ v ∈ own, v ∈ d.support ∧ v.target = ⟨B.root, B.acPayload.bid.digest, true⟩).card := by
    simpa only [Declaration.score] using hs
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hn
  have hpos := (Finset.mem_filter.mp hi).2
  dsimp only at hpos
  split at hpos
  · cases hpos
  · obtain ⟨a, _, ha, he⟩ := hpos
    exact ⟨a, ha, he⟩

/-- A proposal merge retains resolution of support, checking it again for carried entries. -/
theorem ptc_resolved_merge (A : State n) (Φ : Frame n) (s : Nat) (decls : List (PtcDeclaration n))
    (base : PtcDeclaration n) (h : ∀ a ∈ base.support, A.ptcStamp Φ a < ⊤) :
    ∀ a ∈ (base.merge s decls (fun _ => True) (fun v => A.ptcStamp Φ v < ⊤)).support,
      A.ptcStamp Φ a < ⊤ := by
  classical
  unfold Declaration.merge
  refine List.foldlRecOn (motive := fun (d : PtcDeclaration n) =>
    ∀ a ∈ d.support, A.ptcStamp Φ a < ⊤) _ _ h ?_
  intro d hd carried _ a ha
  simp only [Finset.mem_union, Finset.mem_filter] at ha
  exact ha.elim (hd a) And.right

/-- Every PTC support entry in a walk was resolved against the same frame and state. -/
theorem ptc_resolved_views (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (proposer : Bool) :
    ∀ a ∈ (AC.views sp A Φ t proposer).2.support, A.ptcStamp Φ a < ⊤ := by
  classical
  have hr (s : Nat) (cut : Goldilocks.AC.ETime) :
      ∀ a ∈ (A.ptcView Φ s cut).support, A.ptcStamp Φ a < ⊤ := by
    intro a ha
    unfold State.ptcView Pool.read at ha
    exact ((Finset.mem_filter.mp ha).2).trans_le le_top
  unfold AC.views
  dsimp only
  by_cases hz : sp.slot t = 0
  · intro a ha
    simp only [hz, ↓reduceDIte] at ha
    exact (Finset.notMem_empty a ha).elim
  · simp only [hz, ↓reduceDIte]
    cases proposer
    · exact ptc_resolved_merge A Φ _ _ _ (hr _ _)
    · exact hr _ _

/-- Positive PTC tallies require only the locally verified envelope. The bound is strict
in the number of participants, but to infer existence we need only positive support. -/
theorem ptc_binds_of_views (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (proposer : Bool) {B : Beacon sp.n}
    (unique : ∀ C ∈ Φ.tree, C.root = B.root → C = B)
    (h : let d := (AC.views sp A Φ t proposer).2
      d.participants.card < 2 * d.score (· = ⟨B.root, B.acPayload.bid.digest, true⟩)) :
    ∃ P, A.holds P ∧ P.Binds B id := by
  obtain ⟨a, ha, he⟩ := ptc_yes_of_majority (B := B) h
  obtain ⟨C, hC, P, hr, _, hP, hb⟩ :=
    ptc_yes_binds (show a.target.yes = true by rw [he])
      (ptc_resolved_views sp A Φ t proposer a ha)
  have hr' : C.root = B.root := by rw [he] at hr; exact hr
  exact ⟨P, hP, unique C hC hr' ▸ hb⟩

end Consensus.EpbsGoldilocks

end
