module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DomainLine

/-! # The recorded domain of a voter cast walk on a line

A voter walk's recorded domain `dq` (`q.walkDomain = some (aq, dq)` with `WalkInput sp q false A`)
is `AC.domain` over the walk's restricted set `S` (beacons stamped before the freeze or below a
current-slot block, or the whole tree when that set has no viable part), plus, for FULL nodes, a
stamp before the freeze or a current-slot proposal above, plus `freshFullReady`
(`walkDomain_voter_iff`; with the W1 start fallback, `walkDomain_voter_of` and
`walkDomain_voter_cases`). On a line below `x` it follows from `AC.domain_on_line` and the two FULL
conditions (`dq_on_line`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams}

/-- The voter walk's restricted beacon set at time `t`. -/
noncomputable def voterSet (sp : ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    Set (Beacon sp.n) :=
  {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
    ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C}

theorem voterSet_iff {A : State sp.n} {Φ : Frame sp.n} {t : Time} {B : Beacon sp.n} :
    B ∈ voterSet sp A Φ t ↔ B ∈ Φ.tree ∧
      (A.targetStamp ⟨B.root, .pending⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C) := Iff.rfl

open Classical in
/-- The voter walk's domain set: the restricted set, or the whole tree when it has no viable
part. -/
noncomputable def voterDomainSet (sp : ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    Set (Beacon sp.n) :=
  if Φ.viableTree (voterSet sp A Φ t) = ∅ then Φ.tree else voterSet sp A Φ t

open Classical in
theorem voterDomainSet_eq {A : State sp.n} {Φ : Frame sp.n} {t : Time} :
    voterDomainSet sp A Φ t =
      if Φ.viableTree (voterSet sp A Φ t) = ∅ then Φ.tree else voterSet sp A Φ t := by rfl

open Classical in
/-- **The recorded voter domain**: a frozen node (`AC.domain` over the voter domain set, with
the FULL stamp gate) or a fallback start node of the walk anchor's root, which is FULL-ready or a
frozen FULL node whose EMPTY node is outside the frozen domain. -/
theorem walkDomain_voter_iff {q : Tally sp.n} {A : State sp.n} (hA : WalkInput sp q false A)
    {aq : Node} {dq : Node → Prop} (hq : q.walkDomain = some (aq, dq)) (x : Node) :
    let frozen := fun x : Node => AC.domain sp A q.frame (voterDomainSet sp A q.frame q.time) x ∧
      ((q.frame.viableTree (voterSet sp A q.frame q.time) = ∅) ∨ x.status ≠ .full ∨
        A.targetStamp x < ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ Extends q.frame x ⟨C.root, .pending⟩)
    dq x ↔ (frozen x ∨ x.root = aq.root ∧ x.status ≠ .pending ∧
        AC.beacon sp q.frame aq ∉ q.frame.viableTree (voterDomainSet sp A q.frame q.time) ∧
        AC.domain sp A q.frame q.frame.tree x) ∧
      (AC.freshFullReady sp A q.frame (sp.slot q.time) x ∨
        frozen x ∧ x.status = .full ∧
          ¬ AC.domain sp A q.frame (voterDomainSet sp A q.frame q.time) ⟨x.root, .empty⟩) := by
  intro frozen
  unfold WalkInput at hA
  have hD : (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
      some (aq, dq) := by rw [hA]; exact hq
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hD)
  subst h1 h2
  unfold voterDomainSet voterSet at *
  simp only [frozen, Bool.false_eq_true, false_or, ↓reduceIte]
  exact Iff.rfl

/-- **A frozen, FULL-ready node is in the recorded voter domain.** -/
theorem walkDomain_voter_of {q : Tally sp.n} {A : State sp.n} (hA : WalkInput sp q false A)
    {aq : Node} {dq : Node → Prop} (hq : q.walkDomain = some (aq, dq)) (x : Node)
    (h : AC.domain sp A q.frame (voterDomainSet sp A q.frame q.time) x ∧
      ((q.frame.viableTree (voterSet sp A q.frame q.time) = ∅) ∨ x.status ≠ .full ∨
        A.targetStamp x < ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ Extends q.frame x ⟨C.root, .pending⟩) ∧
      AC.freshFullReady sp A q.frame (sp.slot q.time) x) : dq x :=
  (walkDomain_voter_iff hA hq x).mpr ⟨Or.inl ⟨h.1, h.2.1⟩, Or.inl h.2.2⟩

/-- **A node of the recorded voter domain** is in `AC.domain` over the voter domain set, or is a
resolved node of the walk anchor's root, in `AC.domain` over the tree, whose block is outside the
viable tree of the voter domain set. -/
theorem walkDomain_voter_cases {q : Tally sp.n} {A : State sp.n} (hA : WalkInput sp q false A)
    {aq : Node} {dq : Node → Prop} (hq : q.walkDomain = some (aq, dq)) {x : Node} (hx : dq x) :
    AC.domain sp A q.frame (voterDomainSet sp A q.frame q.time) x ∨
      x.root = aq.root ∧ x.status ≠ .pending ∧
        AC.beacon sp q.frame aq ∉ q.frame.viableTree (voterDomainSet sp A q.frame q.time) ∧
        AC.domain sp A q.frame q.frame.tree x :=
  ((walkDomain_voter_iff hA hq x).mp hx).1.imp (·.1) id

/-- **A PENDING node of the recorded voter domain** is in `AC.domain` over the voter domain set. -/
theorem walkDomain_voter_pending {q : Tally sp.n} {A : State sp.n} (hA : WalkInput sp q false A)
    {aq : Node} {dq : Node → Prop} (hq : q.walkDomain = some (aq, dq)) {x : Node} (hx : dq x)
    (hp : x.status = .pending) :
    AC.domain sp A q.frame (voterDomainSet sp A q.frame q.time) x :=
  (walkDomain_voter_cases hA hq hx).resolve_right fun h => h.2.1 hp

/-- **The voter domain on the line below `x`.** With the line viable in the voter's domain set, a
ready payload on every FULL node of the line, a resolved refined `x`, every FULL node of the line
stamped before the freeze or below a current-slot block (or the restricted set without a viable
part), and `freshFullReady` on the line, every node below `x` is in the recorded domain. -/
theorem dq_on_line {q : Tally sp.n} {A : State sp.n} (hA : WalkInput sp q false A)
    {aq : Node} {dq : Node → Prop} (hq : q.walkDomain = some (aq, dq))
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree)
    {x : Node} (hx : ∃ B ∈ q.frame.tree, B.root = x.root)
    (hViable : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .pending⟩ x →
      B ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time))
    (hReady : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ x →
      ReadyPayload B A.holds A.sampled id)
    (hTop : x.status ≠ .pending → ∀ B ∈ q.frame.tree, B.root = x.root →
      B ∈ q.frame.viableHeads ∨
        ∃ C ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time), ChildBinds B C x.status)
    (hStamp : ∀ y, Extends q.frame y x → y.status = .full →
      q.frame.viableTree (voterSet sp A q.frame q.time) = ∅ ∨
        A.targetStamp y < ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ Extends q.frame y ⟨C.root, .pending⟩)
    (hFresh : ∀ y, Extends q.frame y x → AC.freshFullReady sp A q.frame (sp.slot q.time) y) :
    ∀ y, Extends q.frame y x → dq y := by
  intro y hy
  refine walkDomain_voter_of hA hq y ⟨AC.domain_on_line hRoot hx hViable hReady hTop y hy,
    ?_, hFresh y hy⟩
  by_cases hf : y.status = .full
  · rcases hStamp y hy hf with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl hf)

end Consensus.EpbsGoldilocks

end
