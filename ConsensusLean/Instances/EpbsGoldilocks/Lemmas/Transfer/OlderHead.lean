module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined

/-! # The older rival-FULL edge at a viable head

The remaining case of the older FULL-rival disjunct of `hSplitF`: `B` (slot below `k`) is a viable
head of the cast frame, the caster's domain holds `⟨B, FULL⟩`, and the gate `OlderFullWins` holds.
Then `⟨B, FULL⟩` is in the proposer's domain once the proposer is ready for `B`.

The readiness comes from an honest counted ballot that extends `⟨B, FULL⟩` (its voter sampled
`B`'s payload). Such a ballot exists by counting alone, given an honest majority of the
participants and non-equivocating honest participants:

* in the strict-majority arm (`participants < 2f`), the FULL count exceeds the dishonest
  participants;
* in the non-viable-parent arm, when every honest participant's ballot crosses `B`'s split
  (extends `⟨B, EMPTY⟩` or `⟨B, FULL⟩`), the EMPTY count would exceed the FULL count (`e > f`)
  unless some honest ballot extends `⟨B, FULL⟩`; wildcard credit goes only to equivocating, hence
  dishonest, participants.

That every honest participant crosses `B` when `B`'s parent is not viable is the named premise
`hReach`, the run-level part of the argument. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

/-- `Finset.mem_filter` with the decidability instance found by unification. -/
private theorem mem_filter' {α : Type} {s : Finset α} {p : α → Prop} {inst : DecidablePred p}
    {a : α} : a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p inst s a

open Classical in
/-- **An honest ballot carries an older FULL win.** At a gate `OlderFullWins Φ J B`, with an honest
majority of `J`'s participants, honest participants holding at most one ballot, and (when `B`'s
parent is viable no more) every honest participant's supported ballot crossing `B`'s split, some
honest supported ballot of `J` extends `⟨B, FULL⟩`. -/
theorem honestFull_of_olderFullWins {Φ : Frame n} {J : Declaration n Node} {B : Beacon n}
    (Honest : Fin n → Prop)
    (hMaj : (J.participants.filter fun i => ¬ Honest i).card <
      (J.participants.filter Honest).card)
    (hSingle : ∀ i ∈ J.participants, Honest i → (J.held.filter fun v => v.signer = i).card ≤ 1)
    (hReach : ForkChoice.parentViable Φ B ∨ ∀ i ∈ J.participants, Honest i →
      ∃ v ∈ J.held, v.signer = i ∧ v ∈ J.support ∧
        (Extends Φ ⟨B.root, .empty⟩ v.target ∨ Extends Φ ⟨B.root, .full⟩ v.target))
    (hG : OlderFullWins Φ J B) :
    ∃ v ∈ J.held, v ∈ J.support ∧ Honest v.signer ∧ Extends Φ ⟨B.root, .full⟩ v.target := by
  by_contra hno
  push Not at hno
  have hcard := Finset.card_filter_add_card_filter_not (s := J.participants) Honest
  have hF : J.score (Extends Φ ⟨B.root, .full⟩) true ≤
      (J.participants.filter fun i => ¬ Honest i).card := by
    unfold Declaration.score
    refine Finset.card_le_card fun i hi => ?_
    rw [mem_filter'] at hi ⊢
    refine ⟨hi.1, fun hH => ?_⟩
    have h2 := hi.2
    simp only at h2
    split at h2
    · exact absurd (hSingle i hi.1 hH) (by omega)
    · obtain ⟨v, hv, hs, hFv⟩ := h2
      rw [mem_filter'] at hv
      exact hno v hv.1 hs (hv.2 ▸ hH) hFv
  obtain ⟨hgate, hle⟩ := olderFullWins_iff.mp hG
  rcases hgate with hpv | hlt
  · have hE : (J.participants.filter Honest).card ≤
        J.score (Extends Φ ⟨B.root, .empty⟩) true := by
      unfold Declaration.score
      refine Finset.card_le_card fun i hi => ?_
      rw [mem_filter'] at hi ⊢
      refine ⟨hi.1, ?_⟩
      simp only
      split
      · have := hSingle i hi.1 hi.2; omega
      obtain ⟨v, hv, rfl, hs, hEv | hFv⟩ := (hReach.resolve_left hpv) _ hi.1 hi.2
      · exact ⟨v, mem_filter'.mpr ⟨hv, rfl⟩, hs, hEv⟩
      · exact absurd hFv (hno v hv hs hi.2)
    have : J.score (Extends Φ ⟨B.root, .empty⟩) true ≤
        J.score (Extends Φ ⟨B.root, .full⟩) true := hle
    omega
  · have : J.participants.card < 2 * J.score (Extends Φ ⟨B.root, .full⟩) true := hlt
    omega

open Classical in
/-- **`hHead` from an honest majority.** At an EMPTY binding edge `B → C` on the proposal's line,
with `B` a viable head of slot below `k`, a cast-domain FULL rival passing `OlderFullWins` is in the
proposer's domain, given:
* `hMaj`, `hSingle`: an honest majority of the cast's slot-`k` participants, honest participants
  holding one ballot each;
* `hFullReady`: an honest supported ballot extending `⟨B, FULL⟩` makes the proposer ready for `B`;
* `hReach`: when `B`'s parent is not viable, every honest participant's supported ballot crosses
  `B`'s split. -/
theorem splitF_head_of_honest {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq : Node} {dp dq : Node → Prop} (hp : p.walkDomain = some (ap, dp))
    (hq : q.walkDomain = some (aq, dq)) {k : Nat} {Q : Beacon sp.n} (hQ : Q ∈ q.frame.tree)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree)
    (hCastBound : BoundTree q.frame.tree)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q) (Honest : Fin sp.n → Prop)
    (hMaj : (q.heads.participants.filter fun i => ¬ Honest i).card <
      (q.heads.participants.filter Honest).card)
    (hSingle : ∀ i ∈ q.heads.participants, Honest i →
      (q.heads.held.filter fun v => v.signer = i).card ≤ 1)
    (hFullReady : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → B ∈ q.frame.viableHeads →
      ChildBinds B C .empty → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      B.slot < k → ∀ v ∈ q.heads.held, v ∈ q.heads.support → Honest v.signer →
      Extends q.frame ⟨B.root, .full⟩ v.target → ReadyPayload B P.holds P.sampled id)
    (hReach : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → B ∈ q.frame.viableHeads →
      ChildBinds B C .empty → Extends q.frame ap ⟨B.root, .empty⟩ →
      Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ → dq ⟨B.root, .full⟩ →
      B.slot < k → ¬ ForkChoice.parentViable q.frame B →
      ∀ i ∈ q.heads.participants, Honest i → ∃ v ∈ q.heads.held, v.signer = i ∧
        v ∈ q.heads.support ∧ (Extends q.frame ⟨B.root, .empty⟩ v.target ∨
          Extends q.frame ⟨B.root, .full⟩ v.target)) :
    ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → B ∈ q.frame.viableHeads →
      ChildBinds B C .empty → Extends q.frame ap ⟨B.root, .empty⟩ →
      Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ → dq ⟨B.root, .full⟩ →
      B.slot < k → OlderFullWins q.frame q.heads B → dp ⟨B.root, .full⟩ := by
  intro B C hB hC hh hBC hap hCQ hd hBs hG
  refine splitF_of_frames_gated hP hA hp hq hQ hRoot hCastBound hRooted hTree hViable hSlots
    hUnique (fun B => B ∈ q.frame.viableHeads ∧ Extends q.frame ap ⟨B.root, .empty⟩ ∧
      B.slot < k ∧ OlderFullWins q.frame q.heads B)
    (fun B C hB hC hBC hCQ hd hG' => ?_) B C hB hC hBC hap hCQ hd ⟨hh, hap, hBs, hG⟩
  obtain ⟨hh, hap, hBs, hG⟩ := hG'
  have hR := (Classical.em (ForkChoice.parentViable q.frame B)).imp_right
    (hReach B C hB hC hh hBC hap hCQ hd hBs)
  obtain ⟨v, hv, hs, hH, hF⟩ := honestFull_of_olderFullWins Honest hMaj hSingle hR hG
  exact hFullReady B C hB hC hh hBC hCQ hBs v hv hs hH hF

open Classical in
/-- **The older rival-FULL edge from an honest majority.** `splitF_older_of_head` with its viable
head case discharged by `splitF_head_of_honest`. -/
theorem splitF_older_of_honest {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq : Node} {dp dq : Node → Prop} (hp : p.walkDomain = some (ap, dp))
    (hq : q.walkDomain = some (aq, dq)) {k : Nat} {Q : Beacon sp.n} (hQ : Q ∈ q.frame.tree)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree)
    (hCastBound : BoundTree q.frame.tree)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hChildReady : ∀ B C', B ∈ p.frame.tree → C' ∈ p.frame.tree → ChildBinds B C' .full →
      ReadyPayload B P.holds P.sampled id) (Honest : Fin sp.n → Prop)
    (hMaj : (q.heads.participants.filter fun i => ¬ Honest i).card <
      (q.heads.participants.filter Honest).card)
    (hSingle : ∀ i ∈ q.heads.participants, Honest i →
      (q.heads.held.filter fun v => v.signer = i).card ≤ 1)
    (hFullReady : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → B ∈ q.frame.viableHeads →
      ChildBinds B C .empty → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      B.slot < k → ∀ v ∈ q.heads.held, v ∈ q.heads.support → Honest v.signer →
      Extends q.frame ⟨B.root, .full⟩ v.target → ReadyPayload B P.holds P.sampled id)
    (hReach : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → B ∈ q.frame.viableHeads →
      ChildBinds B C .empty → Extends q.frame ap ⟨B.root, .empty⟩ →
      Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ → dq ⟨B.root, .full⟩ →
      B.slot < k → ¬ ForkChoice.parentViable q.frame B →
      ∀ i ∈ q.heads.participants, Honest i → ∃ v ∈ q.heads.held, v.signer = i ∧
        v ∈ q.heads.support ∧ (Extends q.frame ⟨B.root, .empty⟩ v.target ∨
          Extends q.frame ⟨B.root, .full⟩ v.target)) :
    ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends q.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → B.slot < k → OlderFullWins q.frame q.heads B → dp ⟨B.root, .full⟩ :=
  splitF_older_of_head hP hA hp hq hQ hRoot hCastBound hRooted hTree hViable hSlots hUnique
    hChildReady (OlderFullWins q.frame q.heads) (splitF_head_of_honest hP hA hp hq hQ hRoot
      hCastBound hRooted hTree hViable hSlots hUnique Honest hMaj hSingle hFullReady hReach)

end Consensus.EpbsGoldilocks

end
