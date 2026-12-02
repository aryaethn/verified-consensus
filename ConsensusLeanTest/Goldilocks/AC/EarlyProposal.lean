module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Walk
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkFacts

public section

/-! # An early proposal vote need not reproduce the proposer's opponents

Definition-level counterexample, not a complete `ACRun`: all calls occur at time 8, before
the slot-2 deadline 9. The proposer holds a faulty validator's two slot-1 votes, stamped 8,
and declares both. The voter accepts the proposal before processing either forwarded vote.
Processing both later at time 8 is compatible with strict-before-deadline delivery.
The single path is g → X → P. Only P is a viable head, so neither edge needs a score.
Declarations are not admitted; the early vote names P while the opponents of g differ. -/

namespace Consensus.Goldilocks.AC.Test.EarlyProposal

abbrev params : Params where
  n := 3
  hn := by decide
  Δ := 1
  hΔ := one_pos
  slotTime := fun s => 4 * (s : Int)
  slotTime_zero := by simp
  slotTime_strictMono := fun a b h => by change 4 * (a : Int) < 4 * (b : Int); omega
  slotTime_public := fun _ => one_dvd _
  genesisRoot := 0
  δt := 0

abbrev sp : ACParams where
  toParams := params
  slotTime_eq := fun s => by change 4 * (s : Int) = 4 * 1 * s; omega
  k := 2
  two_le_k := le_rfl
  c := 2
  two_le_c := le_rfl

def vg : Vote sp.n := ⟨2, 1, 0⟩
def vx : Vote sp.n := ⟨2, 1, 1⟩
def g : Blk sp.n Unit := ⟨0, none, 0, 0, 0, (), ([], [])⟩
def X : Blk sp.n Unit := ⟨1, some 0, 1, 1, 0, (), ([], [])⟩
def P : Blk sp.n Unit := ⟨2, some 1, 2, 0, 0, (), ([vg, vx], [vg])⟩
def tree : Set (Blk sp.n Unit) := {g, X, P}
def Φ : Frm sp.n Unit := ⟨tree, g, {P}⟩
def voter : ACState sp.n := blockReceipt sp (ACState.initial 0) 8 P
def proposer : ACState sp.n := admitVote sp (admitVote sp (ACState.initial 0) 8 vg) 8 vx

private theorem proposer_pool : proposer.pool 1 = [vg, vx] := by
  simp [proposer, admitVote, ACState.initial, ACState.pool, ACState.append,
    vg, vx, show sp.slot 8 = 2 from by decide]

/-- The proposer really holds the pair declared in P; both messages were admitted at time 8. -/
theorem proposer_declares_pair : declaredHeadVotes P = proposer.pool 1 := by
  rw [proposer_pool]
  rfl

private theorem gX : Φ.Anc g X := Relation.ReflTransGen.single
  ⟨by simp [Φ, tree], by simp [Φ, tree], rfl⟩
private theorem XP : Φ.Anc X P := Relation.ReflTransGen.single
  ⟨by simp [Φ, tree], by simp [Φ, tree], rfl⟩

private theorem all_anc (B : Blk sp.n Unit) (hB : B ∈ tree) :
    Φ.Anc g B ∧ Φ.Anc B P := by
  rcases hB with rfl | rfl | rfl
  · exact ⟨.refl, gX.trans XP⟩
  · exact ⟨gX, XP⟩
  · exact ⟨gX.trans XP, .refl⟩

private theorem domain : voteDomain sp voter Φ 2 = tree := by
  have hv : voterBlockTree sp voter Φ 2 = tree := by
    ext B
    exact ⟨And.left, fun h => ⟨h, Or.inr ⟨P, by simp [Φ, tree], rfl, (all_anc B h).2⟩⟩⟩
  have hne : (Φ.viableTree tree).Nonempty :=
    ⟨P, by simp [tree], (all_anc P (by simp [tree])).1,
      P, by simp [tree], rfl, .refl⟩
  rw [voteDomain_eq_of_viable (by rwa [hv]) , hv]

private theorem viable : Φ.viableTree tree = tree := by
  ext B
  exact ⟨fun h => h.1, fun h => ⟨h, (all_anc B h).1,
    P, by simp [tree], rfl, (all_anc B h).2⟩⟩

private theorem empty_view : mergedVoteView sp voter Φ 2 = ⟨∅, ∅⟩ := by
  unfold mergedVoteView
  apply congrArg₂ View.mk <;> ext v <;> simp [voteView, voteViewList, View.ofLists,
    ShouldCountDeclaredVote, equivocators, voter, blockReceipt, ACState.initial,
    ACState.poolAt, ACState.pool]

private theorem unlocked : unlock sp voter.locks Φ 8 1 (mergedVoteView sp voter Φ 2) = ∅ := by
  ext l
  simp [unlock, liveLocks, voter, blockReceipt, ACState.initial]

private theorem anchor : getAnchor sp voter Φ 8 = g := by
  have he : liveLockBlocks sp voter.locks Φ 8 = ∅ := by
    ext B; simp [liveLockBlocks, liveLocks, voter, blockReceipt, ACState.initial]
  rw [getAnchor, highestLiveLock, he, deepest_empty]
  rfl

private theorem walk (sc : Blk sp.n Unit → Nat) (el : Blk sp.n Unit → Prop)
    (hx : el X) (hp : el P) : ∀ fuel, ghost sp tree sc el (fuel + 2) g = P := by
  have hX : ∀ fuel, ghost sp tree sc el (fuel + 1) g = ghost sp tree sc el fuel X := by
    intro fuel
    have best : IsBest sp sc {B | B ∈ tree ∧ B.parent = some g.root ∧ el B} X := by
      refine ⟨⟨by simp [tree], rfl, hx⟩, ?_⟩
      intro B hB hn
      rcases hB.1 with rfl | rfl | rfl <;> simp [g, X, P] at hB hn
    rw [ghost, dite_eq_left (show ∃ C, IsBest sp sc
      {B | B ∈ tree ∧ B.parent = some g.root ∧ el B} C from ⟨X, best⟩)]
    rw [IsBest.unique (Exists.choose_spec _) best]
  have hP : ∀ fuel, ghost sp tree sc el (fuel + 1) X = ghost sp tree sc el fuel P := by
    intro fuel
    have best : IsBest sp sc {B | B ∈ tree ∧ B.parent = some X.root ∧ el B} P := by
      refine ⟨⟨by simp [tree], rfl, hp⟩, ?_⟩
      intro B hB hn
      rcases hB.1 with rfl | rfl | rfl <;> simp [g, X, P] at hB hn
    rw [ghost, dite_eq_left (show ∃ C, IsBest sp sc
      {B | B ∈ tree ∧ B.parent = some X.root ∧ el B} C from ⟨P, best⟩)]
    rw [IsBest.unique (Exists.choose_spec _) best]
  have leaf : ∀ fuel, ghost sp tree sc el fuel P = P := by
    intro fuel
    cases fuel with
    | zero => rfl
    | succ fuel =>
      rw [ghost, dite_eq_right]
      rintro ⟨B, ⟨hB, hpar, -⟩, -⟩
      rcases hB with rfl | rfl | rfl <;> simp [g, X, P] at hpar
  intro fuel
  rw [hX, hP, leaf]

private theorem head : getHead sp voter Φ 8 (Φ.viableTree (voteDomain sp voter Φ 2))
    (mergedVoteView sp voter Φ 2) 1 = P := by
  rw [domain, viable, getHead, anchor]
  have card : Φ.tree.ncard = 3 := by
    simp [Φ, tree, Set.ncard_insert_of_notMem, g, X, P]
  rw [card]
  exact walk _ _ (Or.inl (by simp [Φ, X, P])) (Or.inl (by simp [Φ, P])) 1

/-- The new action casts P at time 8 without either declaration being backed. -/
theorem early_cast : ∃ e ∈ (tryVote sp 1 voter Φ 8).2,
    e.msg.slot = 2 ∧ e.msg.head = P.root ∧ e.readPoint.pool 1 = [] := by
  unfold tryVote
  simp only [show sp.slot 8 = 2 from by decide]
  rw [ite_eq_right (by
    simp only [joined, voter, blockReceipt, ACState.initial]
    decide)]
  norm_num only
  rw [unlocked]
  have hA : { voter with locks := ∅ } = voter := rfl
  rw [hA]
  simp only [ite_self, head]
  rw [ite_eq_right (by simp [P])]
  exact ⟨_, List.mem_singleton_self _, rfl, rfl, rfl⟩

/-- The old early-cast opponents equality is false at the actual definitions. -/
theorem early_opponents_differ :
    opponents sp Φ (View.ofLists P.acPayload) 1 g ≠
      opponents sp Φ (mergedVoteView sp voter Φ 2) 1 g := by
  rw [empty_view]
  intro heq
  have hm : (2 : Fin sp.n) ∈ opponents sp Φ (View.ofLists P.acPayload) 1 g :=
    Or.inl ⟨vg, by simp [View.ofLists, P], vx, by simp [View.ofLists, P],
      by decide, rfl, rfl⟩
  rw [heq] at hm
  simp [opponents, equivocators] at hm

/-- One early emission witnesses the failure of equality at its actual read point. -/
theorem early_cast_opponents_counterexample :
    ∃ e ∈ (tryVote sp 1 voter Φ 8).2,
      (8 : Time) < sp.ts e.msg.slot + sp.Δ ∧ e.msg.head = P.root ∧
      opponents sp Φ (View.ofLists P.acPayload) 1 g ≠
        opponents sp Φ (mergedVoteView sp e.readPoint Φ 2) 1 g := by
  obtain ⟨e, he, hes, heh, hep⟩ := early_cast
  refine ⟨e, he, by rw [hes]; decide, heh, ?_⟩
  have hv : mergedVoteView sp e.readPoint Φ 2 = mergedVoteView sp voter Φ 2 := by
    rw [empty_view]
    unfold mergedVoteView
    apply congrArg₂ View.mk <;> ext v <;>
      simp [voteView, voteViewList, View.ofLists, ShouldCountDeclaredVote,
        equivocators, ACState.poolAt, hep, Φ, tree, declaredHeadVotes,
        declaredSupportVotes, g, X, P, vg, vx]
    · rintro (rfl | rfl) <;> simp [hep]
    · rintro rfl
      simp [hep]
  rw [hv]
  exact early_opponents_differ

/-- A proposal in the frame is not enough: when it is not viable, the early call keeps
the original locks, even though its temporary unlock would drop an expired lock. -/
theorem early_reject_nonviable_proposal_keeps_locks :
    let Ψ : Frm sp.n Unit := { Φ with viableHeads := ∅ }
    let l : Lock := ⟨X.root, 1, false, 1⟩
    let A : ACState sp.n := { voter with locks := {l} }
    P ∈ Ψ.tree ∧
      (∀ dom, P ∉ Ψ.viableTree dom) ∧
      unlock sp A.locks Ψ 8 1 (mergedVoteView sp A Ψ 2) = ∅ ∧
      tryVote sp 1 A Ψ 8 = (A, []) ∧ A.locks = {l} := by
  dsimp only
  generalize hΨ : ({ Φ with viableHeads := ∅ } : Frm sp.n Unit) = Ψ
  generalize hl : (⟨X.root, 1, false, 1⟩ : Lock) = l
  generalize hA : ({ voter with locks := {l} } : ACState sp.n) = A
  have hlocks : A.locks = {l} := by rw [← hA]
  rw [← hlocks]
  have hlive : liveLocks sp A.locks Ψ 8 = ∅ := by
    ext l'
    simp [liveLocks, ← hA, ← hl, Lock.LiveAt, show sp.slot 8 = 2 from by decide]
  have hunlock : unlock sp A.locks Ψ 8 1 (mergedVoteView sp A Ψ 2) = ∅ := by
    ext l'
    simp [unlock, hlive]
  have htree (dom : Set (Blk sp.n Unit)) : Ψ.viableTree dom = ∅ := by
    ext B
    simp [Frame.viableTree, ← hΨ]
  have hanchor : getAnchor sp { A with locks := ∅ } Ψ 8 = g := by
    unfold getAnchor highestLiveLock
    rw [show liveLockBlocks sp ∅ Ψ 8 = ∅ by
      ext B; simp [liveLockBlocks, liveLocks], deepest_empty]
    rw [← hΨ]
    rfl
  have hwalk (sc : Blk sp.n Unit → Nat) (el : Blk sp.n Unit → Prop) :
      ∀ fuel, ghost sp ∅ sc el fuel g = g := by
    intro fuel
    cases fuel <;> simp [ghost, IsBest]
  refine ⟨by simp [Φ, tree], fun dom => by rw [htree]; simp, hunlock, ?_, ?_⟩
  swap
  · rfl
  unfold tryVote
  rw [show sp.slot 8 = 2 from by decide, ite_eq_right (by
    simp only [← hA, joined, voter, blockReceipt, ACState.initial]
    decide)]
  norm_num only
  simp only [↓reduceIte]
  rw [hunlock, htree, getHead, hanchor, hwalk,
    ite_eq_left ⟨by decide, Or.inr (by decide)⟩]

end Consensus.Goldilocks.AC.Test.EarlyProposal

end
