module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ResetVoterFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.PivotGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.LabelTime
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The native reset pivot of a post-drain proposal

`Healing.proposal_pivot_of_supports` on the projected trace with the reset old set: the high
origins written before `t_u` and, under the high-source cover, the healed members written before
the proposal call with a label below `u`. Suffix viability is the native reset proposal floor;
the vote anchors are the native reset vote anchor; the votes extend the healed members by the
cover. The passage of the old set below the duty head, the high-origin vote extension, the
proposal-start support and the older live locks stay inputs. -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

set_option backward.isDefEq.respectTransparency false in
/-- **The native reset pivot.** For the actual honest proposal call `(p, i)` of slot `u` at `t_u`
after the drain of the reset time `a`, with duty head `d.head` the parent of the actual proposal
`B`: there is a pivot `D` between the walk's start and `d.head` whose walk to `d.head` is through
viable heads, and every honest cast of slot `u` by `b` before which every honest slot-`u` vote
heads `B` passes from its anchor to its ghost head through `B` or through that walk. -/
theorem native_reset_pivot {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (ahead : Time) (hahead : 0 ≤ ahead)
    (hbP : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    (g a b : Time)
    (hz0 : 0 ≤ Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g)
    (hzb : Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g ≤ run.2.horizon)
    (law) (labels) (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))) (ini) (ownOrigin)
    (hrun : Growing.LocalRunWith law labels proposer dg
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      (fun v : AC.Vote (Fintype.card V) => v.val)
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) ini ownOrigin)
    (pairing : Compose.EventPairing labels)
    (events : Compose.SelectedEventLaws (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) labels)
    (calendar : Compose.TickCalendar labels) (acIni) (K)
    (hac : AC.Growing.ACRun proposer (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) acIni)
    (hK : Compose.Growing.CommitteeFacts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K)
    (hfrac : ∀ t, 0 ≤ t → t ≤ b → ∀ r : Nat, AC.gbar g ≤ (S.params (Model.pubOf run.1) hn).ts r →
      (S.params (Model.pubOf run.1) hn).ts r ≤ t →
      2 * (K.committee r ∩ ((fun t => {y | run.2.key y ∉ run.2.faultyAt t}) t)ᶜ).ncard <
          (S.params (Model.pubOf run.1) hn).committeeSize)
    (hpos : 0 < (S.params (Model.pubOf run.1) hn).committeeSize)
    (c : Nat)
      (hsnap : Healing.FirstCutAfter (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) c
      (Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g))
    (reset : Healing.Growing.IsReset (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine (S.params (Model.pubOf run.1) hn) g b ∨
      Healing.Growing.HighSourceCover (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b)
    (hbh : b ≤ run.2.horizon)
    {p : Fin (Fintype.card V)} {i u : Nat}
    (hp : run.2.key p ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i))
    {ellp : ACLabel (goldilocksNode (S.params (Model.pubOf run.1) hn))}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hci : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC.CallAt p i ellp)
      (hcall : ellp.call = .proposal)
    (hd :
      (AC.acProposal (S.params (Model.pubOf run.1) hn)
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC.state p i) ellp.frame
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i)).2 =
      some (d, pay))
    (hti : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i =
      (S.params (Model.pubOf run.1) hn).ts u)
      (hib : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ b)
    (hgu : AC.gbar g ≤ (S.params (Model.pubOf run.1) hn).ts u)
    (hR : Healing.drainTime (S.params (Model.pubOf run.1) hn) a ≤
      (S.params (Model.pubOf run.1) hn).ts u)
    {B : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
      (hBU : B ∈
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}))) (hBQ : B.parent = some d.head.root)
    (hpassHigh : ∀ O,
      (∃ x r l, Healing.Growing.HighOrigin (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g x r l O ∧
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time r <
        (S.params (Model.pubOf run.1) hn).ts u) → Anc
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) O d.head)
    (hpassHealed : Healing.Growing.HighSourceCover
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b → ∀ C s,
      Healing.Growing.HealedMemberBefore (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b C s i → s < u → Anc
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) C d.head)
    (hvotesHigh : ∀ k, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ b → ∀ x r l
      O,
      Healing.Growing.HighOrigin (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g x r l O →
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time r ≤ b →
      ∀ y ell e, run.2.key y ∉ run.2.faultyAt
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k) →
      AC.CastAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y k ell e → l <
        e.msg.slot → AC.VoteExtends
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) e.msg O)
    (hstart : ∀ y j ell e, run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j) →
      AC.CastAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y j ell e →
        e.msg.slot = u → (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j ≤ b →
      Anc
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) d.start
        (AC.getHead (S.params (Model.pubOf run.1) hn) e.readPoint ell.frame
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j)
        (ell.frame.viableTree
        (AC.voteDomain (S.params (Model.pubOf run.1) hn) e.readPoint ell.frame u))
        (AC.mergedVoteView (S.params (Model.pubOf run.1) hn) e.readPoint ell.frame u)
        ((u : Int) - 1)))
    (hlocks : ∀ y j ell e, run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j) →
      AC.CastAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y j ell e →
        e.msg.slot = u → (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j ≤ b →
      ∀ l ∈ e.readPoint.locks, l.slot ≠ u → (S.params (Model.pubOf run.1) hn).slot
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j) ≤ l.slot +
        (S.params (Model.pubOf run.1) hn).k →
      ∀ L ∈ ell.frame.tree, L.root = l.block → Anc
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) (ell.frame.viableAncestor L) d.head) :
    ∃ D, ellp.frame.Anc d.start D ∧ ellp.frame.Anc D d.head ∧
      (∀ X, ellp.frame.Anc D X → ellp.frame.Anc X d.head → X ∈ ellp.frame.viableHeads) ∧
      ∀ y j ell e, run.2.key y ∉ run.2.faultyAt
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j) →
        AC.CastAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y j ell e →
          e.msg.slot = u → (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j ≤ b →
        (∀ x j' e', run.2.key x ∉ run.2.faultyAt
          ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j') → j' < j →
          AC.VoteAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC x j' e' →
            e'.msg.slot = u → e'.msg.head = B.root) →
        ∃ X, (X = B ∨ (ellp.frame.Anc D X ∧ ellp.frame.Anc X d.head)) ∧
          ell.frame.Anc
            (AC.getAnchor (S.params (Model.pubOf run.1) hn) e.readPoint ell.frame
            ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j)) X ∧
          ell.frame.Anc X
            (AC.getHead (S.params (Model.pubOf run.1) hn) e.readPoint ell.frame
            ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j)
            (ell.frame.viableTree
            (AC.voteDomain (S.params (Model.pubOf run.1) hn) e.readPoint ell.frame u))
            (AC.mergedVoteView (S.params (Model.pubOf run.1) hn) e.readPoint ell.frame u)
            ((u : Int) - 1)) := by
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy)
    run.2 hn (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  have hΔ := (S.params (Model.pubOf run.1) hn).toParams.hΔ
  have hU := hac.localRun.coherent
  have hih : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ run.2.horizon :=
      hib.trans hbh
  have ht := hrun.time_nonneg i
  have hpre : ∀ q < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i := fun _ h => hrun.time_mono
      h.le
  have hfr := src.frame p i ellp hp hih (Compose.projAC_callAt.mp hci)
  have hPhi : FrameOK ellp.frame := hfr ▸ G.frameOK p i
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i) ht hih hpre hp
  have hPhiU : ellp.frame.tree ⊆
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) := by
    intro W hW
    rw [hfr] at hW
    exact ⟨p, i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i, ht, hpre, hp, hW.1⟩
  -- the cast frames, heads and bounds of eligible casts
  have castFrame : ∀ {y j ell e}, run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j) →
      AC.CastAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y j ell e →
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j ≤ b →
      FrameOK ell.frame ∧ ell.frame.tree ⊆
          ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
          (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) := by
    intro y j ell e hy hc hjb
    have hj0 := hrun.time_nonneg j
    have hjpre : ∀ q < j, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j := fun _ h => hrun.time_mono
        h.le
    have hfy := src.frame y j ell hy (hjb.trans hbh) (Compose.projAC_callAt.mp hc.1)
    refine
        ⟨hfy ▸ G.frameOK y j ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j) hj0
        (hjb.trans hbh) hjpre hy, ?_⟩
    intro W hW
    rw [hfy] at hW
    exact
        ⟨y, j, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j, hj0, hjpre, hy, hW.1⟩
  refine
      (Healing.proposal_pivot_of_supports
      (tr := (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)) (u := u) hU hPhi hPhiU hd hBQ
    {O |
      (∃ x r l, Healing.Growing.HighOrigin (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g x r l O ∧
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time r <
      (S.params (Model.pubOf run.1) hn).ts u) ∨
      (Healing.Growing.HighSourceCover (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b ∧
        ∃ s, Healing.Growing.HealedMemberBefore
          (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
          (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g a b O s i ∧ s < u)}
    (fun y j ell e => run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j) ∧
      AC.CastAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y j ell e ∧
        e.msg.slot = u ∧ (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j ≤ b ∧
      ∀ x j' e', run.2.key x ∉ run.2.faultyAt
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j') → j' < j →
        AC.VoteAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC x j' e' →
          e'.msg.slot = u → e'.msg.head = B.root)
    (fun O hO => hO.elim (hpassHigh O) fun ⟨hc, s, hM, hs⟩ => hpassHealed hc O s hM hs)
    ?_ (fun y j ell e h => castFrame h.1 h.2.1 h.2.2.2.1) ?_
    (fun y j ell e h => hstart y j ell e h.1 h.2.1 h.2.2.1 h.2.2.2.1) ?_ ?_).imp
    fun D ⟨hsD, hDQ, hV, h⟩ =>
      ⟨hsD, hDQ, hV, fun y j ell e hy hc hes hjb hE => h y j ell e ⟨hy, hc, hes, hjb, hE⟩⟩
  · -- suffix viability from the native reset proposal floor
    intro D hDt hsD hDold
    refine Healing.proposal_suffix_viable_of_floor hPhi hPhiU hfr hd hDt hsD ?_
    intro X hX hDX
    exact (native_reset_proposal_floor S P run hn hv hcol hb hobs g a b hz0 hzb law labels
      proposer dg ini ownOrigin hrun pairing acIni K hac hK hfrac c hsnap reset hcover hbh hp hci
      hcall hti hib hgu hR (W := X)
      (fun x r l O ho hrt => (hDold O (Or.inl ⟨x, r, l, ho, hrt⟩)).trans hDX)
      (fun hc C s hM hs => (hDold C (Or.inr ⟨hc, s, hM, hs⟩)).trans hDX)).2 hX
  · -- cast heads
    intro y j ell e h
    obtain ⟨hy, hc, hes, hjb, -⟩ := h
    have hr' := (hac.upTo (hrun.time_nonneg j)).localRun
    have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
    exact hes ▸ (AC.castAt_specU hr'.toU hy hc').2.2.2
  · -- votes extend the old set
    intro O hO y j ell e h
    obtain ⟨hy, hc, hes, hjb, -⟩ := h
    rcases hO with ⟨x, r, l, ho, hrt⟩ | ⟨hcv, s, hM, hs⟩
    · have hl : l < u := by
        obtain ⟨_, _, ⟨CV, ell', D', _, hfl, _⟩, _⟩ := id ho
        have hw : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time r =
            (S.params (Model.pubOf run.1) hn).ts l + 6 * (S.params (Model.pubOf run.1) hn).Δ ∨
            (S.params (Model.pubOf run.1) hn).slot
            ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time r) = l := by
          rcases hfl with ⟨ell'', C', hu, -⟩ | ⟨_, _, _, hsl, _⟩
          · exact Or.inl hu.2.2.1
          · exact Or.inr hsl
        exact Healing.Growing.Outcome.label_lt_of_le_ts (hrun.time_nonneg r) hw hrt.le
          (fun _ _ h => absurd h hrt.ne)
      exact hvotesHigh j hjb x r l O ho (by linarith) y ell e hy hc (hes ▸ hl)
    · exact hcv.s2 O s hM.healedOrigin y j e (Compose.Growing.hVoteAt_iff.2 ⟨hy, ell, hc⟩) hjb
        (hes ▸ hs)
  · -- the vote anchors from the native reset vote anchor
    intro D hDU hQU hDQ hDold y j ell e h
    obtain ⟨hy, hc, hes, hjb, hE⟩ := h
    exact native_reset_vote_anchor S P run hn hv hcol hb hobs ahead hahead hbP g a b hz0 hzb law
      labels proposer dg ini ownOrigin hrun pairing events calendar acIni K hac hK hfrac hpos c
          hsnap
      reset hcover hti hgu hR hBU hBQ hQU hDQ
      (fun x r l O ho hrt => hDold O (Or.inl ⟨x, r, l, ho, hrt⟩))
      (fun hc C s hM hs => hDold C (Or.inr ⟨hc, s, hM, hs⟩))
      y j hy (hjb.trans hbh) hjb hc hes hE (hlocks y j ell e hy hc hes hjb)

end Consensus.Goldilocks.Dynasty

end
