module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ScheduledPublication
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRestartOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Lemmas.Tactic.Linarith

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem dutiesCuts_append (v : V)
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E))
    (xs ys : List (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty) :
    dutiesCuts S P rho hn v nd (xs ++ ys) = dutiesCuts S P rho hn v nd xs ++
      dutiesCuts S P rho hn v (rho.runDuties v nd xs).1 ys := by
  induction xs generalizing nd with
  | nil => rw [List.nil_append, dutiesCuts_nil, rho.runDuties_nil, List.nil_append]
  | cons x xs ih =>
    rw [List.cons_append, dutiesCuts_cons, dutiesCuts_cons, ih,
      rho.runDuties_cons, List.append_assoc]

/-- Selection at a positive slot gives an actual native AC proposal call,
even before proving that the AC returns a proposal. -/
theorem scheduled_proposal_call (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s)) :
    ∃ k l, (nativeACTrace S P rho hn).CallAt (rho.ownKey v) k l ∧
      l.call = .proposal ∧
      (nativeACTrace S P rho hn).time k = (S.params (pubOf E) hn).ts s := by
  let t := (S.params (pubOf E) hn).ts s
  let clk : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E) :=
    ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock (rho.stateBefore i v).st t
      (Model.mempool rho.inbox v t), (rho.stateBefore i v).seen⟩
  let pre := proposalPrefix S P rho v i t
  have hpre : pre = (rho.runDuties v clk
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]).1 :=
    proposalPrefix_eq S P rho v i t
  let l : ACLabel (goldilocksNode (S.params (pubOf E) hn)) :=
    ⟨.proposal, (pre.st.1 hn).fg.toStore.toFrame, []⟩
  have ht : 0 ≤ t := le_trans (Int.natCast_nonneg s)
    (Goldilocks.Simulation.le_slotTime (S.params (pubOf E) hn).toParams s)
  have hslot : (skeleton (pubOf E) S.vote).grid.slotAt? 0 t = some s :=
    (Goldilocks.Simulation.slotAt?_zero_iff _ _ _).mpr
      ((S.params (pubOf E) hn).slotTime_eq s |>.symm |>.trans
        (Goldilocks.Simulation.slotTime_eq S hn s))
  have hd : (protoOf (compiled (AsChainShape.goldilocks S P)) E).duties t =
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
        .propose s hs :: [.poll t.toNat, .poll t.toNat] := by
    have hd := Goldilocks.Simulation.duties_eq (E := E) S t ht
    change (skeleton (pubOf E) S.vote).duties t = _ at hd ⊢
    rw [hd]
    dsimp only [Goldilocks.Simulation.dutiesInit]
    simp only [Skeleton.proposeAt, hslot, hs, dite_true]
    rfl
  have hm : Cut.ac l ∈ engineTickCuts S P rho hn v t (rho.stateBefore i v) := by
    rw [engineTickCuts_eq, hv.tick_awake _ _ (List.mem_of_getElem? he),
      ite_eq_left rfl, dutiesGossipCuts_eq]
    apply List.mem_append_left
    rw [hd, dutiesCuts_append]
    apply List.mem_append_right
    rw (config := { transparency := .default }) [dutiesCuts_cons]
    apply List.mem_append_left
    rw [← hpre]
    rw (config := { transparency := .default }) [dutyCuts_eq]
    have hrole : rho.ownKey v ∈ rho.sel
        ((protoOf (compiled (AsChainShape.goldilocks S P)) E).role (.propose s hs)) := hsel
    rw [ite_eq_left hrole]
    apply List.mem_append_left
    rw [actCuts_propose, proposalCuts_eq]
    exact List.mem_singleton_self _
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp
    (List.mem_map.mpr ⟨Cut.ac l, hm, rfl⟩ : (t, Cut.ac l) ∈
      (engineTickCuts S P rho hn v t (rho.stateBefore i v)).map (fun c => (t, c)))
  rw [← timedCutsAt_tick S P rho hn v i t he] at hj
  have h := nativeTrace_at S P rho hn he hj
  refine ⟨_, l, (nativeACTrace_callAt S P rho hn _ _ _).mpr
    ⟨h.1, h.2.2.2.2.1⟩, rfl, ?_⟩
  exact (nativeACTrace_time_eq S P rho hn _).trans h.2.1

private theorem restartTime_origin (y : Fin (Fintype.card V)) (k : Nat) :
    ((nativeACTrace S P rho hn).state y k).restartTime = ⊥ ∨
      ∃ j < k, (nativeACTrace S P rho hn).RestartAt y j ∧
        ((nativeACTrace S P rho hn).state y k).restartTime =
          ((nativeACTrace S P rho hn).time j : WithBot Time) := by
  classical
  let tr := nativeACTrace S P rho hn
  induction k with
  | zero =>
    left
    rw [Trace.state, nativeACTrace_init_eq, nativeTrace_init_eq]
    change (((protoOf (compiled (AsChainShape.goldilocks S P)) E).init
      (rho.ownKey (rho.key y)) (fun r => decide (rho.ownKey (rho.key y) ∈ rho.sel r))
      (rho.voteIO (rho.key y))).1 hn).node.ac.restartTime = ⊥
    dsimp only [protoOf, compiled, compile, withMempool,
      AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    change (S.vote.installVote
      (fun r => decide (rho.ownKey (rho.key y) ∈ rho.sel r))
      (goldilocksNode (S.params (pubOf E) hn)).initial).restartTime = ⊥
    unfold VoteBinding.installVote
    split <;> rfl
  | succ k ih =>
    change (tr.state y (k + 1)).restartTime = ⊥ ∨ _
    by_cases hc : ∃ l, tr.CallAt y k l
    · obtain ⟨l, hc⟩ := hc
      have he := nativeACTrace_exec S P rho hn hc.2
      rw [hc.1] at he
      have hp : tr.post k = _ := (congrArg Prod.fst he).symm
      have hstate : tr.state y (k + 1) = tr.post k := by
        rw [Trace.state, ite_eq_left ⟨hc.1, by rw [hc.2]; exact Option.some_ne_none _⟩]
      rw [hstate, hp]
      by_cases hl : l.call = .restart
      · right
        refine ⟨k, Nat.lt_succ_self _, ⟨l, hc, hl⟩, ?_⟩
        rw [hl]
        rfl
      · rw [AC.step_restartTime y _ _ _ _ hl]
        rcases ih with ih | ⟨j, hj, hr, htime⟩
        · exact Or.inl ih
        · exact Or.inr ⟨j, by omega, hr, htime⟩
    · have hstate : tr.state y (k + 1) = tr.state y k := by
        rw [Trace.state, ite_eq_right]
        rintro ⟨hy, hl⟩
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hl
        exact hc ⟨l, hy, hl⟩
      rw [hstate]
      rcases ih with ih | ⟨j, hj, hr, htime⟩
      · exact Or.inl ih
      · exact Or.inr ⟨j, by omega, hr, htime⟩

/-- At a positive slot boundary, an awake catch-up interval rules out every
restart later than the previous slot start. -/
theorem ready_proposal_joined (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k s : Nat} {c : Time} (hs : 0 < s)
    (hc : 4 * (S.params (pubOf E) hn).Δ ≤ c + 1)
    (ht : (nativeACTrace S P rho hn).time k = (S.params (pubOf E) hn).ts s)
    (hw : ∀ u, max 0 ((S.params (pubOf E) hn).ts s - c - 1) ≤ u →
      u ≤ (S.params (pubOf E) hn).ts s → (nativeACTrace S P rho hn).awake y u) :
    AC.joined (S.params (pubOf E) hn) ((nativeACTrace S P rho hn).state y k)
      ((S.params (pubOf E) hn).ts s) := by
  let sp := S.params (pubOf E) hn
  have hΔ := sp.toParams.hΔ
  have hslot : sp.slot (sp.ts s) = s :=
    AC.slot_of_mem sp s le_rfl (by simp only [AC.ACParams.ts]; push_cast; nlinarith)
  have hprev : 0 ≤ sp.ts ((s : Int) - 1) := by
    simp only [AC.ACParams.ts]
    have hs' : (1 : Int) ≤ s := by exact_mod_cast hs
    positivity
  have hstart : max 0 (sp.ts s - c - 1) ≤ sp.ts ((s : Int) - 1) := by
    apply max_le hprev
    simp only [AC.ACParams.ts]
    nlinarith
  unfold AC.joined
  rw [hslot]
  rcases restartTime_origin S P rho hn y k with hbot | ⟨j, hj, hr, hstamp⟩
  · rw [hbot]
    exact bot_le
  · rw [hstamp]
    apply WithBot.coe_le_coe.mpr
    obtain ⟨i, t, he, _, hjtime⟩ := nativeACTrace_restart_origin S P rho hn hr
    have hrt : t ≤ sp.ts s := by
      rw [← hjtime, ← ht]
      rw [nativeACTrace_time_eq, nativeACTrace_time_eq]
      exact nativeTrace_time_mono S P rho hn hv hj.le
    obtain ⟨_, _, hsleep⟩ := hv.restart_at_wake _ _ (List.mem_of_getElem? he)
    have hbefore : t - 1 < max 0 (sp.ts s - c - 1) := by
      by_contra hb
      have haw := hw (t - 1) (le_of_not_gt hb) (by linarith)
      have haw' := (nativeTrace_awake_iff S P rho hn y _).mp
        ((nativeACTrace_awake_iff S P rho hn y _).mp haw)
      rw [hsleep] at haw'
      cases haw'.1
    change (nativeACTrace S P rho hn).time j ≤ _
    rw [hjtime]
    have htb : t ≤ max 0 (sp.ts s - c - 1) := by
      have h := Int.add_one_le_iff.mpr hbefore
      simpa only [sub_add_cancel] using h
    exact htb.trans hstart

/-- Native readiness suffices for a successful AC return in any proposal frame. -/
theorem ready_proposal_returns (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k s : Nat} {c : Time} (hs : 0 < s)
    (hc : 4 * (S.params (pubOf E) hn).Δ ≤ c + 1)
    (ht : (nativeACTrace S P rho hn).time k = (S.params (pubOf E) hn).ts s)
    (hw : ∀ u, max 0 ((S.params (pubOf E) hn).ts s - c - 1) ≤ u →
      u ≤ (S.params (pubOf E) hn).ts s → (nativeACTrace S P rho hn).awake y u)
    (f : (goldilocksNode (S.params (pubOf E) hn)).Frm) :
    ∃ d p, ((goldilocksNode (S.params (pubOf E) hn)).proposal
      ((nativeACTrace S P rho hn).state y k) f ((S.params (pubOf E) hn).ts s)).2 =
        some (d, p) := by
  have hj := ready_proposal_joined S P rho hn hv hs hc ht hw
  cases hp : ((goldilocksNode (S.params (pubOf E) hn)).proposal
      ((nativeACTrace S P rho hn).state y k) f ((S.params (pubOf E) hn).ts s)).2 with
  | none =>
    exfalso
    exact (AC.acProposal_none_iff.mp hp) hj
  | some dp => exact ⟨dp.1, dp.2, rfl⟩

/-- A selected ready duty makes an actual proposal call with a successful return. -/
theorem scheduled_proposal_returns (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    {c : Time} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hc : 4 * (S.params (pubOf E) hn).Δ ≤ c + 1)
    (hw : ∀ u, max 0 ((S.params (pubOf E) hn).ts s - c - 1) ≤ u →
      u ≤ (S.params (pubOf E) hn).ts s →
        (nativeACTrace S P rho hn).awake (rho.ownKey v) u) :
    ∃ k l d p, (nativeACTrace S P rho hn).CallAt (rho.ownKey v) k l ∧
      l.call = .proposal ∧
      (nativeACTrace S P rho hn).time k = (S.params (pubOf E) hn).ts s ∧
      ((goldilocksNode (S.params (pubOf E) hn)).proposal
        ((nativeACTrace S P rho hn).state (rho.ownKey v) k) l.frame
        ((S.params (pubOf E) hn).ts s)).2 = some (d, p) := by
  obtain ⟨k, l, hcall, hl, ht⟩ := scheduled_proposal_call S P rho hn hv hs he hsel
  obtain ⟨d, p, hp⟩ := ready_proposal_returns S P rho hn hv hs hc ht hw l.frame
  exact ⟨k, l, d, p, hcall, hl, ht, hp⟩

end Consensus.Goldilocks.Dynasty
end
