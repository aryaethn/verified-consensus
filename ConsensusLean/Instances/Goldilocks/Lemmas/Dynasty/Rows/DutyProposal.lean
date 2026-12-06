module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ScheduledPublication
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace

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

end Consensus.Goldilocks.Dynasty
end
