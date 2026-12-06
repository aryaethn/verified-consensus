module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceInput
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Events
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedPhaseOrder
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedMessageOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ProposalQueue
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions

public section
namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Native AC emissions cannot originate in proposal, toFG or restart calls.
Tick emissions occur only in the AC voting phase. -/
theorem nativeACTrace_vote_call (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (nativeACTrace S P rho hn) y k l e) :
    (l.call = .tick → (nativeACTrace S P rho hn).time k =
      (S.params (pubOf E) hn).ts ((S.params (pubOf E) hn).slot
        ((nativeACTrace S P rho hn).time k)) + (S.params (pubOf E) hn).Δ) ∧
      l.call ≠ .proposal ∧ l.call ≠ .toFG ∧ l.call ≠ .restart := by
  have hx := nativeACTrace_exec S P rho hn hc.1.2
  rw [hc.1.1] at hx
  have he : e ∈ ((goldilocksNode (S.params (pubOf E) hn)).step y
      ((nativeACTrace S P rho hn).state y k) l.frame
      ((nativeACTrace S P rho hn).time k) l.call).2 := by
    rw [hx]
    exact hc.2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at he
  · exact (AC.acOnTick_vote_phase (List.ne_nil_of_mem he)).2
  · simp [ACInterface.step] at he
  · simp [ACInterface.step] at he
  · change e ∈ (AC.acRestart _ y _ l.frame _).2 at he
    rw [((AC.restart_state _) _ y _ l.frame _
      (nativeACTrace_frame_ok S P rho hn hc.1)
      (by rw [nativeACTrace_time_eq]; exact nativeTrace_time_nonneg S P rho hn hv k)).1] at he
    simp at he

/-- At a slot start every native vote comes from a block or message call. -/
theorem nativeACTrace_slot_vote_call (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k s : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (nativeACTrace S P rho hn) y k l e)
    (ht : (nativeACTrace S P rho hn).time k = (S.params (pubOf E) hn).ts s) :
    (∃ B, l.call = .block B) ∨ ∃ m, l.call = .message m := by
  obtain ⟨htick, hp, hf, hr⟩ := nativeACTrace_vote_call S P rho hn hv hc
  have hn : l.call ≠ .tick := by
    intro h
    have he := htick h
    rw [ht] at he
    exact slotStart_not_vote_phase s he
  cases hl : l.call with
  | tick => exact (hn hl).elim
  | proposal => exact (hp hl).elim
  | toFG => exact (hf hl).elim
  | restart => exact (hr hl).elim
  | block B => exact Or.inl ⟨B, rfl⟩
  | message m => exact Or.inr ⟨m, rfl⟩

/-- A block call in a native slot-start tick belongs to the selected
proposal duty, including the actual own-publication release fold. -/
theorem engineTickCuts_slot_block_selected (hv : rho.ExecutionValid)
    {v : V} {i s : Nat}
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : .ac l ∈ engineTickCuts S P rho hn v ((S.params (pubOf E) hn).ts s)
      (rho.stateBefore i v))
    {B : (goldilocksNode (S.params (pubOf E) hn)).Blk} (hb : l.call = .block B) :
    0 < s ∧ rho.ownKey v ∈ rho.sel (.proposer s) := by
  rw [engineTickCuts_eq] at hc
  split at hc
  · rw [dutiesGossipCuts_eq] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨pre, post, r, hr, hd, hsel, _⟩ :=
        dutiesCuts_block_proposal_origin S P rho hn v _ _ l hc B hb
      obtain ⟨_, ht⟩ := scheduled_proposal_prefix_unique S P hn _
        (hv.in_horizon _ (List.mem_of_getElem? he)).1 pre post r hr hd
      rw [(S.params (pubOf E) hn).slotTime_eq] at ht
      have hsr : s = r := by
        have hΔ := (S.params (pubOf E) hn).toParams.hΔ
        change 4 * (S.params (pubOf E) hn).Δ * (s : Int) =
          4 * (S.params (pubOf E) hn).Δ * (r : Int) at ht
        have hcast : (s : Int) = (r : Int) :=
          mul_left_cancel₀ (mul_pos (by decide) hΔ).ne' ht
        exact_mod_cast hcast
      subst r
      exact ⟨hr, hsel⟩
    · exact (releaseCuts_gossip_no_ac S P rho hn _ _ _ _ l hc).elim
  · cases hc

/-- A slot-start vote in a phase-at-most-one native group is an own block
call in the selected proposer's actual tick, not an incoming message. -/
theorem nativeACTrace_slot_vote_in_early_group (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {j k s : Nat}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (nativeACTrace S P rho hn) y k l em)
    (ht : (nativeACTrace S P rho hn).time k = (S.params (pubOf E) hn).ts s)
    (hg : (projectedTrace S P rho hn).InGroupWith
      (nativeEventLabels S P rho hn (projectedTrace S P rho hn) proposer dg)
      y j k ((S.params (pubOf E) hn).ts s) tag)
    (hp : tag.phase ≤ 1) :
    ∃ B i, l.call = .block B ∧ 0 < s ∧ y ∈ rho.sel (.proposer s) ∧
      rho.events[i]? = some (.tick (rho.key y) ((S.params (pubOf E) hn).ts s)) ∧
      j = nativeCutMap S P rho hn i := by
  have hpublic : (S.params (pubOf E) hn).toParams.IsPublic
      ((S.params (pubOf E) hn).ts s) := by
    exact ⟨4 * (s : Int), by simp only [AC.ACParams.ts]; ring⟩
  obtain ⟨i, e, he, hj, htime, hphase, hilen⟩ := nativeTrace_group_phase S P rho hn
    (projectedTrace S P rho hn) (projectedTrace_node S P rho hn)
    (projectedTrace_time S P rho hn) (projectedTrace_event S P rho hn)
    (projectedTrace_pos S P rho hn) (projectedTrace_label S P rho hn)
    proposer dg hv hpublic hg.1
  obtain ⟨b, eb, hb, hjb, _, hls⟩ := nativeTrace_group_origin S P rho hn
    (projectedTrace S P rho hn) (projectedTrace_node S P rho hn)
    (projectedTrace_event S P rho hn) (projectedTrace_pos S P rho hn)
    (projectedTrace_label S P rho hn) _ hg.1
  have hblen : 0 < (nativeEventAddresses S P rho hn b).length := by
    have hne := hg.1.1
    rw [hls] at hne
    rw [nativeEventAddresses_length S P rho hn hb]
    simpa only [List.length_map] using List.length_pos_iff.mpr hne
  have hcn := (nativeACTrace_callAt S P rho hn y k l).mp hc.1
  obtain ⟨a, q, ea, ha, hq, hk, _⟩ := nativeTrace_origin S P rho hn hcn.2
  have hai : a = i := by
    have hbi : b = i := by
      exact nativeCutMap_unique_nonempty S P rho hn hblen hilen (hjb.symm.trans hj)
    subst b
    cases he.symm.trans hb
    have hz := List.length_pos_iff.mpr hg.1.1
    have hlo := hg.2.1
    have hhi := hg.2.2
    have hgidx := (hg.1.2.1 (k - j) (by omega)).2.2.1
    rw [Nat.add_sub_cancel' hg.2.1] at hgidx
    rw [projectedTrace_event, projectedTrace_event] at hgidx
    have hstart : (nativeTrace S P rho hn).event j = i := by
      have hilen : 0 < (timedCutsAt S P rho hn e.node i).length := by
        rwa [nativeEventAddresses_length S P rho hn he] at hblen
      have hfirst := nativeTrace_at S P rho hn he (List.getElem?_eq_getElem hilen)
      rw [hj]
      simpa only [Nat.add_zero] using hfirst.2.2.1
    have hcur := (nativeTrace_at S P rho hn ha hq).2.2.1
    rw [← hk] at hcur
    exact hcur.symm.trans (hgidx.trans hstart)
  subst a
  cases he.symm.trans ha
  have hkey : e.node = rho.key y := by
    have hn' := (nativeTrace_at S P rho hn he hq).1
    rw [← hk, hcn.1] at hn'
    exact (rho.key.apply_symm_apply e.node).symm.trans (congrArg rho.key hn'.symm)
  have hphase' : e.phase ≤ 1 := hphase ▸ hp
  cases e with
  | deliver v o t => simp [Model.Event.phase] at hphase'
  | restart v t =>
    dsimp only [Model.Event.node] at hq
    rw [timedCutsAt_restart S P rho hn v i t he, restartCuts_eq] at hq
    have hm := List.mem_of_getElem? hq
    simp only [Node.restart, Node.acCall, List.mem_map, List.mem_singleton] at hm
    obtain ⟨c, rfl, heq⟩ := hm
    have heq' := congrArg (fun z => match z.2 with | .ac l => l.call | _ => .restart) heq
    change ACInterface.Call.restart = l.call at heq'
    exact ((nativeACTrace_vote_call S P rho hn hv hc).2.2.2 heq'.symm).elim
  | tick v t =>
    change v = rho.key y at hkey
    change t = _ at htime
    subst v t
    dsimp only [Model.Event.node] at hq
    rw [timedCutsAt_tick S P rho hn _ i _ he] at hq
    obtain ⟨c, hm, heq⟩ := List.mem_map.mp (List.mem_of_getElem? hq)
    cases Prod.mk.inj heq |>.2
    rcases nativeACTrace_slot_vote_call S P rho hn hv hc ht with ⟨B, hb⟩ | ⟨m, hm'⟩
    · obtain ⟨hs, hsel⟩ := engineTickCuts_slot_block_selected S P rho hn hv he hm hb
      exact ⟨B, i, hb, hs, by simpa only [Model.Run.ownKey,
        rho.key.symm_apply_apply] using hsel, he, hj⟩
    · exact (engineTickCuts_no_message S P rho hn _ _ _ l hm m hm').elim

end Consensus.Goldilocks.Dynasty.Simulation
end
