module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedOwnBlock
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDutyOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTickInput

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem scheduled_duty_fg_accept (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {v : V} {i s : Nat} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hh : v ∉ rho.faultyAt ((S.params (pubOf E) hn).ts s))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {p : AC.Payload (Fintype.card V)}
    (hp : ((goldilocksNode (S.params (pubOf E) hn)).proposal
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node.ac
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame
      ((S.params (pubOf E) hn).ts s)).2 = some (d, p))
    {B : Blk (S.params (pubOf E) hn)} {acc : Bool}
    (hc : .fg (.block B acc) ∈ dutyCuts S epochOf rho hn v
      (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)) (.propose s hs)) :
    acc = true := by
  let sp := S.params (pubOf E) hn
  let pre := proposalPrefix S epochOf rho v i (sp.ts s)
  let st := pre.st.1 hn
  let atts := st.fg.toStore.proposalAttestations d.head
  let h : Blocks.Header Info := ⟨parentRef sp.genesisRoot (some d.head.root), s,
    encodeTxs pre.st.2, encodeInfo atts p⟩
  let C : Blk sp := ⟨taggedRoot sp.genesisRoot (rho.hash h), some d.head.root,
    s, rho.ownKey v, encodeTxs pre.st.2, atts, p⟩
  have hpnode : (NodeAsChainShape.propose (wireCodec sp S.vote st.envelope.voteIO)
      (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E))) st s).2 =
      some (parentRef sp.genesisRoot (some d.head.root), encodeInfo atts p,
        payloadObjs atts p) := by
    unfold NodeAsChainShape.propose
    dsimp only [AsChainShape.adapter]
    rw [proposalPrefix_now S epochOf rho hn]
    rw (config := { transparency := .default }) [hp]
    rfl
  have hg := proposal_guards st (S.sign (pubOf E)) (S.release (pubOf E)) s pre.seen
    (proposalPrefix_published S epochOf rho hn hv v i s) hpnode (rho.ownKey v)
    (encodeTxs pre.st.2)
  have hg' : Model.releasable pre.seen (blockObj sp C) = true ∧
      (protoOf
          (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).dependencies.ready
        (Model.closure pre.seen) (blockObj sp C) = true := hg
  have hrel : (rho.dutyStep v pre (.propose s hs)).2 = [blockObj sp C] :=
    proposalPrefix_duty_released S epochOf rho hn hv v i s hs hsel _ _ _ hpnode
  have hobs : blockObj sp C ∈ rho.Observed :=
    scheduled_candidate_observed S epochOf rho hn hv hs he (hrel ▸ List.mem_singleton_self _)
  obtain ⟨next, ha⟩ := scheduled_proposal_admitted S epochOf rho hn hv hcol hs he hsel hh
    hp hobs rfl rfl rfl rfl
  have hp' : ((goldilocksNode sp).proposal st.node.ac st.fg.toStore.toFrame
      st.envelope.now).2 = some (d, p) := by
    rw [proposalPrefix_now S epochOf rho hn]
    exact hp
  have hcand := own_proposal_candidate S epochOf rho hn v pre s hs hsel hp'
  have hc1 := own_proposal_duty_accept S epochOf rho hn v pre s hs hsel C hcand hg'
    (Option.some_ne_none _) rfl (by
      rw [proposalPrefix_now S epochOf rho hn]
      exact (Goldilocks.Simulation.slotOf_slotTime sp.toParams s).ge) ha
  have hcuts := own_proposal_duty_cuts S epochOf rho hn v pre s hs hsel C hcand hg'
    (Option.some_ne_none _) rfl
  rw [hcuts, proposalCuts_eq] at hc hc1
  simp only [List.singleton_append, List.getElem?_cons_succ] at hc1
  let post := (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
    pre.st (.propose s hs)).1.1 hn)
  rcases Node.onBlock_cuts_cases AsChainShape.encodeAC post.envelope.self post.envelope.now
      post.node C with h | h | ⟨fg, _, _, h⟩
  · rw [h] at hc1; cases hc1
  · rw [h] at hc1; cases hc1
  · rw [h] at hc
    simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h
    · cases h
    · exact congrArg (fun c : Cut (goldilocksNode sp) =>
        match c with | .fg (.block _ accepted) => accepted | _ => false) h
    · cases h

omit [DecidableEq V] in
private theorem duties_fg_origin (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) ds
    {B : Blk (S.params (pubOf E) hn)} {acc : Bool}
    (hc : .fg (.block B acc) ∈ dutiesCuts S epochOf rho hn v nd ds) :
    ∃ pre post s hs, ds = pre ++ .propose s hs :: post ∧
      rho.ownKey v ∈ rho.sel (.proposer s) ∧
      .fg (.block B acc) ∈ dutyCuts S epochOf rho hn v
        (rho.runDuties v nd pre).1 (.propose s hs) := by
  induction ds generalizing nd with
  | nil => rw [dutiesCuts_nil] at hc; cases hc
  | cons d ds ih =>
    rw [dutiesCuts_cons] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨s, hs, rfl, hsel, _⟩ := dutyCuts_fg_proposal_origin S epochOf rho hn v nd d B acc hc
      exact ⟨[], ds, s, hs, rfl, hsel, hc⟩
    · obtain ⟨pre, post, s, hs, hd, hsel, hc⟩ := ih _ hc
      exact ⟨d :: pre, post, s, hs, by rw [hd]; rfl, hsel,
        by simpa only [rho.runDuties_cons] using hc⟩

private theorem tick_fg_accept (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) (hh : v ∉ rho.faultyAt t)
    {B : Blk (S.params (pubOf E) hn)} {acc : Bool}
    (hc : .fg (.block B acc) ∈ engineTickCuts S epochOf rho hn v t (rho.stateBefore i v)) :
    acc = true := by
  rw [engineTickCuts_eq] at hc
  split at hc
  · rw [dutiesGossipCuts_eq] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨pre, post, s, hs, hd, hsel, hc⟩ := duties_fg_origin S epochOf rho hn v _ _ hc
      obtain ⟨hpre, ht⟩ := scheduled_proposal_prefix_unique S epochOf hn t
        (hv.in_horizon _ (List.mem_of_getElem? he)).1 pre post s hs hd
      subst pre
      rw [← proposalPrefix_eq] at hc
      have hts : t = (S.params (pubOf E) hn).ts s :=
        ht.trans ((S.params (pubOf E) hn).slotTime_eq s)
      rw [hts] at he hh hc
      have hex : ∃ d p, ((goldilocksNode (S.params (pubOf E) hn)).proposal
          ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node.ac
          ((proposalPrefix S epochOf rho v i
              ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame
          ((S.params (pubOf E) hn).ts s)).2 = some (d, p) := by
        by_contra hnret
        have hnnone : ((goldilocksNode (S.params (pubOf E) hn)).proposal
            ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node.ac
            ((proposalPrefix S epochOf rho v i
                ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame
            ((S.params (pubOf E) hn).ts s)).2 = none := by
          cases h : ((goldilocksNode (S.params (pubOf E) hn)).proposal
              ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node.ac
              ((proposalPrefix S epochOf rho v i
                ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame
              ((S.params (pubOf E) hn).ts s)).2 with
          | none => rfl
          | some dp => exact (hnret ⟨dp.1, dp.2, h⟩).elim
        rw (config := { transparency := .default })
          [dutyCuts_eq, ite_eq_left hsel, actCuts_propose, proposalCuts_eq] at hc
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | hc
        · cases hc
        · rw [proposal_candidates S epochOf rho hn _ _ s hs hsel] at hc
          unfold NodeAsChainShape.propose at hc
          dsimp only [AsChainShape.adapter] at hc
          rw [proposalPrefix_now S epochOf rho hn] at hc
          rw (config := { transparency := .default }) [hnnone] at hc
          simp only [Option.map_none, Option.toList_none, releaseCuts_nil] at hc
          cases hc
      obtain ⟨d, p, hp⟩ := hex
      exact scheduled_duty_fg_accept S epochOf rho hn hv hcol hs he hsel hh hp hc
    · exact (releaseCuts_gossip_no_fg S epochOf rho hn _ _ _ B acc hc).elim
  · simp at hc

/-- Positive native block positions occur only in public proposal ticks;
honest scheduled proposals are admitted by the actual dynasty handler. -/
theorem projectedTrace_ownBlockAt_accept (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hown : (projectedTrace S epochOf rho hn).OwnBlockAt y k B) :
    (projectedTrace S epochOf rho hn).AcceptAt y k B := by
  obtain ⟨⟨acc, hc⟩, hp⟩ := hown
  have hcn := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc
  obtain ⟨i, q, e, he, hg, hk, _⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  have hat := nativeTrace_at S epochOf rho hn he hg
  have htime := timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hg)
  have hhonest : e.node ∉ rho.faultyAt e.time := by
    have hnode : e.node = rho.key y := by
      rw [← hcn.1, hk, hat.1]
      exact (rho.key.apply_symm_apply _).symm
    rw [hnode]
    rwa [projectedTrace_time, hk, hat.2.1, htime] at hy
  have hm : ((timedCutsAt S epochOf rho hn e.node i).map Prod.snd)[q]? =
      some (.fg (.block B acc)) := by rw [List.getElem?_map, hg]; rfl
  rw [projectedTrace_pos, hk, hat.2.2.2.1] at hp
  have hacc : acc = true := by
    cases e with
    | tick v t =>
      dsimp only [Model.Event.node] at hm
      by_cases hpublic : (S.params (pubOf E) hn).toParams.IsPublic t
      · have hc' := List.mem_of_getElem? hm
        rw [timedCutsAt_tick S epochOf rho hn v i t he, List.map_map] at hc'
        change Cut.fg (.block B acc) ∈ List.map id
          (engineTickCuts S epochOf rho hn v t (rho.stateBefore i v)) at hc'
        rw [List.map_id] at hc'
        exact tick_fg_accept S epochOf rho hn hv hcol he hhonest hc'
      · simp only [nativeSegmentStart_eq, he, hpublic, ite_false, Model.Event.node] at hp
        have hs := receiptStart_of_tag hm
          (show admissionTag (.fg (.block B acc)) = some (.block B) by rw [admissionTag_eq])
        exact (hp (by rw [hs]; omega)).elim
    | deliver v o t =>
      simp only [nativeSegmentStart_eq, he, Model.Event.node] at hp
      dsimp only [Model.Event.node] at hm
      have hs := receiptStart_of_tag hm
        (show admissionTag (.fg (.block B acc)) = some (.block B) by rw [admissionTag_eq])
      exact (hp (by rw [hs]; omega)).elim
    | restart v t =>
      dsimp only [Model.Event.node] at hg
      rw [timedCutsAt_restart S epochOf rho hn v i t he, restartCuts_eq] at hg
      have hl := List.mem_of_getElem? hg
      simp [Node.restart, Node.acCall] at hl
  subst acc
  exact hc

end Consensus.Goldilocks.Dynasty.Simulation
end
