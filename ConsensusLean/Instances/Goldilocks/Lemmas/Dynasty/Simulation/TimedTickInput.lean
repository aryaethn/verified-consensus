module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockInput
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedGroupQueries
public section

/-! # Native tick input compatibility

Every FG block admission in a tick, accepted or rejected, carries the
unchanged encoded engine mempool. Local duties and gossip add no blocks.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)
variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

private def NoFGBlock (cs : List (Cut (goldilocksNode sp))) : Prop :=
  ∀ B acc, .fg (.block B acc) ∉ cs

private theorem nfb_nil : NoFGBlock ([] : List (Cut (goldilocksNode sp))) := by
  intro B acc h; cases h

private theorem nfb_append {cs ds : List (Cut (goldilocksNode sp))}
    (hc : NoFGBlock cs) (hd : NoFGBlock ds) : NoFGBlock (cs ++ ds) := by
  intro B acc h
  exact (List.mem_append.mp h).elim (hc B acc) (hd B acc)

private theorem nfb_ac (l : ACLabel (goldilocksNode sp)) : NoFGBlock [.ac l] := by
  intro B acc h; cases List.mem_singleton.mp h

private theorem nfb_attest (self : Fin sp.n) (st : NodeState (goldilocksNode sp) R) b :
    NoFGBlock (Node.attest self st b).2 := by
  unfold Node.attest
  split <;> (intro B acc h; cases List.mem_singleton.mp h)

private theorem nfb_admissions (as : List (FG.Att sp.n)) :
    NoFGBlock (admissionCuts as : List (Cut (goldilocksNode sp))) := by
  induction as with
  | nil => rw [admissionCuts_nil]; exact nfb_nil
  | cons a as ih =>
    rw [admissionCuts_cons]
    intro B acc h
    rcases List.mem_cons.mp h with h | h
    · cases h
    · exact ih B acc h

private theorem nfb_update (st : AsChainShape.State sp R binding) :
    NoFGBlock (updateCuts st) := by
  rw [updateCuts_eq]
  apply nfb_append (nfb_ac _)
  split
  · exact nfb_nil
  · exact nfb_attest _ _ _

private theorem nfb_updateAdmissions release (st : AsChainShape.State sp R binding) :
    NoFGBlock (updateAdmissions release st) := by
  rw [updateAdmissions_eq]
  dsimp only
  split
  · exact nfb_nil
  · split
    · exact nfb_nil
    · split
      · intro B acc h; cases List.mem_singleton.mp h
      · exact nfb_nil

private theorem nfb_poll release (st : AsChainShape.State sp R binding) :
    NoFGBlock (pollCuts release st) := by
  rw [pollCuts_eq]
  apply nfb_append
  · split
    · exact nfb_admissions _
    · exact nfb_nil
  · dsimp only
    split
    · exact nfb_append (nfb_update _) (nfb_updateAdmissions _ _)
    · exact nfb_nil

private theorem onBlock_fg_eq (st : NodeState (goldilocksNode sp) R) self t b B acc
    (hc : .fg (.block B acc) ∈ (Node.onBlock AsChainShape.encodeAC self st t b).2) : B = b := by
  rcases Node.onBlock_cuts_cases AsChainShape.encodeAC self t st b with h | h | ⟨fg, _, _, h⟩
  · rw [h] at hc; cases hc
  · rw [h] at hc; cases List.mem_singleton.mp hc; rfl
  · rw [h] at hc
    rcases List.mem_cons.mp hc with he | he
    · cases he; rfl
    · cases List.mem_singleton.mp he

private theorem recordOwnCuts_fg_origin (st : AsChainShape.State sp R binding) o hs B acc
    (hc : .fg (.block B acc) ∈ recordOwnCuts st o hs) :
    ∃ key s h cs, o = .mk (.signed key (.proposer s)) (.item h) cs ∧ B.input = h.input := by
  rw [recordOwnCuts_eq] at hc
  split at hc
  · refine ⟨_, _, _, _, rfl, ?_⟩
    rw [recordBlockCuts_eq] at hc
    split at hc
    · rw [onBlock_fg_eq st.node _ _ _ B acc hc]; rfl
    · simp at hc
  · simp at hc

private theorem onBlock_ac_eq (st : NodeState (goldilocksNode sp) R) self t b l
    (hc : .ac l ∈ (Node.onBlock AsChainShape.encodeAC self st t b).2)
    (B : (goldilocksNode sp).Blk) (hb : l.call = .block B) : B = b := by
  rcases Node.onBlock_cuts_cases AsChainShape.encodeAC self t st b with h | h | ⟨fg, _, _, h⟩
  · rw [h] at hc; cases hc
  · rw [h] at hc; simp at hc
  · rw [h] at hc
    have hl := List.mem_cons.mp hc
    rcases hl with hl | hl
    · cases hl
    · have he := Cut.ac.inj (List.mem_singleton.mp hl)
      rw [he] at hb
      cases hb
      rfl

private theorem recordBlockCuts_input (st : AsChainShape.State sp R binding)
    (key : Fin sp.n) (h : Blocks.Header Info) hs l
    (hc : .ac l ∈ recordBlockCuts st key h hs)
    (B : (goldilocksNode sp).Blk) (hb : l.call = .block B) : B.input = h.input := by
  rw [recordBlockCuts_eq] at hc
  split at hc
  · have he := onBlock_ac_eq st.node _ _ _ l hc B hb
    rw [he]
    rfl
  · simp at hc

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem nfb_act st
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    NoFGBlock (actCuts S epochOf hn st d) := by
  classical
  cases d with
  | propose s hs => rw [actCuts_propose, proposalCuts_eq]; exact nfb_ac _
  | act s k => rw [actCuts_act]; exact nfb_nil
  | poll t => rw [actCuts_poll]; exact nfb_poll _ _
  | pollPropose t =>
    rw [actCuts_pollPropose, tickCuts_eq]
    split
    · exact nfb_ac _
    · exact nfb_nil

omit [DecidableEq V] in
private theorem releaseCuts_fg_origin key nd cs B acc
    (hc : .fg (.block B acc) ∈ releaseCuts S epochOf rho hn key nd cs) :
    ∃ o ∈ cs, ∃ post : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E),
      .fg (.block B acc) ∈ recordOwnCuts (post.st.1 hn) o (Model.digests rho.hash o) := by
  induction cs generalizing nd with
  | nil => rw [releaseCuts_nil] at hc; cases hc
  | cons c cs ih =>
    rw [releaseCuts_cons] at hc
    split at hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact ⟨c, List.mem_cons_self, nd, hc⟩
      · obtain ⟨o, ho, post, hp⟩ := ih _ hc
        exact ⟨o, List.mem_cons_of_mem _ ho, post, hp⟩
    · obtain ⟨o, ho, post, hp⟩ := ih _ hc
      exact ⟨o, List.mem_cons_of_mem _ ho, post, hp⟩

omit [DecidableEq V] in
theorem dutyCuts_fg_proposal_origin v nd d B acc
    (hc : .fg (.block B acc) ∈ dutyCuts S epochOf rho hn v nd d) :
    ∃ s hs, d = .propose s hs ∧ rho.ownKey v ∈ rho.sel (.proposer s) ∧
      .fg (.block B acc) ∈ releaseCuts S epochOf rho hn (rho.ownKey v)
        ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
            nd.st d).1,
            nd.seen⟩
        (rho.signedCandidate v d
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
              d).2) := by
  rw [dutyCuts_eq] at hc
  split at hc
  · rename_i hsel
    rcases List.mem_append.mp hc with hc | hc
    · exact (nfb_act S epochOf hn nd.st d B acc hc).elim
    · obtain ⟨o, ho, post, hp⟩ := releaseCuts_fg_origin S epochOf rho hn _ _ _ B acc hc
      obtain ⟨key, s, h, cs, he, _⟩ := recordOwnCuts_fg_origin _ _ _ B acc hp
      obtain ⟨s', hs, hd⟩ := signedCandidate_item_duty S epochOf rho hn v nd d o ho key s h cs he
      subst d
      exact ⟨s', hs, rfl, hsel, hc⟩
  · simp at hc

omit [DecidableEq V] in
private theorem dutyCuts_fg_input v nd d B acc
    (hc : .fg (.block B acc) ∈ dutyCuts S epochOf rho hn v nd d) :
    B.input = encodeTxs nd.st.2 := by
  rw [dutyCuts_eq] at hc
  split at hc
  · rename_i hsel
    rcases List.mem_append.mp hc with hc | hc
    · exact (nfb_act S epochOf hn nd.st d B acc hc).elim
    · obtain ⟨o, ho, post, hp⟩ := releaseCuts_fg_origin S epochOf rho hn _ _ _ B acc hc
      obtain ⟨key, s, h, cs, he, hi⟩ := recordOwnCuts_fg_origin _ _ _ B acc hp
      obtain ⟨s', hs, rfl⟩ := signedCandidate_item_duty S epochOf rho hn v nd d o ho key s h cs he
      rw [proposal_candidates S epochOf rho hn v nd s' hs hsel] at ho
      cases hz : (NodeAsChainShape.propose
        (wireCodec (S.params (pubOf E) hn) S.vote (nd.st.1 hn).envelope.voteIO)
        (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E))) (nd.st.1 hn) s').2 with
      | none => rw [hz] at ho; exact (List.not_mem_nil ho).elim
      | some q =>
        rcases q with ⟨par, info, carried⟩
        rw [hz] at ho
        simp only [Option.map_some, Option.toList_some] at ho
        have heq := (List.mem_singleton.mp ho).symm.trans he
        cases heq
        exact hi
  · simp at hc

omit [DecidableEq V] in
theorem native_proposal_release_input (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (s : Nat) (hs : 0 < s) (hsel : rho.ownKey v ∈ rho.sel (.proposer s)) l
    (hc : .ac l ∈ releaseCuts S epochOf rho hn (rho.ownKey v)
      ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
          (.propose s hs)).1,
        nd.seen⟩
      (rho.signedCandidate v (.propose s hs)
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            (.propose s hs)).2))
    (B : (goldilocksNode (S.params (pubOf E) hn)).Blk) (hb : l.call = .block B) :
    B.input = encodeTxs nd.st.2 := by
  obtain ⟨o, ho, post, hp⟩ := releaseCuts_block_origin S epochOf rho hn _ _ _ l hc
  rw [proposal_candidates S epochOf rho hn v nd s hs hsel] at ho
  cases he : (NodeAsChainShape.propose
      (wireCodec (S.params (pubOf E) hn) S.vote (nd.st.1 hn).envelope.voteIO)
      (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E))) (nd.st.1 hn) s).2 with
  | none => rw [he] at ho; exact (List.not_mem_nil ho).elim
  | some q =>
    rcases q with ⟨par, info, cs⟩
    rw [he] at ho
    simp only [Option.map_some, Option.toList_some] at ho
    have ho' := List.mem_singleton.mp ho
    change o = _ at ho'
    cases ho'
    rw (config := { transparency := .default }) [recordOwnCuts_eq] at hp
    exact recordBlockCuts_input post _ _ _ l hp B hb

omit [DecidableEq V] in
private theorem releaseAll_mempool (k : Fin (Fintype.card V))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        cs :
    (Model.releaseAll _ rho.hash k nd cs).1.st.2 = nd.st.2 := by
  induction cs generalizing nd with
  | nil => rfl
  | cons c cs ih =>
    unfold Model.releaseAll
    split
    · exact ih _
    · exact ih nd

omit [DecidableEq V] in
theorem runDuties_mempool (v : V)
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) :
    (rho.runDuties v nd ds).1.st.2 = nd.st.2 := by
  induction ds generalizing nd with
  | nil => rfl
  | cons d ds ih =>
    rw [rho.runDuties_cons]
    dsimp only
    rw [ih]
    unfold Model.Run.dutyStep
    split
    · rw [releaseAll_mempool S epochOf rho]
      cases d <;> rfl
    · rfl

omit [DecidableEq V] in
private theorem dutiesCuts_fg_input v ds nd B acc
    (hc : .fg (.block B acc) ∈ dutiesCuts S epochOf rho hn v nd ds) :
    B.input = encodeTxs nd.st.2 := by
  induction ds generalizing nd with
  | nil => rw [dutiesCuts_nil] at hc; cases hc
  | cons d ds ih =>
    rw [dutiesCuts_cons] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact dutyCuts_fg_input S epochOf rho hn v nd d B acc hc
    · have hi := ih _ hc
      have hm := runDuties_mempool S epochOf rho v [d] nd
      change (rho.dutyStep v nd d).1.st.2 = nd.st.2 at hm
      exact hi.trans (congrArg encodeTxs hm)

omit [DecidableEq V] in
theorem releaseCuts_gossip_no_fg key nd t B acc
    (hc : .fg (.block B acc) ∈ releaseCuts S epochOf rho hn key nd
      (Model.gossipCandidates _ nd.st t)) : False := by
  obtain ⟨o, ho, post, hp⟩ := releaseCuts_fg_origin S epochOf rho hn _ _ _ B acc hc
  obtain ⟨k, s, h, cs, he, _⟩ := recordOwnCuts_fg_origin _ _ _ B acc hp
  obtain ⟨mc, _, ho⟩ := Model.mem_gossipCandidates.mp ho
  rw [ho] at he
  cases he

theorem engineTickCuts_fg_input (v : V) (i : Nat) (t : Time) B acc
    (hc : .fg (.block B acc) ∈ engineTickCuts S epochOf rho hn v t (rho.stateBefore i v)) :
    B.input = encodeTxs (Model.mempool rho.inbox v t) := by
  rw [engineTickCuts_eq] at hc
  split at hc
  · rw [dutiesGossipCuts_eq] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact dutiesCuts_fg_input S epochOf rho hn v _ _ B acc hc
    · exact (releaseCuts_gossip_no_fg S epochOf rho hn _ _ _ B acc hc).elim
  · simp at hc

theorem timedTick_input {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) B acc
    (hc : .fg (.block B acc) ∈ (timedCutsAt S epochOf rho hn v i).map Prod.snd) :
    B.input = encodeTxs (Model.mempool rho.inbox v t) := by
  rw [timedCutsAt_tick S epochOf rho hn v i t he, List.map_map] at hc
  change Cut.fg (.block B acc) ∈ List.map id
    (engineTickCuts S epochOf rho hn v t (rho.stateBefore i v)) at hc
  rw [List.map_id] at hc
  exact engineTickCuts_fg_input S epochOf rho hn v i t B acc hc

theorem nativeTrace_actual_tick_groupAt (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (hnodes : ∀ k, tr.node k = (nativeTrace S epochOf rho hn).node k)
    (htimes : ∀ k, tr.time k = (nativeTrace S epochOf rho hn).time k)
    (hevents : ∀ k, tr.event k = (nativeTrace S epochOf rho hn).event k)
    (hpositions : ∀ k, tr.pos k = (nativeTrace S epochOf rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S epochOf rho hn).label k)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t))
    (hp : (S.params (pubOf E) hn).toParams.IsPublic t) :
    tr.GroupAtWith (nativeEventLabels S epochOf rho hn tr proposer dg)
      (rho.ownKey v) (nativeCutMap S epochOf rho hn i) t
      (.tick (encodeTxs (Model.mempool rho.inbox v t)) (S.sign (pubOf E) (rho.ownKey v) t)) := by
  apply nativeTrace_tick_groupAt S epochOf rho hn hv tr hnodes htimes hevents hpositions hlabels
    proposer dg (i := i)
  · rw [nativeTickQuery_iff]
    exact ⟨by simpa only [Model.Run.ownKey, rho.key.apply_symm_apply] using he, rfl, hp, rfl⟩
  · intro B acc hc
    simp only [Model.Run.ownKey, rho.key.apply_symm_apply] at hc
    exact timedTick_input S epochOf rho hn he B acc hc

theorem engineTickCuts_block_input (v : V) (i : Nat) (t : Time) l
    (hc : .ac l ∈ engineTickCuts S epochOf rho hn v t (rho.stateBefore i v))
    (B : (goldilocksNode (S.params (pubOf E) hn)).Blk) (hb : l.call = .block B) :
    B.input = encodeTxs (Model.mempool rho.inbox v t) := by
  rw [engineTickCuts_eq] at hc
  split at hc
  · rw [dutiesGossipCuts_eq] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨pre, post, s, hs, hd, hsel, hr⟩ :=
        dutiesCuts_block_proposal_origin S epochOf rho hn v _ _ l hc B hb
      have hi := native_proposal_release_input S epochOf rho hn v _ s hs hsel l hr B hb
      rw [runDuties_mempool] at hi
      exact hi
    · exact (releaseCuts_gossip_no_ac S epochOf rho hn _ _ _ _ l hc).elim
  · simp at hc

end Consensus.Goldilocks.Dynasty.Simulation
end
