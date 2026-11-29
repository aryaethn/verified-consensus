module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Proposal.Stable
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.RunSimulates
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Forwarding
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationQueue
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationProvenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ForwardingInvariant
import ConsensusLean.Lemmas.Model.Constant

public section

/-! # Goldilocks Simulation: vote-forward envelopes up to their release

The engine's vote-forward queue: a fresh vote-pool insertion of a handler queues an envelope at
the current clock (`onBlock_pool_insertion_queued`, `nodeTick_pool_insertion_queued`), a released
envelope carries its release time and a pooled vote (`released_voteForward_stamp`,
`released_voteForward_pool`), and the poll steps and the tick's leading and trailing polls release
the queued envelopes (`dutyStep_poll_voteForward`, `proposal_pool_insertion_queued`). -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Shape Blocks
open Consensus.Model (pubOf)

variable {binding : VoteBinding}

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

private def VoteQueueStamped {sp : AC.ACParams}
    (t : Time) (st : State sp binding) : Prop :=
  st.now = t ∧ ∀ q ∈ st.voteForwards, q.1 = t

/-- The own-token gate of a node state: the envelope's vote authentication holds an own token
for every slot its AC may vote in. -/
def VoteGate {sp : AC.ACParams}
    (st : State sp binding) : Prop :=
  ∀ m : AC.Vote sp.n, st.node.ac.mayVote m.slot = true → ∃ z, ownToken st.voteIO m = some z

/-- `VoteGate st`: an own token for every slot the AC may vote in. -/
theorem voteGate_iff {sp : AC.ACParams}
    (st : State sp binding) : VoteGate st ↔
      ∀ m : AC.Vote sp.n, st.node.ac.mayVote m.slot = true → ∃ z, ownToken st.voteIO m = some z :=
  Iff.rfl

/-- A fresh admission is queued with some object: an own emission with its own token, or a
received vote with its origin. -/
private theorem apply_voteForward_exists {sp : AC.ACParams}
    (st : State sp binding) origin r
    (v : AC.Vote sp.n) (ℓ : ACLabel (goldilocksNode sp)) (hℓ : .ac ℓ ∈ r.2)
    (hsource : ℓ.call = .message v ∨ ∃ e ∈ ℓ.emits, e.msg = v)
    (hold : v ∉ st.node.ac.pool v.slot) (hnew : v ∈ r.1.ac.pool v.slot)
    (hown : ∀ ℓ', Cut.ac ℓ' ∈ r.2 → ∀ e ∈ ℓ'.emits, ∃ z, ownToken st.voteIO e.msg = some z)
    (horig : (∃ e ∈ ℓ.emits, e.msg = v) ∨ ∃ o, origin = some o) :
    ∃ w, (st.now, v, w) ∈ (apply st origin r).voteForwards := by
  by_cases hv : v ∈ r.2.flatMap (fun
      | .fg _ => []
      | .ac l => l.emits.map (·.msg))
  · obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv
    cases c with
    | fg _ => cases hvc
    | ac ℓ' =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hvc
      obtain ⟨z, hz⟩ := hown ℓ' hc e he
      exact ⟨voteObj e.msg z, apply_voteForward_of_admission st origin r e.msg ℓ hℓ hsource
        hold hnew (by
        split
        · rw [hz]; rfl
        · rename_i h; exact absurd hv h)⟩
  · rcases horig with ⟨e, he, rfl⟩ | ⟨o, ho⟩
    · exact absurd (List.mem_flatMap.mpr ⟨_, hℓ, List.mem_map.mpr ⟨e, he, rfl⟩⟩) hv
    · exact ⟨o, apply_voteForward_of_admission st origin r v ℓ hℓ hsource hold hnew
        (by
          split
          · rename_i h; exact absurd h hv
          · exact ho)⟩

/-- Every fresh block-handler insertion is queued, given the own-token gate. -/
private theorem onBlock_pool_insertion_queued {sp : AC.ACParams}
    (st : State sp binding) (hg : VoteGate st)
    (B : Blk sp) (m : AC.Vote sp.n) (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (Node.onBlock st.self st.node st.now B).1.ac.pool m.slot) :
    ∃ w, (st.now, m, w) ∈ (apply st none (Node.onBlock st.self st.node st.now B)).voteForwards := by
  unfold Node.onBlock at hnew ⊢
  split_ifs at hnew ⊢ with ht
  · exact False.elim (hold hnew)
  · cases hf : st.node.fg.onBlock B with
    | none => simp only [hf] at hnew; exact False.elim (hold hnew)
    | some fg =>
      simp only [hf] at hnew ⊢
      have hsrc := Compose.step_pool_insertion_source st.self st.node.ac
          (Node.frame { st.node with fg := fg }) st.now (.block B) (by simp) m hold hnew
      refine apply_voteForward_exists st none _ m
        ⟨.block B, Node.frame { st.node with fg := fg },
          ((goldilocksNode sp).step st.self st.node.ac
            (Node.frame { st.node with fg := fg }) st.now (.block B)).2⟩
        (by simp [Node.acCall]) hsrc hold hnew ?_ ?_
      · intro ℓ' hℓ' e he
        simp only [Node.acCall, List.mem_cons, List.not_mem_nil, or_false] at hℓ'
        rcases hℓ' with h | h
        · cases h
        · cases Cut.ac.inj h
          exact hg e.msg (AC.emits_mayVote _ _ _ _ _ e he)
      · rcases hsrc with h | h
        · cases h
        · exact Or.inl h

/-- Every fresh message-handler insertion is queued, given the own-token gate. -/
private theorem onMessage_pool_insertion_queued {sp : AC.ACParams}
    (st : State sp binding) (hg : VoteGate st)
    (o : Wire sp.n binding) (v m : AC.Vote sp.n) (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (Node.onMessage st.self st.node st.now v).1.ac.pool m.slot) :
    ∃ w, (st.now, m, w) ∈
      (apply st (some o) (Node.onMessage st.self st.node st.now v)).voteForwards := by
  have hsrc := Compose.step_pool_insertion_source st.self st.node.ac (Node.frame st.node)
      st.now (.message v) (by simp) m hold hnew
  refine apply_voteForward_exists st (some o) _ m ⟨.message v, Node.frame st.node,
    ((goldilocksNode sp).step st.self st.node.ac (Node.frame st.node) st.now (.message v)).2⟩
    (by simp [Node.onMessage, Node.acCall]) ?_ hold hnew ?_ (Or.inr ⟨o, rfl⟩)
  · rcases hsrc with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr h
  · intro ℓ' hℓ' e he
    simp only [Node.onMessage, Node.acCall, List.mem_singleton] at hℓ'
    cases Cut.ac.inj hℓ'
    exact hg e.msg (AC.emits_mayVote _ _ _ _ _ e he)

/-- Processing keeps the AC's vote permission. -/
private theorem processOne_mayVote {sp : AC.ACParams}
    (io : VoteAuth sp.n binding) hs
    (st : State sp binding) o :
    (processOne io hs st o).node.ac.mayVote = st.node.ac.mayVote := by
  rw [AsChainShape.processOne_eq]
  split
  · unfold relayIf
    dsimp only
    split <;>
    · change (Node.onBlock st.self st.node st.now _).1.ac.mayVote = _
      unfold Node.onBlock
      split_ifs
      · rfl
      · split
        · rfl
        · exact AC.step_mayVote _ _ _ _ _
  · exact AC.step_mayVote _ _ _ _ _
  · unfold relayIf
    simp only [↓reduceIte]
    rfl
  · rfl

/-- Processing keeps the own-token gate. -/
private theorem processOne_voteGate {sp : AC.ACParams}
    (io : VoteAuth sp.n binding) hs
    (st : State sp binding) o (hg : VoteGate st) : VoteGate (processOne io hs st o) := by
  intro m hm
  rw [processOne_mayVote] at hm
  rw [processOne_voteIO]
  exact hg m hm

/-- Recording an own object keeps the own-token gate. -/
private theorem recordOwn_voteGate {sp : AC.ACParams}
    (st : State sp binding) o hs
    (hg : VoteGate st) : VoteGate (recordOwn st o hs) := by
  have hmv : (recordOwn st o hs).node.ac.mayVote = st.node.ac.mayVote := by
    rw [AsChainShape.recordOwn_eq]
    split
    · rfl
    · split
      · change (Node.onBlock st.self st.node st.now _).1.ac.mayVote = _
        unfold Node.onBlock
        split_ifs
        · rfl
        · split
          · rfl
          · exact AC.step_mayVote _ _ _ _ _
      · rfl
    · rfl
  have hio : (recordOwn st o hs).voteIO = st.voteIO := by
    rw [AsChainShape.recordOwn_eq]; split <;> (try split) <;> rfl
  intro m hm
  rw [hmv] at hm
  rw [hio]
  exact hg m hm

/-- The slot proposal keeps the own-token gate. -/
private theorem propose_voteGate {sp : AC.ACParams}
    (st : State sp binding) s
    (hg : VoteGate st) : VoteGate (propose st s).1 := by
  have hmv : (propose st s).1.node.ac.mayVote = st.node.ac.mayVote := by
    have hp : (Node.acProposal st.node st.now).1.ac.mayVote = st.node.ac.mayVote := by
      change (AC.acProposal _ st.node.ac (Node.frame st.node) st.now).1.mayVote = _
      exact AC.acProposal_mayVote _ _ _ _
    rw [propose_eq]
    dsimp only
    split <;> exact hp
  have hio : (propose st s).1.voteIO = st.voteIO := by
    rw [propose_eq]; dsimp only; split <;> rfl
  intro m hm
  rw [hmv] at hm
  rw [hio]
  exact hg m hm

/-- Processing any canonical object queues every newly inserted pool vote. -/
theorem processOne_pool_insertion_queued {sp : AC.ACParams}
    (io : VoteAuth sp.n binding) hs
    (st : State sp binding) (hg : VoteGate st) o
    (m : AC.Vote sp.n) (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (processOne io hs st o).node.ac.pool m.slot) :
    ∃ w, (st.now, m, w) ∈ (processOne io hs st o).voteForwards := by
  rcases canonEvent_cases io hs o with h | ⟨B, h⟩ | ⟨v, h⟩ | ⟨a, h⟩
  · simp only [AsChainShape.processOne_eq, h] at hnew
    exact False.elim (hold hnew)
  · simp only [AsChainShape.processOne_eq, h] at hnew ⊢
    unfold relayIf at hnew ⊢
    split_ifs at hnew ⊢ <;> exact onBlock_pool_insertion_queued st hg B m hold hnew
  · simp only [AsChainShape.processOne_eq, h] at hnew ⊢
    exact onMessage_pool_insertion_queued st hg o v m hold hnew
  · simp only [AsChainShape.processOne_eq, h, relayIf, ↓reduceIte] at hnew
    exact False.elim (hold hnew)

/-- Recursive delivery processing cannot insert a vote without queueing its envelope. -/
theorem foldl_processOne_pool_insertion_queued {sp : AC.ACParams}
    (io : VoteAuth sp.n binding) hs
    (os : List (Wire sp.n binding))
    (st : State sp binding) (hg : VoteGate st) (m : AC.Vote sp.n)
    (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (os.foldl (processOne io hs) st).node.ac.pool m.slot) :
    ∃ w, (st.now, m, w) ∈ (os.foldl (processOne io hs) st).voteForwards := by
  induction os generalizing st with
  | nil => exact False.elim (hold hnew)
  | cons o os ih =>
    by_cases hm : m ∈ (processOne io hs st o).node.ac.pool m.slot
    · obtain ⟨w, hw⟩ := processOne_pool_insertion_queued io hs st hg o m hold hm
      exact ⟨w, foldl_processOne_voteForwards_subset io hs os _ hw⟩
    · obtain ⟨w, hq⟩ := ih (processOne io hs st o) (processOne_voteGate io hs st o hg) hm hnew
      rw [processOne_now] at hq
      exact ⟨w, hq⟩

/-- Recording an own block queues every fresh pool insertion as well. -/
private theorem recordOwn_pool_insertion_queued {sp : AC.ACParams}
    (st : State sp binding) (hg : VoteGate st)
    o hs (m : AC.Vote sp.n) (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (recordOwn st o hs).node.ac.pool m.slot) :
    ∃ w, (st.now, m, w) ∈ (recordOwn st o hs).voteForwards := by
  rw [AsChainShape.recordOwn_eq] at hnew ⊢
  split at hnew
  · exact False.elim (hold hnew)
  · split at hnew
    · exact onBlock_pool_insertion_queued st hg _ m hold hnew
    · exact False.elim (hold hnew)
  · exact False.elim (hold hnew)

/-- Every fresh public AC-tick insertion belongs to its forwarding queue. -/
theorem nodeTick_pool_insertion_queued {sp : AC.ACParams}
    {sign : Fin sp.n → Time → Bool}
      (st : State sp binding) (hg : VoteGate st)
    (m : AC.Vote sp.n) (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (nodeTick st sign).node.ac.pool m.slot) :
    ∃ w, (st.now, m, w) ∈ (nodeTick st sign).voteForwards := by
  rw [nodeTick_eq (sign := _)] at hnew ⊢
  split_ifs at hnew ⊢
  · have hsrc := Compose.step_pool_insertion_source st.self st.node.ac (Node.frame st.node)
      st.now .tick (by simp) m hold hnew
    refine apply_voteForward_exists st none _ m ⟨.tick, Node.frame st.node,
      ((goldilocksNode sp).step st.self st.node.ac (Node.frame st.node) st.now .tick).2⟩
      (by simp [Node.acCall]) hsrc hold hnew ?_ ?_
    · intro ℓ' hℓ' e he
      simp only [Node.acCall, List.mem_singleton] at hℓ'
      cases Cut.ac.inj hℓ'
      exact hg e.msg (AC.emits_mayVote _ _ _ _ _ e he)
    · rcases hsrc with h | h
      · cases h
      · exact Or.inl h
  · exact False.elim (hold hnew)

private theorem voteStamped_apply {sp : AC.ACParams}
    (t : Time) (st : State sp binding) origin r
    (h : VoteQueueStamped t st) : VoteQueueStamped t (apply st origin r) := by
  refine ⟨h.1, ?_⟩
  intro q hq
  by_cases hold : q ∈ st.voteForwards
  · exact h.2 q hold
  · exact ((apply_voteForward_fresh st origin r q.1 q.2.1 q.2.2 hq hold).1).trans h.1

private theorem voteStamped_recordOwn {sp : AC.ACParams}
    (t : Time) (st : State sp binding) o hs
    (h : VoteQueueStamped t st) : VoteQueueStamped t (recordOwn st o hs) := by
  rw [AsChainShape.recordOwn_eq]
  split
  · exact h
  · split
    · exact voteStamped_apply t st none _ h
    · exact h
  · exact h

private theorem voteStamped_propose {sp : AC.ACParams}
    (t : Time) (st : State sp binding) s
    (h : VoteQueueStamped t st) : VoteQueueStamped t (propose st s).1 := by
  rw [propose_eq]
  dsimp only
  split <;> exact h

private theorem voteStamped_nodeTick {sp : AC.ACParams}
    (t : Time) {sign : Fin sp.n → Time → Bool}
      (st : State sp binding)
    (h : VoteQueueStamped t st) : VoteQueueStamped t (nodeTick st sign) := by
  rw [nodeTick_eq (sign := _)]
  split
  · exact voteStamped_apply t st none _ h
  · exact h

private theorem voteStamped_poll {sp : AC.ACParams}
    {release : Fin sp.n → Time → Bool} (t : Time)
    (st : State sp binding) u (h : VoteQueueStamped t st) :
    VoteQueueStamped t (pollBatch st u release).1 := by
  rw [pollBatch_fst]
  refine ⟨(poll_now _ u).trans (by split <;> [exact (heldDrain_now st).trans h.1; exact h.1]),
    ?_⟩
  intro q hq
  rw [poll_voteForwards] at hq
  cases hq

private theorem voteStamped_process {sp : AC.ACParams}
    (t : Time) (st : State sp binding) o hs
    (h : VoteQueueStamped t st) : VoteQueueStamped t (process st o hs) := by
  refine ⟨(process_now st o hs).trans h.1, ?_⟩
  intro q hq
  rcases foldl_processOne_voteForward_stamp st.voteIO hs (delivered st.voteIO hs st o) st q.1
      q.2.1 q.2.2 hq with hq | ht
  · exact h.2 q hq
  · exact ht.trans h.1

omit [DecidableEq V] in
private theorem poll_candidate_vote_stamp (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (u : Nat)
    {t : Time} {m : AC.Vote (Fintype.card V)} {w : Wire (Fintype.card V) S.vote}
    (ho : Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward t (encodeVote m))) [w] ∈ rho.signedCandidate v (.poll u)
        ((Model.protoOf (compiled (goldilocks S)) E).act nd.st (.poll u)).2) :
    ∃ q ∈ (shapeOf S hn nd).voteForwards, q.1 = t ∧ q.2.1 = m ∧ q.2.2 = w := by
  obtain ⟨body, cs, hm, _, _, he⟩ := rho.mem_signedCandidate.mp ho
  have hmsg := congrArg Model.Obj.msg he
  have hcar := congrArg Model.Obj.carried he
  rw [act_poll_snd S hn] at hm
  rcases List.mem_append.mp hm with hm | hflush
  swap
  · obtain ⟨a, _, heq⟩ := List.mem_map.mp hflush
    cases heq
    cases hmsg
  rcases List.mem_append.mp hm with hpre | hvote
  · rcases List.mem_append.mp hpre with hbody | hblock
    · cases hh : (pollPre (shapeOf S hn nd) (S.release (pubOf E))).outbox.head? with
      | none =>
        rw [hh] at hbody
        exact False.elim (List.not_mem_nil hbody)
      | some b =>
        rw [hh] at hbody
        have heq : (body, cs) = (.data b, []) := List.mem_singleton.mp hbody
        cases heq
        cases hcar
    · obtain ⟨q, _, hq⟩ := List.mem_map.mp hblock
      cases hq
      cases hmsg
  · obtain ⟨q, hq, heq⟩ := List.mem_map.mp hvote
    cases heq
    have heq := Body.voteForward.inj (Model.Msg.data.inj hmsg)
    have hm := congrArg (decodeVote (Fintype.card V)) heq.2
    simp only [decodeVote_encodeVote] at hm
    exact ⟨q, hq, heq.1.symm, Option.some.inj hm.symm, (List.cons.inj hcar).1.symm⟩

omit [DecidableEq V] in
private theorem duty_vote_stamp (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (d : (Model.protoOf (compiled (goldilocks S)) E).Duty) (u : Time)
    (hs : VoteQueueStamped u (shapeOf S hn nd)) {t : Time} {m : AC.Vote (Fintype.card V)}
    {w : Wire (Fintype.card V) S.vote}
    (ho : Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward t (encodeVote m))) [w] ∈
        rho.signedCandidate v d ((Model.protoOf (compiled (goldilocks S)) E).act nd.st d).2) :
    t = u := by
  cases d with
  | poll n =>
    obtain ⟨q, hq, ht, -, -⟩ := poll_candidate_vote_stamp S rho hn v nd n ho
    exact ht.symm.trans (hs.2 q hq)
  | act s k =>
    obtain ⟨_, _, hm, _⟩ := rho.mem_signedCandidate.mp ho
    exact absurd hm List.not_mem_nil
  | propose s hpos =>
    obtain ⟨body, cs, _, _, _, he⟩ := rho.mem_signedCandidate.mp ho
    injection he with hauth hmsg _
    subst hmsg
    have hh : (ShapeRole.poll : ShapeRole S.vote.Kind) = .proposer s := by
      injection hauth with _ h
      exact h.trans (propose_candidateRole_of_not_vote S s hpos fun _ _ h => by cases h)
    cases hh
  | pollPropose n =>
    have hempty : ((Model.protoOf (compiled (goldilocks S)) E).act nd.st (.pollPropose n)).2 =
        [] := by
      change (Option.map _ ((goldilocks S (pubOf E)).pollPropose nd.st.1 n).2).toList = []
      rw [goldilocks_pollPropose_eq S _ nd.st.1 n, dite_eq_left hn]
      rfl
    obtain ⟨body, cs, hm, _, _⟩ := rho.mem_signedCandidate.mp ho
    rw [hempty] at hm
    cases hm

omit [DecidableEq V] in
private theorem duty_vote_pool (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (d : (Model.protoOf (compiled (goldilocks S)) E).Duty)
    (hp : ∀ q ∈ (shapeOf S hn nd).voteForwards,
      q.2.1 ∈ (shapeOf S hn nd).node.ac.pool q.2.1.slot)
    {t : Time} {m : AC.Vote (Fintype.card V)} {w : Wire (Fintype.card V) S.vote}
    (ho : Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward t (encodeVote m))) [w] ∈
        rho.signedCandidate v d ((Model.protoOf (compiled (goldilocks S)) E).act nd.st d).2) :
    m ∈ (shapeOf S hn nd).node.ac.pool m.slot := by
  cases d with
  | poll n =>
    obtain ⟨q, hq, -, hqm, -⟩ := poll_candidate_vote_stamp S rho hn v nd n ho
    exact hqm ▸ hp q hq
  | act s k =>
    obtain ⟨_, _, hm, _⟩ := rho.mem_signedCandidate.mp ho
    exact absurd hm List.not_mem_nil
  | propose s hpos =>
    obtain ⟨body, cs, _, _, _, he⟩ := rho.mem_signedCandidate.mp ho
    injection he with hauth hmsg _
    subst hmsg
    have hh : (ShapeRole.poll : ShapeRole S.vote.Kind) = .proposer s := by
      injection hauth with _ h
      exact h.trans (propose_candidateRole_of_not_vote S s hpos fun _ _ h => by cases h)
    cases hh
  | pollPropose n =>
    have hempty : ((Model.protoOf (compiled (goldilocks S)) E).act nd.st (.pollPropose n)).2 =
        [] := by
      change (Option.map _ ((goldilocks S (pubOf E)).pollPropose nd.st.1 n).2).toList = []
      rw [goldilocks_pollPropose_eq S _ nd.st.1 n, dite_eq_left hn]
      rfl
    obtain ⟨body, cs, hm, _, _⟩ := rho.mem_signedCandidate.mp ho
    rw [hempty] at hm
    cases hm

private theorem dutyBatches_vote_stamp (v : V) (u : Time) :
    ∀ (ds : List (Model.protoOf (compiled (goldilocks S)) E).Duty)
      (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)),
    VoteQueueStamped u (shapeOf S hn nd) →
    ∀ b ∈ dutyBatches rho v nd ds, ∀ t (m : AC.Vote (Fintype.card V))
      (w : Wire (Fintype.card V) S.vote),
      Model.Obj.mk (.signed (rho.ownKey v) .poll)
        (.data (.voteForward t (encodeVote m))) [w] ∈ b.candidates → t = u := by
  intro ds
  induction ds with
  | nil => intro nd hs b hb; rw [dutyBatches_nil] at hb; cases hb
  | cons d ds ih =>
    intro nd hs b hb t m w ho
    rw [dutyBatches_cons] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · split at ho
      · exact duty_vote_stamp S rho hn v nd d u hs ho
      · cases ho
    · exact ih _ (dutyStep_pres S rho hn (VoteQueueStamped u)
        (voteStamped_recordOwn u) (voteStamped_propose u) (voteStamped_nodeTick u)
        (voteStamped_poll u) v nd d hs) b hb t m w ho

private theorem dutyBatches_vote_pool (v : V) :
    ∀ (ds : List (Model.protoOf (compiled (goldilocks S)) E).Duty)
      (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)),
    (∀ q ∈ (shapeOf S hn nd).voteForwards,
      q.2.1 ∈ (shapeOf S hn nd).node.ac.pool q.2.1.slot) →
    ∀ b ∈ dutyBatches rho v nd ds, ∀ t (m : AC.Vote (Fintype.card V))
      (w : Wire (Fintype.card V) S.vote),
      Model.Obj.mk (.signed (rho.ownKey v) .poll)
        (.data (.voteForward t (encodeVote m))) [w] ∈ b.candidates →
      m ∈ (shapeOf S hn (rho.runDuties v nd ds).1).node.ac.pool m.slot := by
  intro ds
  induction ds with
  | nil => intro nd hp b hb; rw [dutyBatches_nil] at hb; cases hb
  | cons d ds ih =>
    intro nd hp b hb t m w ho
    rw [dutyBatches_cons] at hb
    rw [rho.runDuties_cons]
    rcases List.mem_cons.mp hb with rfl | hb
    · have hm : m ∈ (shapeOf S hn nd).node.ac.pool m.slot := by
        split at ho
        · exact duty_vote_pool S rho hn v nd d hp ho
        · cases ho
      exact runDuties_pool_subset S rho hn v _ ds m.slot
        (dutyStep_pool_subset S rho hn v nd d m.slot hm)
    · exact ih _ (dutyStep_voteForward_in_pool S rho hn v nd d hp) b hb t m w ho

include hn in
/-- Every released vote envelope carries the actual sending event's time, including
ticks and recursively processed deliveries. No first-release premise is used. -/
theorem released_voteForward_stamp (hv : rho.ExecutionValid) {i : Nat} {v : V} {u t : Time}
    (he : rho.SendsAt v i u) (m : AC.Vote (Fintype.card V)) {w : Wire (Fintype.card V) S.vote}
    (ho : Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward t (encodeVote m))) [w] ∈ rho.releasesAt i) : t = u := by
  obtain ⟨b, hb, ho⟩ := released_candidate_batch S rho he ho
  have hg : ∀ nd, Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward t (encodeVote m))) [w] ∉
        Model.gossipCandidates (Model.protoOf (compiled (goldilocks S)) E) nd u := by
    intro nd h
    obtain ⟨mc, _, heq⟩ := Model.mem_gossipCandidates.mp h
    have ha := congrArg Model.Obj.auth heq
    cases ha
  rcases he with he | ⟨receipt, he⟩
  · rw [eventBatches_eq, he] at hb
    simp only at hb
    split at hb
    · rcases List.mem_append.mp hb with hb | hb
      · apply dutyBatches_vote_stamp S rho hn v u _ _ ?_ b hb t m w ho
        change VoteQueueStamped u { (rho.stateBefore i v).st.1 hn with now := u }
        rw [← stateAt_eq S rho hn v i]
        refine ⟨rfl, ?_⟩
        intro q hq
        change q ∈ (stateAt S rho hn v i).voteForwards at hq
        rw [voteForwards_empty S rho hn hv v i] at hq
        cases hq
      · obtain rfl := List.mem_singleton.mp hb
        exact False.elim (hg _ ho)
    · cases hb
  · rw [eventBatches_eq, he] at hb
    rcases List.mem_append.mp hb with hb | hb
    · apply dutyBatches_vote_stamp S rho hn v u _ _ ?_ b hb t m w ho
      change VoteQueueStamped u
        (process ((rho.stateBefore i v).st.1 hn) receipt (Model.digests rho.hash receipt))
      rw [← stateAt_eq S rho hn v i]
      apply voteStamped_process
      refine ⟨(now_eq_lastClock S rho hn hv v i).trans (lastClock_of_deliver S rho hv v he), ?_⟩
      intro q hq
      rw [voteForwards_empty S rho hn hv v i] at hq
      cases hq
    · obtain rfl := List.mem_singleton.mp hb
      exact False.elim (hg _ ho)

include hn in
/-- Every released vote envelope is backed by its sender's pool at the end of
the sending event, for ticks as well as recursive deliveries. -/
theorem released_voteForward_pool (hv : rho.ExecutionValid) {i : Nat} {v : V} {u t : Time}
    (he : rho.SendsAt v i u) (m : AC.Vote (Fintype.card V)) {w : Wire (Fintype.card V) S.vote}
    (ho : Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward t (encodeVote m))) [w] ∈ rho.releasesAt i) :
    m ∈ (stateAt S rho hn v (i + 1)).node.ac.pool m.slot := by
  obtain ⟨b, hb, ho⟩ := released_candidate_batch S rho he ho
  have hg : ∀ nd, Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward t (encodeVote m))) [w] ∉
        Model.gossipCandidates (Model.protoOf (compiled (goldilocks S)) E) nd u := by
    intro nd h
    obtain ⟨mc, _, heq⟩ := Model.mem_gossipCandidates.mp h
    have ha := congrArg Model.Obj.auth heq
    cases ha
  rcases he with he | ⟨receipt, he⟩
  · rw [eventBatches_eq, he] at hb
    simp only at hb
    split at hb
    · rename_i hawake
      rcases List.mem_append.mp hb with hb | hb
      · rw [stateAt_tick S rho hn v he]
        simp only [Model.Run.tick, hawake, ↓reduceIte]
        rw [gossip_node_eq]
        apply dutyBatches_vote_pool S rho hn v _ _ ?_ b hb t m w ho
        intro q hq
        change q ∈ ((rho.stateBefore i v).st.1 hn).voteForwards at hq
        rw [← stateAt_eq S rho hn v i] at hq
        rw [voteForwards_empty S rho hn hv v i] at hq
        cases hq
      · obtain rfl := List.mem_singleton.mp hb
        exact False.elim (hg _ ho)
    · cases hb
  · rw [eventBatches_eq, he] at hb
    rcases List.mem_append.mp hb with hb | hb
    · rw [stateAt_deliver S rho hn v he]
      simp only [Model.Run.deliver]
      rw [gossip_node_eq]
      apply dutyBatches_vote_pool S rho hn v _ _ ?_ b hb t m w ho
      have h := delivery_voteForward_in_pool S rho hn hv v i receipt
      rw [stateAt_eq] at h
      exact h
    · obtain rfl := List.mem_singleton.mp hb
      exact False.elim (hg _ ho)

omit [DecidableEq V] in
/-- Vote envelopes drain after the actual ordinary/block release prefix when each carries a
canonical vote object that is held there. No success assumption is imposed on the prefix
candidates themselves. -/
private theorem releaseAll_voteForward_suffix (hash : Blocks.Header Info → Nat)
    (x : Fin (Fintype.card V))
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (pre : List (Model.protoOf (compiled (goldilocks S)) E).Object)
    (vs : List (Time × AC.Vote (Fintype.card V) × Wire (Fintype.card V) S.vote))
    (hheld : ∀ tv ∈ vs, ∃ z, tv.2.2 = voteObj tv.2.1 z ∧ voteObj tv.2.1 z ∈ Model.closure
      (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) hash x nd pre).1.seen) :
    let cs : List (Model.protoOf (compiled (goldilocks S)) E).Object := vs.map fun tv =>
      .mk (.signed x .poll) (.data (.voteForward tv.1 (encodeVote tv.2.1))) [tv.2.2]
    (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) hash x nd (pre ++ cs)).2 =
      (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) hash x nd pre).2 ++ cs := by
  dsimp only
  rw [Model.releaseAll_append (P := Model.protoOf (compiled (goldilocks S)) E) hash x nd pre]
  dsimp only
  congr 1
  apply (releaseAll_of_prefix_guards (Model.protoOf (compiled (goldilocks S)) E)
    hash x _ _ ?_).1
  intro i o hi
  obtain ⟨tv, htv, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hi)
  obtain ⟨z, hz, hh⟩ := hheld tv htv
  rw [hz]
  refine ⟨releasable_voteForward S x _ tv.1 tv.2.1 z ?_,
    dependencies_voteForward _ x tv.1 tv.2.1 z⟩
  exact Model.closure_mono (fun _ h => List.mem_append_left _ h) hh

omit [DecidableEq V] in
/-- A middle segment that `releaseAll` releases whole after `pre` is released whatever follows. -/
private theorem mem_releaseAll_middle (hash : Blocks.Header Info → Nat)
    (x : Fin (Fintype.card V)) (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (pre cs fl : List (Model.protoOf (compiled (goldilocks S)) E).Object)
    (o : (Model.protoOf (compiled (goldilocks S)) E).Object)
    (h : (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) hash x nd (pre ++ cs)).2 =
      (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) hash x nd pre).2 ++ cs)
    (ho : o ∈ cs) :
    o ∈ (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) hash x nd
      (pre ++ (cs ++ fl))).2 := by
  rw [Model.releaseAll_append (P := Model.protoOf (compiled (goldilocks S)) E) hash x nd pre]
    at h ⊢
  rw [Model.releaseAll_append (P := Model.protoOf (compiled (goldilocks S)) E) hash x _ cs fl]
  have hc := List.append_cancel_left h
  dsimp only at hc ⊢
  rw [hc]
  exact List.mem_append_right _ (List.mem_append_left _ ho)

omit [DecidableEq V] in
/-- The actual poll releases its vote envelopes when each carries a canonical vote object held
after the ordinary/block prefix. This permits an own vote first released by this very poll. -/
private theorem dutyStep_poll_voteForward_of_prefix (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (t : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hself : (shapeOf S hn nd).self = rho.ownKey v)
    (hheld : ∀ tv ∈ (shapeOf S hn nd).voteForwards, ∃ z, tv.2.2 = voteObj tv.2.1 z ∧
      voteObj tv.2.1 z ∈ Model.closure
        (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) rho.hash (rho.ownKey v)
          ⟨((Model.protoOf (compiled (goldilocks S)) E).act nd.st (.poll t)).1, nd.seen⟩
          (@HAppend.hAppend _ (List (Model.protoOf (compiled (goldilocks S)) E).Object) _ _
            (pollOrdinary S rho v
              ((pollPre (shapeOf S hn nd) (S.release (pubOf E))).outbox.head?.map
                fun b => (b, [])))
            (pendingWrappers (shapeOf S hn nd)))).1.seen) :
    ∀ tv ∈ (shapeOf S hn nd).voteForwards,
      Model.Obj.mk (.signed (rho.ownKey v) .poll)
        (.data (.voteForward tv.1 (encodeVote tv.2.1))) [tv.2.2] ∈
          (rho.dutyStep v nd (.poll t)).2 := by
  intro tv htv
  unfold Model.Run.dutyStep
  simp only [show (Model.protoOf (compiled (goldilocks S)) E).role (.poll t) = .poll from rfl,
    hsel, ↓reduceIte]
  rw [signedCandidate_poll_eq S rho hn v nd t hsel hself]
  have hsuf := releaseAll_voteForward_suffix S rho.hash (rho.ownKey v)
    ⟨((Model.protoOf (compiled (goldilocks S)) E).act nd.st (.poll t)).1, nd.seen⟩ _ _ hheld
  dsimp only at hsuf
  exact mem_releaseAll_middle S _ _ _ _ _ _ _ hsuf (List.mem_map.mpr ⟨tv, htv, rfl⟩)

omit [DecidableEq V] in
/-- A selected poll publishes every queued envelope whose canonical vote object is already
held. The intervening ordinary/block candidates preserve these holdings even if their guards
fail. -/
theorem dutyStep_poll_voteForward (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (t : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hself : (shapeOf S hn nd).self = rho.ownKey v)
    (hheld : ∀ tv ∈ (shapeOf S hn nd).voteForwards, ∃ z, tv.2.2 = voteObj tv.2.1 z ∧
      voteObj tv.2.1 z ∈ Model.closure nd.seen) :
    ∀ tv ∈ (shapeOf S hn nd).voteForwards,
      Model.Obj.mk (.signed (rho.ownKey v) .poll)
        (.data (.voteForward tv.1 (encodeVote tv.2.1))) [tv.2.2] ∈
          (rho.dutyStep v nd (.poll t)).2 := by
  apply dutyStep_poll_voteForward_of_prefix S rho hn v nd t hsel hself
  intro q hq
  obtain ⟨z, hz, hh⟩ := hheld q hq
  refine ⟨z, hz, ?_⟩
  erw [Model.releaseAll_seen]
  exact Model.closure_mono (fun _ h => List.mem_append_left _ h) hh

omit [DecidableEq V] in
/-- A canonical own vote at the head of the actual ordinary poll output supplies its own
envelope's dependency. Other queued votes need only be held already; block guards may fail. -/
theorem dutyStep_poll_voteForward_of_own_vote (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (t : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hself : (shapeOf S hn nd).self = rho.ownKey v)
    (m : AC.Vote (Fintype.card V)) (z : Nat) (hm : m.val = rho.ownKey v)
    (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole m.slot))
    (hout : (pollPre (shapeOf S hn nd) (S.release (pubOf E))).outbox.head? =
      some (.vote (encodeVote m) z))
    (hheld : ∀ tv ∈ (shapeOf S hn nd).voteForwards, ∃ z', tv.2.2 = voteObj tv.2.1 z' ∧
      ((tv.2.1 = m ∧ z' = z) ∨ voteObj tv.2.1 z' ∈ Model.closure nd.seen)) :
    ∀ tv ∈ (shapeOf S hn nd).voteForwards,
      Model.Obj.mk (.signed (rho.ownKey v) .poll)
        (.data (.voteForward tv.1 (encodeVote tv.2.1))) [tv.2.2] ∈
          (rho.dutyStep v nd (.poll t)).2 := by
  apply dutyStep_poll_voteForward_of_prefix S rho hn v nd t hsel hself
  intro tv htv
  obtain ⟨z', hz', he | he⟩ := hheld tv htv
  · obtain ⟨hm', rfl⟩ := he
    refine ⟨z', hz', ?_⟩
    rw [hm', voteObj_eq_pollObj S rho z' hm]
    erw [Model.releaseAll_seen]
    apply Model.mem_closure_of_mem
    apply List.mem_append_right
    rw [hout, Option.map_some]
    erw [pollOrdinary_some_pos S rho (v := v) (b := .vote (encodeVote m) z')
      (by rw [pollRole_vote]; exact hmem)]
    erw [List.singleton_append, Model.releaseAll.eq_def]
    dsimp only
    split
    · exact List.mem_cons_self
    · rename_i h
      exfalso
      apply h
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_, ?_⟩
      · rfl
      · exact pollObj_ready S rho v _ _
  · refine ⟨z', hz', ?_⟩
    erw [Model.releaseAll_seen]
    exact Model.closure_mono (fun _ h => List.mem_append_left _ h) he

/-- A poll with at most one ordinary pending body releases its vote queue when each queued
object is a canonical vote object that is held or is the pending own vote with that token.
The FG update appends only an attestation. -/
theorem dutyStep_poll_voteForward_of_available (hv : rho.ExecutionValid) {v : V}
    (hv' : v ∉ rho.faultyAt 0) {i p : Nat}
    {nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)}
    (hc : EngineDutyCut S rho v i p nd) (t : Nat)
    (hlen : (shapeOf S hn nd).outbox.length ≤ 1)
    (hav : ∀ q ∈ (shapeOf S hn nd).voteForwards, ∃ z, q.2.2 = voteObj q.2.1 z ∧
      (voteObj q.2.1 z ∈ Model.closure nd.seen ∨
        Body.vote (encodeVote q.2.1) z ∈ (shapeOf S hn nd).outbox)) :
    ∀ q ∈ (shapeOf S hn nd).voteForwards,
      Model.Obj.mk (.signed (rho.ownKey v) .poll)
        (.data (.voteForward q.1 (encodeVote q.2.1))) [q.2.2] ∈
          (rho.dutyStep v nd (.poll t)).2 := by
  have hself := cut_self S rho hn hc
  by_cases hh : ∀ q ∈ (shapeOf S hn nd).voteForwards, ∃ z, q.2.2 = voteObj q.2.1 z ∧
      voteObj q.2.1 z ∈ Model.closure nd.seen
  · exact dutyStep_poll_voteForward S rho hn v nd t (poll_selected S rho hv v) hself hh
  · push Not at hh
    obtain ⟨q, hq, hnot⟩ := hh
    obtain ⟨z, hz, hq'⟩ := hav q hq
    have hmem := hq'.resolve_left (hnot z hz)
    have hlist : (shapeOf S hn nd).outbox = [.vote (encodeVote q.2.1) z] := by
      cases ho : (shapeOf S hn nd).outbox with
      | nil => simp [ho] at hmem
      | cons b bs =>
        have hb : bs = [] := by
          apply List.length_eq_zero_iff.mp
          simp only [ho, List.length_cons] at hlen
          omega
        subst bs
        have hb := List.mem_singleton.mp (ho ▸ hmem)
        exact congrArg (fun b => [b]) hb.symm
    have hhead : (pollPre (shapeOf S hn nd) (S.release (pubOf E))).outbox.head? =
        some (.vote (encodeVote q.2.1) z) := by
      rw [pollPre_eq]
      split
      · rcases fgUpdate_outbox_cases (release := S.release (pubOf E)) (shapeOf S hn nd) with
          h | ⟨a, h⟩ <;> rw [h, hlist] <;> rfl
      · rw [hlist]; rfl
    obtain ⟨hval, hk⟩ := duty_cut_vote_member S rho hn hv hv' hc q.2.1 hmem
    apply dutyStep_poll_voteForward_of_own_vote S rho hn v nd t
      (poll_selected S rho hv v) hself q.2.1 z hval hk hhead
    intro r hr
    obtain ⟨z', hz', h | h⟩ := hav r hr
    · exact ⟨z', hz', Or.inr h⟩
    · rw [hlist, List.mem_singleton] at h
      obtain ⟨hw, hzz⟩ := Body.vote.inj h
      have hd := congrArg (decodeVote (Fintype.card V)) hw
      simp only [decodeVote_encodeVote, Option.some.injEq] at hd
      exact ⟨z', hz', Or.inl ⟨hd, hzz⟩⟩

omit [DecidableEq V] in
/-- Through the optional proposal, every newly pooled vote is queued at the unchanged clock,
given the own-token gate. -/
theorem proposal_pool_insertion_queued (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (t : Time)
    (hg : VoteGate (shapeOf S hn nd))
    (m : AC.Vote (Fintype.card V))
    (hbase : m ∈ (shapeOf S hn nd).node.ac.pool m.slot →
      ∃ w, ((shapeOf S hn nd).now, m, w) ∈ (shapeOf S hn nd).voteForwards) :
    let out := (rho.runDuties v nd ((skeleton (pubOf E) S.vote).proposeAt t)).1
    m ∈ (shapeOf S hn out).node.ac.pool m.slot →
      ∃ w, ((shapeOf S hn nd).now, m, w) ∈ (shapeOf S hn out).voteForwards := by
  let Q := fun st : State (S.params (pubOf E) hn) S.vote =>
    st.now = (shapeOf S hn nd).now ∧ VoteGate st ∧
      (m ∈ st.node.ac.pool m.slot → ∃ w, ((shapeOf S hn nd).now, m, w) ∈ st.voteForwards)
  have hrec : ∀ st o hs, Q st → Q (recordOwn st o hs) := by
    intro st o hs h
    refine ⟨(recordOwn_now st o hs).trans h.1, recordOwn_voteGate st o hs h.2.1, ?_⟩
    intro hm
    by_cases hold : m ∈ st.node.ac.pool m.slot
    · obtain ⟨w, hw⟩ := h.2.2 hold
      exact ⟨w, recordOwn_voteForwards_subset st o hs hw⟩
    · rw [← h.1]
      exact recordOwn_pool_insertion_queued st h.2.1 o hs m hold hm
  have hprop : ∀ st s, Q st → Q (propose st s).1 := by
    intro st s h
    have hp : (propose st s).1.node.ac.pool = st.node.ac.pool := by
      have hp : (Node.acProposal st.node st.now).1.ac.pool = st.node.ac.pool := by
        change (AC.acProposal _ st.node.ac (Node.frame st.node) st.now).1.pool = _
        exact AC.acProposal_pool _ _ _ _
      rw [propose_eq]
      dsimp only
      split <;> exact hp
    refine ⟨(propose_now st s).trans h.1, propose_voteGate st s h.2.1, ?_⟩
    rw [hp, propose_voteForwards]
    exact h.2.2
  rcases Skeleton.proposeAt_cases (skeleton (pubOf E) S.vote) t with ⟨h, -⟩ | ⟨s, hs, h, -⟩
  · rw [h]; exact hbase
  · rw [h]
    exact (dutyStep_propose_pres S rho hn Q hrec hprop v nd s hs ⟨rfl, hg, hbase⟩).2.2

end Consensus.Goldilocks.Simulation

end
