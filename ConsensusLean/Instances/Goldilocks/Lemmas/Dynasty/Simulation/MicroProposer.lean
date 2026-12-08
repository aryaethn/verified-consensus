module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ProposalRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierTraversal
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.EngineSteps

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

include hn

omit [DecidableEq V] in
private theorem candidate_item {v : V}
    {nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)}
    {d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty}
    {o : Wire (Fintype.card V) S.vote} {hd : Blocks.Header Info}
    (ho : o ∈ rho.signedCandidate v d
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st d).2)
    (hm : o.msg = .item hd) :
    ∃ hs : 0 < hd.pos, d = .propose hd.pos hs := by
  obtain ⟨m, cs, hm', _, _, he⟩ := rho.mem_signedCandidate.mp ho
  have hmsg : m = .item hd := (congrArg Model.Obj.msg he).symm.trans hm
  subst m
  cases d with
  | act s k => cases hm'
  | pollPropose t =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps] at hm'
    simp only [dite_eq_left hn, Option.map_none, Option.toList_none] at hm'
    cases hm'
  | poll t =>
    obtain ⟨b, _, he⟩ := List.mem_map.mp hm'
    cases he
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps] at hm'
    rw [dite_eq_left hn] at hm'
    obtain ⟨q, _, he⟩ := Option.mem_map.mp (Option.mem_toList.mp hm')
    have he' := congrArg Prod.fst he
    have hd' := Model.Msg.item.inj he'
    have hp : s = hd.pos := congrArg Blocks.Header.pos hd'
    subst s
    exact ⟨hs, rfl⟩

omit [DecidableEq V] in
private theorem duty_item {v : V}
    {nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)}
    {d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty}
    {o : Wire (Fintype.card V) S.vote} {hd : Blocks.Header Info}
    (ho : o ∈ (rho.dutyStep v nd d).2) (hm : o.msg = .item hd) :
    ∃ hs : 0 < hd.pos, d = .propose hd.pos hs := by
  rw [rho.dutyStep_eq] at ho
  split at ho
  · exact candidate_item S epochOf rho hn (Model.releaseAll_subset _ _ _ _ _ ho) hm
  · cases ho

omit [DecidableEq V] in
private theorem duty_item_unique (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    {o o' : Wire (Fintype.card V) S.vote} {hd hd' : Blocks.Header Info}
    (ho : o ∈ (rho.dutyStep v nd d).2) (ho' : o' ∈ (rho.dutyStep v nd d).2)
    (hm : o.msg = .item hd) (_hm' : o'.msg = .item hd') : o = o' := by
  obtain ⟨hs, rfl⟩ := duty_item S epochOf rho hn ho hm
  rw (config := { transparency := .default }) [rho.dutyStep_eq] at ho ho'
  split at ho
  · rename_i hsel
    rw [ite_eq_left hsel] at ho'
    have hc := proposal_candidates S epochOf rho hn v nd hd.pos hs hsel
    have h := Model.releaseAll_subset _ _ _ _ _ ho
    have h' := Model.releaseAll_subset _ _ _ _ _ ho'
    rw [hc] at h h'
    cases hp : (NodeAsChainShape.propose
        (wireCodec (S.params (pubOf E) hn) S.vote (nd.st.1 hn).envelope.voteIO)
        (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E)))
        (nd.st.1 hn) hd.pos).2 with
    | none => simp only [hp, Option.map_none, Option.toList_none] at h; cases h
    | some q =>
      simp only [hp, Option.map_some, Option.toList_some] at h h'
      exact (List.mem_singleton.mp h).trans (List.mem_singleton.mp h').symm
  · cases ho

omit [DecidableEq V] in
private theorem duties_item (v : V)
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    {o : Wire (Fintype.card V) S.vote} {hd : Blocks.Header Info}
    (ho : o ∈ (rho.runDuties v nd ds).2) (hm : o.msg = .item hd) :
    ∃ hs : 0 < hd.pos, ShapeDuty.propose hd.pos hs ∈ ds := by
  induction ds generalizing nd with
  | nil => rw [rho.runDuties_nil] at ho; cases ho
  | cons d ds ih =>
    rw [rho.runDuties_cons] at ho
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨hs, rfl⟩ := duty_item S epochOf rho hn ho hm
      exact ⟨hs, List.mem_cons_self⟩
    · obtain ⟨hs, h⟩ := ih _ ho
      exact ⟨hs, List.mem_cons_of_mem _ h⟩

omit [DecidableEq V] in
private theorem duties_item_unique (v : V)
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (hnd : (ds.filter (fun d : ShapeDuty S.vote.Kind =>
      match d with | .propose _ _ => true | _ => false)).Nodup)
    {o o' : Wire (Fintype.card V) S.vote} {hd hd' : Blocks.Header Info}
    (ho : o ∈ (rho.runDuties v nd ds).2) (ho' : o' ∈ (rho.runDuties v nd ds).2)
    (hm : o.msg = .item hd) (hm' : o'.msg = .item hd') (hs : hd.pos = hd'.pos) :
    o = o' := by
  induction ds generalizing nd with
  | nil => rw [rho.runDuties_nil] at ho; cases ho
  | cons d ds ih =>
    have htail : (ds.filter (fun d : ShapeDuty S.vote.Kind =>
        match d with | .propose _ _ => true | _ => false)).Nodup :=
      by cases d <;> first | exact hnd | exact hnd.of_cons
    rw [rho.runDuties_cons] at ho ho'
    rcases List.mem_append.mp ho with ho | ho <;>
      rcases List.mem_append.mp ho' with ho' | ho'
    · exact duty_item_unique S epochOf rho hn v nd d ho ho' hm hm'
    · obtain ⟨hp, rfl⟩ := duty_item S epochOf rho hn ho hm
      obtain ⟨hp', hmem⟩ := duties_item S epochOf rho hn v ds _ ho' hm'
      have he : ShapeDuty.propose hd'.pos hp' =
          (ShapeDuty.propose hd.pos hp :
            (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
                E).Duty) := by
        simp only [hs]
      have hnot := (List.nodup_cons.mp hnd).1
      exact (hnot (List.mem_filter.mpr ⟨he ▸ hmem, rfl⟩)).elim
    · obtain ⟨hp, rfl⟩ := duty_item S epochOf rho hn ho' hm'
      obtain ⟨hp', hmem⟩ := duties_item S epochOf rho hn v ds _ ho hm
      have he : ShapeDuty.propose hd.pos hp' =
          (ShapeDuty.propose hd'.pos hp :
            (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
                E).Duty) := by
        simp only [hs]
      have hnot := (List.nodup_cons.mp hnd).1
      exact (hnot (List.mem_filter.mpr ⟨he ▸ hmem, rfl⟩)).elim
    · exact ih _ htail ho ho'

omit [DecidableEq V] hn in
private theorem gossip_not_signed
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (t : Time) {o : Wire (Fintype.card V) S.vote}
    (ho : o ∈ Model.gossipCandidates _ st t) {k s} (ha : o.auth = .signed k (.proposer s)) :
    False := by
  obtain ⟨mc, _, he⟩ := Model.mem_gossipCandidates.mp ho
  have he' := congrArg Model.Obj.auth he
  rw [ha] at he'
  cases he'

omit [DecidableEq V] in
private theorem duties_proposal_time (t : Time) (s : Nat) (hs : 0 < s)
    (hm : ShapeDuty.propose s hs ∈
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t) :
    t = (S.params (pubOf E) hn).ts s := by
  change ShapeDuty.propose s hs ∈ (skeleton (pubOf E) S.vote).duties t at hm
  simp only [Skeleton.duties, skeleton, List.flatMap_cons, List.flatMap_nil,
    Skeleton.stepAt, List.append_nil] at hm
  have hp : ShapeDuty.propose s hs ∈ (skeleton (pubOf E) S.vote).proposeAt t := by
    split at hm
    · change ShapeDuty.propose s hs ∈
        [ShapeDuty.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
          (skeleton (pubOf E) S.vote).proposeAt t ++ [.poll t.toNat, .poll t.toNat] at hm
      simpa only [List.mem_append, List.mem_cons, List.not_mem_nil,
        reduceCtorEq, false_or, or_false] using hm
    · simpa only [List.nil_append, List.append_nil, skeleton] using hm
  rcases Goldilocks.Simulation.Skeleton.proposeAt_cases (skeleton (pubOf E) S.vote) t with
      h | ⟨q, hq, he, ht⟩
  · rw [h.1] at hp; cases hp
  · rw [he] at hp
    have heq := List.mem_singleton.mp hp
    cases heq
    change t = (s : Time) * (4 * E.ΔAC) at ht
    change t = 4 * E.ΔAC * (s : Time)
    exact ht.trans (mul_comm _ _)

private theorem tick_item (hv : rho.ExecutionValid) {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t))
    {o : Wire (Fintype.card V) S.vote} {hd : Blocks.Header Info}
    (ho : o ∈ rho.releasesAt i) (hm : o.msg = .item hd)
    {k s} (ha : o.auth = .signed k (.proposer s)) :
    o ∈ (rho.runDuties v
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
        (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
        (rho.stateBefore i v).seen⟩
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t)).2 ∧
      0 < hd.pos ∧ t = (S.params (pubOf E) hn).ts hd.pos := by
  have hw := hv.tick_awake v t (List.mem_of_getElem? he)
  simp only [Model.Run.releasesAt, he] at ho
  rw [rho.tick_of_awake _ v t hw] at ho
  rcases List.mem_append.mp ho with ho | ho
  · obtain ⟨hs, hp⟩ := duties_item S epochOf rho hn v _ _ ho hm
    exact ⟨ho, hs, duties_proposal_time S epochOf hn t hd.pos hs hp⟩
  · exact (gossip_not_signed S epochOf _ t (Model.releaseAll_subset _ _ _ _ _ ho) ha).elim

private theorem released_item_tick (hv : rho.ExecutionValid) {v : V} {i : Nat} {t : Time}
    (hs : rho.SendsAt v i t)
    {o : Wire (Fintype.card V) S.vote} {hd : Blocks.Header Info}
    (ho : o ∈ rho.releasesAt i) (hm : o.msg = .item hd)
    {k s} (ha : o.auth = .signed k (.proposer s)) :
    rho.events[i]? = some (.tick v t) ∧
      0 < hd.pos ∧ t = (S.params (pubOf E) hn).ts hd.pos := by
  rcases hs with he | ⟨p, he⟩
  · exact ⟨he, (tick_item S epochOf rho hn hv he ho hm ha).2⟩
  · simp only [Model.Run.releasesAt, he, Model.Run.deliver] at ho
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨hs, hduty⟩ := duties_item S epochOf rho hn v _ _ ho hm
      change ShapeDuty.propose hd.pos hs ∈ (skeleton (pubOf E) S.vote).deliverDuties t at hduty
      simp [Skeleton.deliverDuties, skeleton, Skeleton.stepAt] at hduty
      split at hduty
      · have heq := List.mem_singleton.mp hduty
        cases heq
      · cases hduty
    · exact (gossip_not_signed S epochOf _ t (Model.releaseAll_subset _ _ _ _ _ ho) ha).elim

/-- A signed proposal release comes from its scheduled tick and actual duty fold. -/
theorem released_proposal_tick (hv : rho.ExecutionValid) {v : V} {i : Nat} {t : Time}
    (hs : rho.SendsAt v i t)
    {o : Wire (Fintype.card V) S.vote} {hd : Blocks.Header Info}
    (ho : o ∈ rho.releasesAt i) (hm : o.msg = .item hd)
    {k s} (ha : o.auth = .signed k (.proposer s)) :
    rho.events[i]? = some (.tick v t) ∧
      0 < hd.pos ∧ t = (S.params (pubOf E) hn).ts hd.pos ∧
      o ∈ (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties
            t)).2 := by
  obtain ⟨he, hp, ht⟩ := released_item_tick S epochOf rho hn hv hs ho hm ha
  exact ⟨he, hp, ht, (tick_item S epochOf rho hn hv he ho hm ha).1⟩

set_option backward.isDefEq.respectTransparency false in
/-- A node releases at most one signed proposal item of a given slot. The
native duty fold, not an engine-end FG store, supplies this uniqueness. -/
theorem released_proposal_item_unique (hv : rho.ExecutionValid) {v : V}
    {i j : Nat} {t u : Time} (hi : rho.SendsAt v i t) (hj : rho.SendsAt v j u)
    {o o' : Wire (Fintype.card V) S.vote} {hd hd' : Blocks.Header Info}
    (ho : o ∈ rho.releasesAt i) (ho' : o' ∈ rho.releasesAt j)
    (hm : o.msg = .item hd) (hm' : o'.msg = .item hd')
    {k k' s s'} (ha : o.auth = .signed k (.proposer s))
    (ha' : o'.auth = .signed k' (.proposer s')) (hs : hd.pos = hd'.pos) : o = o' := by
  obtain ⟨he, _, ht⟩ := released_item_tick S epochOf rho hn hv hi ho hm ha
  obtain ⟨he', _, hu⟩ := released_item_tick S epochOf rho hn hv hj ho' hm' ha'
  have htu : t = u := ht.trans ((congrArg (fun s : Nat =>
    (S.params (pubOf E) hn).ts s) hs).trans hu.symm)
  rw [← htu] at he'
  have hij := (hv.nodup.getElem?_inj (List.getElem?_eq_some_iff.mp he).1).mp
    (he.trans he'.symm)
  subst j
  have h := (tick_item S epochOf rho hn hv he ho hm ha).1
  have h' := (tick_item S epochOf rho hn hv he ho' hm' ha').1
  apply duties_item_unique S epochOf rho hn v _ _ ?_ h h' hm hm' hs
  dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
    Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
  simp only [Skeleton.duties, skeleton, List.flatMap_cons, List.flatMap_nil,
    Skeleton.stepAt, List.append_nil]
  split <;> simp only [List.filter_append, List.filter_cons, List.filter_nil,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
  all_goals
    rcases Goldilocks.Simulation.Skeleton.proposeAt_cases (skeleton (pubOf E) S.vote) t with
      h | ⟨q, hq, he, _⟩
    · rw (config := { transparency := .default }) [h.1]
      exact List.nodup_nil
    · rw (config := { transparency := .default }) [he]
      exact List.nodup_singleton _

/-- A non-genesis held block originates at an earlier actual native acceptance. -/
theorem nativeTrace_held_origin (y : Fin (Fintype.card V)) (k : Nat)
    {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ ((nativeTrace S epochOf rho hn).state y k).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    ∃ j < k, (nativeTrace S epochOf rho hn).CallAt y j (.fg (.block B true)) := by
  induction k with
  | zero =>
    rw [Trace.state, nativeTrace_init_eq] at hb
    change (if B.root = S.genesisRoot then some _ else none) = some B at hb
    have hg' : B.root ≠ S.genesisRoot := hg
    simp only [hg', ↓reduceIte, reduceCtorEq] at hb
  | succ k ih =>
    rw [Trace.state] at hb
    split at hb
    · rename_i h
      obtain ⟨hy, hl⟩ := h
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hl
      rw [nativeTrace_post_cut S epochOf rho hn hc, hy] at hb
      rcases cutPost_mem_origin _ _ _ c B hb with hb | he
      · obtain ⟨j, hj, hc⟩ := ih hb
        exact ⟨j, Nat.lt_succ_of_lt hj, hc⟩
      · subst c
        exact ⟨k, Nat.lt_succ_self _, hy, hc⟩
    · obtain ⟨j, hj, hc⟩ := ih hb
      exact ⟨j, Nat.lt_succ_of_lt hj, hc⟩

/-- Publication provenance retains the acceptance time, rather than only
membership in the unbounded observed-object universe. -/
theorem nativeTrace_block_in_view (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true))) :
    ∃ v i, i ≤ rho.events.length ∧
      rho.cutTime i = (nativeTrace S epochOf rho hn).time k ∧
      blockObj (S.params (pubOf E) hn) B ∈ rho.ViewIdx v i := by
  obtain ⟨i, j, e, he, hg, hk, _⟩ := nativeTrace_origin S epochOf rho hn hc.2
  have ht := nativeTrace_at S epochOf rho hn he hg
  have htime : (nativeTrace S epochOf rho hn).time k = e.time := by
    rw [hk, ht.2.1]
    exact timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hg)
  obtain ⟨_, _, hs⟩ := timedCutsAt_block_source S epochOf rho hn he B hg
  refine ⟨e.node, i + 1, Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp he).1, ?_, ?_⟩
  · simpa only [Model.Run.cutTime, he] using htime.symm
  · apply rho.mem_viewIdx_iff.mpr
    rcases hs with hs | ⟨o, ho, hc⟩
    · exact ⟨i, _, Nat.lt_succ_self _, Or.inl ⟨e.time, hs⟩, Model.Obj.Contains.refl _⟩
    · exact ⟨i, o, Nat.lt_succ_self _, Or.inr ⟨e.time, ho ▸ he⟩, hc⟩

/-- A held native block is in a real reader view no later than its read time.
No honesty premise or containment in an engine-end FG store is needed. -/
theorem nativeTrace_held_in_view (hv : rho.ExecutionValid)
    (y : Fin (Fintype.card V)) (k : Nat) (t : Time)
    (ht : ∀ j < k, (nativeTrace S epochOf rho hn).time j ≤ t)
    {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ ((nativeTrace S epochOf rho hn).state y k).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    ∃ v i, i ≤ rho.events.length ∧ rho.cutTime i ≤ t ∧
      blockObj (S.params (pubOf E) hn) B ∈ rho.ViewIdx v i := by
  obtain ⟨j, hj, hc⟩ := nativeTrace_held_origin S epochOf rho hn y k hb hg
  obtain ⟨v, i, hi, he, ho⟩ := nativeTrace_block_in_view S epochOf rho hn hv hc
  exact ⟨v, i, hi, he ▸ ht j hj, ho⟩

/-- A proposer still honest at the reading time really released every held
non-genesis proposal attributed to it. -/
theorem nativeTrace_held_proposer_released (hv : rho.ExecutionValid)
    (y : Fin (Fintype.card V)) (k : Nat) (t : Time)
    (ht : ∀ j < k, (nativeTrace S epochOf rho hn).time j ≤ t)
    {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ ((nativeTrace S epochOf rho hn).state y k).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot)
    (hh : rho.key B.proposer ∉ rho.faultyAt t) :
    ∃ i u, rho.SendsAt (rho.key B.proposer) i u ∧
      blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt i := by
  obtain ⟨v, i, hi, ht', ho⟩ := nativeTrace_held_in_view S epochOf rho hn hv y k t ht hb hg
  have hs : rho.signerOf (blockObj (S.params (pubOf E) hn) B) =
      some (rho.key B.proposer) := by
    simp only [Model.Run.signerOf, blockObj_eq, Model.Obj.signer?, Model.Obj.auth,
      Option.map_some]
  obtain ⟨j, _, u, hj, ho⟩ := rho.signed_seen_released hv hi (rho.viewIdx_closure ho)
    (fun h => hh (rho.faultyAt_mono ht' h)) hs
  exact ⟨j, u, hj, ho⟩

/-- The native AC frame contract: a proposer honest at both reading cuts has
one block per slot, including the genesis boundary case. -/
theorem nativeACTrace_frame_one_block (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision)
    {y y' : Fin (Fintype.card V)} {i i' : Nat}
    {l l' : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {B B' : Blk (S.params (pubOf E) hn)}
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time i))
    (hc : (nativeACTrace S epochOf rho hn).CallAt y i l) (hb : B ∈ l.frame.tree)
    (hy' : rho.key y' ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time i'))
    (hc' : (nativeACTrace S epochOf rho hn).CallAt y' i' l') (hb' : B' ∈ l'.frame.tree)
    (hh : rho.key B.proposer ∉ rho.faultyAt
      (max ((nativeACTrace S epochOf rho hn).time i) ((nativeACTrace S epochOf rho hn).time i')))
    (hp : B.proposer = B'.proposer) (hs : B.slot = B'.slot) : B = B' := by
  rw [nativeACTrace_frame_eq S epochOf rho hn hc] at hb
  rw [nativeACTrace_frame_eq S epochOf rho hn hc'] at hb'
  have hB : B ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) := by
    refine ⟨y, i, (nativeTrace S epochOf rho hn).time i,
      nativeTrace_time_nonneg S epochOf rho hn hv i, ?_, ?_, ?_⟩
    · intro j hj
      simpa only [projectedTrace_time] using nativeTrace_time_mono S epochOf rho hn hv hj.le
    · simpa only [Set.mem_ofPred_eq, nativeACTrace_time_eq] using hy
    · rw [projectedTrace_state, project_eq]; exact hb.1
  have hB' : B' ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) := by
    refine ⟨y', i', (nativeTrace S epochOf rho hn).time i',
      nativeTrace_time_nonneg S epochOf rho hn hv i', ?_, ?_, ?_⟩
    · intro j hj
      simpa only [projectedTrace_time] using nativeTrace_time_mono S epochOf rho hn hv hj.le
    · simpa only [Set.mem_ofPred_eq, nativeACTrace_time_eq] using hy'
    · rw [projectedTrace_state, project_eq]; exact hb'.1
  have released {C : Blk (S.params (pubOf E) hn)} {z : Fin (Fintype.card V)} {q : Nat}
      (hm : C ∈ ((nativeTrace S epochOf rho hn).state z q).fg.tree)
      (hg : C.root ≠ (S.params (pubOf E) hn).genesisRoot)
      (hh : rho.key C.proposer ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time q)) :=
    nativeTrace_held_proposer_released S epochOf rho hn hv z q _
      (fun j hj => nativeTrace_time_mono S epochOf rho hn hv hj.le) hm hg hh
  have honestB : rho.key B.proposer ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time i) := by
    simpa only [nativeACTrace_time_eq] using
      (fun h => hh (rho.faultyAt_mono (le_max_left _ _) h))
  have honestB' : rho.key B'.proposer ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time i') := by
    rw [← hp]
    simpa only [nativeACTrace_time_eq] using
      (fun h => hh (rho.faultyAt_mono (le_max_right _ _) h))
  have gen {C : Blk (S.params (pubOf E) hn)} {z : Fin (Fintype.card V)} {q : Nat}
      (hm : C ∈ ((nativeTrace S epochOf rho hn).state z q).fg.tree)
      (hg : C.root = (S.params (pubOf E) hn).genesisRoot) :
      C = (S.params (pubOf E) hn).toParams.genesisBlock
        (goldilocksNode (S.params (pubOf E) hn)).genesisPayload := by
    have h := genesis_held (nativeTrace_store_reachable S epochOf rho hn z q)
    change ((nativeTrace S epochOf rho hn).state z q).fg.blocks _ = some _ at hm h
    rw [hg] at hm
    exact Option.some.inj (hm.symm.trans h)
  have positive {C : Blk (S.params (pubOf E) hn)} {z : Fin (Fintype.card V)} {q : Nat}
      (hm : C ∈ ((nativeTrace S epochOf rho hn).state z q).fg.tree)
      (hg : C.root ≠ (S.params (pubOf E) hn).genesisRoot)
      (hh : rho.key C.proposer ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time q)) :
      0 < C.slot := by
    obtain ⟨j, u, hj, ho⟩ := released hm hg hh
    exact (released_item_tick S epochOf rho hn hv hj ho (by rw [blockObj_eq]; rfl)
      (by rw [blockObj_eq]; rfl)).2.1
  by_cases hg : B.root = (S.params (pubOf E) hn).genesisRoot
  · have he := gen hb.1 hg
    by_cases hg' : B'.root = (S.params (pubOf E) hn).genesisRoot
    · exact he.trans (gen hb'.1 hg').symm
    · have hpos := positive hb'.1 hg' honestB'
      have hz : B.slot = 0 := by rw [he]; rfl
      omega
  · by_cases hg' : B'.root = (S.params (pubOf E) hn).genesisRoot
    · have he := gen hb'.1 hg'
      have hpos := positive hb.1 hg honestB
      have hz : B'.slot = 0 := by rw [he]; rfl
      omega
    · obtain ⟨j, u, hj, ho⟩ := released hb.1 hg honestB
      obtain ⟨j', u', hj', ho'⟩ := released hb'.1 hg' honestB'
      rw [← hp] at hj'
      have he := released_proposal_item_unique S epochOf rho hn hv hj hj' ho ho'
        (by rw [blockObj_eq]; rfl) (by rw [blockObj_eq]; rfl)
        (by rw [blockObj_eq]; rfl) (by rw [blockObj_eq]; rfl) hs
      have hheader : headerOf (S.params (pubOf E) hn) B =
          headerOf (S.params (pubOf E) hn) B' :=
        Model.Msg.item.inj (congrArg Model.Obj.msg he)
      obtain ⟨hr, _, _⟩ := nativeTrace_held_authenticated S epochOf rho hn hv y i _
        (fun j hj => nativeTrace_time_mono S epochOf rho hn hv hj.le)
        (by simpa only [nativeACTrace_time_eq] using hy) hb.1 hg
      obtain ⟨hr', _, _⟩ := nativeTrace_held_authenticated S epochOf rho hn hv y' i' _
        (fun j hj => nativeTrace_time_mono S epochOf rho hn hv hj.le)
        (by simpa only [nativeACTrace_time_eq] using hy') hb'.1 hg'
      exact projectedTrace_honest_blocks_root_injective S epochOf rho hn hv hcol hB hB'
        (hr.trans ((congrArg (fun h => taggedRoot S.genesisRoot (rho.hash h))
          hheader).trans hr'.symm))

end Consensus.Goldilocks.Dynasty.Simulation

end
