module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family

public section

/-! # Signed forwarding candidates

`Family.publish` is `Family.transition` with the forwarding state updated: every other field
agrees (`publish_node`, …). A queued forwarding wrapper becomes a `forward` or `messageForward`
candidate (`Family.forwardCandidate`): never an item, an AC message or an FG attestation. -/

namespace Consensus.EpbsGoldilocks.Family

section Publish

variable {ep : EpbsParams} {p : Model.Public} (L : Local ep p) (o : Option (Wire.Object p.n))
  (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))

theorem publish_node : (publish L o r).node = (transition L r).node := rfl
theorem publish_outbox : (publish L o r).outbox = (transition L r).outbox := rfl
theorem publish_key : (publish L o r).key = L.key := rfl
theorem publish_time : (publish L o r).time = L.time := rfl
theorem publish_pending : (publish L o r).pending = L.pending := rfl
theorem publish_seen : (publish L o r).seen = L.seen := rfl

private theorem lookup_mem {α β : Type} [BEq α] :
    ∀ (l : List (α × β)) (a : α) (b : β), l.lookup a = some b → ∃ k, (k, b) ∈ l
  | [], _, _, h => by cases h
  | (k, v) :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨k, List.mem_cons_self⟩
    · obtain ⟨k', hk⟩ := lookup_mem l a b h
      exact ⟨k', List.mem_cons_of_mem _ hk⟩

/-- A property of objects closed under the node's own block wrappers survives `publish`: every
wrapper and every carried object of the forwarding queue has it, given that the old ones, the
processed object `o` and the node's own emitted objects have it. -/
theorem publish_closed (P : Wire.Object p.n → Prop)
    (hwrap : ∀ t parts, (∀ x ∈ parts, P x) →
      P (.mk (.signed L.key .localDuty) (.data (.forward t)) parts))
    (hw : ∀ w ∈ L.wrappers, P w.2) (hf : ∀ f ∈ L.forwards, ∀ x ∈ f.2.2, P x)
    (ho : ∀ x, o = some x → P x)
    (hown : ∀ l, Goldilocks.Cut.ac l ∈ r.2 → ∀ e ∈ l.emits,
      P (.mk (.signed L.key (Wire.msgRole e.msg)) (.data (.ac e.msg))
        (L.seen.filter fun o => o.auth ≠ .none))) :
    (∀ w ∈ (publish L o r).wrappers, P w.2) ∧
      ∀ f ∈ (publish L o r).forwards, ∀ x ∈ f.2.2, P x := by
  classical
  let Good (W : List (Nat × Wire.Object p.n) × List (Forward p.n)) : Prop :=
    (∀ w ∈ W.1, P w.2) ∧ ∀ f ∈ W.2, ∀ x ∈ f.2.2, P x
  have push (W : List (Nat × Wire.Object p.n) × List (Forward p.n)) (hW : Good W) (root : Nat)
      (parts : List (Wire.Object p.n)) (hp : ∀ y ∈ parts, P y) :
      Good ((root, .mk (.signed L.key .localDuty) (.data (.forward L.time)) parts) :: W.1,
        W.2 ++ [(L.time, none, parts)]) := by
    refine ⟨fun w hw => ?_, fun f hf y hy => ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact hwrap _ _ hp
      · exact hW.1 w hw
    · rcases List.mem_append.mp hf with hf | hf
      · exact hW.2 f hf y hy
      · obtain rfl := List.mem_singleton.mp hf; exact hp y hy
  have step (x : Wire.Object p.n) (hx : P x) (W : List (Nat × Wire.Object p.n) × List (Forward p.n))
      (hW : Good W) (B : Beacon p.n) : Good (queueAccepted L x W B) := by
    unfold queueAccepted
    rcases hB : B.parent with _ | root
    · exact hW
    · dsimp only
      by_cases hg : root = ep.genesisRoot
      · simp only [hg, ite_true]
        refine push W hW _ _ fun y hy => ?_
        simp only [Option.toList_none, List.nil_append, List.mem_singleton] at hy
        exact hy ▸ hx
      · simp only [hg, ite_false]
        cases hl : W.1.lookup root with
        | none => exact hW
        | some w =>
          obtain ⟨k, hk⟩ := lookup_mem W.1 root w hl
          refine push W hW _ _ fun y hy => ?_
          simp only [Option.toList_some, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact hW.1 _ hk
          · exact hx
  have hq : Good (o.elim (L.wrappers, L.forwards) fun x =>
      (r.2.filterMap fun c => match c with
        | .fg (.block B true) => some B
        | _ => none).foldl (queueAccepted L x) (L.wrappers, L.forwards)) := by
    cases o with
    | none => exact ⟨hw, hf⟩
    | some x =>
      exact List.foldlRecOn (motive := Good) _ _ ⟨hw, hf⟩
        fun W hW B _ => step x (ho x rfl) W hW B
  refine ⟨hq.1, fun f hf' y hy => ?_⟩
  rcases List.mem_append.mp hf' with hf' | hf'
  · exact hq.2 f hf' y hy
  · obtain ⟨m, hm, hfm⟩ := List.mem_filterMap.mp hf'
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hfm
    obtain rfl := List.mem_singleton.mp hy
    dsimp only at hz
    split at hz
    · rename_i hown'
      cases hz
      obtain ⟨c, hc, hmc⟩ := List.mem_flatMap.mp hown'
      cases c with
      | fg _ => cases hmc
      | ac l =>
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmc
        exact hown l hc e he
    · exact ho _ hz

end Publish

variable {n : Nat}

/-- A forwarding candidate carries the queued objects. -/
theorem forwardCandidate_carried (f : Forward n) : (forwardCandidate f).2 = f.2.2 := by
  obtain ⟨t, _ | m, cs⟩ := f <;> rfl

/-- A forwarding candidate carries a wrapper body. -/
theorem forwardCandidate_msg (f : Forward n) :
    ∃ t, (forwardCandidate f).1 = .data (.forward t) ∨
      ∃ m, (forwardCandidate f).1 = .data (.messageForward t m) := by
  obtain ⟨t, _ | m, cs⟩ := f
  · exact ⟨t, Or.inl rfl⟩
  · exact ⟨t, Or.inr ⟨m, rfl⟩⟩

/-- No forwarding candidate is an item. -/
theorem forwardCandidate_ne_item (f : Forward n) (i : Wire.Item n) :
    (forwardCandidate f).1 ≠ .item i := by
  obtain ⟨t, h | ⟨m, h⟩⟩ := forwardCandidate_msg f <;> rw [h] <;> exact nofun

/-- No forwarding candidate is an AC message. -/
theorem forwardCandidate_ne_ac (f : Forward n) (m : Message n) :
    (forwardCandidate f).1 ≠ .data (.ac m) := by
  obtain ⟨t, h | ⟨x, h⟩⟩ := forwardCandidate_msg f <;> rw [h] <;> exact nofun

/-- No forwarding candidate is an FG attestation. -/
theorem forwardCandidate_ne_fg (f : Forward n) (a : Goldilocks.FG.Att n) :
    (forwardCandidate f).1 ≠ .data (.fg a) := by
  obtain ⟨t, h | ⟨x, h⟩⟩ := forwardCandidate_msg f <;> rw [h] <;> exact nofun

/-- A candidate of a drained forwarding queue is no item. -/
theorem not_mem_forwards_item {fs : List (Forward n)} {i : Wire.Item n}
    {cs : List (Wire.Object n)} : (Model.Msg.item i, cs) ∉ fs.map forwardCandidate := by
  intro h
  obtain ⟨f, -, hf⟩ := List.mem_map.mp h
  exact forwardCandidate_ne_item f i (congrArg Prod.fst hf)

/-- A candidate of a drained forwarding queue is no AC message. -/
theorem not_mem_forwards_ac {fs : List (Forward n)} {m : Message n}
    {cs : List (Wire.Object n)} : (Model.Msg.data (.ac m), cs) ∉ fs.map forwardCandidate := by
  intro h
  obtain ⟨f, -, hf⟩ := List.mem_map.mp h
  exact forwardCandidate_ne_ac f m (congrArg Prod.fst hf)

/-- An AC message among a duty's drained candidates comes from its outbox. -/
theorem mem_outbox_of_mem_drain {os : List (Candidate n)} {fs : List (Forward n)}
    {m : Message n} {cs : List (Wire.Object n)}
    (h : (Model.Msg.data (.ac m), cs) ∈ os ++ fs.map forwardCandidate) :
    (Model.Msg.data (.ac m), cs) ∈ os :=
  (List.mem_append.mp h).resolve_right not_mem_forwards_ac

/-- An item among a duty's drained candidates comes from its outbox. -/
theorem mem_outbox_of_mem_drain_item {os : List (Candidate n)} {fs : List (Forward n)}
    {i : Wire.Item n} {cs : List (Wire.Object n)}
    (h : (Model.Msg.item i, cs) ∈ os ++ fs.map forwardCandidate) : (Model.Msg.item i, cs) ∈ os :=
  (List.mem_append.mp h).resolve_right not_mem_forwards_item

end Consensus.EpbsGoldilocks.Family

end
