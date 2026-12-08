module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease

/-! # Nested finalized and confirmed ledger reads -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

private theorem find_root {blocks : List (Beacon n)}
    (unique : ∀ B ∈ blocks, ∀ C ∈ blocks, B.root = C.root → B = C)
    {B : Beacon n} (hB : B ∈ blocks) {p : Beacon n → Bool}
    (hp : p B = true) (hr : ∀ C, p C = true → C.root = B.root) :
    blocks.find? p = some B := by
  cases he : blocks.find? p with
  | none => exact (List.find?_eq_none.mp he B hB hp).elim
  | some C => exact congrArg some (unique _ (List.mem_of_find?_eq_some he) _ hB
      (hr C (List.find?_some he)))

/-- Fuel need only count the headers at or below the selected header's slot. Strict
parent slots, not the numerical slot gaps or the list order, justify dropping fuel. -/
private theorem collect_succ {blocks : List (Beacon n)}
    (unique : ∀ B ∈ blocks, ∀ C ∈ blocks, B.root = C.root → B = C)
    (k : Nat) (x : Node) (B : Beacon n)
    (hB : blocks.find? (fun C => C.root == x.root) = some B)
    (hk : (blocks.filter fun C => decide (C.slot ≤ B.slot)).length ≤ k) :
    refinedPath.collect blocks (k+1) x = refinedPath.collect blocks k x := by
  induction k generalizing x B with
  | zero =>
    have hpos : 0 < (blocks.filter fun C => decide (C.slot ≤ B.slot)).length :=
      List.length_filter_pos_iff.mpr ⟨B, List.mem_of_find?_eq_some hB, by simp⟩
    exact (Nat.not_lt_of_ge hk hpos).elim
  | succ k ih =>
    rw [refinedPath.collect, hB, refinedPath.collect, hB]
    dsimp only
    cases B.parent with
    | none => rfl
    | some p =>
      simp only [Option.bind_some]
      split
      · rfl
      rename_i C hC
      have hm := List.mem_of_find?_eq_some hC
      have htest := List.find?_some hC
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htest
      have hc : blocks.find? (fun D => D.root == C.root) = some C :=
        find_root unique hm (by simp) (fun _ => beq_iff_eq.mp)
      have hlt : (blocks.filter fun D => decide (D.slot ≤ C.slot)).length <
          (blocks.filter fun D => decide (D.slot ≤ B.slot)).length := by
        have he : (blocks.filter fun D => decide (D.slot ≤ B.slot)).filter
            (fun D => decide (D.slot ≤ C.slot)) =
              blocks.filter (fun D => decide (D.slot ≤ C.slot)) := by
          rw [List.filter_filter]
          congr 1
          funext D
          by_cases h : D.slot ≤ C.slot
          · simp [h, h.trans htest.2.le]
          · simp [h]
        rw [← he]
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨B, List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hB, by simp⟩,
          by simp [Nat.not_le_of_lt htest.2]⟩
      exact congrArg (· ++ [(B, x.status)]) (ih ⟨C.root,
        if B.acPayload.parentPayload = some C.acPayload.bid.digest then .full else .empty⟩
        C hc (by omega))

private theorem eraseDups_prefix {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    (h : xs <+: ys) : xs.eraseDups <+: ys.eraseDups := by
  obtain ⟨zs, rfl⟩ := h
  rw [List.eraseDups_append]
  exact List.prefix_append _ _

private theorem collect_prefix_of_edge (blocks : List (Beacon n)) (Φ : Frame n)
    (unique : ∀ B ∈ blocks, ∀ C ∈ blocks, B.root = C.root → B = C)
    (retained : ∀ B ∈ Φ.tree, eraseBlock B ∈ blocks)
    (txs : Beacon n × Status → List Tx)
    (pending : ∀ B s, txs (B, .pending) <+: txs (B, s))
    {a b : Node} (he : RefinedEdge Φ a b) :
    (refinedPath blocks a).flatMap txs <+: (refinedPath blocks b).flatMap txs := by
  obtain ⟨B, hB, hr, hsplit | ⟨hb, C, hC, hroot, hbind⟩⟩ := he
  · have hm := retained B hB
    have ha : blocks.find? (fun D => D.root == a.root) = some (eraseBlock B) :=
      find_root unique hm (beq_iff_eq.mpr hr) (fun _ h => (beq_iff_eq.mp h).trans hr.symm)
    have hb : blocks.find? (fun D => D.root == b.root) = some (eraseBlock B) := by
      rw [hsplit.2.1, hr]
      exact ha
    unfold refinedPath
    cases blocks.length with
    | zero => simp [refinedPath.collect]
    | succ k =>
      simp only [refinedPath.collect, ha, hb, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, hsplit.1]
      obtain ⟨suffix, h⟩ := pending (eraseBlock B) b.status
      exact ⟨suffix, by rw [List.append_assoc, h]⟩
  · let D := eraseBlock B
    let E := eraseBlock C
    have hD := retained B hB
    have hE := retained C hC
    have ha : blocks.find? (fun X => X.root == a.root) = some D :=
      find_root unique hD (beq_iff_eq.mpr hr) (fun _ h => (beq_iff_eq.mp h).trans hr.symm)
    have hc : blocks.find? (fun X => X.root == b.root) = some E :=
      find_root unique hE (beq_iff_eq.mpr hroot) (fun _ h => (beq_iff_eq.mp h).trans hroot.symm)
    have hp : E.parent = some D.root := hbind.1
    have hs : D.slot < E.slot := hbind.2.1
    have hfind : blocks.find? (fun X => X.root == D.root && X.slot < E.slot) = some D := by
      apply find_root unique hD
      · change (D.root == D.root && decide (D.slot < E.slot)) = true
        simp [hs]
      · intro X h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        exact h.1
    have hstatus : (if E.acPayload.parentPayload = some D.acPayload.bid.digest then
        Status.full else Status.empty) = a.status := by
      have h := hbind.2.2
      cases ht : a.status <;> rw [ht] at h
      · exact h.elim
      · exact ite_eq_left h
      · exact ite_eq_right (by change E.acPayload.parentPayload = none at h; rw [h]; simp)
    have hpos := List.length_pos_iff.mpr (List.ne_nil_of_mem hE)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hcount : (blocks.filter fun X => decide (X.slot ≤ D.slot)).length ≤ k := by
      have hlt : (blocks.filter fun X => decide (X.slot ≤ D.slot)).length < blocks.length :=
        List.length_filter_lt_length_iff_exists.mpr
        ⟨E, hE, show ¬ decide (E.slot ≤ D.slot) = true by simp [Nat.not_le_of_lt hs]⟩
      omega
    have hchild : refinedPath.collect blocks (k+1) b =
        refinedPath.collect blocks k a ++ [(E, b.status)] := by
      rw [refinedPath.collect, hc]
      dsimp only
      rw [hp, Option.bind_some, hfind]
      dsimp only
      rw [hstatus, show (⟨D.root, a.status⟩ : Node) = a from (Node.mk.injEq ..).mpr ⟨hr, rfl⟩]
    unfold refinedPath
    rw [hk, hchild, List.flatMap_append,
      collect_succ unique k a D ha hcount]
    exact List.prefix_append _ _

private theorem finalized_prefix {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    Family.out (Reads.atCut r v i) .finalized <+: Family.out (Reads.atCut r v i) .confirmed := by
  classical
  let L := Reads.atCut r v i
  let Φ := Goldilocks.Node.frame L.node
  have he : Extends Φ ⟨Φ.F.root, .pending⟩
      (AC.refinedTip (Family.params L) L.node.ac Φ L.time) := by
    simp only [AC.refinedTip, Confirmation.deepest]
    split
    · rename_i h
      exact h.choose_spec.1.1
    · exact .refl
  let txs (x : Beacon (Fintype.card V) × Status) : List Tx :=
    if x.1.slot = 0 then [] else Blocks.decodeTxs x.1.input ++
      (if x.2 = .full then
        (L.node.ac.envelopes.find? (fun e => decide (e.1.Binds x.1 id))).toList.flatMap
          (fun e => Blocks.decodeTxs e.1.payload) else [])
  apply eraseDups_prefix
  change (refinedPath (L.node.ac.blocks.map Prod.fst) ⟨Φ.F.root, .pending⟩).flatMap txs <+:
    (refinedPath (L.node.ac.blocks.map Prod.fst) _).flatMap txs
  have hstep {a b : Node} (h : RefinedEdge Φ a b) :=
    collect_prefix_of_edge _ Φ (Family.retained_headers r v i).2
      (fun B hB => eraseBlock_mem_retained r v i hB.1) txs (by
        intro B s
        by_cases hz : B.slot = 0
        · simp [txs, hz]
        · have hn : Status.pending ≠ Status.full := by decide
          simp only [txs, hz, hn, ↓reduceIte, List.append_nil]
          exact List.prefix_append _ _) h
  generalize AC.refinedTip (Family.params L) L.node.ac Φ L.time = tip at he ⊢
  induction he with
  | refl => exact List.prefix_rfl
  | tail _ h ih => exact ih.trans (hstep h)

namespace Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Nesting of the provided ledgers on every valid run of the unrestricted system. -/
theorem nested_unrestricted : ∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank →
    (epbsSystem ep V).schema.output c₁ = some g₁ → (epbsSystem ep V).schema.output c₂ = some g₂ →
    (epbsSystem ep V).HoldsAlways (fun r => ((epbsSystem ep V).trace r).Nested g₁ g₂) := by
  intro c₁ c₂ g₁ g₂ hlt h₁ h₂ r _ v i _ _
  change epbsSchema.output c₁ = some g₁ at h₁
  change epbsSchema.output c₂ = some g₂ at h₂
  cases c₁ <;> cases c₂ <;> simp [Capability.rank, epbsSchema] at hlt h₁ h₂
  all_goals cases h₁; cases h₂
  all_goals first | exact List.prefix_rfl | exact finalized_prefix r v i

theorem nested : Nested ep V := fun c₁ c₂ g₁ g₂ hlt h₁ h₂ r hv =>
  nested_unrestricted c₁ c₂ g₁ g₂ hlt h₁ h₂ r hv.1

end Correct

end Consensus.EpbsGoldilocks

end
