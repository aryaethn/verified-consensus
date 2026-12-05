module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledSuffix
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers

/-! # Final records queue no block forward

A forward wrapper without a message (`f.2.1 = none`) is queued only when the node accepts a
block. The records on a final node keep its FG blocks (`final_record`, `final_record_att`), so
every forward they queue names a message (`final_record_fwd`, `final_releaseAll_fwd`,
`gossip_final_fwd`). -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public}

/-! ## Forwards along engine steps -/

/-- `U` keeps the FG blocks of `L`, and every forward of `U` not in `L` names a message unless
`U` holds a block under a root that `L` does not. -/
def FwdStep (L U : Local ep p) : Prop :=
  (∀ x B, L.node.fg.blocks x = some B → U.node.fg.blocks x = some B) ∧
    ∀ f ∈ U.forwards, f ∈ L.forwards ∨ f.2.1 ≠ none ∨
      ∃ x, L.node.fg.blocks x = none ∧ (U.node.fg.blocks x).isSome

theorem fwdStep_iff {L U : Local ep p} : FwdStep L U ↔
    (∀ x B, L.node.fg.blocks x = some B → U.node.fg.blocks x = some B) ∧
      ∀ f ∈ U.forwards, f ∈ L.forwards ∨ f.2.1 ≠ none ∨
        ∃ x, L.node.fg.blocks x = none ∧ (U.node.fg.blocks x).isSome := Iff.rfl

theorem FwdStep.of_eq {L U : Local ep p} (hb : U.node.fg.blocks = L.node.fg.blocks)
    (hf : U.forwards = L.forwards) : FwdStep L U :=
  ⟨fun _ _ h => by rw [hb]; exact h, fun f h => Or.inl (hf ▸ h)⟩

theorem FwdStep.refl (L : Local ep p) : FwdStep L L := FwdStep.of_eq rfl rfl

theorem FwdStep.trans {L M U : Local ep p} (h1 : FwdStep L M) (h2 : FwdStep M U) :
    FwdStep L U := by
  refine ⟨fun x B h => h2.1 x B (h1.1 x B h), fun f hf => ?_⟩
  rcases h2.2 f hf with hf | hf | ⟨x, hx, hs⟩
  · rcases h1.2 f hf with hf | hf | ⟨x, hx, hs⟩
    · exact Or.inl hf
    · exact Or.inr (Or.inl hf)
    · obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp hs
      exact Or.inr (Or.inr ⟨x, hx, by rw [h2.1 x B hB]; rfl⟩)
  · exact Or.inr (Or.inl hf)
  · refine Or.inr (Or.inr ⟨x, ?_, hs⟩)
    cases hL : L.node.fg.blocks x with
    | none => rfl
    | some B => rw [h1.1 x B hL] at hx; cases hx

theorem FwdStep.pre {L L' U : Local ep p} (h : FwdStep L' U)
    (hb : L'.node.fg.blocks = L.node.fg.blocks) (hf : L'.forwards = L.forwards) : FwdStep L U :=
  (FwdStep.of_eq hb hf).trans h

theorem FwdStep.ite {c : Prop} {_ : Decidable c} {L A B : Local ep p} (ha : FwdStep L A)
    (hb : FwdStep L B) : FwdStep L (if c then A else B) := by
  split
  · exact ha
  · exact hb

/-- With equal FG blocks, every new forward names a message. -/
theorem FwdStep.msg {L U : Local ep p} (h : FwdStep L U)
    (hb : U.node.fg.blocks = L.node.fg.blocks) :
    ∀ f ∈ U.forwards, f ∈ L.forwards ∨ f.2.1 ≠ none := by
  intro f hf
  rcases h.2 f hf with hf | hf | ⟨x, hx, hs⟩
  · exact Or.inl hf
  · exact Or.inr hf
  · rw [hb, hx] at hs; cases hs

/-- An accepted block is new to the store, which gains exactly it. -/
theorem store_onBlock_blocks {sp : Goldilocks.AC.ACParams}
    {st st' : Goldilocks.Store sp.toParams (epbsAC sp).Payload} {B : Beacon sp.n}
    (h : st.onBlock B = some st') :
    st.blocks B.root = none ∧ st'.blocks = Function.update st.blocks B.root (some B) := by
  obtain ⟨pr, σ', -, hnew, -, -, -, rfl⟩ := Goldilocks.Store.onBlock_eq_some h
  refine ⟨hnew, ?_⟩
  obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq (Goldilocks.Store.updateFinality
    { st with blocks := Function.update st.blocks B.root (some B),
              σ := Function.update st.σ B.root σ' } σ') B.fgPayload
  rw [he]
  exact (Goldilocks.Store.updateFinality_spec _ _).1

theorem foldl_queueAccepted (L : Local ep p) (o : Object p.n) (l : List (Beacon p.n))
    (W : List (Nat × Object p.n) × List (Forward p.n)) :
    ∀ f ∈ (l.foldl (queueAccepted L o) W).2, f ∈ W.2 ∨ l ≠ [] := by
  intro f hf
  cases l with
  | nil => exact Or.inl hf
  | cons B l => exact Or.inr (List.cons_ne_nil _ _)

/-- **A publication** queues a forward without a message only for an accepted block. -/
theorem publish_fwdStep (L : Local ep p) (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hg : ∀ x B, L.node.fg.blocks x = some B → r.1.fg.blocks x = some B)
    (hacc : ∀ B, Goldilocks.Cut.fg (.block B true) ∈ r.2 →
      ∃ x, L.node.fg.blocks x = none ∧ (r.1.fg.blocks x).isSome) :
    FwdStep L (publish L origin r) := by
  classical
  refine ⟨hg, fun f hf => ?_⟩
  unfold publish at hf
  dsimp only at hf
  rcases List.mem_append.mp hf with hf | hf
  · cases origin with
    | none => exact Or.inl hf
    | some o =>
      rcases foldl_queueAccepted L o _ _ f hf with hf | hne
      · exact Or.inl hf
      · obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨c, hc, hcB⟩ := List.mem_filterMap.mp hB
        refine Or.inr (Or.inr (hacc B ?_))
        split at hcB
        · cases hcB; exact hc
        · cases hcB
  · obtain ⟨m, -, hm⟩ := List.mem_filterMap.mp hf
    obtain ⟨o', -, rfl⟩ := Option.map_eq_some_iff.mp hm
    exact Or.inr (Or.inl (by simp))

/-- An AC message call keeps the store and makes no FG cut. -/
theorem publish_onMessage_fwdStep (L : Local ep p) (origin : Option (Object p.n))
    (k : Fin p.n) (t : Time) (m : Message p.n) :
    FwdStep L (publish L origin (Goldilocks.Node.onMessage k L.node t m)) :=
  publish_fwdStep L origin _ (fun _ _ h => h) (fun B hB => by
    simp [Goldilocks.Node.onMessage, Goldilocks.Node.acCall] at hB)

/-- A block call accepts at most the block, under a new root. -/
theorem publish_onBlock_fwdStep (L : Local ep p) (origin : Option (Object p.n))
    (k : Fin p.n) (t : Time) (B : Beacon p.n) :
    FwdStep L (publish L origin (Goldilocks.Node.onBlock k L.node t B)) := by
  refine publish_fwdStep L origin _ ?_ ?_
  · unfold Goldilocks.Node.onBlock
    split
    · exact fun _ _ h => h
    split
    · exact fun _ _ h => h
    · rename_i fg' hfg
      obtain ⟨hnew, hb⟩ := store_onBlock_blocks hfg
      intro x C hx
      change fg'.blocks x = some C
      have hne : x ≠ B.root := by rintro rfl; rw [hnew] at hx; cases hx
      rw [hb, Function.update_of_ne hne]; exact hx
  · intro C hC
    revert hC
    unfold Goldilocks.Node.onBlock
    split
    · intro hC; cases hC
    split
    · intro hC
      have h1 := List.mem_singleton.mp hC
      injection h1 with h2
      injection h2 with _ h3
      cases h3
    · rename_i fg' hfg
      intro _
      obtain ⟨hnew, hb⟩ := store_onBlock_blocks hfg
      refine ⟨B.root, hnew, ?_⟩
      change (fg'.blocks B.root).isSome
      rw [hb, Function.update_self]; rfl

theorem ingest_fwdStep (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    FwdStep L (ingest L o ds) := by
  classical
  unfold ingest
  split; · exact FwdStep.refl L
  split; · exact FwdStep.refl L
  split; · exact FwdStep.refl L
  split; · exact FwdStep.of_eq rfl rfl
  dsimp only
  split
  · split
    · exact FwdStep.pre (publish_onMessage_fwdStep _ _ _ _ _) rfl rfl
    · exact FwdStep.of_eq rfl rfl
  · split
    · refine FwdStep.of_eq ?_ rfl
      exact onAttestation_blocks _ _
    · exact FwdStep.of_eq rfl rfl
  · exact FwdStep.of_eq rfl rfl
  · split
    · split
      · refine FwdStep.pre (FwdStep.ite ?_ (publish_onBlock_fwdStep _ _ _ _ _)) rfl rfl
        exact (publish_onBlock_fwdStep _ _ _ _ _).trans (FwdStep.of_eq rfl rfl)
      · exact FwdStep.of_eq rfl rfl
    · exact FwdStep.of_eq rfl rfl

theorem release_fwdStep (L : Local ep p) : FwdStep L (release L) := by
  unfold Family.release
  dsimp only
  split <;> exact FwdStep.of_eq rfl rfl

theorem retry_fwdStep (k : Nat) (L : Local ep p) : FwdStep L (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact FwdStep.refl L
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact FwdStep.refl L
    · rename_i e _
      exact (FwdStep.of_eq rfl rfl).trans
        ((ingest_fwdStep { L with pending := L.pending.erase e } e.1 e.2).trans
        ((release_fwdStep _).trans (ih _)))

theorem recordOwn_fwdStep (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    FwdStep L (recordOwn L o ds) := by
  have hn : FwdStep L (noteProposals L [o] ds) := FwdStep.of_eq rfl rfl
  have hu := hn.trans ((ingest_fwdStep _ o ds).trans ((release_fwdStep _).trans
    (retry_fwdStep (if L.atTick then 0 else
      (release (ingest (noteProposals L [o] ds) o ds)).pending.length) _)))
  unfold recordOwn
  dsimp only
  generalize retry (if L.atTick then 0 else
    (release (ingest (noteProposals L [o] ds) o ds)).pending.length)
    (release (ingest (noteProposals L [o] ds) o ds)) = U at hu ⊢
  split
  · refine FwdStep.ite (hu.trans ?_) hu
    exact FwdStep.trans (publish_onMessage_fwdStep _ _ _ _ _) (retry_fwdStep _ _)
  · exact hu

/-! ## Final records -/

/-- Every queued forward names a message. -/
def MsgFwd (L : Local ep p) : Prop := ∀ f ∈ L.forwards, f.2.1 ≠ none

theorem msgFwd_iff {L : Local ep p} : MsgFwd L ↔ ∀ f ∈ L.forwards, f.2.1 ≠ none := Iff.rfl

theorem msgFwd_of_nil {L : Local ep p} (h : L.forwards = []) : MsgFwd L := fun f hf => by
  rw [h] at hf; cases hf

/-- **A record on a final node** keeps its FG tree and queues only forwards that name a
message. -/
theorem final_record_fwd {s : Nat} {L : Local ep p} (hF : FinalOK s L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (hc : FinalCand L o) :
    (recordOwn L o ds).node.fg.tree = L.node.fg.tree ∧
      ∀ f ∈ (recordOwn L o ds).forwards, f ∈ L.forwards ∨ f.2.1 ≠ none := by
  have hb : (recordOwn L o ds).node.fg.blocks = L.node.fg.blocks := by
    rcases finalCand_iff.mp hc with h | h | h | ⟨h1, a, h2⟩
    · exact (final_record hF o ds (Or.inl h)).2.2.2.2.2
    · exact (final_record hF o ds (Or.inr (Or.inl h))).2.2.2.2.2
    · exact (final_record hF o ds (Or.inr (Or.inr h))).2.2.2.2.2
    · exact (final_record_att hF h1 o ds h2).2.2.2.2.2
  exact ⟨Goldilocks.Store.tree_congr hb, (recordOwn_fwdStep L o ds).msg hb⟩

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The records of final candidates on a final node** keep it final, keep its FG tree, and
queue only forwards that name a message. -/
theorem final_releaseAll_fwd (r : (epbsSystem ep V).Run) (v : V) (s : Nat)
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (cs : List (Object (Fintype.card V)))
    (hF : FinalOK s nd.st) (hc : ∀ c ∈ cs, FinalCand nd.st c) :
    let U := (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).1.st
    FinalOK s U ∧ U.node.fg.tree = nd.st.node.fg.tree ∧
      ∀ f ∈ U.forwards, f ∈ nd.st.forwards ∨ f.2.1 ≠ none := by
  intro U
  have hF' : FinalOK s U := final_releaseAll r v s nd cs hF hc
  suffices h : U.node.fg.blocks = nd.st.node.fg.blocks ∧
      (∀ f ∈ U.forwards, f ∈ nd.st.forwards ∨ f.2.1 ≠ none) ∧ FinalOK s U ∧
        ∀ c ∈ cs, FinalCand U c by
    exact ⟨hF', Goldilocks.Store.tree_congr h.1, h.2.1⟩
  refine releaseAll_invariant_digests r v (fun L => L.node.fg.blocks = nd.st.node.fg.blocks ∧
    (∀ f ∈ L.forwards, f ∈ nd.st.forwards ∨ f.2.1 ≠ none) ∧ FinalOK s L ∧
      ∀ c ∈ cs, FinalCand L c) nd cs (fun L o ho hL => ?_) ⟨rfl, fun f hf => Or.inl hf, hF, hc⟩
  obtain ⟨hb, hfw, hFL, hcL⟩ := hL
  have hcand := hcL o (releaseAll_subset _ _ _ _ o ho)
  obtain ⟨-, hm⟩ := final_record_fwd hFL o (digests r.2.hash o) hcand
  have hb' : (recordOwn L o (digests r.2.hash o)).node.fg.blocks = L.node.fg.blocks := by
    rcases finalCand_iff.mp hcand with h | h | h | ⟨h1, a, h2⟩
    · exact (final_record hFL o _ (Or.inl h)).2.2.2.2.2
    · exact (final_record hFL o _ (Or.inr (Or.inl h))).2.2.2.2.2
    · exact (final_record hFL o _ (Or.inr (Or.inr h))).2.2.2.2.2
    · exact (final_record_att hFL h1 o _ h2).2.2.2.2.2
  have hstep : FinalOK s (recordOwn L o (digests r.2.hash o)) ∧
      ∀ c ∈ cs, FinalCand (recordOwn L o (digests r.2.hash o)) c := by
    have hmono : FinalOK s (recordOwn L o (digests r.2.hash o)) ∧
        Mono L (recordOwn L o (digests r.2.hash o)) ∧
        (Sett L → Sett (recordOwn L o (digests r.2.hash o))) ∧
        (recordOwn L o (digests r.2.hash o)).atTick = L.atTick := by
      rcases finalCand_iff.mp hcand with h | h | h | ⟨h1, a, h2⟩
      · obtain ⟨-, h3, h4, h5, h6, -⟩ := final_record hFL o _ (Or.inl h); exact ⟨h3, h4, h5, h6⟩
      · obtain ⟨-, h3, h4, h5, h6, -⟩ := final_record hFL o _ (Or.inr (Or.inl h))
        exact ⟨h3, h4, h5, h6⟩
      · obtain ⟨-, h3, h4, h5, h6, -⟩ := final_record hFL o _ (Or.inr (Or.inr h))
        exact ⟨h3, h4, h5, h6⟩
      · obtain ⟨-, h3, h4, h5, h6, -⟩ := final_record_att hFL h1 o _ h2
        exact ⟨h3, h4, h5, h6⟩
    obtain ⟨h3, h4, h5, h6⟩ := hmono
    refine ⟨h3, fun c hcc => ?_⟩
    rcases finalCand_iff.mp (hcL c hcc) with h | h | h | ⟨h1, h2⟩
    · exact finalCand_iff.mpr (Or.inl (h.mono h4 h5))
    · exact finalCand_iff.mpr (Or.inr (Or.inl h))
    · exact finalCand_iff.mpr (Or.inr (Or.inr (Or.inl h)))
    · exact finalCand_iff.mpr (Or.inr (Or.inr (Or.inr ⟨h6.trans h1, h2⟩)))
  refine ⟨hb'.trans hb, fun f hf => ?_, hstep⟩
  rcases hm f hf with hf | hf
  · exact hfw f hf
  · exact Or.inr hf

/-- **Gossip records on a final node** keep its FG tree and queue only forwards that name a
message. -/
theorem gossip_final_fwd (r : (epbsSystem ep V).Run) (v : V) {s : Nat}
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (t : Time) (hF : FinalOK s nd.st) :
    let U := (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
      (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t)).1.st
    U.node.fg.tree = nd.st.node.fg.tree ∧
      ∀ f ∈ U.forwards, f ∈ nd.st.forwards ∨ f.2.1 ≠ none := by
  refine (final_releaseAll_fwd r v s nd _ hF fun o ho => ?_).2
  obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp ho
  change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
  split at hmc
  · cases hmc
  · rw [List.mem_singleton.mp hmc]
    exact finalCand_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))

/-- The records of final candidates on a final node keep every queued forward naming a
message. -/
theorem final_releaseAll_msg (r : (epbsSystem ep V).Run) (v : V) (s : Nat)
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (cs : List (Object (Fintype.card V)))
    (hF : FinalOK s nd.st) (hc : ∀ c ∈ cs, FinalCand nd.st c) (hm : MsgFwd nd.st) :
    FinalOK s (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).1.st ∧
      MsgFwd (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).1.st := by
  obtain ⟨h1, -, h3⟩ := final_releaseAll_fwd r v s nd cs hF hc
  exact ⟨h1, fun f hf => (h3 f hf).elim (hm f) id⟩

end Consensus.EpbsGoldilocks.Family

end
