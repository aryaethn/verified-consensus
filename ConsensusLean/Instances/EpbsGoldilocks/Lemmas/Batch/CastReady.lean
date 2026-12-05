module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStep
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Next-slot readiness for the candidate

An honest HEAD naming the candidate in its own slot lets the next-slot voter relay and
store the candidate before freeze. In the actual cast frame the frozen domain therefore
includes the entire line from the finalized block to the candidate. A FULL ancestor is
strictly older than the candidate, so the fresh FULL gate is vacuous on this line. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

private theorem candidate_held_by_slot_deadline (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {b : Beacon (Fintype.card V)}
    (hbH : b ∈ HonestBlocks r) {a₀ : HeadVote (Fintype.card V)} {j₀ : Nat}
    (ha₀ : EmittedAt r a₀ j₀) (ha₀s : a₀.slot = b.slot) (ha₀b : a₀.target.root = b.root) :
    ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      b ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC := by
  obtain ⟨q, hq, he, hh⟩ := emittedAt_iff.mp ha₀
  obtain ⟨D, hD, hDr⟩ := emitted_target_held hv hq he
  have hDb : D = b := (heldBlocks_coherent hv hnc).1
    (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hD⟩) (honestBlocks_subset_held hbH)
    (hDr.trans ha₀b)
  have ht := (head_cast_sends hv hq he).2.1
  exact ⟨_, _, emittedAt_lt_length hv ha₀, ht ▸ hh, hDb ▸ hD, ha₀s ▸ (emittedAt_time hv ha₀).2⟩

/-- **The next-slot voter holds the candidate before its cast.** Relay the candidate from
an honest vote naming it in its own slot, using run-level ancestry from the reader's
finalized block; no local membership of the candidate is assumed. -/
theorem nextCast_holds_candidate (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r)
    (hg : g ≤ 4 * r.1.ΔAC * b.slot) {a₀ : HeadVote (Fintype.card V)} {j₀ : Nat}
    (ha₀ : EmittedAt r a₀ j₀) (ha₀s : a₀.slot = b.slot) (ha₀b : a₀.target.root = b.root)
    {v : V} {j : Nat} (hvh : r.2.point.HonestAt v (evtTime r j)) (hjz : evtTime r j ≤ z)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) (has : a.slot = b.slot + 1)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F b) :
    b ∈ (Reads.atCut r v j).node.fg.tree := by
  have hs : a.slot - 1 = b.slot := by omega
  obtain ⟨k, hkj, hb, -⟩ := line_stored_before_cast_freeze hv hD.2.2.2.1.1 hvh hjz hq ha
    (hs.symm ▸ hg) (show b.slot < a.slot by omega)
    (candidate_held_by_slot_deadline hv hnc hbH ha₀ ha₀s ha₀b) hFb
  exact fg_blocks_mono hv v hkj hb

private theorem stamp_lt_of_entry {α : Type} {entries : List (α × Time)} {ok : α → Prop}
    {e : α × Time} {d : Time} (he : e ∈ entries) (hok : ok e.1) (ht : e.2 < d) :
    State.stamp entries ok < ETime.of d := by
  classical
  have htime : ETime.of e.2 < ETime.of d := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr ht)
  unfold State.stamp
  suffices ∀ acc : ETime,
      entries.foldl (fun u x => if ok x.1 then min u (ETime.of x.2) else u) acc < ETime.of d
    from this ⊤
  intro acc
  induction entries generalizing acc with
  | nil => cases he
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | he
    · rw [ite_eq_left hok]
      exact List.foldlRecOn (motive := fun v => v < ETime.of d) xs _
        ((min_le_right _ _).trans_lt htime) (fun u hu x _ => by
          split
          · exact (min_le_left _ _).trans_lt hu
          · exact hu)
    · exact ih he _

private theorem block_entry_of_early_cut (hv : (epbsSystem ep V).Valid r) {v : V} {k j : Nat}
    (hjl : j < r.2.events.length) (hkj : k ≤ j) {B : Beacon (Fintype.card V)}
    (hBk : B ∈ (Reads.atCut r v k).node.fg.tree) :
    ∃ u ≤ r.2.cutTime k, (eraseBlock B, u) ∈ (Reads.atCut r v j).node.ac.blocks := by
  cases k with
  | zero =>
    obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v 0)).1 B hBk
    change (eraseBlock B, u) ∈ [((params (Reads.atCut r v 0)).toParams.genesisBlock
      (epbsAC (params (Reads.atCut r v 0))).genesisPayload, (0 : Time))] at hu
    have hu0 := (Prod.mk.inj (List.mem_singleton.mp hu)).2
    exact ⟨u, hu0.le, blocks_persist hv v hkj hu⟩
  | succ k =>
    obtain ⟨u, hu, hut⟩ := stored_block_entry hv v (by omega) hkj hBk
    exact ⟨u, hut, hu⟩

/-- **The next-slot cast has the candidate line ready.** The seed gives early acceptance,
so stored ancestors have pre-freeze block stamps and FULL edges have both a binding
envelope and a sample before freeze. This discharges `castBallot_above`'s `hReady`. -/
theorem nextCast_ready (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r)
    (hg : g ≤ 4 * r.1.ΔAC * b.slot) {a₀ : HeadVote (Fintype.card V)} {j₀ : Nat}
    (ha₀ : EmittedAt r a₀ j₀) (ha₀s : a₀.slot = b.slot) (ha₀b : a₀.target.root = b.root)
    {v : V} {j : Nat} (hvh : r.2.point.HonestAt v (evtTime r j)) (hjz : evtTime r j ≤ z)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) (has : a.slot = b.slot + 1)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F b)
    (hbj : b ∈ (Reads.atCut r v j).node.fg.tree)
    (hbF : (Reads.atCut r v (j + 1)).node.fg.Anc (Reads.atCut r v (j + 1)).node.fg.F b) :
    ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams (Header (Fintype.card V)),
      q.frame = eraseFrame st.toFrame → (Reads.atCut r v j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree → ∀ A : State (Fintype.card V),
      (Reads.atCut r v j).node.ac.heads ⊆ A.heads →
      (∀ e ∈ (Reads.atCut r v j).node.ac.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations) →
      WalkInput (Family.params (Reads.atCut r v j)) q false A →
      CastReady (Family.params (Reads.atCut r v j)) st A q.time b := by
  let sp := params (Reads.atCut r v j)
  let d := freeze sp (sp.slot q.time)
  have hs : a.slot - 1 = b.slot := by omega
  obtain ⟨hslot, hfreeze, hdl⟩ := cast_times hv hq ha (by omega)
  have hjl := (head_cast_sends hv hq ha).1.2.1
  obtain ⟨k, hkj, hbk, hkt⟩ := line_stored_before_cast_freeze hv hD.2.2.2.1.1 hvh hjz hq ha
    (hs.symm ▸ hg) (show b.slot < a.slot by omega)
    (candidate_held_by_slot_deadline hv hnc hbH ha₀ ha₀s ha₀b) hFb
  have hkt' : r.2.cutTime k < d := hkt.trans_eq hfreeze.symm
  obtain ⟨st₀, hr, -, hf₀, hlo₀, -, hFF, hanc, -⟩ := Family.castStore_in_cut hq ha
  have hbst := hlo₀ hbj
  have hFst := (Store.cache_invariants _ _ _ _ hr).1
  have hbq : eraseBlock b ∈ q.frame.tree := by
    rw [hf₀]
    exact ⟨b, ⟨hbst, hanc _ hFst _ hbst (hFF.trans hbF)⟩, rfl⟩
  have hroot : Set.InjOn (fun X : Beacon _ => X.root) q.frame.tree := hf₀ ▸ AC.erase_injOn hr
  intro st hf _ hhi A _ hBlocks hEnv hObs _
  have entry (B : Beacon _) (hB : B ∈ (Reads.atCut r v k).node.fg.tree) :
      ∃ u < d, (eraseBlock B, u) ∈ A.blocks := by
    obtain ⟨u, hut, hu⟩ := block_entry_of_early_cut hv hjl hkj hB
    refine ⟨u, hut.trans_lt hkt', ?_⟩
    rcases hBlocks _ hu with h | h
    · exact h
    · rwa [blocks_erased hv v j _ hu] at h
  have pend (B : Beacon _) (hB : B ∈ (Reads.atCut r v k).node.fg.tree) :
      A.targetStamp ⟨B.root, .pending⟩ < ETime.of d := by
    obtain ⟨u, hu, he⟩ := entry B hB
    simpa [State.targetStamp] using (stamp_lt_of_entry (ok := fun X : Beacon _ => X.root = B.root)
      he rfl hu)
  apply castReady_iff.mpr
  dsimp only
  refine ⟨⟨⟨hf ▸ hbq, Or.inl (pend b hbk)⟩, ?_⟩, ?_, ?_⟩
  · intro B hB hFB hBb
    have hBk := anc_stored hv v (show k ≤ j + 1 by omega) hbk (hBb.mono hhi)
    exact ⟨⟨B, ⟨hB, hFB⟩, rfl⟩, Or.inl (pend B hBk)⟩
  · intro B hB hpath
    obtain ⟨hBs, ⟨D, hD, rfl⟩, P, u, τ, hP, hu, hut, hτ, -⟩ :=
      full_line_observations hv hjl hkj hq hbk hEnv hObs (hf.symm ▸ hB) (hf.symm ▸ hpath)
    obtain ⟨w, hw, hDb⟩ := entry D hD
    refine ⟨⟨P, ⟨u, hu⟩, hP, τ, hτ⟩, Or.inl ?_, ?_⟩
    · simp only [State.targetStamp, ↓reduceIte, max_lt_iff]
      exact ⟨stamp_lt_of_entry hDb rfl hw,
        stamp_lt_of_entry hu ⟨eraseBlock D, w, hDb, rfl, hP⟩ (hut.trans_lt hkt')⟩
    · intro C hC hCs hEq
      have hCD := hroot (hf.symm ▸ hC) (hf.symm ▸ hB) (congrArg Node.root hEq).symm
      rw [hCD, hslot] at hCs
      omega
  · intro B hB hpath
    obtain ⟨-, -, P, u, τ, hP, hu, -, hτ, ht⟩ :=
      full_line_observations hv hjl hkj hq hbk hEnv hObs (hf.symm ▸ hB) (hf.symm ▸ hpath)
    exact ⟨P, ⟨u, hu⟩, hP, τ, ht.trans_lt (hkt'.trans hdl), hτ⟩

end Consensus.EpbsGoldilocks

end
