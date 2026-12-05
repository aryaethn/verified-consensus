module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastReady
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Cast readiness for a candidate held early, at any later slot

`cast_ready_of_held`: `nextCast_ready` (Batch/CastReady) with the seed ballot replaced by its use,
an honest node holding `b` by `ts(b.slot) + Δ`, and the cast of any slot after `b.slot` with the
GST by the start of the slot before the cast. Conjunct 4 uses it at the slot-`(b.slot + 2)` cast,
with `b`'s proposer as the holder. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The next-slot cast has the candidate line ready.** The seed gives early acceptance,
so stored ancestors have pre-freeze block stamps and FULL edges have both a binding
envelope and a sample before freeze. This discharges `castBallot_above`'s `hReady`. -/
theorem cast_ready_of_held (hv : (epbsSystem ep V).Valid r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {b : Beacon (Fintype.card V)}
    (hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      b ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC)
    {v : V} {j : Nat} (hvh : r.2.point.HonestAt v (evtTime r j)) (hjz : evtTime r j ≤ z)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) (hl : b.slot < a.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F b)
    (hbj : b ∈ (Reads.atCut r v j).node.fg.tree)
    (hbF : ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
        (Header (Fintype.card V)),
      q.frame = eraseFrame st.toFrame → (Reads.atCut r v j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree → st.Anc st.F b) :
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
  obtain ⟨hslot, hfreeze, hdl⟩ := cast_times hv hq ha (by omega)
  have hjl := (head_cast_sends hv hq ha).1.2.1
  obtain ⟨k, hkj, hbk, hkt⟩ := line_stored_before_cast_freeze hv hD.2.2.2.1.1 hvh hjz hq ha
    hg hl hx hFb
  have hkt' : r.2.cutTime k < d := hkt.trans_eq hfreeze.symm
  obtain ⟨st₀, hr, -, hf₀, -⟩ := Family.castStore_in_cut hq ha
  have hroot : Set.InjOn (fun X : Beacon _ => X.root) q.frame.tree := hf₀ ▸ AC.erase_injOn hr
  intro st hf hlo hhi A _ hBlocks hEnv hObs _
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
  refine ⟨⟨⟨⟨b, ⟨hlo hbj, hbF st hf hlo hhi⟩, rfl⟩, Or.inl (pend b hbk)⟩, ?_⟩, ?_, ?_⟩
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

/-- **An honest proposer holds its proposal from the proposal tick**, by `ts(b.slot) + Δ`: the
holder input of `cast_ready_of_held` (`proposal_own_accept`). -/
theorem proposer_holds (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {i : Nat} {b : Beacon (Fintype.card V)} (hB : HonestProposal r i b) (hs0 : 0 < b.slot) :
    ∃ x k, k ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime k) ∧
      b ∈ (Reads.atCut r x k).node.fg.tree ∧ r.2.cutTime k ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨hacc, -⟩ := proposal_own_accept hv hnc hB hs0
  have he : r.2.events[i]? = some (.tick (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot)) := hB.1.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have ht : r.2.cutTime (i + 1) = 4 * r.1.ΔAC * b.slot := Family.evtTime_of he
  refine ⟨_, i + 1, hil, ?_, Family.accept_tree hv hacc, by rw [ht]; linarith⟩
  rw [ht]
  have hle : (4 * r.1.ΔAC * b.slot : Time) ≤ slotStart r b.slot + r.1.ΔAC := by
    change _ ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC
    linarith
  exact fun hf => hB.2 (r.2.point.faultyAt_mono hle hf)

end Consensus.EpbsGoldilocks

end
