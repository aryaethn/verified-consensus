module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.BatchMajority

/-! # Signers in a healthy HEAD batch -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- A non-equivocating supported signer counts as a direct positive; the same signed
target contributes to actual support once its root is in the receiving frame. -/
theorem batch_majority {n : Nat} {Φ : Frame n} {D : Declaration n Node} {x : Node}
    {seats faults : Finset (Fin n)} (hParticipants : D.participants ⊆ seats)
    (hVotes : ∀ k ∈ seats \ faults, ∃ a ∈ D.held, a.signer = k ∧ a ∈ D.support ∧
      Extends Φ x a.target ∧ (∃ B ∈ Φ.tree, B.root = a.target.root) ∧
      ∀ b ∈ D.held, b.signer = k → b = a) :
    (3 * (seats ∩ faults).card < seats.card → D.participants.card < 2 * D.score (Extends Φ x)) ∧
    (4 * (seats ∩ faults).card < seats.card →
      3 * seats.card ≤ 4 * (Confirmation.actual Φ D x).card) := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  let own (k : Fin n) := D.held.filter fun b => b.signer = k
  let positive := D.participants.filter fun k =>
    if 1 < (own k).card then false = true else
      ∃ a ∈ own k, a ∈ D.support ∧ Extends Φ x a.target
  have hs : seats \ faults ⊆ positive := by
    intro k hk
    obtain ⟨a, ha, hkey, hsup, hext, _, hunique⟩ := hVotes k hk
    have hown : own k = {a} := by
      ext b
      simp only [own, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => hunique b h.1 h.2, fun h => h.symm ▸ ⟨ha, hkey⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, hkey⟩, ?_⟩
    change (if 1 < (own k).card then false = true else
      ∃ b ∈ own k, b ∈ D.support ∧ Extends Φ x b.target)
    rw [hown]
    simp only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton, exists_eq_left]
    exact ⟨hsup, hext⟩
  have ha : seats \ faults ⊆ Confirmation.actual Φ D x := by
    intro k hk
    obtain ⟨a, ha, hkey, _, hext, hroot, _⟩ := hVotes k hk
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hext, hroot⟩, hkey⟩
  exact ProtocolBlocks.AC.batch_majority hParticipants hs ha

private theorem stamp_le_of_entry {α : Type} {entries : List (α × Time)} {ok : α → Prop}
    {a : α} {u : Time} (hm : (a, u) ∈ entries) (ha : ok a) :
    State.stamp entries ok ≤ Goldilocks.AC.ETime.of u := by
  classical
  unfold State.stamp
  suffices ∀ init : Goldilocks.AC.ETime,
      entries.foldl (fun v e => if ok e.1 then min v (Goldilocks.AC.ETime.of e.2) else v)
        init ≤ Goldilocks.AC.ETime.of u from this ⊤
  intro init
  induction entries generalizing init with
  | nil => simp at hm
  | cons e es ih =>
    simp only [List.mem_cons] at hm
    rw [List.foldl_cons]
    rcases hm with rfl | hm
    · rw [ite_eq_left ha]
      exact (List.foldlRecOn (motive := fun v => v ≤ Goldilocks.AC.ETime.of u) es
        _ (min_le_right _ _) fun v hv _ _ => by
          split
          · exact (min_le_left _ _).trans hv
          · exact hv)
    · exact ih hm _

/-- A retained ballot is in early support when its target also resolves
before the cut. For a FULL target the envelope needs its own strict stamp bound. -/
theorem honest_votes_in_early_view {n : Nat} {A : State n} {Φ : Frame n} {s : Nat}
    {a : HeadVote n} {c : Time} (hs : a.slot = s)
    (hVote : ∃ u < c, (a, u) ∈ A.heads)
    (hRoot : ∃ B ∈ Φ.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
      (B.slot = a.slot → a.target.status = .pending))
    (hBlock : ∃ B u, (B, u) ∈ A.blocks ∧ B.root = a.target.root ∧ u < c)
    (hFull : a.target.status = .full → ∃ P p B u, (P, p) ∈ A.envelopes ∧
      p < c ∧ (B, u) ∈ A.blocks ∧ B.root = a.target.root ∧ P.Binds B id) :
    a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of c)).support := by
  classical
  obtain ⟨u, huc, hu⟩ := hVote
  obtain ⟨B, b, hb, hr, hbc⟩ := hBlock
  unfold State.headView Pool.read
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter]
  have hlt : ∀ {u : Time}, u < c → Goldilocks.AC.ETime.of u < Goldilocks.AC.ETime.of c :=
    fun h => WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr h)
  refine ⟨⟨(a, u), ⟨hu, decide_eq_true ⟨hs, ?_⟩⟩, rfl⟩, ?_⟩
  · exact hlt huc
  unfold State.headStamp State.targetStamp
  rw [ite_eq_left hRoot]
  have hB := (stamp_le_of_entry (ok := fun C => C.root = a.target.root) hb hr).trans_lt (hlt hbc)
  split
  · rename_i hf
    obtain ⟨P, p, C, v, hP, hpc, hC, hCr, hBind⟩ := hFull hf
    refine max_lt hB (lt_of_le_of_lt ?_ (hlt hpc))
    exact stamp_le_of_entry hP ⟨C, v, hC, hCr, hBind⟩
  · exact hB

end Consensus.EpbsGoldilocks

end
