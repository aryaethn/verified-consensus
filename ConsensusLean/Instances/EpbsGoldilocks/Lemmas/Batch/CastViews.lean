module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput

/-! # The previous slot's honest casts in a next-slot cast's views

An honest HEAD cast of slot `s + 1` records the views of its voter walk. Every slot-`s` cast of a
seat honest at the horizon, whose target block the caster holds stamped early, is held and
resolved there, and is its signer's only held name (`castViews_vote`). The relay is
`heads_relayed_at_cast` and `cast_target_relayed_early` under `NetService`; uniqueness is one
emission per honest seat and slot. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A previous-slot honest cast is a unique held, resolved name of a next-slot cast's views.** -/
theorem castViews_vote (hv : (epbsSystem ep V).Valid r) {g z : Time} (hnet : NetService r g z)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hav : r.2.point.HonestAt v q.time) {s : Nat} (has : a.slot = s + 1)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hz : evtTime r j ≤ z)
    {c : HeadVote (Fintype.card V)} {jc : Nat} (hcE : EmittedAt r c jc)
    (hxc : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon) (hcs : c.slot = s)
    (hcp : c.target.status = .pending)
    (hanc : ∀ D ∈ (Reads.atCut r (r.2.key c.signer) (jc + 1)).node.fg.tree,
      D.root = c.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F D)
    (hRoot : ∃ B ∈ q.frame.tree, B.root = c.target.root ∧ B.slot ≤ s) :
    c ∈ q.heads.held ∧ c ∈ q.heads.support ∧
      ∀ c' ∈ q.heads.held, c'.signer = c.signer → c' = c := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨qc, hqc, hc, -⟩ := emittedAt_iff.mp hcE
  have hcut : ∀ k < r.2.events.length, r.2.cutTime (k + 1) ≤ r.2.horizon := fun k hk => by
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hk]
    exact ((show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hk)).2
  obtain ⟨hsa, hta, hla, hra⟩ := head_cast_sends hv hq ha
  obtain ⟨hsc, htc, -, -⟩ := head_cast_sends hv hqc hc
  have hrs := head_cast_restarts hv hq ha
  rw [has] at hla hra hrs
  simp only [Nat.add_sub_cancel] at hrs
  obtain ⟨-, hjl, e, he, -⟩ := hsa
  obtain ⟨-, hjcl, -, -, -⟩ := hsc
  have hcall : IsCall r v j := ⟨hjl, List.ne_nil_of_mem he⟩
  have hxq : r.2.point.HonestAt (r.2.key c.signer) qc.time := by
    rw [← htc]; exact fun hf => hxc (r.2.point.faultyAt_mono (hcut jc hjcl) hf)
  -- one held ballot per honest seat
  have honly : ∀ k ≤ j + 1, ∀ p u, (p, u) ∈ (Reads.atCut r v k).node.ac.heads →
      p.signer = c.signer → p.slot = s → p = c := by
    intro k hk p u hp hps hpsl
    have hpk : r.2.point.HonestAt (r.2.key p.signer) (r.2.cutTime k) := by
      rw [hps]
      exact fun hf => hxc (r.2.point.faultyAt_mono
        ((cutTime_le hv hk (by omega)).trans (hcut j hjl)) hf)
    obtain ⟨j', -, hpE⟩ := pool_ballot_emitted hv (by omega) hp hpk
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) p c j' jc hpE hcE hps
      (hpsl.trans hcs.symm)
  -- the pre-cast state
  obtain ⟨A, ⟨l1, l2, -, -⟩, -, hhs, -, -, -, hWI, h7, -, -, -, -, -⟩ :=
    walkInput_of_head_cast_lower r hv hq ha
  have hV : AC.views (Family.params (Reads.atCut r v j)) A q.frame q.time false = q.heads := by
    have := congrArg (fun l : List (Tally _) => l.head?.map Tally.heads) hWI
    simpa [AC.walk] using this
  have hslot : (Family.params (Reads.atCut r v j)).slot q.time = s + 1 := by rw [← hhs, has]
  have hfreeze : Goldilocks.AC.freeze (Family.params (Reads.atCut r v j)) (s + 1) =
      4 * r.1.ΔAC * (s : Nat) + 3 * r.1.ΔAC := by
    change 4 * r.1.ΔAC * (((s + 1 : Nat) : Int) - 1) + 3 * r.1.ΔAC = _
    push_cast; simp
  -- the ballot is pooled before the freeze
  have hpool := heads_relayed_at_cast hv hnet hq ha hav (by omega)
    (by rw [has]; simpa using hg) hz (r.2.key c.signer) c jc qc hqc hc hxq
    (by rw [has, hcs]; rfl)
  simp only [has, Nat.add_sub_cancel] at hpool
  have hVote : ∃ u < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
      ((Family.params (Reads.atCut r v j)).slot q.time), (c, u) ∈ A.heads := by
    rw [hslot, hfreeze]
    rcases hpool with ⟨u, hu, hm⟩ |
      ⟨a₁, a₂, h12, -, -, hs1, hs2, hl1, hl2, ⟨u₁, -, hm₁⟩, u₂, -, hm₂⟩
    · exact ⟨u, hu, l1 hm⟩
    · exact absurd ((honly j (by omega) a₁ u₁ hm₁ hs1 hl1).trans
        (honly j (by omega) a₂ u₂ hm₂ hs2 hl2).symm) h12
  -- the target block is stamped before the freeze
  obtain ⟨D, -, hDr, -, ⟨u, hu, hDu⟩, -⟩ := cast_target_relayed_early hv hnet hqc hc hxq hcs hg
    (y := v) (k := j) (hta ▸ hav) hcall hz (by push_cast at hla; linarith) hrs hanc
  have hBlock : ∃ B u, (B, u) ∈ A.blocks ∧ B.root = c.target.root ∧
      u < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
        ((Family.params (Reads.atCut r v j)).slot q.time) := by
    rw [hslot, hfreeze]
    rcases l2 _ hDu with h | h
    · exact ⟨eraseBlock D, u, h, hDr, by linarith⟩
    · exact ⟨eraseBlock (eraseBlock D), u, h, hDr, by linarith⟩
  obtain ⟨B, hB, hBr, hBs⟩ := hRoot
  have hmem := AC.views_mem_of_pool (A := A) (Φ := q.frame) (t := q.time) (by omega)
    (by rw [hslot, hcs]; rfl) hVote ⟨B, hB, hBr, hcs ▸ hBs, fun _ => hcp⟩ hBlock
    (fun h => absurd (hcp.symm.trans h) (by decide))
  rw [hV] at hmem
  refine ⟨hmem.1, hmem.2, fun c' hc' hsig => ?_⟩
  obtain ⟨hsl, hcnt⟩ := AC.views_held_counts (hV ▸ hc')
  rw [hslot] at hsl
  simp only [Nat.add_sub_cancel] at hsl
  rcases hcnt with h | ⟨a₁, h1, a₂, h2, h12, hs1, hs2, hg1, hg2⟩
  · obtain ⟨⟨p, u⟩, hp, rfl⟩ := List.mem_map.mp h
    exact honly (j + 1) le_rfl p u (h7 hp) hsig hsl
  · obtain ⟨⟨p₁, u₁⟩, hp₁, rfl⟩ := List.mem_map.mp h1
    obtain ⟨⟨p₂, u₂⟩, hp₂, rfl⟩ := List.mem_map.mp h2
    exact absurd ((honly (j + 1) le_rfl p₁ u₁ (h7 hp₁) (hg1.trans hsig) (hs1.trans hsl)).trans
      (honly (j + 1) le_rfl p₂ u₂ (h7 hp₂) (hg2.trans hsig) (hs2.trans hsl)).symm) h12

end Consensus.EpbsGoldilocks

end
