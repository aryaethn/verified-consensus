module
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.ForwardSecure.Pool
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Growth
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Optimistic.Check
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Inclusion
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Optimistic inclusion with forward-secure vote keys

* `Regimes.Growing.optimistic_inclusion_forward_secure : OptimisticInclusionForwardSecure`
  (`Results/Statements/OptimisticInclusionForwardSecure`). As `optimistic_inclusion`, through
  `Compose.Growing.optimistic_record_extends_at_of_genuine` with the quorum of members of slot
  `p`'s committee honest, awake and joined at `t_p + Δ`. The two facts that honesty through
  `t_p + 2Δ` supplies under ordinary keys come from honesty at the vote deadline `t_p + Δ` and the
  forward-secure law:
  - **uniqueness**: a member's vote in the reader's slot-`p` pools was cast by the member by
    `t_p + Δ`, so while honest (`Compose.Growing.upTo_pool_vote_cast_by_deadline`), and an honest
    validator casts one vote per slot (`one_vote_per_slot_at`);
  - **genuineness**: a member's vote in the pool of an optimistic point of the reader lies in the
    pool after the point's cut (`AC.optimisticPoint_pool_postU`), so the same lemma applies. -/

namespace Consensus.Goldilocks.Regimes.Growing

open AC (ACParams Payload)

/-- **Optimistic inclusion with forward-secure vote keys.** -/
theorem optimistic_inclusion_forward_secure : OptimisticInclusionForwardSecure := by
  intro sp dg H tr proposer ΔF K hopt hrun hfs hnc hKB hsl hCS p P hP hU hQ y t j ht hy hw hj
  have hΔ := sp.toParams.hΔ
  obtain ⟨p₀, kP, hpr, hph, hPa, hkP⟩ := hP
  have hPs := Compose.Growing.proposesAt_slot_eq hPa hkP
  have hpos : 0 < p := hPs ▸ Compose.Growing.proposesAt_slot_pos hrun (hkP ▸ hpr.1) hPa
  have hp0 : (0 : Time) ≤ sp.ts p := Compose.Growing.ts_natCast_nonneg p
  set b := max t (sp.ts p + 6 * sp.Δ)
  have hb0 : 0 ≤ b := le_trans (by linarith) (le_max_right _ _)
  have ht0 : 0 ≤ t := by linarith
  have hsync := sleepyServiceBefore_of_syncOnAt hrun hsl.1 b
  have hB := sleepyBoundsFrom_of_sleepyRunAt hrun.antitone hsl b
  have hBK := hCS.boundsFrom b
  have hinv := Compose.Growing.sleepy_invariant_at hrun hnc hKB hb0 hsync hB hBK
  have hcs : 0 < sp.committeeSize := by
    have := hCS.2 p (sp.ts p) le_rfl (by linarith)
    rw [hKB.hsize] at this
    omega
  set Q := {x | x ∈ K.committee p ∧ x ∈ H (sp.ts p + sp.Δ) ∧
    tr.awake x (sp.ts p + sp.Δ) ∧ tr.JoinedAt x (sp.ts p + sp.Δ)} with hQdef
  have hd0 : (0 : Time) ≤ sp.ts p + 2 * sp.Δ := by linarith
  have hyd : y ∈ H (sp.ts p + 2 * sp.Δ) := hrun.antitone ht hy.1
  -- uniqueness: a member's vote in the reader's pools is its one honest vote of the slot
  have huniq : ∀ x ∈ Q, ∀ jx e, Compose.Growing.HVoteAt tr H x jx e → e.msg.slot = p →
      ∀ c, ∀ w ∈ ((tr.projAC.upTo (sp.ts p + 2 * sp.Δ)).state y c).pool p, w.val = x →
        w = e.msg := by
    intro x hxQ jx e he hes c w hw' hwx
    have hx1 : w.val ∈ H (Goldilocks.Growing.voteDeadline sp p) := by
      rw [hwx]
      exact hxQ.2.1
    obtain ⟨hws, j', -, hj't, e', hv', hev'⟩ :=
      Compose.Growing.upTo_pool_vote_cast_by_deadline hrun hnc hfs hd0 hyd c hw' hx1
    rw [hwx] at hv'
    have hxj' : x ∈ H (tr.time j') := hrun.antitone hj't hxQ.2.1
    have hsl' : e'.msg.slot = e.msg.slot := by rw [hev', hws, hes]
    obtain ⟨-, rfl⟩ := Compose.Growing.one_vote_per_slot_at hrun hnc
      (Compose.Growing.hVoteAt_iff.2 ⟨hxj', hv'⟩) he hsl'
    exact hev'.symm
  -- genuineness: a member's vote at an optimistic point of the reader is its own cast
  have hgen : ∀ i ℓ A, y ∈ H (tr.time i) → tr.time i < sp.ts p + 2 * sp.Δ →
      AC.OptimisticPoint tr.projAC y i ℓ A → ∀ v ∈ A.pool p, v.val ∈ Q →
        v.slot = p ∧ ∃ j ≤ i, ∃ e, AC.VoteAt tr.projAC v.val j e ∧ e.msg = v := by
    intro i ℓ A hyi _ hpt v hv hvQ
    have hi0 := hrun.time_nonneg i
    have hr := (Compose.Growing.acRun_upTo hrun hnc hi0).localRun
    have hpt' := (AC.upTo_optimisticPoint (tr := tr.projAC) (d := tr.time i)
      hrun.time_mono).mpr ⟨le_rfl, hpt⟩
    have hpost := AC.optimisticPoint_pool_postU hr.toU hyi hpt' p hv
    obtain ⟨hs, j', hj', -, e, he, hev⟩ :=
      Compose.Growing.upTo_pool_vote_cast_by_deadline hrun hnc hfs hi0 hyi (i + 1) hpost hvQ.2.1
    exact ⟨hs, j', Nat.lt_succ_iff.mp hj', e, he, hev⟩
  obtain ⟨E, hE, hEr, hPE⟩ := Compose.Growing.optimistic_record_extends_at_of_genuine hrun hnc hb0
    hsync hB hinv hKB hBK hopt hcs hph hPa hPs hpos (le_max_right _ _) hU (Q := Q)
    (fun _ hx => hx.1) (fun _ hx => hx.2.1) (fun _ hx => ⟨hx.2.2.1, hx.2.2.2⟩) hQ ht
    (le_max_left _ _) hy.1 hw huniq hgen hj
  exact read_extends_of_record_at hrun hnc hinv hsync hKB hBK ht0 hj hy (le_max_left _ _)
    ⟨E, hE, hEr, Or.inl hPE⟩

end Consensus.Goldilocks.Regimes.Growing

end
