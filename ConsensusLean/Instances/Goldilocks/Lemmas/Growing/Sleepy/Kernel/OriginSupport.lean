module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Growing.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.SideCount
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Optimistic origin support from the native AC projection -/

public section
namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {proposer : Nat → Fin sp.n} {acIni : Fin sp.n → AC.ACState sp.n}

/-- **An optimistic write has an honest supporting vote at or before its cut**: the supporter
is honest at its vote and votes at a cut `q ≤ r`. -/
theorem optimistic_supporter_le_at
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hP : AC.CommitteePAt K tr.projAC H)
    (hpos : 0 < sp.committeeSize)
    {x : Fin sp.n} {r s : Nat} (hx : x ∈ H (tr.time r))
    (hf : 2 * (K.committee s ∩ (H (tr.time r))ᶜ).ncard < sp.committeeSize)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hop : AC.OptimisticLockAt tr.projAC x r s B CV) :
    ∃ z q e, q ≤ r ∧ z ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC z q e ∧
      e.msg.slot = s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  have hr := hac.upTo (hac.localRun.time_nonneg r)
  have hop' := (AC.upTo_optimisticLockAt hac.localRun.time_mono).mpr ⟨le_rfl, hop⟩
  obtain ⟨ell, A, hpt, hsl, hsel, _⟩ := hop'
  have h34 := AC.optimisticSelect_pass hsel
  rw [hsl] at h34
  have hOK : AC.optimisticVoters sp A ell.frame s B ⊆ K.committee s :=
    fun _ ⟨v, hv, hvu, _⟩ => hvu ▸
      (AC.CommitteePAt.upTo hac.localRun.time_mono hac.localRun.antitone hP (tr.time r)).2
        x hx r ell A hpt s v hv
  obtain ⟨z, hzO, hz⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := K.committee s ∩ (H (tr.time r))ᶜ)
    (t := AC.optimisticVoters sp A ell.frame s B) (by omega)
  have hzH : z ∈ H (tr.time r) := by_contra fun h => hz ⟨hOK hzO, h⟩
  rw [← hsl] at hzO
  obtain ⟨v, hv, rfl, R, hR, hRr, hBR⟩ := hzO
  obtain ⟨hvs, q, hqr, e, he, rfl⟩ := AC.optimisticPoint_pool_voteU hr.toU hx hpt hv hzH
  have hframe := (AC.frameIn_of_callAt hr.localRun hx hpt.1).2
  exact ⟨_, q, e, hqr, hac.localRun.antitone (hac.localRun.time_mono hqr) hzH,
    (AC.upTo_voteAt.mp he).2, hvs.trans hsl, R, hframe hR, hRr, hBR.mono hframe⟩

theorem optimistic_supporter_at
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hP : AC.CommitteePAt K tr.projAC H)
    (hpos : 0 < sp.committeeSize)
    {b : Time} {x : Fin sp.n} {r s : Nat} (hx : x ∈ H (tr.time r)) (hrb : tr.time r ≤ b)
    (hf : 2 * (K.committee s ∩ (H (tr.time r))ᶜ).ncard < sp.committeeSize)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hop : AC.OptimisticLockAt tr.projAC x r s B CV) :
    ∃ z q e, z ∈ H (tr.time q) ∧ tr.time q ≤ b ∧ AC.VoteAt tr.projAC z q e ∧
      e.msg.slot = s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg B :=
  let ⟨z, q, e, hqr, hz, hv, hs, hB⟩ := optimistic_supporter_le_at hac hP hpos hx hf hop
  ⟨z, q, e, hz, (hac.localRun.time_mono hqr).trans hrb, hv, hs, hB⟩

theorem optimistic_sources_compatible_at
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hP : AC.CommitteePAt K tr.projAC H)
    (hsize : ∀ s, (K.committee s).ncard = sp.committeeSize)
    {x y : Fin sp.n} {r q s : Nat} (hx : x ∈ H (tr.time r)) (hy : y ∈ H (tr.time q))
    (hf : 2 * (K.committee s ∩ (H (max (tr.time r) (tr.time q)))ᶜ).ncard < sp.committeeSize)
    {C D : AC.Blk sp.n (List (FG.Att sp.n))} {CV DV : Set (AC.Vote sp.n)}
    (hC : AC.OptimisticLockAt tr.projAC x r s C CV)
    (hD : AC.OptimisticLockAt tr.projAC y q s D DV) :
    Compatible (tr.HonestBlocksAt H) C D := by
  have hr := hac.upTo (hac.localRun.time_nonneg r)
  have hq := hac.upTo (hac.localRun.time_nonneg q)
  have hd := hac.upTo ((hac.localRun.time_nonneg r).trans (le_max_left _ (tr.time q)))
  have hC' := (AC.upTo_optimisticLockAt hac.localRun.time_mono).mpr ⟨le_rfl, hC⟩
  have hD' := (AC.upTo_optimisticLockAt hac.localRun.time_mono).mpr ⟨le_rfl, hD⟩
  obtain ⟨ell, A, hpt, hsl, hsel, _⟩ := hC'
  obtain ⟨ell', A', hpt', hsl', hsel', _⟩ := hD'
  have hU := (AC.frameIn_of_callAt hr.localRun hx hpt.1).2
  have hU' := (AC.frameIn_of_callAt hq.localRun hy hpt'.1).2
  have h34 := AC.optimisticSelect_pass hsel
  have h34' := AC.optimisticSelect_pass hsel'
  rw [hsl] at h34
  rw [hsl'] at h34'
  have hPK := fun t => AC.CommitteePAt.upTo hac.localRun.time_mono hac.localRun.antitone hP t
  have hOK : AC.optimisticVoters sp A ell.frame s C ⊆ K.committee s :=
    fun _ ⟨v, hv, hvu, _⟩ => hvu ▸ (hPK (tr.time r)).2 x hx r ell A hpt s v hv
  have hOK' : AC.optimisticVoters sp A' ell'.frame s D ⊆ K.committee s :=
    fun _ ⟨v, hv, hvu, _⟩ => hvu ▸ (hPK (tr.time q)).2 y hy q ell' A' hpt' s v hv
  rw [← hsize s] at hf
  obtain ⟨z, ⟨⟨v, hv, rfl, R, hR, hRr, hCR⟩,
      ⟨v', hv', hvz, R', hR', hRr', hDR⟩⟩, hz⟩ :=
    AC.quorums_meet _ (hsize s) hOK hOK' h34 h34' hf
  have hz := not_not.mp hz
  have hzr := hac.localRun.antitone (le_max_left _ _) hz
  have hzq := hac.localRun.antitone (le_max_right _ _) (hvz ▸ hz)
  obtain ⟨hvs, i, _, e, he, rfl⟩ := AC.optimisticPoint_pool_voteU hr.toU hx hpt hv hzr
  obtain ⟨hvs', i', _, e', he', rfl⟩ := AC.optimisticPoint_pool_voteU hq.toU hy hpt' hv' hzq
  rw [hvz] at he'
  obtain ⟨hit, he₀⟩ := AC.upTo_voteAt.mp he
  obtain ⟨hit', he₀'⟩ := AC.upTo_voteAt.mp he'
  have heD := (AC.upTo_voteAt (d := max (tr.time r) (tr.time q))).mpr
    ⟨hit.trans (le_max_left _ _), he₀⟩
  have heD' := (AC.upTo_voteAt (d := max (tr.time r) (tr.time q))).mpr
    ⟨hit'.trans (le_max_right _ _), he₀'⟩
  obtain ⟨_, rfl⟩ := AC.one_vote_per_slotU sp _ _ _ _ hd.localRun.toU _ hz i i' e e' heD
    heD' (hvs.trans hvs'.symm)
  obtain rfl : R = R' := hac.localRun.coherent.1 (hU hR) (hU' hR') (hRr.trans hRr'.symm)
  exact AC.anc_total hac.localRun.coherent (hCR.mono hU) (hDR.mono hU')

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
