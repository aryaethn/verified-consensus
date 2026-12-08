module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HealedReads
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWindow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeReadPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.EngineReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetNative
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalSourceCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalUpdate
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedReader
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Chains
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Healed safety from a post-drain honest proposal

For a healthy query whose query and window end are the heal point, the reset drains
before an honest designated proposal of a slot `u` whose update precedes every read
after the heal point (`seed`). Every honest ready reader then made its own slot-`u`
update before its read, so its confirmed reads agree with every other such reader's
(`final_healed_reads_compatible`), and its effective records only extend
(`final_healed_effective_mono`); its read equals its effective record (`readEq`).
Ancestry of held reads is chain-prefix order (`native_chain_prefix_of`). -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- An honest ready reader at a read point `t ≥` query − 1 made its own slot-`u` update
before the read cut, for a slot `u` after GST whose update precedes the query by `2Δ`. -/
private theorem healed_reader_update (Q : HealthyQueryAt S A V cfg M cap) {u : Nat}
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hq : Q.params.ts u + 8 * Q.params.Δ ≤ Q.query)
    {y : Fin (Fintype.card V)} {i : Nat} {t : Time}
    (hrp : Regimes.ReadPoint Q.trace i t) (htq : Q.query ≤ t + 1) (htb : t ≤ Q.deadline)
    (hyt : Q.run.2.key y ∉ Q.run.2.faultyAt t) :
    ∃ j ell, AC.UpdateAt Q.trace.projAC y j u ell ∧ j < i ∧
      Q.params.ts u + 6 * Q.params.Δ ≤ t := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun0 := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hmono := hrun0.toLocalRun.time_mono
  have hΔ := Q.params.toParams.hΔ
  have hΔ1 : (1 : Time) ≤ Q.params.Δ := Q.run.1.ΔAC_pos
  obtain ⟨_, -, -, hawake, _⟩ := final_native_regime Q htb
  have hmargin : Q.params.ts u + 6 * Q.params.Δ < t := by linarith
  have hyu : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.params.ts u + 6 * Q.params.Δ) :=
    fun hf => hyt (Q.run.2.faultyAt_mono hmargin.le hf)
  obtain ⟨j, ell, hup⟩ := Simulation.projectedTrace_update_of_awake S policy Q.run.2 Q.hn
    Q.valid Q.noCollision (b := AC.gbar Q.gst) hyu (by linarith) (fun s hgs hst =>
      hawake y s (fun hf => hyu (Q.run.2.faultyAt_mono hst hf)) hgs
        (hst.trans hmargin.le))
  have hjt : Q.trace.time j = Q.params.ts u + 6 * Q.params.Δ := hup.2.2.1
  refine ⟨j, ell, hup, ?_, hmargin.le⟩
  by_contra hh
  have := hmono (Nat.le_of_not_lt hh)
  linarith [hrp.2]

set_option backward.isDefEq.respectTransparency false in
/-- **Healed safety from a post-drain seed and read equality.** `seed` supplies, for
every healthy query of a nonfinal capability and every reset, an honest designated
own proposal of a drained slot `u` after GST whose update precedes the query by `2Δ`;
`readEq` equates an honest ready read after the reader's own slot-`u` update with its
effective record. Both are native results (`healthy_seed_proposal`,
`final_healed_read_eq_record`); they are arguments here only to keep this leaf apart
from their branches. -/
theorem native_healed_safe_of (C : Valset.Advertisement V) (K : DynamicContract S A)
    (seed : ∀ (M : Valset.Policy (Valset.Slot V)) (cap : Capability),
      (cap = .available ∨ cap = .stable) → ∀ (Q : HealthyQueryAt S A V cfg M cap) {a : Time},
      Healing.Growing.IsReset Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a →
      ∃ (u : Nat) (B : Blk Q.params) (z : Fin (Fintype.card V)) (q : Nat),
        B.slot = u ∧
        Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
          Q.trace z q (q + 1) B ∧
        Q.trace.time (q + 1) = Q.params.ts u ∧
        z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u ∧
        Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ) ∧
        Healing.drainTime Q.params a ≤ Q.params.ts u ∧
        AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u ∧
        Q.params.ts u + 8 * Q.params.Δ ≤ Q.query)
    (readEq : ∀ (M : Valset.Policy (Valset.Slot V)) (cap : Capability)
      (Q : HealthyQueryAt S A V cfg M cap) {a : Time},
      Healing.Growing.IsReset Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a →
      (Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
        Healing.Growing.HighSourceCover Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline) →
      ∀ {u : Nat}, Healing.drainTime Q.params a ≤ Q.params.ts u →
      AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u →
      ∀ {B : AsChainShape.Blk Q.params}, B.slot = u →
      ∀ {z : Fin (Fintype.card V)} {q k : Nat},
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace z q k B →
      Q.trace.time k = Q.params.ts u →
      z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u →
      Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ) →
      ∀ {y : Fin (Fintype.card V)} {j₀ : Nat} {ell : ACLabel (goldilocksNode Q.params)},
      AC.UpdateAt Q.trace.projAC y j₀ u ell →
      ∀ {i : Nat} {t : Time}, j₀ < i → Regimes.ReadPoint Q.trace i t →
      Q.params.ts u + 6 * Q.params.Δ ≤ t → t ≤ Q.deadline →
      ∀ {c : Time}, 8 * Q.params.Δ ≤ c + 1 → Q.run.2.point.Ready c (Q.run.2.key y) t →
      Regimes.readAfter Q.trace y i t =
        (AC.lookup (Node.frame (Q.trace.state y i)) (Q.trace.state y i).ac.latestConfirmed).getD
          (Q.trace.state y i).fg.F) :
    HealedSafe S A V cfg C K := by
  intro _ M _ sys cap g hcap hg idx gst r hv hA
  obtain ⟨E, rho⟩ := r
  by_cases hcol : rho.HashCollision
  · exact Or.inr hcol
  refine Or.inl ?_
  obtain ⟨hH, hob, hprog⟩ := hA
  have hg' : g = Out.confirmed := by
    rcases hcap with rfl | rfl <;> exact Option.some.inj hg.symm
  subst hg'
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact ⟨fun u => (IsEmpty.false u).elim, fun v => (IsEmpty.false v).elim⟩
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let run : (WSys (AsChainShape.goldilocks S policy) V).Run := ⟨E, rho⟩
  set heal := sys.heal K.toCapabilityContract.base cap idx gst ⟨E, rho⟩ with hheal
  have hlaws := (Model.sysOf_laws _ _ V).trace run hv
  by_cases hb : heal ≤ rho.horizon
  swap
  · have hnone : ∀ k, ¬ (chainTrace rho).InCuts heal k := fun k hk =>
      hb (hk.2.trans (hlaws.cutTime_le_horizon k hk.1))
    exact ⟨fun _ _ i _ hi => (hnone i hi).elim, fun _ i _ hi => (hnone i hi).elim⟩
  have hΔ : (1 : Time) ≤ E.ΔAC := E.ΔAC_pos
  set c : Time := sys.cDur K.toCapabilityContract.base ⟨E, rho⟩ - 1 with hc
  have hcD : sys.cDur K.toCapabilityContract.base ⟨E, rho⟩ = 19 * E.ΔAC := by
    have h19 : (contract_catchUp S A : Nat) = 19 := rfl
    change ((contract_catchUp S A : Nat) : Time) * E.ΔAC = _
    rw [h19]
    norm_num
  have hc0 : 0 ≤ c := by rw [hc, hcD]; linarith
  have hc8 : 8 * (S.params (Model.pubOf E) hn).Δ ≤ c + 1 := by
    rw [hc, hcD]
    change 8 * E.ΔAC ≤ 19 * E.ΔAC - 1 + 1
    linarith
  have hready : ∀ {v t}, rho.point.Ready (sys.cDur K.toCapabilityContract.base ⟨E, rho⟩) v t →
      rho.point.Ready (c + 1) v t := fun h => by
    rw [hc, sub_add_cancel]
    exact h
  -- the healthy query of a later read, with query and window end the heal point
  let mkQ (v : V) (i : Nat) (hi : (chainTrace rho).InCuts heal i)
      (hr : rho.point.Ready (sys.cDur K.toCapabilityContract.base ⟨E, rho⟩) v
        (rho.cutTime i)) : HealthyQueryAt S A V cfg M cap :=
    { run := run, hn := hn, index := idx, gst := gst, query := heal, stop := heal,
      reader := v, cut := i, valid := hv, noCollision := hcol, observationBudget := hob,
      healthy := hH, progress := hprog, stop_bounded := hb, mature := le_rfl,
      query_stop := le_rfl, cut_bound := hi.1, query_deadline := hi.2, ready := hr }
  have store := heldStoreGeometry S policy rho hn rho.horizon hv hcol
  have hU := Simulation.projectedTrace_honest_blocks_coherent S policy rho hn hv hcol
  -- the healed facts of one query
  have facts : ∀ (Q : HealthyQueryAt S A V cfg M cap),
      ∃ a, Healing.Growing.IsReset Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a ∧
        (Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
          Healing.Growing.HighSourceCover Q.trace
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline) ∧
        ∃ (u : Nat) (B : Blk Q.params) (z : Fin (Fintype.card V)) (q : Nat),
          B.slot = u ∧
          Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
            Q.trace z q (q + 1) B ∧
          Q.trace.time (q + 1) = Q.params.ts u ∧
          z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u ∧
          Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ) ∧
          Healing.drainTime Q.params a ≤ Q.params.ts u ∧
          AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u ∧
          Q.params.ts u + 8 * Q.params.Δ ≤ Q.query := by
    intro Q
    obtain ⟨a, ha, -⟩ := final_reset_native Q
    exact ⟨a, ha, final_deep_cover Q ha, seed M cap hcap Q ha⟩
  refine ⟨fun u v i j hi hj hu hv' => ?_, fun v i j hi hij hj hvi hvj => ?_⟩
  · obtain ⟨qu, -, hrpu, -, hu0, hub, -, hreadu⟩ :=
      native_engine_ready_read_point S policy rho hn hv hi.1 hc0 (hready hu)
    obtain ⟨qv, -, hrpv, -, hv0, hvb, -, hreadv⟩ :=
      native_engine_ready_read_point S policy rho hn hv hj.1 hc0 (hready hv')
    change Consensus.Compatible ((chainTrace rho).read .confirmed u i)
      ((chainTrace rho).read .confirmed v j)
    rw [hreadu .confirmed, hreadv .confirmed]
    have hku : rho.key (rho.ownKey u) = u := rho.key.apply_symm_apply u
    have hkv : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
    have hru := Simulation.ready_at_stored_now S policy rho hn hv hi.1 hc0 (hready hu)
    have hrv := Simulation.ready_at_stored_now S policy rho hn hv hj.1 hc0 (hready hv')
    have hyu : rho.key (rho.ownKey u) ∉ rho.faultyAt
        (Simulation.stateAt S policy rho hn u i).envelope.now := by rw [hku]; exact hru.1
    have hyv : rho.key (rho.ownKey v) ∉ rho.faultyAt
        (Simulation.stateAt S policy rho hn v j).envelope.now := by rw [hkv]; exact hrv.1
    have hnu := Simulation.now_bounds_cut S policy rho hn hv u hi.1
    have hnv := Simulation.now_bounds_cut S policy rho hn hv v hj.1
    have hlu := Simulation.stored_now_ge_cutTime_sub_one S policy rho hn hv hi.1 hc0 (hready hu)
    have hlv := Simulation.stored_now_ge_cutTime_sub_one S policy rho hn hv hj.1 hc0 (hready hv')
    have agree (w : V) (k : Nat) (hk : (chainTrace rho).InCuts heal k)
        (hrk : rho.point.Ready (sys.cDur K.toCapabilityContract.base ⟨E, rho⟩) w
          (rho.cutTime k))
        (hdu : (Simulation.stateAt S policy rho hn u i).envelope.now ≤ rho.cutTime k)
        (hdv : (Simulation.stateAt S policy rho hn v j).envelope.now ≤ rho.cutTime k) :
        Compatible ((projectedTrace S policy rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t}))
          ((goldilocksNode (S.params (Model.pubOf E) hn)).confirmed
            ((projectedTrace S policy rho hn).state (rho.ownKey u)
              (Simulation.nativeCutMap S policy rho hn qu)).ac
            (Node.frame ((projectedTrace S policy rho hn).state (rho.ownKey u)
              (Simulation.nativeCutMap S policy rho hn qu)))
            (Simulation.stateAt S policy rho hn u i).envelope.now)
          ((goldilocksNode (S.params (Model.pubOf E) hn)).confirmed
            ((projectedTrace S policy rho hn).state (rho.ownKey v)
              (Simulation.nativeCutMap S policy rho hn qv)).ac
            (Node.frame ((projectedTrace S policy rho hn).state (rho.ownKey v)
              (Simulation.nativeCutMap S policy rho hn qv)))
            (Simulation.stateAt S policy rho hn v j).envelope.now) := by
      obtain ⟨a, ha, hcover, uu, B, z, q, hBs, ho, hta, hdes, hz, hR, hgu, hq⟩ :=
        facts (mkQ w k hk hrk)
      obtain ⟨j₁, ell₁, hup₁, hj₁, -⟩ := healed_reader_update (mkQ w k hk hrk) hgu hq hrpu
        (by have h := hi.2; change heal ≤ rho.cutTime i at h; change heal ≤ _; linarith)
        hdu hyu
      obtain ⟨j₂, ell₂, hup₂, hj₂, -⟩ := healed_reader_update (mkQ w k hk hrk) hgu hq hrpv
        (by have h := hj.2; change heal ≤ rho.cutTime j at h; change heal ≤ _; linarith)
        hdv hyv
      exact final_healed_reads_compatible (mkQ w k hk hrk) ha hcover hR hgu hBs ho hta hdes hz
        hup₁ hj₁ hrpu.1 hdu hyu hup₂ hj₂ hrpv.1 hdv hyv _ _
    have hcmp := (le_total (rho.cutTime i) (rho.cutTime j)).elim
      (fun h => agree v j hj hv' (hnu.2.trans h) hnv.2)
      (fun h => agree u i hi hu hnu.2 (hnv.2.trans h))
    have hCu := native_read_mem_tree_of S (cfg.policies M) run hn store hu0 hrpu.1 hub hyu
    have hCv := native_read_mem_tree_of S (cfg.policies M) run hn store hv0 hrpv.1 hvb hyv
    rcases hcmp with h | h
    · exact Or.inl (native_chain_prefix_of S (cfg.policies M) run hn store hU hu0 hrpu.1 hub
        hyu hv0 hrpv.1 hvb hyv hCu hCv h)
    · exact Or.inr (native_chain_prefix_of S (cfg.policies M) run hn store hU hv0 hrpv.1 hvb
        hyv hu0 hrpu.1 hub hyu hCv hCu h)
  · obtain ⟨qi, qj, hq, ⟨hrpi, -, hi0, hib, -, hreadi⟩, ⟨hrpj, -, hj0, hjb, -, hreadj⟩⟩ :=
      native_engine_ready_read_points_mono S policy rho hn hv hij hj.1 hc0 (hready hvi)
        (hready hvj)
    change ((chainTrace rho).read .confirmed v i).IsPrefix
      ((chainTrace rho).read .confirmed v j)
    rw [hreadi .confirmed, hreadj .confirmed]
    have hkv : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
    have hri := Simulation.ready_at_stored_now S policy rho hn hv hi.1 hc0 (hready hvi)
    have hrj := Simulation.ready_at_stored_now S policy rho hn hv hj.1 hc0 (hready hvj)
    have hri' : rho.point.Ready c (rho.key (rho.ownKey v))
        (Simulation.stateAt S policy rho hn v i).envelope.now := by rw [hkv]; exact hri
    have hrj' : rho.point.Ready c (rho.key (rho.ownKey v))
        (Simulation.stateAt S policy rho hn v j).envelope.now := by rw [hkv]; exact hrj
    have hni := Simulation.now_bounds_cut S policy rho hn hv v hi.1
    have hnj := Simulation.now_bounds_cut S policy rho hn hv v hj.1
    have hli := Simulation.stored_now_ge_cutTime_sub_one S policy rho hn hv hi.1 hc0 (hready hvi)
    have hlj := Simulation.stored_now_ge_cutTime_sub_one S policy rho hn hv hj.1 hc0 (hready hvj)
    have hcut : rho.cutTime i ≤ rho.cutTime j := hlaws.cutTime_mono i j hij hj.1
    have hhi := hi.2
    have hhj := hj.2
    change heal ≤ rho.cutTime i at hhi
    change heal ≤ rho.cutTime j at hhj
    obtain ⟨a, ha, hcover, uu, B, z, q, hBs, ho, hta, hdes, hz, hR, hgu, hqq⟩ :=
      facts (mkQ v j hj hvj)
    obtain ⟨j₀, ell, hup, hj₀, hmi⟩ := healed_reader_update (mkQ v j hj hvj) hgu hqq hrpi
      (by change heal ≤ _; linarith) (hni.2.trans hcut) hri'.1
    obtain ⟨-, -, -, -, hmj⟩ := healed_reader_update (mkQ v j hj hvj) hgu hqq hrpj
      (by change heal ≤ _; linarith) hnj.2 hrj'.1
    have hqm := Simulation.nativeCutMap_mono S policy rho hn hq
    have hei := readEq M cap (mkQ v j hj hvj) ha hcover hR hgu hBs ho hta hdes hz hup hj₀ hrpi
      hmi (hni.2.trans hcut) hc8 hri'
    have hej := readEq M cap (mkQ v j hj hvj) ha hcover hR hgu hBs ho hta hdes hz hup
      (lt_of_lt_of_le hj₀ hqm) hrpj hmj hnj.2 hc8 hrj'
    have hmono := final_healed_effective_mono (mkQ v j hj hvj) ha hcover hR hgu hBs ho hta
      hdes hz hup hj₀ hqm hrpj.1 hnj.2 hrj'.1
    have hanc : Anc ((projectedTrace S policy rho hn).HonestBlocksAt
        (fun u => {x | rho.key x ∉ rho.faultyAt u}))
        (Regimes.readAfter (projectedTrace S policy rho hn) (rho.ownKey v)
          (Simulation.nativeCutMap S policy rho hn qi)
          (Simulation.stateAt S policy rho hn v i).envelope.now)
        (Regimes.readAfter (projectedTrace S policy rho hn) (rho.ownKey v)
          (Simulation.nativeCutMap S policy rho hn qj)
          (Simulation.stateAt S policy rho hn v j).envelope.now) := by
      rw [hei, hej]
      exact hmono
    exact native_chain_prefix_of S (cfg.policies M) run hn store hU hi0 hrpi.1 hib hri'.1
      hj0 hrpj.1 hjb hrj'.1
      (native_read_mem_tree_of S (cfg.policies M) run hn store hi0 hrpi.1 hib hri'.1)
      (native_read_mem_tree_of S (cfg.policies M) run hn store hj0 hrpj.1 hjb hrj'.1) hanc

end Consensus.Goldilocks.Dynasty.FinalProgress
end
