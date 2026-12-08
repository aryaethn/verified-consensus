module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OutageProtection
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeReadPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeSelection
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native persistence of the dynasty adapter

`native_persists`: after an outage `[b₀, b₁)` armed at `T`, under the consumption-time pair
budget, the stable read of every source ready at `T` is a prefix of the available read of every
reader ready at a time from the recovery point `b₁ + recovery·ΔAC` to the horizon. -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Compose.Growing

set_option backward.isDefEq.respectTransparency false in
/-- **Native persistence** of the dynasty adapter: the outage protection on the native projected
trace, read through the end-of-time engine cuts as header-chain prefixes. -/
theorem native_persists (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V]
    [DecidableEq V] (cfg : AsChainShape.AdapterConfig V)
    (K : DynamicContract S A) : Persists S A V cfg K := by
  let sys := WSys (AsChainShape.dynamicAdapter S cfg).shape V
  intro g hg T b₀ b₁ r hv hA
  obtain ⟨E, rho⟩ := r
  by_cases hcol : rho.HashCollision
  · exact Or.inr hcol
  refine Or.inl ?_
  obtain ⟨hout, hpb⟩ := hA
  have hg' : g = Out.confirmed := Option.some.inj hg.symm
  subst hg'
  intro v hvT t hrec hth w hwt
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  let P := cfg.epochOf
  let policy := cfg.epochOf
  let sp := S.params (Model.pubOf E) hn
  let run : (WSys (AsChainShape.goldilocks S policy) V).Run := ⟨E, rho⟩
  let base := K.toCapabilityContract.base
  have hΔ : (1 : Time) ≤ E.ΔAC := E.ΔAC_pos
  -- the statement's shifted committee family on the run's vote-role selection
  have hsl : ∀ δ : Time, 0 ≤ δ → δ ≤ (base.params.η : Time) * E.ΔAC →
      rho.point.CommitteeSleepyOn
        (fun t => (rho.sel (S.vote.voteRole (sp.slot (max 0 (t - δ))))).map rho.key.toEmbedding)
        base.params.θ ((base.params.η : Time) * E.ΔAC)
        (max (sys.cDur base run) ((base.params.η : Time) * E.ΔAC - 1))
        (sys.committeeAheadDur base run) 0 rho.horizon := by
    intro δ h0 hδ u hu hub hne
    have heq := native_selected_eq S policy rho hn hv (le_max_left 0 (u - δ))
    have h := hout.committeeSleepy h0 hδ u hu hub
    dsimp only at hne h ⊢
    rw [← heq] at hne ⊢
    exact h hne
  have hcD : sys.cDur base run = 19 * E.ΔAC := by
    change ((contract_catchUp S A : Nat) : Time) * E.ΔAC = 19 * E.ΔAC
    rw [show (contract_catchUp S A : Nat) = 19 from rfl]
    norm_num
  have hcD0 : 0 ≤ sys.cDur base run := by rw [hcD]; linarith
  have hahead0 : 0 ≤ sys.aheadDur base run := by
    change (0 : Time) ≤ ((5 : Nat) : Time) * E.ΔAC
    positivity
  have hrec' : sys.recoveryAt base b₁ run ≤ t := hrec
  have hT0 : 0 ≤ T := hout.times.1
  have hTt : T ≤ t := by
    have hlag := hout.times.2.1
    have hb01 := hout.times.2.2.1
    change b₁ + ((9 : Nat) : Time) * E.ΔAC ≤ t at hrec'
    have : (0 : Time) ≤ ((4 * S.k + 6 : Nat) : Time) * E.ΔAC := by positivity
    change T + ((4 * S.k + 6 : Nat) : Time) * E.ΔAC ≤ b₀ at hlag
    push_cast at hrec'
    linarith
  have hTh : T ≤ rho.horizon := hTt.trans hth
  have ht0 : 0 ≤ t := hT0.trans hTt
  have hanc := native_outage_protected S A P run hn hv hcol hout hpb hsl hvT hrec' hth hwt
  obtain ⟨hcv, -, -, hreadv⟩ := native_ready_endCut_read_point S policy rho hn hv hcD0 hT0 hTh hvT
  obtain ⟨hcw, -, -, hreadw⟩ := native_ready_endCut_read_point S policy rho hn hv hcD0 ht0 hth hwt
  have hyv : rho.key (rho.ownKey v) ∉ rho.faultyAt T := by
    rw [show rho.key (rho.ownKey v) = v from rho.key.apply_symm_apply v]
    exact hvT.1
  have hyw : rho.key (rho.ownKey w) ∉ rho.faultyAt t := by
    rw [show rho.key (rho.ownKey w) = w from rho.key.apply_symm_apply w]
    exact hwt.1
  change ((chainTrace rho).read .confirmed v ((chainTrace rho).endCut T)).IsPrefix
    ((chainTrace rho).read .confirmed w ((chainTrace rho).endCut t))
  rw [hreadv .confirmed, hreadw .confirmed]
  exact native_chain_prefix S P run hn hv hcol _ hahead0 hpb hT0 hcv.1 hTh hyv ht0 hcw.1 hth hyw
    (native_read_mem_tree S P run hn hv hcol _ hahead0 hpb hT0 hcv.1 hTh hyv)
    (native_read_mem_tree S P run hn hv hcol _ hahead0 hpb ht0 hcw.1 hth hyw) hanc

end Consensus.Goldilocks.Dynasty
end
