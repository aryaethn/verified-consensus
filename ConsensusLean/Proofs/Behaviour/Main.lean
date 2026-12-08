module
public import ConsensusLean.Spec.Shape.Claims
public import ConsensusLean.Spec.Shape.OnRuns
public import ConsensusLean.Lemmas.Shape.Trace
public import ConsensusLean.Lemmas.Shape.Payload
public import ConsensusLean.Lemmas.Problem.Facts.Transfer
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Refinement: shape claims give the L0 behaviour (L2)

`refinement F K V`: if shape family `F` meets `ShapeClaims F K`, the numbers
are admissible and the schema serves a ledger, then its compiled system, with
the progress reader `shapeProgress`, has the L0 `Behaviour` for contract `K`.
The bridges are visible:

* `ledgerTrace`: the compiled ledger trace is the chain trace mapped by
  `ledgerOf` (definitionally); with `ledgerOf_prefix` every prefix-based
  property (safety, nesting, monotonicity, resilience, ready safety)
  transfers.
* Regimes: the shape claims use the L0 regimes of the compiled system.
* `proposalLive_txLive`: reader-conditional proposal liveness and partial synchrony with a GST at
  or before the start give transaction liveness (the payload bridge, at the
  release time `τ`); `proposalLive_txLive_above`, for the deadlines from some `b`, from the
  proposal liveness for those deadlines.
* Accountability: the conviction sets of the chain trace and of the ledger
  system coincide.
* Laws are an L1 theorem (`sysOf_laws`); non-framing follows from the idle slashing guard
  (`GuardIdleAlways`, `sysOf_nonFraming`). -/

namespace Consensus.Shape

open Blocks
open Consensus.Model (pubOf protoOf sysOf Obj)

variable {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
  {F : ChainShapeFamily O Info} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- An object is in a node's system view iff it is in its run view. -/
theorem mem_sysView (rho : Model.Run (compiled F) E) (v : V) (i : Nat)
    (o : (protoOf (compiled F) E).Object) :
    (⟨E, o⟩ : (sysOf O (compiled F) V).Obs) ∈ (sysOf O (compiled F) V).view ⟨E, rho⟩ v i ↔
      o ∈ rho.ViewIdx v i := by
  constructor
  · rintro ⟨o', ho', he⟩
    cases he
    exact ho'
  · intro ho
    exact ⟨o, ho, rfl⟩

/-- Chain-level local accountability is ledger-level local accountability:
the two conviction sets coincide, and compatibility transfers along `ledgerOf`. -/
theorem accountablySafe_ledger (rho : Model.Run (compiled F) E) {α : ℚ} {g : O.Id}
    (h : (chainTrace rho).AccountablySafe rho.ViewIdx rho.Slashable α g 0) :
    (sysOf O (compiled F) V).AccountablySafe ⟨E, rho⟩ α g 0 := by
  intro u v i j hi hj hu hv
  rcases h u v i j hi hj hu hv with hh | hh
  · exact Or.inl (Compatible.map ledgerOf_prefix hh)
  · right
    have hset : {o' | (⟨E, o'⟩ : (sysOf O (compiled F) V).Obs) ∈
        (sysOf O (compiled F) V).view ⟨E, rho⟩ u i ∪ (sysOf O (compiled F) V).view ⟨E, rho⟩ v j} =
        rho.ViewIdx u i ∪ rho.ViewIdx v j := by
      ext o
      exact or_congr (mem_sysView rho u i o) (mem_sysView rho v j o)
    have hconv : Consensus.convicted ((sysOf O (compiled F) V).convicts ⟨E, rho⟩)
        ((sysOf O (compiled F) V).view ⟨E, rho⟩ u i ∪ (sysOf O (compiled F) V).view ⟨E, rho⟩ v j) =
        Consensus.convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j) := by
      unfold Consensus.convicted
      congr 1
      funext x
      exact congrArg (fun A => rho.Slashable A x) hset
    rw [hconv]
    exact hh

/-- The headline: shape claims, admissible numbers, a served ledger and an idle slashing guard
give the L0 behaviour of the compiled system, with progress read by
`shapeProgress`. -/
theorem refinement (F : ChainShapeFamily O Info) (K : Contract ProgressReq) (V : Type)
    [Fintype V] [DecidableEq V] (hc : ShapeClaims F K) (ha : K.params.Admissible)
    (hs : O.Serves) (hg : GuardIdleAlways F) :
    Behaviour (sysOf O (compiled F) V) (shapeProgress F V) K := by
  have hc := hc V
  refine ⟨Model.sysOf_laws _ _ _, ha, hs, Model.sysOf_nonFraming _ _ _ (hg V), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rintro c₁ c₂ g₁ g₂ hlt h₁ h₂ ⟨E, rho⟩ hv
    rw [ledgerTrace]
    exact (hc.nested c₁ c₂ g₁ g₂ hlt h₁ h₂ ⟨E, rho⟩ hv).map ledgerOf_prefix
  · rintro g hg ⟨E, rho⟩ hv
    rw [ledgerTrace]
    simp only [Trace.Monotone, Trace.map_point]
    exact (hc.finalMonotone g hg ⟨E, rho⟩ hv).map ledgerOf_prefix
  · rintro g hg ⟨E, rho⟩ hv -
    exact (hc.finalAccountable g hg ⟨E, rho⟩ hv trivial).imp (accountablySafe_ledger rho) id
  · rintro cap g hg i gst ⟨E, rho⟩ hv hA
    simp only [ledgerTrace]
    exact (hc.healthyLive cap g hg i gst ⟨E, rho⟩ hv hA).imp
      (proposalLive_txLive hv ha.catchUp_pos (psync_of_sys hA.1.1) (gst_le_heal K rho cap i gst)) id
  · rintro cap g hcap hg ⟨E, rho⟩ hv hS
    simp only [ledgerTrace]
    exact (hc.sleepySafe cap g hcap hg ⟨E, rho⟩ hv hS).imp (fun h => h.map ledgerOf_prefix) id
  · rintro cap g hcap hg i ⟨E, rho⟩ hv hA
    simp only [ledgerTrace]
    exact (hc.sleepyLive cap g hcap hg i ⟨E, rho⟩ hv hA).imp
      (proposalLive_txLive hv ha.catchUp_pos (psync_of_sys hA.1.1) le_rfl) id
  · rintro cap g hcap hg i gst ⟨E, rho⟩ hv hA
    simp only [ledgerTrace]
    exact (hc.healedSafe cap g hcap hg i gst ⟨E, rho⟩ hv hA).imp (fun h => h.map ledgerOf_prefix) id
  · rintro g hg T b₀ b₁ ⟨E, rho⟩ hv hO
    simp only [ledgerTrace]
    refine (hc.persists g hg T b₀ b₁ ⟨E, rho⟩ hv hO).imp (fun h => ?_) id
    unfold Trace.ProtectedReadyFrom
    rw [Trace.map_point]
    exact h.map ledgerOf_prefix

/-- Refinement on a class of environment points, without restricting the
model's independent coverage and realizability obligations. -/
theorem refinementOn (F : ChainShapeFamily O Info) (K : Contract ProgressReq) (V : Type)
    [Fintype V] [DecidableEq V] (Q : EnvPoint V → Prop)
    (hc : ShapeClaimsOnAt F K V Q) (ha : K.params.Admissible) (hs : O.Serves)
    (hg : GuardIdleAlways F) :
    Behaviour ((Sys F V).restrict fun r => Q ((Sys F V).pt r))
      ((shapeProgress F V).restrict fun r => Q ((Sys F V).pt r)) K := by
  dsimp only [System.restrict, Progress.restrict]
  refine ⟨?_, ha, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hl := Model.sysOf_laws O (compiled F) V
    exact ⟨fun r hv => hl.trace r hv.1, hl.convicts_mono, hl.view_mono⟩
  · intro r hv
    exact Model.sysOf_nonFraming O (compiled F) V (hg V) r hv.1
  · rintro c₁ c₂ g₁ g₂ hlt h₁ h₂ ⟨E, rho⟩ ⟨hv, hq⟩
    rw [ledgerTrace]
    exact (hc.nested c₁ c₂ g₁ g₂ hlt h₁ h₂ ⟨E, rho⟩ hv hq).map ledgerOf_prefix
  · rintro g hg ⟨E, rho⟩ ⟨hv, hq⟩
    rw [ledgerTrace]
    simp only [Trace.Monotone, Trace.map_point]
    exact (hc.finalMonotone g hg ⟨E, rho⟩ hv hq).map ledgerOf_prefix
  · rintro g hg ⟨E, rho⟩ ⟨hv, hq⟩ _
    exact (hc.finalAccountable g hg ⟨E, rho⟩ hv hq).imp (accountablySafe_ledger rho) id
  · rintro cap g hg i gst ⟨E, rho⟩ ⟨hv, hq⟩ hA
    simp only [ledgerTrace]
    exact (hc.healthyLive cap g hg i gst ⟨E, rho⟩ hv ⟨hq, hA⟩).imp
      (proposalLive_txLive hv ha.catchUp_pos (psync_of_sys hA.1.1)
        (gst_le_heal K rho cap i gst)) id
  · rintro cap g hcap hg ⟨E, rho⟩ ⟨hv, hq⟩ hS
    simp only [ledgerTrace]
    exact (hc.sleepySafe cap g hcap hg ⟨E, rho⟩ hv ⟨hq, hS⟩).imp
      (fun h => h.map ledgerOf_prefix) id
  · rintro cap g hcap hg i ⟨E, rho⟩ ⟨hv, hq⟩ hA
    simp only [ledgerTrace]
    exact (hc.sleepyLive cap g hcap hg i ⟨E, rho⟩ hv ⟨hq, hA⟩).imp
      (proposalLive_txLive hv ha.catchUp_pos (psync_of_sys hA.1.1) le_rfl) id
  · rintro cap g hcap hg i gst ⟨E, rho⟩ ⟨hv, hq⟩ hA
    simp only [ledgerTrace]
    exact (hc.healedSafe cap g hcap hg i gst ⟨E, rho⟩ hv ⟨hq, hA⟩).imp
      (fun h => h.map ledgerOf_prefix) id
  · rintro g hg T b₀ b₁ ⟨E, rho⟩ ⟨hv, hq⟩ hO
    simp only [ledgerTrace]
    refine (hc.persists g hg T b₀ b₁ ⟨E, rho⟩ hv ⟨hq, hO⟩).imp (fun h => ?_) id
    unfold Trace.ProtectedReadyFrom
    rw [Trace.map_point]
    exact h.map ledgerOf_prefix

end Consensus.Shape

end
