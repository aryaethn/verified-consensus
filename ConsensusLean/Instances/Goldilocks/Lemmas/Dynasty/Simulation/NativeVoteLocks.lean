module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeHealthyPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FreshLock
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A stored lock of an honest node retains its actual earlier writer and viable
ancestor. The block universe remains historical, including after the writer is
compromised. -/
theorem projectedTrace_stored_lock_origin
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {l : AC.Lock} (hl : l ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).locks) :
    ∃ a < i, ∃ ellw D, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a) ∧
      (projectedTrace S epochOf rho hn).projAC.CallAt y a ellw ∧ D ∈ ellw.frame.tree ∧
      (((∃ CV, AC.FastUpdateAt (projectedTrace S epochOf rho hn).projAC y a l.slot D CV) ∨
        AC.SlowLockAt (projectedTrace S epochOf rho hn).projAC y a l.slot D) ∨
        ∃ CV, AC.OptimisticLockAt (projectedTrace S epochOf rho hn).projAC y a l.slot D CV) ∧
      ∃ A ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {x | rho.key x ∉ rho.faultyAt t}), A.root = l.block ∧
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {x | rho.key x ∉ rho.faultyAt t})) A (ellw.frame.viableAncestor D) := by
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  have hsi := Trace.upTo_state tr.projAC y (d := tr.time i) (i := i)
    (fun q hq => hac.localRun.time_mono hq.le)
  rw [← hsi] at hl
  obtain ⟨a, hai, ellw, D, ha, hD, ho, A, hA, hAr, hAD⟩ :=
    AC.lock_selection_candidate_provenance hr.localRun hr.vstart hy i l hl
  have hat := hac.localRun.time_mono hai.le
  have hya := hac.localRun.antitone hat hy
  have hsa := Trace.upTo_state tr.projAC y (d := tr.time i) (i := a)
    (fun q hq => (hac.localRun.time_mono hq.le).trans hat)
  have hcall : ∀ ℓ, (tr.projAC.upTo (tr.time i)).CallAt y a ℓ ↔ tr.projAC.CallAt y a ℓ :=
    fun _ => Trace.upTo_callAt_of_le _ hat
  have ho' : ((∃ CV, AC.FastUpdateAt tr.projAC y a l.slot D CV) ∨
      AC.SlowLockAt tr.projAC y a l.slot D) ∨
      ∃ CV, AC.OptimisticLockAt tr.projAC y a l.slot D CV := by
    have ho₀ : (∃ CV, AC.FastUpdateAt (tr.projAC.upTo (tr.time i)) y a l.slot D CV ∨
        AC.OptimisticLockAt (tr.projAC.upTo (tr.time i)) y a l.slot D CV) ∨
        AC.SlowLockAt (tr.projAC.upTo (tr.time i)) y a l.slot D := by
      rcases ho with ⟨_, CV, hf | hop⟩ | ⟨_, hslow⟩
      · exact Or.inl ⟨CV, Or.inl hf⟩
      · exact Or.inl ⟨CV, Or.inr hop⟩
      · exact Or.inr hslow
    have ho₁ : (∃ CV, AC.FastUpdateAt tr.projAC y a l.slot D CV ∨
        AC.OptimisticLockAt tr.projAC y a l.slot D CV) ∨
        AC.SlowLockAt tr.projAC y a l.slot D := by
      simpa only [AC.FastUpdateAt, AC.UpdateAt, AC.SlowLockAt, AC.OptimisticLockAt,
        AC.OptimisticPoint, hcall, hsa, Trace.upTo_time] using ho₀
    rcases ho₁ with ⟨CV, hf | hop⟩ | hslow
    · exact Or.inl (Or.inl ⟨CV, hf⟩)
    · exact Or.inr ⟨CV, hop⟩
    · exact Or.inl (Or.inr hslow)
  exact ⟨a, hai, ellw, D, hya, ((Trace.upTo_callAt _).mp ha).2, hD, ho', A, hA, hAr, hAD⟩

/-- An older read lock retains its actual earlier writer and viable ancestor.
The block universe remains historical, including after the writer is compromised. -/
theorem projectedTrace_older_read_lock_origin
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e)
    (hpos : 0 < e.msg.slot) {l : AC.Lock} (hl : l ∈ e.readPoint.locks)
    (holder : l.slot < e.msg.slot)
    {L : Blk (S.params (pubOf E) hn)} (hL : L ∈ ell.frame.tree) (hLr : L.root = l.block) :
    ∃ a < i, ∃ ellw D, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a) ∧
      (projectedTrace S epochOf rho hn).projAC.CallAt y a ellw ∧ D ∈ ellw.frame.tree ∧
      (((∃ CV, AC.FastUpdateAt (projectedTrace S epochOf rho hn).projAC y a l.slot D CV) ∨
        AC.SlowLockAt (projectedTrace S epochOf rho hn).projAC y a l.slot D) ∨
        ∃ CV, AC.OptimisticLockAt (projectedTrace S epochOf rho hn).projAC y a l.slot D CV) ∧
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) L (ellw.frame.viableAncestor D) := by
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hPhi := AC.frameIn_of_callAt hr.localRun hy hc'.1
  have hslot := (AC.castAt_specU hr.localRun.toU hy hc').2.1.symm
  obtain ⟨l₀, hl₀, hs, B₀, hB₀, hBr₀, C, hC, hCr, hCB⟩ :=
    AC.readPoint_locks_below_stored hr.localRun hy hc' (hslot ▸ hpos) l hl
      (by rw [hslot]; omega)
  obtain rfl : C = L := hPhi.1.coherent.1 hC hL (hCr.trans hLr.symm)
  have hsi := Trace.upTo_state tr.projAC y (d := tr.projAC.time i) (i := i)
    (fun q hq => hac.localRun.time_mono hq.le)
  rw [hsi] at hl₀
  obtain ⟨a, hai, ellw, D, hya, ha, hD, ho, A, hA, hAr, hAD⟩ :=
    projectedTrace_stored_lock_origin S epochOf rho hn hv hcol hy hl₀
  obtain rfl : A = B₀ := hr.localRun.coherent.1 hA (hPhi.2 hB₀) (hAr.trans hBr₀.symm)
  rw [← hs] at ho
  exact ⟨a, hai, ellw, D, hya, ha, hD, ho, (hCB.mono hPhi.2).trans hAD⟩

/-- The native warm restart bound supplies the actual vote batch, charged at
the receiving cut rather than at an earlier signing cut. Equality at GST is
allowed: the preceding slot boundary is already past the restart bound. -/
theorem projectedTrace_warm_vote_batch
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g b : Time} (hnet : rho.log.PSync rho.point g) (hb : b ≤ rho.horizon)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ b →
      (projectedTrace S epochOf rho hn).awake y t)
    (hf : ∀ d, 0 ≤ d → d ≤ b →
      3 * ({x | rho.key x ∉ rho.faultyAt d}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ d, 0 ≤ d → d ≤ b → ∀ s : Nat,
      AC.gbar g ≤ (S.params (pubOf E) hn).ts s → (S.params (pubOf E) hn).ts s ≤ d →
      2 * ((voteK S epochOf rho).committee s ∩ {x | rho.key x ∉ rho.faultyAt d}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ b →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    {m c : Nat}
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts m)
    (hmc : (S.params (pubOf E) hn).ts m + (S.params (pubOf E) hn).Δ ≤
      (projectedTrace S epochOf rho hn).time c)
    (hcb : (projectedTrace S epochOf rho hn).time c ≤ b) :
    ∀ x ∈ (voteK S epochOf rho).committee m ∩
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time c)},
      ∃ j e, AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e ∧
        e.msg.slot = m ∧ (projectedTrace S epochOf rho hn).time j ≤
          (S.params (pubOf E) hn).ts m + (S.params (pubOf E) hn).Δ := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hd0 := hac.localRun.time_nonneg c
  have hS := projectedTrace_healthyBaseUpTo S epochOf rho hn hv hcol hnet hd0 (hcb.trans hb)
    hboot (fun y hy t hgt htc =>
      hawake y t (hac.localRun.antitone htc hy) hgt (htc.trans hcb))
    (hf _ hd0 hcb) (hcs _ hd0 hcb)
  have hΔ := sp.toParams.hΔ
  have hslot : sp.slot (sp.ts m + sp.Δ) = m :=
    AC.slot_of_mem sp m (by linarith) (by rw [AC.ts_succ]; linarith)
  have hprev : AC.gbar g ≤ sp.ts ((sp.slot (sp.ts m + sp.Δ) : Int) - 1) := by
    rw [hslot, AC.ts_sub_one]
    linarith
  have hgu : AC.gbar g ≤ sp.ts m := by linarith
  have hbatch := AC.honest_votes_of_joined_before hS hgu hmc (fun x hx j hj ht => by
    have hj' := (ACTrace.upTo_restartAt.mp hj).2
    exact (hnr x j (hac.localRun.antitone (ht.trans hmc) hx) hj'
      ((ht.trans hmc).trans hcb)).trans hprev)
  intro x hx
  obtain ⟨j, e, hj, hs, ht⟩ := hbatch x hx.2 hx.1
  exact ⟨j, e, (AC.upTo_voteAt.mp hj).2, hs, ht⟩

/-- At a warm receiving clock the actual honest committee is awake and joined.
The half bound and the fault bound therefore use the same receiving-cut set. -/
theorem projectedTrace_warm_faultBoundK
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g b : Time}
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ b →
      (projectedTrace S epochOf rho hn).awake y t)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ b →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    {m : Nat} {t : Time} (htb : t ≤ b)
    (ht : AC.gbar g ≤ (S.params (pubOf E) hn).ts
      (((S.params (pubOf E) hn).slot t : Int) - 1))
    (hgt : AC.gbar g ≤ t)
    (hhalf : 2 * ((voteK S epochOf rho).committee m ∩
      {x | rho.key x ∉ rho.faultyAt t}ᶜ).ncard < (S.params (pubOf E) hn).committeeSize) :
    AC.FaultBoundK (voteK S epochOf rho) m (projectedTrace S epochOf rho hn).projAC
      {x | rho.key x ∉ rho.faultyAt t} t := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hjoined : ∀ x, rho.key x ∉ rho.faultyAt t →
      AC.JoinedAt (projectedTrace S epochOf rho hn).projAC x t := by
    intro x hx j hj hjt
    exact (hnr x j (hac.localRun.antitone hjt hx) hj (hjt.trans htb)).trans ht
  have heq : (voteK S epochOf rho).committee m ∩
      {x | rho.key x ∉ rho.faultyAt t ∧ (projectedTrace S epochOf rho hn).projAC.awake x t ∧
        AC.JoinedAt (projectedTrace S epochOf rho hn).projAC x t} =
      (voteK S epochOf rho).committee m ∩ {x | rho.key x ∉ rho.faultyAt t} := by
    ext x
    exact ⟨fun h => ⟨h.1, h.2.1⟩,
      fun h => ⟨h.1, h.2, hawake x t h.2 hgt htb, hjoined x h.2⟩⟩
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard
    ((voteK S epochOf rho).committee m) {x | rho.key x ∉ rho.faultyAt t}
    (Set.toFinite _)
  rw [voteK_ncard S epochOf rho hn hv m] at hsplit
  change ((voteK S epochOf rho).committee m ∩ {x | rho.key x ∉ rho.faultyAt t}).ncard +
    ((voteK S epochOf rho).committee m ∩ {x | rho.key x ∉ rho.faultyAt t}ᶜ).ncard = _ at hsplit
  change _ < ((voteK S epochOf rho).committee m ∩
    {x | rho.key x ∉ rho.faultyAt t ∧ (projectedTrace S epochOf rho hn).projAC.awake x t ∧
      AC.JoinedAt (projectedTrace S epochOf rho hn).projAC x t}).ncard
  rw [heq]
  change ((voteK S epochOf rho).committee m ∩ {x | rho.key x ∉ rho.faultyAt t}ᶜ).ncard <
    ((voteK S epochOf rho).committee m ∩ {x | rho.key x ∉ rho.faultyAt t}).ncard
  omega

end Consensus.Goldilocks.Dynasty.Simulation
end
