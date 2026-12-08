module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRetention
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockFloorStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A native floor witness stays in every later reader frame that contains
its lower endpoint. Native held-tree retention needs no honesty premise. -/
theorem projectedTrace_floor_frame_transport {y : Fin (Fintype.card V)}
    {i k : Nat} (hik : i ≤ k) {A B : Blk (S.params (pubOf E) hn)}
    (hA : A ∈ ((projectedTrace S epochOf rho hn).state y k).fg.toFrame.tree)
    (hB : B ∈ ((projectedTrace S epochOf rho hn).state y i).fg.toFrame.tree)
    (hab : ((projectedTrace S epochOf rho hn).state y i).fg.toFrame.Anc A B) :
    B ∈ ((projectedTrace S epochOf rho hn).state y k).fg.toFrame.tree ∧
      ((projectedTrace S epochOf rho hn).state y k).fg.toFrame.Anc A B := by
  have hsub := projectedTrace_tree_mono S epochOf rho hn y hik
  have h : Anc ((projectedTrace S epochOf rho hn).state y k).fg.tree A B :=
    (hab.mono fun _ hx => hx.1).mono hsub
  exact ⟨⟨hsub hB.1, hA.2.trans h⟩, Anc.restrict hA.2 h⟩

/-- A native fast floor may move while keeping its slot, fast bit and expiry.
Its witness is transported into the next reader frame, not left in the
pre-call frame. Viability and unlock preservation are internal suppliers. -/
theorem projectedTrace_fast_floor_succ (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {i j m : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {A : Blk (S.params (pubOf E) hn)}
    (hfloor : ∃ l ∈ ((projectedTrace S epochOf rho hn).state y i).ac.locks,
      l.slot = j ∧ l.fast = true ∧ m ≤ l.expiry ∧
      ∃ B ∈ ((projectedTrace S epochOf rho hn).state y i).fg.toFrame.tree,
        B.root = l.block ∧ ((projectedTrace S epochOf rho hn).state y i).fg.toFrame.Anc A B)
    (hm : (S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time i) ≤ m)
    (hA : A ∈ ((projectedTrace S epochOf rho hn).state y i).fg.toFrame.tree)
    (hA' : A ∈ ((projectedTrace S epochOf rho hn).state y (i + 1)).fg.toFrame.tree)
    (hva : ((projectedTrace S epochOf rho hn).state y i).fg.toFrame.viableAncestor A = A)
    (hu : ∀ ell, (projectedTrace S epochOf rho hn).CallAt y i (.ac ell) →
      ((S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time i) : Int) - 1 ≤ j ∨
        AC.unlockTarget (S.params (pubOf E) hn) ell.frame
          (AC.unlockView ((projectedTrace S epochOf rho hn).state y i).ac ell.frame
            ((projectedTrace S epochOf rho hn).time i) ell.call)
          (((S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time i) : Int) -
              1) A = A) :
    ∃ l ∈ ((projectedTrace S epochOf rho hn).state y (i + 1)).ac.locks,
      l.slot = j ∧ l.fast = true ∧ m ≤ l.expiry ∧
      ∃ B ∈ ((projectedTrace S epochOf rho hn).state y (i + 1)).fg.toFrame.tree,
        B.root = l.block ∧ ((projectedTrace S epochOf rho hn).state y
            (i + 1)).fg.toFrame.Anc A B := by
  classical
  have hold : ∃ l ∈ ((projectedTrace S epochOf rho hn).state y (i + 1)).ac.locks,
      l.slot = j ∧ l.fast = true ∧ m ≤ l.expiry ∧
      ∃ B ∈ ((projectedTrace S epochOf rho hn).state y i).fg.toFrame.tree,
        B.root = l.block ∧ ((projectedTrace S epochOf rho hn).state y i).fg.toFrame.Anc A B := by
    by_cases hc : ∃ c, (projectedTrace S epochOf rho hn).CallAt y i c
    · obtain ⟨c, hc⟩ := hc
      have hlaw := projectedTrace_cutStepWith S epochOf rho hn hc
      have hs : (projectedTrace S epochOf rho hn).state y (i + 1) =
          (projectedTrace S epochOf rho hn).post i := by
        simp only [Trace.state, hc.1, hc.2, ne_eq, reduceCtorEq,
          not_false_eq_true, and_self, ite_true]
      rw [hs]
      cases c with
      | ac ell =>
        obtain ⟨hfr, he, -, -⟩ := hlaw
        have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
        have hr := hac.localRun.upTo (hac.localRun.time_nonneg i)
        have hca : (projectedTrace S epochOf rho hn).projAC.CallAt y i ell := by
          simpa only [Trace.CallAt, RunTrace.projAC, hc.2, hc.1,
            Option.bind_some, RunTrace.acLabel] using hc
        have hPhi := (AC.frameIn_of_callAt hr hy
          ((Trace.upTo_callAt _).mpr ⟨le_rfl, hca⟩)).1
        have hu' := hu ell hc
        rw [hfr] at hPhi he hu'
        have h := AC.exists_step_locks_fastFloor y ell.call hPhi
          (hac.localRun.time_nonneg i) hA hva hm hu' hfloor
        have he' : ((AC.goldilocksAC (S.params (pubOf E) hn)
            (List (FG.Att (Fintype.card V)))).step y
            ((projectedTrace S epochOf rho hn).state y i).ac
            (Node.frame ((projectedTrace S epochOf rho hn).state y i))
            ((projectedTrace S epochOf rho hn).projAC.time i) ell.call).1 =
            ((projectedTrace S epochOf rho hn).post i).ac := congrArg Prod.fst he
        rw [he'] at h
        exact h
      | fg ell =>
        cases ell with
        | block B acc => cases acc with
          | true => rw [hlaw.2.2.1]; exact hfloor
          | false => rw [hlaw.2]; exact hfloor
        | attestation a => rw [hlaw.2.1]; exact hfloor
        | attest C a => cases a with
          | none => rw [hlaw.2]; exact hfloor
          | some a => rw [hlaw.2.2]; exact hfloor
    · have hno : ¬ ((projectedTrace S epochOf rho hn).node i = y ∧
          (projectedTrace S epochOf rho hn).label i ≠ none) := by
        rintro ⟨hn, hl⟩
        obtain ⟨c, he⟩ := Option.ne_none_iff_exists'.mp hl
        exact hc ⟨c, hn, he⟩
      simpa only [Trace.state, ite_eq_right hno] using hfloor
  obtain ⟨l, hl, hs, hf, he, B, hB, hBr, hab⟩ := hold
  obtain ⟨hB', hab'⟩ := projectedTrace_floor_frame_transport S epochOf rho hn
    (Nat.le_succ i) hA' hB hab
  exact ⟨l, hl, hs, hf, he, B, hB', hBr, hab'⟩

/-- Moving native fast floors survive an interval under the corresponding
frame, viability and actual-call unlock suppliers. Honesty is required only
at the final reader, not at every intermediate cut. -/
theorem projectedTrace_fast_floor_interval (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {i k j m : Nat}
    (hik : i ≤ k)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {A : Blk (S.params (pubOf E) hn)}
    (hfloor : ∃ l ∈ ((projectedTrace S epochOf rho hn).state y i).ac.locks,
      l.slot = j ∧ l.fast = true ∧ m ≤ l.expiry ∧
      ∃ B ∈ ((projectedTrace S epochOf rho hn).state y i).fg.toFrame.tree,
        B.root = l.block ∧ ((projectedTrace S epochOf rho hn).state y i).fg.toFrame.Anc A B)
    (hm : ∀ q, i ≤ q → q < k →
      (S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time q) ≤ m)
    (hA : ∀ q, i ≤ q → q ≤ k →
      A ∈ ((projectedTrace S epochOf rho hn).state y q).fg.toFrame.tree)
    (hva : ∀ q, i ≤ q → q < k →
      ((projectedTrace S epochOf rho hn).state y q).fg.toFrame.viableAncestor A = A)
    (hu : ∀ q, i ≤ q → q < k →
      ∀ ell, (projectedTrace S epochOf rho hn).CallAt y q (.ac ell) →
        ((S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time q) : Int) - 1 ≤ j ∨
          AC.unlockTarget (S.params (pubOf E) hn) ell.frame
            (AC.unlockView ((projectedTrace S epochOf rho hn).state y q).ac ell.frame
              ((projectedTrace S epochOf rho hn).time q) ell.call)
            (((S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time q) : Int) - 1)
            A = A) :
    ∃ l ∈ ((projectedTrace S epochOf rho hn).state y k).ac.locks,
      l.slot = j ∧ l.fast = true ∧ m ≤ l.expiry ∧
      ∃ B ∈ ((projectedTrace S epochOf rho hn).state y k).fg.toFrame.tree,
        B.root = l.block ∧ ((projectedTrace S epochOf rho hn).state y k).fg.toFrame.Anc A B := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  suffices hh : ∀ q, i ≤ q → q ≤ k →
      ∃ l ∈ ((projectedTrace S epochOf rho hn).state y q).ac.locks,
        l.slot = j ∧ l.fast = true ∧ m ≤ l.expiry ∧
        ∃ B ∈ ((projectedTrace S epochOf rho hn).state y q).fg.toFrame.tree,
          B.root = l.block ∧ ((projectedTrace S epochOf rho hn).state y q).fg.toFrame.Anc A B
    from hh k hik le_rfl
  intro q hiq hqk
  induction q, hiq using Nat.le_induction with
  | base => exact hfloor
  | succ q hiq ih =>
    have hq : q < k := by omega
    exact projectedTrace_fast_floor_succ S epochOf rho hn hv hcol
      (fun hf => hy (rho.faultyAt_mono (hac.localRun.time_mono hq.le) hf))
      (ih hq.le) (hm q hiq hq) (hA q hiq hq.le)
      (hA (q + 1) (by omega) hqk) (hva q hiq hq) (hu q hiq hq)

end Consensus.Goldilocks.Dynasty.Simulation

end
