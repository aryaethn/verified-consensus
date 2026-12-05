module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # No slow lock of a recent slot before its regular read

A slow lock (`fast = false`) is written only by the `z` path of `AC.regular`, at the tick at
`ts(σ + 1) + 2Δ` of its slot `σ`. So before `ts(lo + 1) + 2Δ` every slow lock has slot below `lo`.
Obligation O1 of G4(b) reads the anchor at the regular read of slot `s`; this file removes the
slow locks of slots `s` and later from it, and the fast ones are counted (`Compat`). -/

public section

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- Every slow lock has slot below `lo`. -/
def SlowBelow (lo : Nat) (A : State sp.n) : Prop := ∀ l ∈ A.locks, l.fast = false → l.slot < lo

theorem slowBelow_iff {lo : Nat} {A : State sp.n} :
    SlowBelow lo A ↔ ∀ l ∈ A.locks, l.fast = false → l.slot < lo := Iff.rfl

theorem slowBelow_of_locks_eq {lo : Nat} {A B : State sp.n} (h : B.locks = A.locks)
    (hA : SlowBelow lo A) : SlowBelow lo B := by
  unfold SlowBelow; rw [h]; exact hA

variable {A : State sp.n} {Φ : Frame sp.n} {t : Time} {lo : Nat}

theorem slowBelow_live (hA : SlowBelow lo A) {l : Lock} (hl : l ∈ live sp A Φ t)
    (hf : l.fast = false) : l.slot < lo := by
  obtain ⟨l₀, h₀, -, -, hs, hff, -⟩ := mem_live hl
  rw [hs]; exact hA l₀ h₀ (hff ▸ hf)

/-- An optimistic step writes only fast locks. -/
theorem slowBelow_optimistic (hA : SlowBelow lo A) : SlowBelow lo (optimistic sp A Φ t) := by
  classical
  intro l hl hf
  unfold optimistic at hl
  dsimp only at hl
  by_cases hc : joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hl
    split at hl
    · exact hA l hl hf
    · rcases List.mem_cons.mp hl with rfl | hl
      · cases hf
      · exact slowBelow_live hA hl hf
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hl
    split at hl
    · exact hA l hl hf
    · rcases List.mem_cons.mp hl with rfl | hl
      · cases hf
      · exact slowBelow_live hA hl hf

theorem slowBelow_unlock (hA : SlowBelow lo A) (V : Declaration sp.n Node) (batch : Nat) :
    SlowBelow lo (unlock sp A Φ t V batch) := by
  intro l hl hf
  obtain ⟨l₀, h₀, hs, hff, -⟩ := unlock_locks hl
  rw [hs]; exact slowBelow_live hA h₀ (hff ▸ hf)

theorem slowBelow_tryHead (hA : SlowBelow lo A) (self : Fin sp.n) :
    SlowBelow lo (tryHead sp A Φ t self).1 := by
  unfold tryHead
  dsimp only
  split
  · exact hA
  have hw : SlowBelow lo (walk sp A Φ t false).1 :=
    slowBelow_of_locks_eq (walk_locks false false) (slowBelow_unlock hA _ _)
  generalize walk sp A Φ t false = w at hw
  obtain ⟨U, H, d⟩ := w
  dsimp only at hw ⊢
  split
  · exact hA
  split
  · exact slowBelow_of_locks_eq rfl hw
  · exact slowBelow_optimistic (slowBelow_of_locks_eq (receive_locks _).1
      (slowBelow_of_locks_eq rfl hw))

theorem slowBelow_tick (hA : SlowBelow lo A) (self : Fin sp.n)
    (ht : t < sp.ts (lo + 1 : Nat) + 2 * sp.Δ) : SlowBelow lo (tick sp A Φ t self).1 := by
  intro l hl hf
  rcases tick_locks self hl with h | h | ⟨hts, hs0, h⟩
  · exact hA l h hf
  · exact slowBelow_tryHead hA self l h hf
  · rcases regular_locks_mem h with h | h | h
    · exact hA l h hf
    · exact slowBelow_live hA h hf
    · have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
      have hlt : sp.ts (sp.slot t : Nat) < sp.ts (lo + 1 : Nat) := by linarith
      unfold Goldilocks.AC.ACParams.ts at hlt
      have h4 : (0 : Int) < 4 * sp.Δ := by linarith
      have := Int.lt_of_mul_lt_mul_left hlt h4.le
      push_cast at this
      omega

/-- **An AC call before `ts(lo + 1) + 2Δ` writes no slow lock of slot at least `lo`.** -/
theorem slowBelow_step {Ψ : Frame sp.n} (h : SlowBelow lo A)
    (ht : t < sp.ts (lo + 1 : Nat) + 2 * sp.Δ) (self : Fin sp.n)
    (c : (epbsAC sp).Call) : SlowBelow lo ((epbsAC sp).step self A Ψ t c).1 := by
  classical
  have hE : SlowBelow lo (eraseState A) := slowBelow_of_locks_eq rfl h
  cases c with
  | tick => exact slowBelow_tick hE self ht
  | proposal => exact slowBelow_of_locks_eq proposal_locks hE
  | toFG => exact hE
  | message m =>
    exact slowBelow_tryHead (slowBelow_optimistic
      (slowBelow_of_locks_eq (receive_locks m).1 hE)) self
  | block B =>
    refine slowBelow_tryHead (slowBelow_optimistic ?_) self
    split
    · exact hE
    · exact slowBelow_of_locks_eq rfl hE
  | restart => exact slowBelow_of_locks_eq rfl hE

/-- A node AC call before `ts(lo + 1) + 2Δ` keeps the bound. -/
theorem slowBelow_acCall {lo : Nat} {nd : Goldilocks.NodeState (epbsAC sp)}
    (h : SlowBelow lo nd.ac) (self : Fin sp.n) {t : Time}
    (ht : t < sp.ts (lo + 1 : Nat) + 2 * sp.Δ) (c : (epbsAC sp).Call) :
    SlowBelow lo (Goldilocks.Node.acCall self nd t c).1.ac := by
  exact slowBelow_step h ht self c

/-- A node block call before `ts(lo + 1) + 2Δ` keeps the bound. -/
theorem slowBelow_onBlock {lo : Nat} {nd : Goldilocks.NodeState (epbsAC sp)}
    (h : SlowBelow lo nd.ac) (self : Fin sp.n) {t : Time}
    (ht : t < sp.ts (lo + 1 : Nat) + 2 * sp.Δ) (B : Beacon sp.n) :
    SlowBelow lo (Goldilocks.Node.onBlock self nd t B).1.ac := by
  unfold Goldilocks.Node.onBlock
  split
  · exact h
  split
  · exact h
  · rename_i fg' _
    exact slowBelow_acCall (nd := { nd with fg := fg' }) h self ht _

end AC

namespace Family

open Goldilocks Model Wire

variable {ep : EpbsParams} {p : Public}

/-- **The slow-lock bound lifts while the clock stays before `ts(lo + 1) + 2Δ`.** -/
theorem slowBelow_lift (ok : Object p.n → Prop) (lo : Nat) :
    NodeLiftOn (ep := ep) (p := p) ok
      (fun t => t < 4 * p.ΔAC * (lo + 1 : Nat) + 2 * p.ΔAC)
      (fun L => AC.SlowBelow (sp := params L) lo L.node.ac) := by
  refine ⟨fun k own => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    change l ∈ ([] : List Lock) at hl
    cases hl
  · intro L U _ _ hq _ hn
    rw [hn]; exact hq
  · rintro L U _ _ hq _ _ ⟨tal, dec, rcp, inp, blk, ha⟩
    rw [ha]; exact hq
  · intro L m _ _ hq hG _
    exact AC.slowBelow_acCall hq _ hG _
  · intro L B _ _ hq hG _
    exact AC.slowBelow_onBlock hq _ hG B
  · intro L a _ _ hq _
    exact hq
  · intro L t _ _ hq hG
    exact AC.slowBelow_acCall hq _ hG _
  · intro L _ _ _ _ hq
    exact hq

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The slow-lock bound at a cut.** When every tick and delivery of node `v` before cut `i`
is before `ts(lo + 1) + 2Δ`, every slow lock of `v` at the cut has slot below `lo`. -/
theorem slowBelow_atCut (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    {i : Nat} (hi : i ≤ r.2.events.length) (lo : Nat)
    (hT : ∀ j < i, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (lo + 1 : Nat) + 2 * r.1.ΔAC) :
    AC.SlowBelow (sp := params (Reads.atCut r v i)) lo (Reads.atCut r v i).node.ac := by
  refine (nodeLiftOn_atCut r (slowBelow_lift _ lo) v i fun j hj e he hn hp => ?_).1
  have hG := hT j hj e he hn hp
  refine ⟨hG, lt_of_le_of_lt ?_ hG⟩
  have hjl : j < r.2.events.length := lt_of_lt_of_le hj hi
  have hcut : r.2.cutTime (j + 1) = e.time := by simp only [Run.cutTime, he]
  have hle : r.2.cutTime j ≤ e.time := hcut ▸
    ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono j (j + 1) (by omega) hjl
  exact (key_time_queuedHeads r hv v hjl.le).2.2.1.trans hle

end Family

end Consensus.EpbsGoldilocks

end
