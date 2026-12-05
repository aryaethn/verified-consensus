module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain

/-! # Lock expiry within the window

Every lock the AC writes expires at most `k` slots after its own slot: a slow lock at `s + k`, a
fast lock at `fastExpiry ≤ s + k` (`Spec/AC.lean`, `fastExpiry`). Live retargeting and unlock keep
the slot and the expiry. So a lock live at a time of slot `c` has slot at least `c - k`
(`lockExpiry_atCut`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- Every stored lock expires at most `k` slots after its slot. -/
def ExpiryOk (k : Nat) (A : State sp.n) : Prop := ∀ l ∈ A.locks, l.expiry ≤ l.slot + k

theorem expiryOk_iff {k : Nat} : ExpiryOk k A ↔ ∀ l ∈ A.locks, l.expiry ≤ l.slot + k := Iff.rfl

theorem fastExpiry_le (s : Nat) : fastExpiry sp A Φ t s ≤ s + sp.k := by
  unfold fastExpiry
  exact min_le_left _ _

theorem live_expiryOk (hA : ExpiryOk sp.k A) {l : Lock} (hl : l ∈ live sp A Φ t) :
    l.expiry ≤ l.slot + sp.k := by
  obtain ⟨l₀, h₀, -, -, hs, -, he, -, -⟩ := mem_live hl
  rw [hs, he]; exact hA l₀ h₀

theorem unlock_expiryOk (hA : ExpiryOk sp.k A) (V : Declaration sp.n Node) (batch : Nat) :
    ExpiryOk sp.k (unlock sp A Φ t V batch) := by
  intro l hl
  obtain ⟨l₀, h₀, hs, -, he, -, -⟩ := unlock_locks hl
  rw [hs, he]; exact live_expiryOk hA h₀

theorem optimistic_expiryOk (hA : ExpiryOk sp.k A) : ExpiryOk sp.k (optimistic sp A Φ t) := by
  classical
  intro l hl
  unfold optimistic at hl
  dsimp only at hl
  have hA' : ExpiryOk sp.k (if joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ
      then {A with tallies := ⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤, none,
        none, none⟩ :: A.tallies} else A) := by
    split <;> exact hA
  split at hl
  · exact hA' l hl
  · rcases List.mem_cons.mp hl with rfl | hl
    · exact fastExpiry_le _
    · exact live_expiryOk hA' hl

theorem receive_expiryOk (hA : ExpiryOk sp.k A) (m : Message sp.n) :
    ExpiryOk sp.k (receive sp A t m) := by
  unfold ExpiryOk; rw [(receive_locks m).1]; exact hA

theorem tryHead_expiryOk (hA : ExpiryOk sp.k A) (self : Fin sp.n) :
    ExpiryOk sp.k (tryHead sp A Φ t self).1 := by
  intro l hl
  unfold tryHead at hl
  dsimp only at hl
  split at hl
  · exact hA l hl
  have hw := walk_locks (sp := sp) (A := A) (Φ := Φ) (t := t) false false
  generalize walk sp A Φ t false = w at hl hw
  obtain ⟨U, H, d⟩ := w
  simp only [Bool.false_eq_true, ↓reduceIte] at hw
  have hU : ExpiryOk sp.k U := by
    unfold ExpiryOk; rw [hw]; exact unlock_expiryOk hA _ _
  dsimp only at hl
  split at hl
  · exact hA l hl
  split at hl
  · exact hU l hl
  exact optimistic_expiryOk (receive_expiryOk (sp := sp) (t := t)
    (A := {U with voted := sp.slot t, tallies := _}) hU _) l hl

theorem regular_expiryOk (hA : ExpiryOk sp.k A) (s : Nat) :
    ExpiryOk sp.k (regular sp A Φ t s) := by
  classical
  intro l hl
  unfold regular at hl
  dsimp only at hl
  split at hl
  · exact hA l hl
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at hl
        obtain ⟨y, -, rfl⟩ := hl
        exact fastExpiry_le _
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at hl
        obtain ⟨y, -, rfl⟩ := hl
        exact le_rfl
    · exact live_expiryOk hA hl

theorem tick_expiryOk (hA : ExpiryOk sp.k A) (self : Fin sp.n) :
    ExpiryOk sp.k (tick sp A Φ t self).1 := by
  intro l hl
  rcases tick_locks self hl with h | h | ⟨-, -, h⟩
  · exact hA l h
  · exact tryHead_expiryOk hA self l h
  · exact regular_expiryOk hA _ l h

/-- **Every AC call keeps the expiry bound.** -/
theorem step_expiryOk {A : State sp.n} {Φ : Frame sp.n} {t : Time} (hA : ExpiryOk sp.k A)
    (self : Fin sp.n) (call : (epbsAC sp).Call) :
    ExpiryOk sp.k ((epbsAC sp).step self A Φ t call).1 := by
  have hE : ExpiryOk sp.k (eraseState A) := hA
  cases call with
  | tick => exact tick_expiryOk hE self
  | proposal => intro l hl; exact hE l (proposal_locks ▸ hl)
  | toFG => exact hE
  | message m => exact tryHead_expiryOk (optimistic_expiryOk (receive_expiryOk hE m)) self
  | block B =>
    refine tryHead_expiryOk (optimistic_expiryOk ?_) self
    intro l hl
    split at hl
    · exact hE l hl
    · exact hE l hl
  | restart => exact hE

/-- An AC call keeps the node-level bound. -/
theorem expiryOk_acCall {nd : Goldilocks.NodeState (epbsAC sp)} (h : ExpiryOk sp.k nd.ac)
    (self : Fin sp.n) (t : Time) (call : (epbsAC sp).Call) :
    ExpiryOk sp.k (Goldilocks.Node.acCall self nd t call).1.ac :=
  step_expiryOk h self call

/-- A block delivery keeps the node-level bound. -/
theorem expiryOk_onBlock {nd : Goldilocks.NodeState (epbsAC sp)} (h : ExpiryOk sp.k nd.ac)
    (self : Fin sp.n) (t : Time) (B : Beacon sp.n) :
    ExpiryOk sp.k (Goldilocks.Node.onBlock self nd t B).1.ac := by
  unfold Goldilocks.Node.onBlock
  split
  · exact h
  split
  · exact h
  · rename_i fg' _
    exact expiryOk_acCall (nd := {nd with fg := fg'}) h self t _

end AC

namespace Family

open Goldilocks Model Wire

variable {ep : EpbsParams} {p : Public}

/-- **The expiry bound lifts through node events.** -/
theorem lockExpiry_lift (ok : Object p.n → Prop) :
    NodeLift (ep := ep) (p := p) ok
      (fun L => AC.ExpiryOk (sp := params L) (params L).k L.node.ac) := by
  refine ⟨fun k own => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    change l ∈ ([] : List Lock) at hl
    cases hl
  · intro L U _ _ hq _ hn
    rw [hn]; exact hq
  · rintro L U _ _ hq _ _ ⟨tal, dec, rcp, inp, blk, ha⟩
    intro l hl
    rw [ha] at hl
    exact hq l hl
  · intro L m _ _ hq _
    exact AC.expiryOk_acCall hq _ _ _
  · intro L B _ _ hq _
    exact AC.expiryOk_onBlock hq _ _ B
  · intro L a _ _ hq
    exact hq
  · intro L t _ _ hq
    exact AC.expiryOk_acCall hq _ _ _
  · intro L k t _ _ hq
    exact AC.expiryOk_acCall hq _ _ _

/-- **A lock of a node at a cut expires at most `k` slots after its slot.** -/
theorem lockExpiry_atCut {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    (v : V) (i : Nat) :
    ∀ l ∈ (Reads.atCut r v i).node.ac.locks, l.expiry ≤ l.slot + (params (Reads.atCut r v i)).k :=
  (nodeLift_atCut r (lockExpiry_lift _) v i).1

end Family

end Consensus.EpbsGoldilocks

end
