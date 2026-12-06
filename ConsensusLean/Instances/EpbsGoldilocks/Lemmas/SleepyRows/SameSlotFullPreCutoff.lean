module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LiveStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ArmedLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock

/-! # A same-slot FULL record before the slot's support cutoff

The pre-cutoff case of `SameSlotFullCover`: the reader's clock at the read cut is before
`ts(s) + 2Δ`. The record `c = ⟨X, FULL⟩` was selected optimistically before the reader held its
payload sample, so the selection's lock may have been clipped below `c`. At the first call whose
received state makes `c` ready (a message call: no other call adds envelopes or samples), the
optimistic step selects again at or above `c` and pushes a fast lock of the slot, which the HEAD
attempt keeps since `c` is now in the walk domain; later calls keep it (adv6 §43a). -/

public section

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

private theorem optimistic_observations (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (optimistic sp A Φ t).observations = A.observations := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem tryHead_observations (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (i : Fin sp.n) : (tryHead sp A Φ t i).1.observations = A.observations := by
  unfold tryHead
  dsimp only
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.observations = A.observations := by
    rw [← show (walk sp A Φ t false).1.observations = A.observations from rfl, hw]
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  exact (optimistic_observations ..).trans hU

private theorem tick_observations (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (tick sp A Φ t i).1.observations = A.observations := by
  unfold tick
  dsimp only
  split
  · rfl
  split
  · exact tryHead_observations ..
  split
  · have hU : (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)).observations =
        A.observations := by
      split
      · rfl
      · unfold regular record
        dsimp only
        split <;> (try split_ifs) <;> rfl
    generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hU
    split <;> exact hU
  · rfl

/-- **Only a message call adds envelopes or samples**: the call's payload pools are those of its
received state for a message, and of its erased pre-state otherwise. -/
theorem step_payload (self : Fin sp.n) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) :
    let P := ((epbsAC sp).step self A Ψ t c).1
    let U := match c with
      | .message m => receive sp (eraseState A) t m
      | _ => eraseState A
    P.envelopes = U.envelopes ∧ P.observations = U.observations := by
  classical
  cases c with
  | tick =>
    exact ⟨tick_envelopes sp (eraseState A) (eraseFrame Ψ) t self,
      tick_observations (eraseState A) (eraseFrame Ψ) t self⟩
  | proposal =>
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.envelopes = _ ∧
      (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.observations = _
    unfold AC.proposal
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  | toFG => exact ⟨rfl, rfl⟩
  | message m =>
    exact ⟨(tryHead_envelopes ..).trans (optimistic_envelopes ..),
      (tryHead_observations ..).trans (optimistic_observations ..)⟩
  | block B =>
    refine ⟨(tryHead_envelopes ..).trans ((optimistic_envelopes ..).trans ?_),
      (tryHead_observations ..).trans ((optimistic_observations ..).trans ?_)⟩ <;>
      (dsimp only; split <;> rfl)
  | restart => exact ⟨rfl, rfl⟩

/-- **A selection at or above a domain node leaves a fast lock at or above it**: an inbound
optimistic step selecting `y` above `a` pushes a fast lock of the slot on `y`, and the HEAD
attempt that follows keeps it at or above `a` when `a` is in the walk domain. -/
theorem inbound_select_lock (self : Fin sp.n) {A : State sp.n} {Ψ : Frame sp.n} {t : Time}
    (c : (epbsAC sp).Call) (U : State sp.n) {a y : Node}
    (hstep : ((epbsAC sp).step self A Ψ t c).1 =
      (tryHead sp (optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1)
    (hTree : (eraseFrame Ψ).tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame Ψ).tree)
    (hF : (eraseFrame Ψ).F ∈ (eraseFrame Ψ).tree)
    (hFa : Extends (eraseFrame Ψ) ⟨(eraseFrame Ψ).F.root, .pending⟩ a)
    (hdom : domain sp U (eraseFrame Ψ) (eraseFrame Ψ).tree a)
    (hsel : Confirmation.optimisticSelect sp (eraseFrame Ψ) t (joined sp U t)
      (veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some y)
    (hay : Extends (eraseFrame Ψ) a y) :
    ∃ l ∈ ((epbsAC sp).step self A Ψ t c).1.locks, l.fast = true ∧ l.slot = sp.slot t ∧
      sp.slot t + 2 ≤ l.expiry ∧ Extends (eraseFrame Ψ) a l.target := by
  obtain ⟨l₁, hl₁, hy, hf, hs, he⟩ := lockP_optimistic_of_select
    (P := fun l => l.target = y ∧ l.fast = true ∧ l.slot = sp.slot t ∧ sp.slot t + 2 ≤ l.expiry)
    hsel fun e he => ⟨rfl, rfl, rfl, he⟩
  have hdom₁ : domain sp (optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ)
      (eraseFrame Ψ).tree a := by
    obtain ⟨hh, hsm⟩ := optimistic_holds (Φ := eraseFrame Ψ) (t := t) U
    unfold domain at hdom ⊢
    rw [hh, hsm]
    exact hdom
  obtain ⟨x, hax, hx⟩ := tryHead_keeps_armed_lock (t := t) hTree hRoot hF hFa hdom₁ hl₁
    (by omega) (hy ▸ hay) (fun h => absurd h (by omega)) self
  rw [hstep]
  exact ⟨{l₁ with target := x}, hx, hf, hs, he, hax⟩

end AC

end Consensus.EpbsGoldilocks

end
