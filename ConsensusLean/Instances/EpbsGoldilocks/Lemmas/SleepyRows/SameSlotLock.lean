module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ArmedLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # A reader's own lock above a prefix survives to a later cut

The lock route for a record whose own lock is still stored (the same-slot optimistic case): a
lock written by a logged call of the reader, above a prefix `x`, is retained (its target
possibly shortened, still above `x`; slot, fast flag and expiry unchanged) at every later honest
cut, unless the finalized floor covers `x` first (`floor_or_stored_lock_of_retention`, started
inside the writing event). One call keeps it (`armed_lock_call`) when the call's frame holds `x`
above its floor in the walk's domain, the lock is unexpired at the call, and the call's unlock
batch is not after the lock's slot (`AC.step_keeps_armed_lock` with its batch guard false). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **One AC step keeps an armed lock whose unlock batch is not after the lock's slot.** -/
theorem armed_lock_call {sp : Goldilocks.AC.ACParams} {pre : State sp.n} {Ψ : Frame sp.n}
    {t : Time} {a : Node} {l : Lock} (self : Fin sp.n) (c : (epbsAC sp).Call)
    (hTree : (eraseFrame Ψ).tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame Ψ).tree)
    (hF : (eraseFrame Ψ).F ∈ (eraseFrame Ψ).tree)
    (hFa : Extends (eraseFrame Ψ) ⟨(eraseFrame Ψ).F.root, .pending⟩ a)
    (hDomain : AC.domain sp (eraseState pre) (eraseFrame Ψ) (eraseFrame Ψ).tree a)
    (hl : l ∈ pre.locks) (hExpiry : sp.slot t ≤ l.expiry) (hal : Extends (eraseFrame Ψ) a l.target)
    (hbatch : sp.slot t ≤ l.slot + 1) :
    ∃ x, Extends (eraseFrame Ψ) a x ∧
      {l with target := x} ∈ ((epbsAC sp).step self pre Ψ t c).1.locks :=
  AC.step_keeps_armed_lock self c hTree hRoot hF hFa hDomain hl hExpiry hal
    (fun _ _ hb => absurd hb (by omega))

open Family Goldilocks in
open Classical in
/-- **A lock written by a logged call of the reader is retained at a later honest cut, or the
floor covers the prefix.** The one-call premise is required for every later AC call of the
reader up to the cut, in events whose post-event floor does not cover `x`. -/
theorem written_lock_retained (clean : CleanRun r) {y : V} {j₀ q k : Nat} (hjk : j₀ < k)
    (hk : HonestCut r y k) {x : Node} {seed : Lock}
    {e₀ : LogEntry (params (Reads.atCut r y j₀))} (he₀ : (eventLog r y j₀)[q]? = some e₀)
    (hseed : seed ∈ e₀.acPost.locks) (hx : RunExtends r x seed.target)
    (calls : ∀ j, j₀ ≤ j → j < k →
      ¬ RunExtends r x ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩ →
      ∀ (p : Nat) (e : LogEntry (params (Reads.atCut r y j))), (eventLog r y j)[p]? = some e →
      (j = j₀ → q < p) →
      ∀ ℓ : ACLabel (epbsAC (params (Reads.atCut r y j))), e.cut = .ac ℓ →
      ∀ z, {seed with target := z} ∈ e.acPre.locks → RunExtends r x z →
        ∃ w, {seed with target := w} ∈ e.acPost.locks ∧ Extends (eraseFrame ℓ.frame) x w) :
    RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ ∨
      ∃ z, {seed with target := z} ∈ (Reads.atCut r y k).node.ac.locks ∧ RunExtends r x z := by
  let retained (ls : List Lock) := ∃ z, {seed with target := z} ∈ ls ∧ RunExtends r x z
  have hj₁ := honestCut_of_le clean.1 (Nat.succ_le_of_lt hjk) hk
  -- the writing event
  have first : RunExtends r x ⟨(Reads.atCut r y (j₀ + 1)).node.fg.F.root, .pending⟩ ∨
      retained (Reads.atCut r y (j₀ + 1)).node.ac.locks := by
    by_cases hF : RunExtends r x ⟨(Reads.atCut r y (j₀ + 1)).node.fg.F.root, .pending⟩
    · exact Or.inl hF
    have hlen : q < (eventLog r y j₀).length := (List.getElem?_eq_some_iff.mp he₀).1
    obtain ⟨hend, -⟩ := eventLog_locks_forward (r := r) (y := y) (j := j₀)
      (P := fun p ls => p ≤ q ∨ retained ls) (Or.inl (Nat.zero_le _)) (by
        intro p e he hpre
        rcases Nat.lt_trichotomy p q with hpq | rfl | hpq
        · exact Or.inl hpq
        · rw [he₀] at he
          cases he
          exact Or.inr ⟨seed.target, by simpa using hseed, hx⟩
        · rcases hpre with hpre | ⟨z, hz, hxz⟩
          · omega
          refine Or.inr ?_
          have hm := List.mem_of_getElem? he
          cases hc : e.cut with
          | fg f => rw [eventLog_fg_locks hm hc]; exact ⟨z, hz, hxz⟩
          | ac ℓ =>
            obtain ⟨w, hw, hxw⟩ := calls j₀ le_rfl hjk hF p e he (fun _ => hpq) ℓ hc z hz hxz
            rw [acCall_frame_eq_replay he hc] at hxw
            have hr := reachable_fgBeforeCall (r := r) y j₀ p
            let st := fgBeforeCall r y j₀ p
            have hsub : st.tree ⊆ HonestBlocks r := fun _ h =>
              store_subset_honestBlocks clean.1 hj₁.1 hj₁.2
                ((fgBeforeCall_tree_bounds y j₀ p).2 h)
            have hFr := (Store.cache_invariants _ _ _ _ hr).1
            exact ⟨w, hw, st.F, hsub hFr,
              extends_of_erase (Ψ := st.toFrame) (fun _ h => hsub h.1) hxw⟩)
    rcases hend with h | h
    · omega
    · exact Or.inr h
  rcases first with hF | ⟨z, hz, hxz⟩
  · exact Or.inl (runExtends_trans hF (finalized_pending_runExtends clean.1 clean.2
      (Nat.succ_le_of_lt hjk) hk))
  have h := floor_or_stored_lock_of_retention clean (Nat.succ_le_of_lt hjk) hk
    (seed := {seed with target := z}) hz hxz (fun j hj hjk' hF p e he ℓ hc w hw hxw => by
      simpa using calls j (by omega) hjk' hF p e he (fun h => by omega) ℓ hc w
        (by simpa using hw) hxw)
  simpa using h

end Consensus.EpbsGoldilocks

end
