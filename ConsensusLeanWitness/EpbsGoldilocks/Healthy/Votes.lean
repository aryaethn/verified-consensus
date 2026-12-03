module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Events

@[expose] public section

/-! # Healthy kit: prompt HEAD votes on HK

`VoteOk` decides, at one event of `v`, everything `PromptHeads` asks of `v`'s HEAD vote: the
event is a send slot of `v` at `u`, it releases an authentic HEAD vote of `v` for slot `s`
whose target passes `tgt`, the event's `j`-th tally is the voter tally that emitted it at `u`
with a PTC declaration passing `pt`, and every node's slot-`s` HEAD view at the end of `tt`
resolves it. `seat_of` turns it into `PromptHeads`' clause for that seat. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

variable {hz : Nat}

/-- The HEAD vote an object carries. -/
def headOf (o : PH.Object) : Option (HeadVote N) := match o.msg with
  | .data (.ac (.head a)) => some a
  | _ => none

theorem headOf_some {o : PH.Object} {a : HeadVote N} (h : headOf o = some a) :
    o.msg = .data (.ac (.head a)) := by
  unfold headOf at h; split at h
  · cases h; assumption
  · cases h

/-- The checks of one prompt HEAD vote of `v`, at event `e` from world `W`. -/
def VoteOk (W : Wd) (e : Ev) (v : VH) (j s : Nat) (u : Time) (tt : Nat) (tgt : Node → Bool)
    (pt : Option (PtcCount N) → Bool) : Prop :=
  sendsB v u e = true ∧ ∃ o ∈ (stepE W e).2, (headOf o).any (fun a => decide (
    o.auth = .signed a.signer (.c1 a.slot) ∧ a.signer.val = v.val ∧ a.slot = s ∧
    tgt a.target = true ∧
    ((talW W e v)[j]?).any (fun q => decide (q.kind = .voter ∧ q.emittedHead = some a ∧
      q.time = u ∧ pt q.ptc = true)) = true ∧
    ∀ w : VH, a ∈ (headViewC (worldH tt w).S.ac ((worldH tt w).S.cc.drop (worldH tt w).S.fi) s
      ⊤).support)) = true

noncomputable instance (W : Wd) (e : Ev) (v : VH) (j s : Nat) (u : Time) (tt : Nat)
    (tgt : Node → Bool) (pt : Option (PtcCount N) → Bool) :
    Decidable (VoteOk W e v j s u tt tgt pt) := by
  unfold VoteOk; infer_instance

theorem opt_any {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) :
    ∃ a, o = some a ∧ f a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- `PromptHeads`' clause for one seat `k`, elaborated generically as `PromptHeads` is, so that
`promptHeads_iff` holds by `Iff.rfl`. -/
def PHk {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams) (r : (epbsSystem ep V).Run)
    (s : Nat) (x : Node) (full : Option (Beacon (Fintype.card V))) (k : Fin (Fintype.card V)) :
    Prop :=
  let t : Time := 4*r.1.ΔAC*s
  ∃ i u o, ∃ a : HeadVote (Fintype.card V), t ≤ u ∧ u ≤ t+r.1.ΔAC ∧
      r.2.SendsAt (r.2.key k) i u ∧ o ∈ r.2.releasesAt i ∧ o.msg = .data (.ac (.head a)) ∧
      Wire.authentic o (.head a) ∧ a.signer = k ∧ a.slot = s ∧
      ∃ q ∈ Reads.talliesAt r (r.2.key k) i, q.kind = .voter ∧ q.emittedHead = some a ∧
        q.time = u ∧ Extends q.frame x a.target ∧
        (∀ b, full = some b → ∃ p, q.ptc = some p ∧ directMajority b p) ∧
        ∀ w, ReadyRead ep r w (t+2*r.1.ΔAC) →
          ∃ z, t ≤ z ∧ z < t+2*r.1.ΔAC ∧
            let L := localAt ep r w z
            a ∈ (L.node.ac.headView (Goldilocks.Node.frame L.node) s ⊤).support

theorem promptHeads_of {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {s : Nat} {x : Node} {full : Option (Beacon (Fintype.card V))}
    (h : ∀ k, PHk ep r s x full k) : PromptHeads ep r s x full := fun k _ _ => h k

/-- `PromptHeads`' clause for the seat of `v`, from `VoteOk` at the event `i`. -/
theorem seat_of (h : HKOkOf hz) (he : EndOkOf hz) {s : Nat} {x : Node} {full : Option Blk}
    {k : Fin (Fintype.card VH)} {v : VH} (hkv : (RHof hz).2.key k = v) {i j tt : Nat} {u : Time}
    {e : Ev}
    {W : Wd}
    {tgt : Node → Bool} {pt : Option (PtcCount N) → Bool}
    (hev : (esOf hz)[i]? = some e) (hW : simW w0 ((esOf hz).take i) = W)
    (hok : VoteOk W e v j s u tt tgt pt)
    (hu : (4 * (RHof hz).1.ΔAC * s : Time) ≤ u ∧ u ≤ 4 * (RHof hz).1.ΔAC * s + (RHof hz).1.ΔAC)
    (htt : (4 * (RHof hz).1.ΔAC * s : Time) ≤ (tt : Time) ∧
      (tt : Time) < 4 * (RHof hz).1.ΔAC * s + 2 * (RHof hz).1.ΔAC)
    (htt19 : tt < hz + 1)
    (hext : ∀ q, (talW W e v)[j]? = some q → ∀ y, tgt y = true → Extends q.frame x y)
    (hpt : ∀ q, (talW W e v)[j]? = some q → pt q.ptc = true →
      ∀ b, full = some b → ∃ p, q.ptc = some p ∧ directMajority b p) :
    PHk epH (RHof hz) s x full k := by
  unfold PHk
  obtain ⟨hs, o, ho, ha⟩ := hok
  obtain ⟨a, hao, hab⟩ := opt_any ha
  simp only [decide_eq_true_eq] at hab
  obtain ⟨hauth, hsig, hslot, htgt, hq, hread⟩ := hab
  obtain ⟨q, hqj, hqb⟩ := opt_any hq
  simp only [decide_eq_true_eq] at hqb
  obtain ⟨hkind, hemit, htime, hptq⟩ := hqb
  have hsig' : a.signer = k := by
    apply Fin.ext; rw [hsig, ← hkv]; rfl
  refine ⟨i, u, o, a, hu.1, hu.2, ?_, ?_, headOf_some hao, ?_, hsig', hslot, q, ?_, hkind, hemit,
    htime, hext q hqj _ htgt, hpt q hqj hptq, fun w _ => ⟨tt, htt.1, htt.2, ?_⟩⟩
  · rw [hkv]; exact sendsAt_of hev hs
  · change o ∈ (runH (esOf hz) hz).releasesAt i
    rw [releasesAt_sim h.1 hev, hW]; exact ho
  · change o.auth = _; rw [hauth]; rfl
  · rw [hkv, talliesAt_eq h hev, hW]; exact List.mem_of_getElem? hqj
  · dsimp only
    have hok' := (good_worldH h htt19 w).ok
    rw [localAt_eq h he htt19, hok'.frame_loc, loc_ac]
    erw [headView_eq]
    exact hread w

end Consensus.EpbsGoldilocks.Healthy

end
