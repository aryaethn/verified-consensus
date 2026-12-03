module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family

@[expose] public section

/-! # NetService message row: an early forwarded copy of a faulty HEAD ballot

Node-local steps of the claimed counterexample to `NetService.message` under Healthy. `v` is a
slot-`s` HEAD ballot signed by a faulty C1 member; `ov` is its signed object and `fwd` the unsigned
forwarding wrapper `mk .none (.data .forwarded) [ov]`, exactly what an honest relay of `ov` alone
gossips.

* `fwd_parts`: `process` ingests `ov` before `fwd` (`parts.reverse = [ov, fwd]`).
* At `y` in slot `s − 1` (time `t′`): `y_drops_ov` (`futureSlot`: `ingest` returns `y` unchanged,
  so `ov` is not seen, queued, relayed or passed to the AC) and `y_marks_fwd` (`fwd` is marked
  seen, nothing relayed).
* At `x` in slot `s` (time `τ`): `x_admits_ov` (`ov` is seen, relayed and given to
  `Node.onMessage`); `x_gossip` (with relay `[ov]` the family gossips exactly `fwd`).
* `y_redelivery_ignored`: a second copy of `fwd` at `y` is ignored on the wrapper's `seen` check;
  the inner `ov` is reached only through `process`, which reads `fwd.parts`, so whether `y` is
  served depends on the engine redelivering an object `y` already holds, which the PSync `Held`
  clause does not require. `y_would_admit` is the control: had `ov` itself reached `y` in slot `s`,
  `ingest` would accept it.
* No AC carrier after the HEAD deadline: `tryHead_late` (a HEAD ballot is emitted only up to
  `ts s + Δ`) and `tick_quiet` (a tick emits only at `ts s + Δ` and `ts s + 2Δ`). -/

namespace Consensus.EpbsGoldilocks.Test.G4aRejection.ForwardedEarly

open Goldilocks Model Wire Family

variable {ep : EpbsParams} {p : Model.Public}

/-- The faulty slot-`s` HEAD ballot of signer `f` on target `x`. -/
def v (f : Fin p.n) (s : Nat) (x : Node) : HeadVote p.n := ⟨f, s, x⟩

/-- Its signed object. -/
def ov (f : Fin p.n) (s : Nat) (x : Node) : Object p.n :=
  .mk (.signed f (.c1 s)) (.data (.ac (.head (v f s x)))) []

/-- The unsigned forwarding wrapper of `ov` alone. -/
def fwd (f : Fin p.n) (s : Nat) (x : Node) : Object p.n :=
  .mk .none (.data .forwarded) [ov f s x]

variable (f : Fin p.n) (s : Nat) (x : Node)

theorem fwd_parts : (fwd f s x).parts.reverse = [ov f s x, fwd f s x] := rfl

theorem ov_authentic : authentic (ov f s x) (.head (v f s x)) := rfl

theorem ov_ne_fwd : ov f s x ≠ fwd f s x := fun h => by cases h

/-! ## `y` in slot `s − 1` -/

/-- **`y` drops the inner ballot.** In a slot before `s`, `ingest` returns `y` unchanged. -/
theorem y_drops_ov (L : Local ep p) (ds : List (Item p.n × Nat))
    (hslot : (params L).slot L.time < s) : ingest L (ov f s x) ds = L := by
  have hfs : futureSlot L (ov f s x) := Or.inl ⟨v f s x, rfl, hslot⟩
  unfold ingest
  by_cases h : ov f s x ∈ L.seen
  · simp only [h, ↓reduceIte]
  · simp only [h, hfs, ↓reduceIte]

/-- **`y` marks the wrapper.** `fwd` is unsigned data: it is marked seen and not relayed. -/
theorem y_marks_fwd (L : Local ep p) (ds : List (Item p.n × Nat)) (h : fwd f s x ∉ L.seen) :
    ingest L (fwd f s x) ds = {L with seen := fwd f s x :: L.seen} := by
  have hfs : ¬ futureSlot L (fwd f s x) := by
    rintro (⟨w, hw, -⟩ | ⟨w, hw, -⟩ | ⟨i, hi, -⟩)
    · cases hw
    · cases hw
    · cases hi
  have hmd : ¬ missingDependency L (fwd f s x) := fun ⟨i, hi, _⟩ => by cases hi
  unfold ingest
  simp only [h, hfs, hmd, ↓reduceIte]
  rfl

/-- After both steps of `process` at `y`, `fwd` is held and `ov` is not. -/
theorem y_after (L : Local ep p) (ds : List (Item p.n × Nat))
    (hslot : (params L).slot L.time < s) (h : fwd f s x ∉ L.seen) (h' : ov f s x ∉ L.seen) :
    let U := ingest (ingest L (ov f s x) ds) (fwd f s x) ds
    fwd f s x ∈ U.seen ∧ ov f s x ∉ U.seen ∧ U.relay = L.relay ∧ U.pending = L.pending ∧
      U.node = L.node := by
  simp only
  rw [y_drops_ov f s x L ds hslot, y_marks_fwd f s x L ds h]
  refine ⟨List.mem_cons_self .., fun hm => ?_, rfl, rfl, rfl⟩
  rcases List.mem_cons.1 hm with he | he
  · exact ov_ne_fwd f s x he
  · exact h' he

/-! ## `x` in slot `s` -/

/-- **`x` admits the ballot.** In slot `s` (or later), an unseen `ov` is marked seen and relayed
(it is signed), and the node state is the one `Node.onMessage` returns for `head v` (the AC call:
`receive`, then `optimistic` and `tryHead`). -/
theorem x_admits_ov (L : Local ep p) (ds : List (Item p.n × Nat)) (h : ov f s x ∉ L.seen)
    (hslot : s ≤ (params L).slot L.time) :
    let U := ingest L (ov f s x) ds
    U.seen = ov f s x :: L.seen ∧ U.relay = ov f s x :: L.relay ∧ U.pending = L.pending := by
  have hfs : ¬ futureSlot L (ov f s x) := by
    rintro (⟨w, hw, hl⟩ | ⟨w, hw, -⟩ | ⟨i, hi, -⟩)
    · cases hw; exact absurd hl (by simp [v]; omega)
    · cases hw
    · cases hi
  have hmd : ¬ missingDependency L (ov f s x) := fun ⟨i, hi, _⟩ => by cases hi
  unfold ingest
  simp only [h, hfs, hmd, ↓reduceIte]
  have ha : (ov f s x).auth ≠ .none := fun h => by cases h
  have hm : (ov f s x).msg = .data (.ac (.head (v f s x))) := rfl
  simp only [ha, ↓reduceIte]
  split
  · rename_i m hm'
    rw [hm] at hm'; cases hm'
    simp only [ov_authentic f s x, ↓reduceIte]
    exact ⟨rfl, rfl, rfl⟩
  all_goals (rename_i hm'; rw [hm] at hm'; cases hm')

/-- `transition` leaves the relay. -/
theorem transition_relay (L : Local ep p) (r) : (transition L r).relay = L.relay := rfl

/-- **`x` relays the identical wrapper.** With relay `[ov]` the family's gossip is the single
candidate `(forwarded, [ov])`, which the engine releases unsigned: `fwd`. -/
theorem x_gossip (L : Local ep p) (t : Time) (h : L.relay = [ov f s x]) :
    ((epbsFamily ep p).gossip L t).map (fun mc => (Obj.mk .none mc.1 mc.2 : Object p.n)) =
      [fwd f s x] := by
  simp [epbsFamily, h, fwd]

/-! ## Redelivery and the control -/

/-- A second copy of `fwd` at `y` is ignored on the wrapper. -/
theorem y_redelivery_ignored (L : Local ep p) (ds : List (Item p.n × Nat))
    (h : fwd f s x ∈ L.seen) : ingest L (fwd f s x) ds = L := by
  unfold ingest; simp only [h, ↓reduceIte]

/-- Control: had `ov` itself reached `y` in slot `s`, `y` would accept it. -/
theorem y_would_admit (L : Local ep p) (ds : List (Item p.n × Nat)) (h : ov f s x ∉ L.seen)
    (hslot : s ≤ (params L).slot L.time) :
    ov f s x ∈ (ingest L (ov f s x) ds).seen := by
  rw [(x_admits_ov f s x L ds h hslot).1]
  exact List.mem_cons_self ..

/-! ## No AC HEAD emission after the deadline -/

/-- After `ts s + Δ` the HEAD duty emits nothing. -/
theorem tryHead_late (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (self : Fin sp.n) (h : sp.ts (sp.slot t) + sp.Δ < t) :
    AC.tryHead sp A Φ t self = (A, []) := by
  unfold AC.tryHead
  simp only
  simp only [h, or_true, ↓reduceIte]

/-- A tick off the `Δ` and `2Δ` duties of its slot emits nothing. -/
theorem tick_quiet (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (self : Fin sp.n) (h1 : t ≠ sp.ts (sp.slot t) + sp.Δ)
    (h2 : t ≠ sp.ts (sp.slot t) + 2 * sp.Δ) : (AC.tick sp A Φ t self).2 = [] := by
  unfold AC.tick
  simp only
  split_ifs <;> rfl

end Consensus.EpbsGoldilocks.Test.G4aRejection.ForwardedEarly

end
