module
public import ConsensusLeanTest.EpbsGoldilocks.G4bRejection.Kit

@[expose] public section

/-! # G4(a) liveness: a late sample orphans a FULL-binding honest proposal

AC-level obstruction; full-run counterexample open. The AC-level regression for the M3 plan's
§2.4 sample-timeliness check. `X` (root 1, slot 1, digest
7) is a faulty self-build; its slot-1 C1 votes are honest origin votes on `(X, PENDING)`. The
honest slot-2 proposal `C` (root 2) binds `X` FULL. A faulty PTC majority says YES on `X`, and the
faulty builder gives the envelope and a sample to the slot-2 proposer only, just before its tick.

* `proposer_binds_full`: origin votes count for neither status, so the next-slot split of `X` is
  the tie broken by the PTC majority: the proposer walk returns `(X, FULL)`, and `C` binds FULL.
* `service_allows_late_sample`: the voters receive the envelope only through the proposer's
  relay or `C`'s parts, by `ts + Δ − 1`. When availability started at least Δ earlier, `ServiceR`
  owes their sample only strictly before `e₀ + Δ = ts + 2Δ − 1`, so for `Δ ≥ 2` a sample at
  `ts + Δ` is served but misses the vote deadline (`tryHead` reads samples `< ts + Δ`).
  `service_timely_at_unit_delay` is the control: at `Δ = 1` every served sample is in time.
* `voter_retreats`: without the sample, `(X, FULL)` is outside the voter's domain (and `C` is held
  back as a missing dependency); the walk returns `(X, EMPTY)` and the ballot names `(X, EMPTY)`,
  which `C` does not extend.
* `next_split_orphans`: with the honest slot-2 ballots on `(X, EMPTY)`, the slot-3 split of `X`
  takes EMPTY and the walk stops at `(X, EMPTY)`; `C`, which binds FULL, is off every honest head.

Repeated before every honest proposer by a faulty proposer that is also the builder and the
PTC majority (neither role is bounded by `Healthy`), no honest beacon survives. -/

namespace Consensus.EpbsGoldilocks.Test.G4bRejection.SampleDeadline

open Goldilocks

variable (sp : Goldilocks.AC.ACParams)

/-- Keys: `0` the faulty `f`; `1` and `2` honest; distinct when `sp.n ≥ 3`. -/
def key (i : Nat) : Fin sp.n := ⟨i % sp.n, Nat.mod_lt _ sp.toParams.hn⟩

def f : Fin sp.n := key sp 0

def hdr (s : Nat) (pp : Option Nat) (digest : Nat) : Header sp.n :=
  ⟨pp, ⟨s, f sp, digest, 0⟩, ⟨∅, ∅⟩, ⟨∅, ∅⟩, []⟩

/-- The faulty self-build `X`. -/
def X : Beacon sp.n := ⟨1, some 0, 1, f sp, 0, [], hdr sp 1 none 7⟩

/-- The honest proposal `C`, binding `X` FULL. -/
def C : Beacon sp.n := ⟨2, some 1, 2, key sp 1, 0, [], hdr sp 2 (some 7) 8⟩

/-- Before `C` is admitted. -/
def Φ1 : Frame sp.n := ⟨{X sp}, X sp, {X sp}⟩

/-- At slot 3, with `C`. -/
def Φ2 : Frame sp.n := ⟨{X sp, C sp}, X sp, {X sp, C sp}⟩

/-- An honest slot-1 origin vote. -/
def v1 : HeadVote sp.n := ⟨key sp 2, 1, ⟨1, .pending⟩⟩

/-- An honest slot-2 retreat vote. -/
def u2 : HeadVote sp.n := ⟨key sp 2, 2, ⟨1, .empty⟩⟩

theorem inj2 : Set.InjOn Goldilocks.Block.root (Φ2 sp).tree := by
  rintro A (rfl | rfl) B (rfl | rfl) h <;> first | rfl | cases h

/-- In either frame, the only node below `(X, PENDING)` is itself. -/
theorem anc_pending {Φ : Frame sp.n} (hΦ : ∀ B ∈ Φ.tree, B.root ≠ 0)
    (hX : ∀ B ∈ Φ.tree, B.root = 1 → B = X sp) {x : Node}
    (h : Extends Φ x ⟨1, .pending⟩) : x = ⟨1, .pending⟩ :=
  of_extends_closed (Q := (· = (⟨1, .pending⟩ : Node))) (fun a b he hb => by
    subst hb
    obtain ⟨B, hB, -, he | ⟨-, D, hD, hDb, hBD⟩⟩ := he
    · exact absurd he.2.2 (by simp)
    · obtain rfl := hX D hD hDb
      exact (hΦ B hB (Option.some.inj hBD.1.symm)).elim) h rfl

theorem hΦ1 : ∀ B ∈ (Φ1 sp).tree, B.root ≠ 0 := by rintro _ rfl; simp [X]
theorem hX1 : ∀ B ∈ (Φ1 sp).tree, B.root = 1 → B = X sp := fun _ h _ => h
theorem hΦ2 : ∀ B ∈ (Φ2 sp).tree, B.root ≠ 0 := by rintro _ (rfl | rfl) <;> simp [X, C]
theorem hX2 : ∀ B ∈ (Φ2 sp).tree, B.root = 1 → B = X sp := by
  rintro _ (rfl | rfl) h
  · rfl
  · cases h

/-- **The proposer binds FULL.** -/
theorem proposer_binds_full (a : Node) (heads : Declaration sp.n Node) (ptc : PtcDeclaration sp.n)
    (dom : Node → Prop) (signed : Envelope sp.n → Prop) (fuel : Nat)
    (hF : dom ⟨1, .full⟩) (hHeld : FullHeld signed id (X sp)) (hPtc : directMajority (X sp) ptc) :
    headWalk (Φ1 sp) a 2 heads ptc ⟨{v1 sp}, {v1 sp}⟩ dom signed id fuel (X sp) .pending =
      ⟨1, .full⟩ := by
  classical
  have h0 (st : Status) (hst : st ≠ .pending) :
      (⟨{v1 sp}, {v1 sp}⟩ : Declaration sp.n Node).score (Extends (Φ1 sp) ⟨1, st⟩) true = 0 := by
    rw [score_single rfl (Finset.mem_singleton_self _)]
    exact ite_eq_right fun h => hst (congrArg Node.status (anc_pending sp (hΦ1 sp) (hX1 sp) h))
  have hst : chooseStatus (Φ1 sp) a 2 (X sp) heads ptc dom signed id ⟨{v1 sp}, {v1 sp}⟩ =
      .full := by
    unfold chooseStatus
    rw [ite_eq_right (show ¬ 2 ≤ (X sp).slot by simp [X]),
      ite_eq_left (show 2 = (X sp).slot + 1 by simp [X])]
    dsimp only
    rw [ite_eq_left ⟨hF, hHeld⟩, ite_eq_left (Or.inr (Or.inr ⟨by
      simp only [show (X sp).root = 1 from rfl]; rw [h0 .full (by decide), h0 .empty (by decide)],
      hPtc⟩))]
  cases fuel with
  | zero => rw [headWalk]; simp only [↓reduceIte, hst]; rfl
  | succ k =>
    rw [headWalk]
    dsimp only
    rw [dite_eq_right fun ⟨D, ⟨hD, _, hb, _⟩, _⟩ => by
      rw [show D = X sp from hD] at hb; cases hb.1]
    simp only [↓reduceIte, hst]; rfl

/-- **Served too late.** The voter's envelope arrives at `e₀ = ts + Δ − 1` (the PSync deadline
of the proposer's relay at `ts`), availability started by `e₀ − Δ`; `ServiceR`'s deadline `d`
then admits a sample at `ts + Δ`, which is not before the vote deadline `ts + Δ`. -/
theorem service_allows_late_sample (Δ ts a e₀ : Int) (hΔ : 2 ≤ Δ) (he : e₀ = ts + Δ - 1)
    (ha : a + Δ ≤ e₀) :
    max a e₀ ≤ ts + Δ ∧ ts + Δ < (if e₀ < a + Δ then a + Δ else e₀ + Δ) ∧
      ¬ ts + Δ < ts + Δ := by
  have hlt : ¬ e₀ < a + Δ := by omega
  rw [ite_eq_right hlt]
  exact ⟨max_le (by omega) (by omega), by omega, lt_irrefl _⟩

/-- Control: at `Δ = 1`, with availability and the envelope by `ts`, every sample `ServiceR`
owes arrives before the vote deadline. -/
theorem service_timely_at_unit_delay (ts a e₀ z : Int) (ha : a ≤ ts) (he : e₀ ≤ ts)
    (hz : z < if e₀ < a + 1 then a + 1 else e₀ + 1) : z < ts + 1 := by
  split_ifs at hz <;> omega

/-- **The voter retreats.** Without a sample before the deadline, `(X, FULL)` is outside the
domain; the walk returns `(X, EMPTY)` and the ballot is `(X, EMPTY)`, which `C` does not extend. -/
theorem voter_retreats (a : Node) (heads votes : Declaration sp.n Node) (ptc : PtcDeclaration sp.n)
    (dom : Node → Prop) (signed : Envelope sp.n → Prop) (fuel : Nat)
    (hF : ¬ dom ⟨1, .full⟩) (hE : dom ⟨1, .empty⟩) :
    headWalk (Φ1 sp) a 2 heads ptc votes dom signed id fuel (X sp) .pending = ⟨1, .empty⟩ ∧
    AC.present ⟨1, .empty⟩ false = ⟨1, .empty⟩ ∧
    ¬ Extends (Φ2 sp) ⟨(C sp).root, .pending⟩ ⟨1, .empty⟩ := by
  have hst : chooseStatus (Φ1 sp) a 2 (X sp) heads ptc dom signed id votes = .empty := by
    unfold chooseStatus
    rw [ite_eq_right (show ¬ 2 ≤ (X sp).slot by simp [X]),
      ite_eq_left (show 2 = (X sp).slot + 1 by simp [X])]
    dsimp only
    rw [ite_eq_right fun h => hF h.1, ite_eq_left (show dom ⟨(X sp).root, .empty⟩ from hE)]
  refine ⟨?_, rfl, fun h => ?_⟩
  · cases fuel with
    | zero => rw [headWalk]; simp only [↓reduceIte, hst]; rfl
    | succ k =>
      rw [headWalk]
      dsimp only
      rw [dite_eq_right fun ⟨D, ⟨hD, _, hb, _⟩, _⟩ => by
        rw [show D = X sp from hD] at hb; cases hb.1]
      simp only [↓reduceIte, hst]; rfl
  · have := root_of_extends (R := {1}) (fun B hB D hD _ hp => by
      rcases hB with rfl | rfl <;> rcases hD with rfl | rfl <;> first | rfl | cases hp) h rfl
    simp [C] at this

/-- **The next split orphans `C`.** The honest slot-2 ballots on `(X, EMPTY)` make the slot-3
split of `X` EMPTY, and the walk stops at `(X, EMPTY)`: `C` binds FULL, so it is not a child. -/
theorem next_split_orphans (a : Node) (heads : Declaration sp.n Node) (ptc : PtcDeclaration sp.n)
    (dom : Node → Prop) (signed : Envelope sp.n → Prop) (fuel : Nat) (hE : dom ⟨1, .empty⟩) :
    headWalk (Φ2 sp) a 3 heads ptc ⟨{u2 sp}, {u2 sp}⟩ dom signed id fuel (X sp) .pending =
      ⟨1, .empty⟩ := by
  classical
  have hnot : ¬ Extends (Φ2 sp) ⟨1, .full⟩ ⟨1, .empty⟩ := fun h => by
    have := of_extends_closed (Q := fun x : Node => x = ⟨1, .empty⟩ ∨ x = ⟨1, .pending⟩)
      (fun a b he hb => by
        obtain ⟨B, hB, hBa, he | ⟨hbp, D, hD, hDb, hBD⟩⟩ := he
        · rcases hb with rfl | rfl
          · exact Or.inr (node_eq (hBa.symm.trans he.2.1.symm) he.1)
          · exact absurd he.2.2 (by simp)
        · rcases hb with rfl | rfl
          · cases hbp
          · obtain rfl := hX2 sp D hD hDb
            exact (hΦ2 sp B hB (Option.some.inj hBD.1.symm)).elim) h (Or.inl rfl)
    rcases this with h | h <;> cases h
  have hst : chooseStatus (Φ2 sp) a 3 (X sp) heads ptc dom signed id ⟨{u2 sp}, {u2 sp}⟩ =
      .empty := by
    unfold chooseStatus
    rw [ite_eq_right (show ¬ 3 ≤ (X sp).slot by simp [X]),
      ite_eq_right (show ¬ 3 = (X sp).slot + 1 by simp [X])]
    unfold ForkChoice.olderStatus
    dsimp only
    rw [score_single rfl (Finset.mem_singleton_self _),
      score_single rfl (Finset.mem_singleton_self _)]
    simp only [u2, show (X sp).root = 1 from rfl]
    rw [ite_eq_right hnot, ite_eq_left Relation.ReflTransGen.refl,
      ite_eq_right (fun h => by rcases h.2 with h | h; exacts [h hE, by omega]), ite_eq_left hE]
  cases fuel with
  | zero => rw [headWalk]; simp only [↓reduceIte, hst]; rfl
  | succ k =>
    rw [headWalk]
    dsimp only
    rw [dite_eq_right fun ⟨D, ⟨hD, _, hb, _⟩, _⟩ => by
      simp only [↓reduceIte, hst] at hb
      rcases hD with rfl | rfl
      · cases hb.1
      · exact absurd hb.2.2 (by simp [C, hdr])]
    simp only [↓reduceIte, hst]; rfl

end Consensus.EpbsGoldilocks.Test.G4bRejection.SampleDeadline

end
