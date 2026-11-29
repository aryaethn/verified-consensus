module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC

public section

/-! # Goldilocks Healing: the committee facts at a constant honest set

The static healing premises (`HSShared`, `ResetPremises`, `ResetPremisesUpTo`) carry the committee
facts of a slot dictionary `K` in the form the growing proofs use,
`Compose.Growing.CommitteeFacts tr (fun _ => H) K`, and CS2 for the slots after the slot of `ḡ`
(`twoK`). This module reads them at the constant honest set:

* `committeeP_of_facts`: P over the AC projection;
* `mayVote_iff_of_facts`: an honest node may vote in exactly its committees' slots (the gate);
* `cs2_of_twoK`: CS2 against `committeeSize`. -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {tr : GoldilocksTrace sp} {K : AC.CommitteeDict sp.n} {H : Set (Fin sp.n)}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **P** over the AC projection, from the committee facts. -/
theorem committeeP_of_facts (hK : Compose.Growing.CommitteeFacts tr (fun _ => H) K)
    (hrun : GoldilocksRun proposer dg H tr ini) : AC.CommitteeP K tr.projAC H :=
  ⟨fun y hy i s v hv => hK.hP.1 (tr.time i) y hy i
      (fun _ hk => hrun.time_mono hk.le) s v hv,
    fun y hy i ℓ A hpt s v hv => hK.hP.2 y i ℓ A hy hpt s v hv⟩

/-- **The gate**: an honest node may vote in slot `s`, at every cut, iff it is in the slot-`s`
committee. -/
private theorem mayVote_iff_of_facts (hK : Compose.Growing.CommitteeFacts tr (fun _ => H) K)
    (hrun : GoldilocksRun proposer dg H tr ini) {y : Fin sp.n} (hy : y ∈ H) (i s : Nat) :
    (tr.state y i).ac.mayVote s = true ↔ y ∈ K.committee s :=
  hK.hGate (tr.time i) (hrun.time_nonneg i) y hy i (fun _ hk => hrun.time_mono hk.le) s

/-- **CS2** against `committeeSize`, at a slot after the slot of `ḡ`. -/
theorem cs2_of_twoK (hK : Compose.Growing.CommitteeFacts tr (fun _ => H) K) {g : Time}
    (htwo : ∀ s : Nat, sp.slot (gbar g) + 1 ≤ s →
      2 * (K.committee s ∩ Hᶜ).ncard < (K.committee s).ncard)
    {s : Nat} (hs : sp.slot (gbar g) + 1 ≤ s) :
    2 * (K.committee s ∩ Hᶜ).ncard < sp.committeeSize :=
  hK.hsize s ▸ htwo s hs

/-- **A cast is by a member of its slot's committee** (the gate at the cast). -/
theorem mem_committee_of_castAt (hK : Compose.Growing.CommitteeFacts tr (fun _ => H) K)
    (hrun : GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) : y ∈ K.committee e.msg.slot := by
  have h := AC.mayVote_of_castAt (Compose.goldilocks_ac_projection_from hrun hnc).localRun hy hc
  rw [Compose.projAC_state hrun.toLocalRun hy i] at h
  exact (mayVote_iff_of_facts hK hrun hy i _).1 h

/-- **A vote is by a member of its slot's committee**. -/
theorem mem_committee_of_voteAt (hK : Compose.Growing.CommitteeFacts tr (fun _ => H) K)
    (hrun : GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {e : AC.Em sp (List (FG.Att sp.n))} (hv : AC.VoteAt tr.projAC y i e) :
    y ∈ K.committee e.msg.slot := by
  obtain ⟨ℓ, hc, he⟩ := hv
  exact mem_committee_of_castAt hK hrun hnc hy ⟨hc, he⟩

/-- Two members of a committee of at most one member are equal. -/
theorem eq_of_mem_committee (hK : Compose.Growing.CommitteeFacts tr (fun _ => H) K) {s : Nat}
    (h1 : sp.committeeSize ≤ 1) {u v : Fin sp.n} (hu : u ∈ K.committee s)
    (hv : v ∈ K.committee s) : u = v :=
  (Set.ncard_le_one (Set.toFinite _)).1 ((hK.hsize s).le.trans h1) u hu v hv

/-- A committee with a member is not empty, so `committeeSize` is positive. -/
theorem committeeSize_pos_of_mem (hK : Compose.Growing.CommitteeFacts tr (fun _ => H) K)
    {s : Nat} {u : Fin sp.n} (hu : u ∈ K.committee s) : 0 < sp.committeeSize :=
  hK.hsize s ▸ (Set.ncard_pos (Set.toFinite _)).2 ⟨u, hu⟩

/-- `committeeSize` is positive: CS2 at the slot after the slot of `ḡ` leaves a member. -/
private theorem committeeSize_pos_of_twoK (hK : Compose.Growing.CommitteeFacts tr (fun _ => H) K)
    {g : Time} (htwo : ∀ s : Nat, sp.slot (gbar g) + 1 ≤ s →
      2 * (K.committee s ∩ Hᶜ).ncard < (K.committee s).ncard) : 0 < sp.committeeSize := by
  have := cs2_of_twoK hK htwo (le_refl (sp.slot (gbar g) + 1))
  omega

/-- A slot that starts at or after `c_z` is after the slot of `ḡ`. -/
theorem slot_gbar_lt_of_cutZ_le {g : Time} {j : Nat} (h : cutZ sp.toParams g ≤ sp.ts j) :
    sp.slot (gbar g) + 1 ≤ j := by
  rw [cutZ_eq sp g] at h
  have := (AC.ts_le_iff sp).1 h
  omega

namespace ResetPremisesUpTo

variable {g ΔF a b : Time} (hp : ResetPremisesUpTo tr H K proposer dg g ΔF a b)
include hp

/-- P over the AC projection. -/
theorem hP : AC.CommitteeP K tr.projAC H := committeeP_of_facts hp.committee hp.run

/-- Every slot committee has `committeeSize` members. -/
theorem hsize (s : Nat) : (K.committee s).ncard = sp.committeeSize := hp.committee.hsize s

/-- CS2 against `committeeSize`, at a slot after the slot of `ḡ`. -/
theorem cs2 {s : Nat} (hs : sp.slot (gbar g) + 1 ≤ s) :
    2 * (K.committee s ∩ Hᶜ).ncard < sp.committeeSize := cs2_of_twoK hp.committee hp.twoK hs

/-- The gate. -/
theorem mayVote_iff {y : Fin sp.n} (hy : y ∈ H) (i s : Nat) :
    (tr.state y i).ac.mayVote s = true ↔ y ∈ K.committee s :=
  mayVote_iff_of_facts hp.committee hp.run hy i s

/-- `committeeSize` is positive. -/
theorem committee_pos : 0 < sp.committeeSize := committeeSize_pos_of_twoK hp.committee hp.twoK

end ResetPremisesUpTo

namespace ResetPremises

variable {g ΔF a : Time} (hp : ResetPremises tr H K proposer dg g ΔF a)
include hp

/-- P over the AC projection. -/
theorem hP : AC.CommitteeP K tr.projAC H := committeeP_of_facts hp.committee hp.run

/-- Every slot committee has `committeeSize` members. -/
theorem hsize (s : Nat) : (K.committee s).ncard = sp.committeeSize := hp.committee.hsize s

/-- CS2 against `committeeSize`, at a slot after the slot of `ḡ`. -/
theorem cs2 {s : Nat} (hs : sp.slot (gbar g) + 1 ≤ s) :
    2 * (K.committee s ∩ Hᶜ).ncard < sp.committeeSize := cs2_of_twoK hp.committee hp.twoK hs

/-- The gate. -/
theorem mayVote_iff {y : Fin sp.n} (hy : y ∈ H) (i s : Nat) :
    (tr.state y i).ac.mayVote s = true ↔ y ∈ K.committee s :=
  mayVote_iff_of_facts hp.committee hp.run hy i s

/-- `committeeSize` is positive. -/
theorem committee_pos : 0 < sp.committeeSize := committeeSize_pos_of_twoK hp.committee hp.twoK

end ResetPremises

namespace HSShared

variable {g ΔF : Time} (hs : HSShared tr H K dg g ΔF)
include hs

/-- CS2 against `committeeSize`, at a slot after the slot of `ḡ`. -/
theorem cs2 {s : Nat} (hsl : sp.slot (gbar g) + 1 ≤ s) :
    2 * (K.committee s ∩ Hᶜ).ncard < sp.committeeSize := cs2_of_twoK hs.committee hs.twoK hsl

/-- `committeeSize` is positive. -/
theorem committee_pos : 0 < sp.committeeSize := committeeSize_pos_of_twoK hs.committee hs.twoK

/-- Every slot committee has `committeeSize` members. -/
theorem hsize (s : Nat) : (K.committee s).ncard = sp.committeeSize := hs.committee.hsize s

/-- P over the AC projection of a run. -/
theorem hP (hrun : GoldilocksRun proposer dg H tr ini) : AC.CommitteeP K tr.projAC H :=
  committeeP_of_facts hs.committee hrun

/-- The gate. -/
theorem mayVote_iff (hrun : GoldilocksRun proposer dg H tr ini) {y : Fin sp.n} (hy : y ∈ H)
    (i s : Nat) : (tr.state y i).ac.mayVote s = true ↔ y ∈ K.committee s :=
  mayVote_iff_of_facts hs.committee hrun hy i s

end HSShared

end Consensus.Goldilocks.Healing

end
