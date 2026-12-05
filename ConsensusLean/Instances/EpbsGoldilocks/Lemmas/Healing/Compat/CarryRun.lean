module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LowFinalized
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Run-level inputs of the carry step

The two branches of the vote-domain disjunction of `LockCarryStep` (stock's `hdomain`,
Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:43), at an honest cast of `a` at event `j`
with the voter's finalized block `F` at cut `j`:
* `P ⪯ F`: the cast is above `P`, since its target extends the cast frame's finalized block,
  which descends from `F` (`ballotAbove_of_le_F`; stock's first branch, FastVotes.lean:83-85);
* `F ⪯ P`: every block above `P` is above `F`, which supplies the ancestry premises of
  `RelayedResolved` and `LineSampled` (`above_F_of_F_le`). -/

namespace Consensus.EpbsGoldilocks

open Family FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A cast above the voter's finalized block.** If `P` is an ancestor, among the honest
blocks, of the finalized block of `a`'s signer at the cut of `a`'s emission, then `a` is above
`P`: its target names a block of the cast frame, which descends from that finalized block. -/
theorem ballotAbove_of_le_F (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (ha : EmittedAt r a j) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hPF : Goldilocks.Anc (HonestBlocks r) P (Reads.atCut r (r.2.key a.signer) j).node.fg.F) :
    BallotAbove r P.root a := by
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  obtain ⟨-, -, -, hfa⟩ := mem_talliesAt hv hq hqa
  obtain ⟨st, hst, hT, hA, -⟩ := frameAbove_iff.mp hfa
  have hF := cast_frame_F_mem r hv hq hqa
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hqa
  obtain ⟨B, hB, hBr⟩ := tryHead_target_root A q.frame q.time self hF e he a hm
  rw [hst] at hB
  obtain ⟨D, ⟨hD, hFD⟩, rfl⟩ := hB
  have hjl := emittedAt_lt_length hv ha
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hsub := store_subset_honestBlocks hv (z := r.2.key a.signer) (k := j + 1) hjl
    (hcut ▸ hqh)
  have hDU := hT D hD
  refine ballotAbove_iff.mpr ⟨P, hP, rfl, D, hsub hDU, hBr, hPF.trans ?_⟩
  exact Goldilocks.Anc.mono hsub (hA.trans (Goldilocks.Anc.mono hT hFD))

/-- **Blocks above `P` are above the voter's finalized block** when it is below `P`. -/
theorem above_F_of_F_le {y : V} {j : Nat} {P : Beacon (Fintype.card V)}
    (hFP : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F P)
    {B : Beacon (Fintype.card V)} (hPB : Goldilocks.Anc (HonestBlocks r) P B) :
    Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B :=
  hFP.trans hPB

/-- **The voter's finalized block is on a high lock's line** (stock's `hdomain`,
Goldilocks/Lemmas/Growing/Healing/Kernel/VoteDomain.lean:33-185, at a cut). Let `P` be held by a
node honest at cut `i` at a state height above the reset height `H`, every honest attestation
above `H` be sourced by a lock of `Q`, and every lock of `Q` at a cut up to `j` be comparable with
`P`. Then the finalized block `F` of every node honest at cut `j` is comparable with `P`:
* if `F`'s store justified above `H`, its justification carries an honest attestation above `H`
  naming `J` (`ProtocolBlocks.J_honest_att`), sourced by a lock on `P`'s line, so `J`, and with it
  `F ⪯ J`, is comparable with `P` (stock's high case, VoteDomain.lean:138-176);
* otherwise `F` is finalized at most at `H`, below `P` by G1.2
  (`ProtocolBlocks.F_anc_of_hj_lt_h_of_safe`; stock's low case, LowFinalized.lean:136). -/
theorem voterFinalized_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop}
    (hA : AttSourcedByLock r Q (resetHeight r g)) {P : Beacon (Fintype.card V)} {x : V}
    {i : Nat} (hi : i ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime i))
    (hPx : P ∈ (Reads.atCut r x i).node.fg.tree)
    (hPh : resetHeight r g < ((Reads.atCut r x i).node.fg.σ P.root).h) {y : V} {j : Nat}
    (hj : j ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime j))
    (hlines : ∀ l n, n ≤ j → Q l n → RootsComparable r l.target.root P.root) :
    Goldilocks.Anc (HonestBlocks r) P (Reads.atCut r y j).node.fg.F ∨
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F P := by
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  have hcoh := heldBlocks_coherent hv hnc
  have hR₁ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  have hR₂ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x i)).1
  have hheld : ∀ (w : V) (k : Nat), (Reads.atCut r w k).node.fg.tree ⊆ HeldBlocks r :=
    fun w k _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, k, h⟩
  have hH₁ := store_subset_honestBlocks hv hj hy
  have hH₂ := store_subset_honestBlocks hv hi hx
  have hFm : (Reads.atCut r y j).node.fg.F ∈ (Reads.atCut r y j).node.fg.tree :=
    (Goldilocks.Store.cache_invariants _ _ _ _ hR₁).1
  -- fewer than `2q − n`, so fewer than `q`, validators are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V :=
      hD.2.2.1.2.1.1
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [hf])
  have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext k
      simp [Hs, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
      Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hV : Hsᶜ.ncard < 2 * (Family.params (Reads.atCut r y j)).toParams.fg.q -
      (Family.params (Reads.atCut r y j)).toParams.n := by
    rw [hc]
    change r.2.point.faultCount r.2.horizon <
      2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
    omega
  have hq : Hsᶜ.ncard < (Family.params (Reads.atCut r y j)).toParams.fg.q := by
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  by_cases hhigh : resetHeight r g + 1 ≤ (Reads.atCut r y j).node.fg.hj
  · -- the justification is honestly attested above `H`, by a lock on `P`'s line
    obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ := ProtocolBlocks.J_honest_att hR₁ hq hhigh
    obtain ⟨j', hj', t, o, hs, ho, hom⟩ := held_att_released hv hn hY ha haH
    obtain ⟨l, hl, T, hT, hTr, L, hL, hLr, hTL⟩ :=
      attSourcedByLock_iff.mp hA j' _ t o hs ho haH a hom hah
    have hJm : (Reads.atCut r y j).node.fg.J ∈ (Reads.atCut r y j).node.fg.tree :=
      (Goldilocks.Store.cache_invariants _ _ _ _ hR₁).2.1
    obtain rfl : T = (Reads.atCut r y j).node.fg.J := hcoh.1 hT (hheld y j hJm) (hTr.trans haT)
    have hJP := comparable_of_anc_comparable hcoh.1 hTL
      (rootsComparable_iff.mp (hlines l (j' + 1) hj' hl) L hL hLr P
        (honestBlocks_subset_held (hH₂ hPx)) rfl)
    have hFJ : Goldilocks.Anc (HeldBlocks r) (Reads.atCut r y j).node.fg.F
        (Reads.atCut r y j).node.fg.J :=
      Goldilocks.Anc.mono (hheld y j) (Goldilocks.Store.cache_invariants _ _ _ _ hR₁).2.2.1
    rcases comparable_of_anc_comparable hcoh.1 hFJ hJP with h | h
    · exact Or.inr (Goldilocks.Anc.mono hH₂ (store_anc_of_held_anc hcoh h hPx))
    · exact Or.inl (Goldilocks.Anc.mono hH₁ (store_anc_of_held_anc hcoh h hFm))
  · -- a low justification: `F` is finalized at most at `H`, below `P` (G1.2)
    refine Or.inr (Goldilocks.Anc.mono hH₂ ?_)
    exact ProtocolBlocks.F_anc_of_hj_lt_h_of_safe hR₁ hR₂ hcoh (hheld y j) (hheld x i) hV
      (fun a b ha hb hav => FGProjection.RunCuts.held_atts_not_slashable r hv (S := HeldBlocks r)
        (fun _ h => h) (let ⟨Y, hY, h⟩ := ha; ⟨Y, hheld y j hY, h⟩)
        (let ⟨Y, hY, h⟩ := hb; ⟨Y, hheld x i hY, h⟩) hav) hPx (by omega)

/-- **`VoterFinalizedOnLine` in a drained run** at the reset height (`voterFinalized_comparable`
at the voter's emission cut). -/
theorem voterFinalizedOnLine_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) (Q : Lock → Nat → Prop) :
    VoterFinalizedOnLine r (resetHeight r g) z Q := by
  refine voterFinalizedOnLine_iff.mpr fun hA l n _ P hP _ hPh a j ha _ _ hlines => ?_
  obtain ⟨x, i, hi, hx, X, hX, hXr, hXh⟩ := highAt_iff.mp hPh
  obtain rfl : X = P := (heldBlocks_coherent hv hnc).1
    (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, i, hX⟩) (honestBlocks_subset_held hP) hXr
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  have hjl := emittedAt_lt_length hv ha
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hy : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime j) := fun hf =>
    hqh (r.2.point.faultyAt_mono (hcut ▸ cutTime_le hv (by omega) hjl) hf)
  exact voterFinalized_comparable hv hnc hD hA hi hx hX hXh hjl.le hy hlines

/-- **An honest regular read of slot `s` counts an honest strict majority of its participants**
(stock's honest-participation count, Goldilocks/Lemmas/Growing/Healing/Clean/ResetSuppliers.lean,
`honest_votes_carry_reset_at`). Let an honest `v` record a regular tally `q` of slot `s ≥ 1` at
event `i`, with the GST `g` at or before `ts(s-1)` and the freeze `ts(s) + 3Δ` within the service
horizon `z`, and let `v`'s finalized block after the read be an ancestor of every honest block
named by an honest slot-`s` HEAD (stock's `hFB`, ResetSuppliers.lean:304-312), and let each such
block be of at most the ballot's slot, the ballot PENDING when equal (`headStamp`'s shape gate,
Spec/AC.lean:104-106; stock targets carry no status). Then a set `H` of `q`'s participants, more
than half of them, each has exactly one held ballot in `q`, of slot `s`, which is in `q`'s
resolved support and was emitted honestly at an event up to `i`. -/
def HonestReadMajority (r : (epbsSystem ep V).Run) (g z : Time) : Prop :=
  ∀ (v : V) (i : Nat) (q : Tally (Fintype.card V)) (s : Nat), i < r.2.events.length →
    r.2.point.HonestAt v (r.2.cutTime (i + 1)) → q ∈ Reads.talliesAt r v i →
    q.kind = .regular → q.slot = s → 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
    4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
    (∀ a j, EmittedAt r a j → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (i + 1)).node.fg.F B) →
    (∀ a j, EmittedAt r a j → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) →
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      ∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
        (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧ ∃ j ≤ i, EmittedAt r a j

theorem honestReadMajority_iff {g z : Time} : HonestReadMajority r g z ↔
    ∀ (v : V) (i : Nat) (q : Tally (Fintype.card V)) (s : Nat), i < r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime (i + 1)) → q ∈ Reads.talliesAt r v i →
      q.kind = .regular → q.slot = s → 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
      (∀ a j, EmittedAt r a j → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (i + 1)).node.fg.F B) →
      (∀ a j, EmittedAt r a j → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) →
      ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
        ∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
          (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧ ∃ j ≤ i, EmittedAt r a j :=
  Iff.rfl

/-- **An honest voter walk's views count an honest strict majority of their participants**: the
voter-tally analogue of `HonestReadMajority`. A voter tally `q` of slot `s` is recorded by a walk
of slot `s + 1` (emitting or not); its heads are the walk's views, the slot-`s` pool frozen at
`ts(s) + 3Δ` merged with declared names. Under the same premises as `HonestReadMajority`, a set
`H` of seats of slot `s`'s committee honest at the horizon, more than half of `q`'s
participants, each has exactly one held ballot in `q`, of slot `s`, supported, whose target root
names a block of `q`'s frame, emitted honestly at an event before `i`. -/
def HonestViewMajority (r : (epbsSystem ep V).Run) (g z : Time) : Prop :=
  ∀ (v : V) (i : Nat) (q : Tally (Fintype.card V)) (s : Nat), i < r.2.events.length →
    r.2.point.HonestAt v (r.2.cutTime (i + 1)) → q ∈ Reads.talliesAt r v i →
    q.kind = .voter → q.slot = s → 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
    4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
    (∀ a j, EmittedAt r a j → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (i + 1)).node.fg.F B) →
    (∀ a j, EmittedAt r a j → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) →
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      (r.2.sel (.c1 s)).card < 2 * H.card ∧
      ∀ k ∈ H, k ∈ r.2.sel (.c1 s) ∧ r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
        ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
          (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧
          (∃ X ∈ q.frame.tree, X.root = a.target.root) ∧ ∃ j < i, EmittedAt r a j

theorem honestViewMajority_iff {g z : Time} : HonestViewMajority r g z ↔
    ∀ (v : V) (i : Nat) (q : Tally (Fintype.card V)) (s : Nat), i < r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime (i + 1)) → q ∈ Reads.talliesAt r v i →
      q.kind = .voter → q.slot = s → 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
      (∀ a j, EmittedAt r a j → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (i + 1)).node.fg.F B) →
      (∀ a j, EmittedAt r a j → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) →
      ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
        (r.2.sel (.c1 s)).card < 2 * H.card ∧
        ∀ k ∈ H, k ∈ r.2.sel (.c1 s) ∧ r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
          ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
            (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧
            (∃ X ∈ q.frame.tree, X.root = a.target.root) ∧ ∃ j < i, EmittedAt r a j :=
  Iff.rfl

/-- **`HonestViewMajority` with the target premises at horizon-honest signers only** (`hFB`
and the target shape for slot-`s` ballots whose signer is honest at the horizon). The proof uses
them only at the honest seats' casts; `HonestViewMajority` follows. -/
def HonestViewMajorityH (r : (epbsSystem ep V).Run) (g z : Time) : Prop :=
  ∀ (v : V) (i : Nat) (q : Tally (Fintype.card V)) (s : Nat), i < r.2.events.length →
    r.2.point.HonestAt v (r.2.cutTime (i + 1)) → q ∈ Reads.talliesAt r v i →
    q.kind = .voter → q.slot = s → 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
    4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
    (∀ a j, EmittedAt r a j → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (i + 1)).node.fg.F B) →
    (∀ a j, EmittedAt r a j → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) →
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      (r.2.sel (.c1 s)).card < 2 * H.card ∧
      ∀ k ∈ H, k ∈ r.2.sel (.c1 s) ∧ r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
        ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
          (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧
          (∃ X ∈ q.frame.tree, X.root = a.target.root) ∧ ∃ j < i, EmittedAt r a j

theorem honestViewMajorityH_iff {g z : Time} : HonestViewMajorityH r g z ↔
    ∀ (v : V) (i : Nat) (q : Tally (Fintype.card V)) (s : Nat), i < r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime (i + 1)) → q ∈ Reads.talliesAt r v i →
      q.kind = .voter → q.slot = s → 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
      (∀ a j, EmittedAt r a j → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
        ∀ B ∈ HonestBlocks r, B.root = a.target.root →
          Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (i + 1)).node.fg.F B) →
      (∀ a j, EmittedAt r a j → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
        ∀ B ∈ HonestBlocks r, B.root = a.target.root →
          B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) →
      ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
        (r.2.sel (.c1 s)).card < 2 * H.card ∧
        ∀ k ∈ H, k ∈ r.2.sel (.c1 s) ∧ r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
          ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
            (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧
            (∃ X ∈ q.frame.tree, X.root = a.target.root) ∧ ∃ j < i, EmittedAt r a j :=
  Iff.rfl

end Consensus.EpbsGoldilocks

end
