module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusParts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput

/-! # The cover of a carried status (`StatusCoverInput`, after the first successor)

A later honest cast `c` of slot at least two after a FULL or EMPTY source `L` reads the slot
`c.slot − 1` ballots. After the GST the honest seats with one resolved, emitted ballot there are a
strict majority of the read's participants (`HonestViewMajority`, CarryRun.lean). Each such ballot
is of a slot after `L`'s, above `L`'s beacon (the beacon carry) and emitted before `c`, so it
extends `L.target` (the prior carry); in the cast frame it does too, since the frame is an erased
store frame holding `L`'s beacon and the ballot's target. These seats are a cover with no
equivocator (`chooseStatus_of_carried_cover`). The first successor, `c.slot = L.slot + 1`, reads
`L`'s own slot, where not every honest ballot extends `L.target`; it is the named input
`StatusFirstCover`. Stock has no statuses and no analogue of the cover. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Honest refined ancestry moves into an erased store frame of honest blocks** holding both
ends: every block on the honest path lies between them, hence in the store above its root. -/
theorem frame_extends_of_runExtends
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r)) {v : V}
    {j : Nat}
    {st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload)
    (hsub : st.tree ⊆ HonestBlocks r) {x y : Node}
    (hx : ∃ X ∈ (eraseFrame st.toFrame).tree, X.root = x.root)
    (hy : ∃ Y ∈ (eraseFrame st.toFrame).tree, Y.root = y.root) (h : RunExtends r x y) :
    Extends (eraseFrame st.toFrame) x y := by
  obtain ⟨F0, -, h⟩ := runExtends_iff.mp h
  obtain ⟨_, ⟨X₀, ⟨hX₀, hFX₀⟩, rfl⟩, hX₀r⟩ := hx
  obtain ⟨_, ⟨Y₀, ⟨hY₀, -⟩, rfl⟩, hY₀r⟩ := hy
  let Φ : Frame (Fintype.card V) := ⟨HonestBlocks r, F0, ∅⟩
  -- a block between the ends is in the frame
  have between : ∀ Z ∈ HonestBlocks r, ∀ i k, Extends Φ x ⟨Z.root, i⟩ →
      Extends Φ ⟨Z.root, k⟩ y → eraseBlock Z ∈ (eraseFrame st.toFrame).tree := by
    intro Z hZ i k hxZ hZy
    obtain ⟨Y', hY', hY'r, hZY'⟩ := anc_of_extends (Φ := Φ) hinj hZ hZy
    obtain rfl : Y' = Y₀ := hinj hY' (hsub hY₀) (hY'r.trans hY₀r.symm)
    have hZst := reachable_anc_of_honest_anc hinj hr hsub hZY' hY₀
    have hZin : Z ∈ st.tree := by
      rcases hZst.cases_head with he | ⟨W, hW, -⟩
      · exact he ▸ hY₀
      · exact hW.1
    have hxZ' : Extends Φ ⟨X₀.root, x.status⟩ ⟨Z.root, i⟩ := by
      have hxe : x = ⟨X₀.root, x.status⟩ := by
        cases x; simp only [Node.mk.injEq, and_true]; exact hX₀r.symm
      rw [← hxe]; exact hxZ
    obtain ⟨Z', hZ', hZ'r, hXZ'⟩ := anc_of_extends (Φ := Φ) hinj (hsub hX₀) hxZ'
    obtain rfl : Z = Z' := (hinj hZ' hZ hZ'r).symm
    exact ⟨Z, ⟨hZin, hFX₀.trans (reachable_anc_of_honest_anc hinj hr hsub hXZ' hZin)⟩, rfl⟩
  suffices ∀ w, Extends Φ x w → Extends Φ w y → Extends (eraseFrame st.toFrame) x w from
    this y h .refl
  intro w hxw hwy
  induction hxw with
  | refl => exact .refl
  | @tail w₁ w₂ hxw₁ he ih =>
    have hw₁y : Extends Φ w₁ y := Relation.ReflTransGen.head he hwy
    refine (ih hw₁y).tail ?_
    obtain ⟨A, hA, hAr, he'⟩ := he
    have hAe : eraseBlock A ∈ (eraseFrame st.toFrame).tree :=
      between A hA w₁.status w₁.status (by rw [hAr]; exact hxw₁) (by rw [hAr]; exact hw₁y)
    rcases he' with he' | ⟨hp, C, hC, hCr, hbind⟩
    · exact ⟨eraseBlock A, hAe, hAr, Or.inl he'⟩
    · have hCe : eraseBlock C ∈ (eraseFrame st.toFrame).tree :=
        between C hC w₂.status w₂.status
          (by rw [hCr]; exact hxw₁.tail ⟨A, hA, hAr, Or.inr ⟨hp, C, hC, hCr, hbind⟩⟩)
          (by rw [hCr]; exact hwy)
      exact ⟨eraseBlock A, hAe, hAr, Or.inr ⟨hp, eraseBlock C, hCe, hCr, hbind⟩⟩

/-- The walk records a voter tally of the previous slot with its beacon votes. -/
theorem walk_head_fields {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) :
    ∃ q', (AC.walk sp A Φ t false).1.tallies.head? = some q' ∧
      q'.heads = AC.views sp A Φ t false ∧ q'.slot = sp.slot t - 1 ∧ q'.kind = .voter := by
  unfold AC.walk
  exact ⟨_, rfl, rfl, rfl, by simp⟩

/-- **Named input: the cover at the first successor.** As `StatusCoverInput`, for the casts of
the slot right after the source's: they read the source's own slot. -/
def StatusFirstCover (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → c.slot = L.slot + 1 → BallotAbove r L.target.root c →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
        (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
          Extends q.frame L.target v.target) ∧
        K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
          2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩

theorem statusFirstCover_iff {Q : Lock → Nat → Prop} {z : Time} : StatusFirstCover r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → c.slot = L.slot + 1 → BallotAbove r L.target.root c →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
          (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
            Extends q.frame L.target v.target) ∧
          K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
            2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩ := Iff.rfl

/-- **Named input: a majority of unique supporters at the first successor**, the form of
`regularMajority_successor_cover` (SlowCarry.lean) at the status target: for a cast of the slot
right after the source's, a set of signers, more than half the participants of the cast's view,
each with a unique held ballot in the view's support above `L.target` in the cast frame. -/
def StatusFirstMajority (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) :
    Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → c.slot = L.slot + 1 → BallotAbove r L.target.root c →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      ∃ S : Finset (Fin (Fintype.card V)), q.heads.participants.card < 2 * S.card ∧
        ∀ k ∈ S, ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
          Extends q.frame L.target a.target ∧ ∀ b ∈ q.heads.held, b.signer = k → b = a

theorem statusFirstMajority_iff {Q : Lock → Nat → Prop} {z : Time} :
    StatusFirstMajority r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → c.slot = L.slot + 1 → BallotAbove r L.target.root c →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        ∃ S : Finset (Fin (Fintype.card V)), q.heads.participants.card < 2 * S.card ∧
          ∀ k ∈ S, ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
            Extends q.frame L.target a.target ∧ ∀ b ∈ q.heads.held, b.signer = k → b = a :=
  Iff.rfl

/-- **The first cover from a majority of unique supporters**: the participants serve as `K`, and
no supporter equivocates. -/
theorem statusFirstCover_of_majority {Q : Lock → Nat → Prop} {z : Time}
    (h : StatusFirstMajority r Q z) : StatusFirstCover r Q z := by
  rw [statusFirstCover_iff]
  intro L n hL hst c j hc hjz h1 hab q hq hqe hBf
  obtain ⟨S, hS, hSm⟩ := statusFirstMajority_iff.mp h L n hL hst c j hc hjz h1 hab q hq hqe hBf
  refine Or.inl ⟨S, q.heads.participants, fun k hk => ?_, fun _ h => h, fun k hk => ?_, ?_⟩
  · obtain ⟨a, ha, rfl, -⟩ := hSm k hk
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  · obtain ⟨a, ha, hak, has, hext, -⟩ := hSm k hk
    exact Or.inr ⟨a, ha, hak, has, hext⟩
  · have hnone : (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card) =
        ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun k hk hlt => ?_
      obtain ⟨a, -, -, -, -, huniq⟩ := hSm k hk
      have : (q.heads.held.filter fun v => v.signer = k).card ≤ 1 :=
        Finset.card_le_one.mpr fun b hb b' hb' =>
          (huniq b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).trans
            (huniq b' (Finset.mem_filter.mp hb').1 (Finset.mem_filter.mp hb').2).symm
      omega
    rw [hnone, Finset.card_empty, Nat.add_zero]
    exact hS

/-- **Named input: the first-successor cover in count form**, the form of Joint's
`CastVoterCover` at the status target: a set of participants of the cast's view, each
equivocating or holding a supporting ballot above `L.target` in the cast frame, outnumbering the
participants outside it or equivocating. It allows equivocators in the cover (an optimistic
quorum's faulty members), which `StatusFirstMajority` does not. -/
def StatusFirstCount (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → c.slot = L.slot + 1 → BallotAbove r L.target.root c →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      (∃ S : Finset (Fin (Fintype.card V)),
        (∀ k ∈ S, k ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun v => v.signer = k).card ∨
            ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
              Extends q.frame L.target a.target)) ∧
        (q.heads.participants.filter fun k =>
          k ∉ S ∨ 1 < (q.heads.held.filter fun v => v.signer = k).card).card < S.card) ∨
        RunExtends r L.target ⟨q.frame.F.root, .pending⟩

theorem statusFirstCount_iff {Q : Lock → Nat → Prop} {z : Time} : StatusFirstCount r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → c.slot = L.slot + 1 → BallotAbove r L.target.root c →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        (∃ S : Finset (Fin (Fintype.card V)),
          (∀ k ∈ S, k ∈ q.heads.participants ∧
            (1 < (q.heads.held.filter fun v => v.signer = k).card ∨
              ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
                Extends q.frame L.target a.target)) ∧
          (q.heads.participants.filter fun k =>
            k ∉ S ∨ 1 < (q.heads.held.filter fun v => v.signer = k).card).card < S.card) ∨
          RunExtends r L.target ⟨q.frame.F.root, .pending⟩ :=
  Iff.rfl

/-- The count margin: a cover `S` of participants `P` outnumbering the participants outside it
or in `E` bounds `P` and the cover's members in `E` by twice the cover. -/
theorem count_margin {n : Nat} (P S : Finset (Fin n)) (E : Fin n → Prop) [DecidablePred E]
    (h : (P.filter fun k => k ∉ S ∨ E k).card < S.card) :
    P.card + (S.filter E).card < 2 * S.card := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := P) (fun k => k ∉ S ∨ E k)
  have h3 := Finset.card_filter_add_card_filter_not (s := S) E
  have h2 : (P.filter fun k => ¬ (k ∉ S ∨ E k)) ⊆ S.filter fun k => ¬ E k := by
    intro k hk
    obtain ⟨-, hk⟩ := Finset.mem_filter.mp hk
    simp only [not_or, not_not] at hk
    exact Finset.mem_filter.mpr hk
  have := Finset.card_le_card h2
  omega

/-- **The first cover from the count form**: with the participants as `K`, the participants
outside the cover or equivocating, plus the cover, bound the participants and the cover's
equivocators. -/
theorem statusFirstCover_of_count {Q : Lock → Nat → Prop} {z : Time}
    (h : StatusFirstCount r Q z) : StatusFirstCover r Q z := by
  rw [statusFirstCover_iff]
  intro L n hL hst c j hc hjz h1 hab q hq hqe hBf
  rcases statusFirstCount_iff.mp h L n hL hst c j hc hjz h1 hab q hq hqe hBf with
    ⟨S, hSm, hS⟩ | hfin
  · exact Or.inl ⟨S, q.heads.participants, fun k hk => (hSm k hk).1, fun _ h => h,
      fun k hk => (hSm k hk).2, count_margin _ _ _ hS⟩
  · exact Or.inr hfin

/-- **The cover from the honest majority of the cast's view.** After the first successor, the
honest seats of `HonestViewMajority` cover the source's status: each one's ballot is above the
source's beacon (`hBA`, the beacon carry) and emitted before the cast, so extends the source
(prior carry), in the cast frame too (`frame_extends_of_runExtends`); none equivocates. -/
theorem statusCoverInput_of_views_by (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} {g z : Time}
    (hM : HonestViewMajority r g z)
    (hFirst : StatusFirstCover r Q z) (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b)
    (hFB : ∀ L n, Q L n → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
      L.slot + 1 < c.slot → ∀ a j', EmittedAt r a j' → a.slot = c.slot - 1 →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key c.signer) (j + 1)).node.fg.F B) :
    StatusCoverInput r Q z := by
  classical
  rw [statusCoverInput_iff]
  intro L n hL hst c j hc hjz hlt hab hprior q hq hqe hBf
  by_cases h1 : c.slot = L.slot + 1
  · exact statusFirstCover_iff.mp hFirst L n hL hst c j hc hjz h1 hab q hq hqe hBf
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hv' : r.2.ExecutionValid := hv
  obtain ⟨q₀, hq₀, hq₀e, hhon⟩ := emittedAt_iff.mp hc
  obtain ⟨ev, hev, -⟩ := cast_event r hv hq hqe
  have hi : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hqt := (tally_frame_retained r.2 hv' _ j hi q hq).1
  have hvj : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) :=
    (tally_frame_retained r.2 hv' _ j hi q₀ hq₀).1 ▸ hhon
  obtain ⟨A, hk, hslot, -, -, -, hWI, -⟩ := walkInput_of_head_cast r hv hq hqe
  obtain ⟨q', hq', -, hq's, -⟩ := walk_head_fields A q.frame q.time
  rw [hWI] at hq'
  obtain rfl := (Option.some.inj hq').symm
  have hqs : q.slot = c.slot - 1 := by rw [hslot]; exact hq's
  have hs : L.slot + 1 < c.slot := by omega
  -- the deadline of the read
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hT0 : 0 ≤ r.2.cutTime (j + 1) := by
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hi]
    exact (hv'.in_horizon _ (List.getElem_mem hi)).1
  have hts := (ProtocolBlocks.ts_le_iff_le_slot
    (Family.params (Reads.atCut r (r.2.key c.signer) j)) (hqt ▸ hT0) _).mpr le_rfl
  change 4 * r.1.ΔAC * (((Family.params (Reads.atCut r (r.2.key c.signer) j)).slot q.time : Nat) :
    Int) ≤ q.time at hts
  rw [← hslot, hqt] at hts
  have hz : 4 * r.1.ΔAC * ((c.slot - 1 : Nat) : Int) + 3 * r.1.ΔAC ≤ z := by
    have : ((c.slot - 1 : Nat) : Int) + 1 = (c.slot : Int) := by omega
    nlinarith
  have hg : g ≤ 4 * r.1.ΔAC * ((c.slot - 1 - 1 : Nat) : Int) :=
    (hQg L n hL).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega)) (by linarith))
  obtain ⟨H, hH, hHc, -, hHa⟩ := honestViewMajority_iff.mp hM _ j q (c.slot - 1) hi hvj hq hk hqs
    (by omega) hg hz (hFB L n hL c j hc hjz hs)
    fun a j' ha _ => honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) a j' ha
  obtain ⟨st, hr, -, hsub, hfr⟩ :=
    castFrameStore_iff.mp (castFrameStore_of_run hv) _ j q c hq hqe hvj
  obtain ⟨B, hB, hBr⟩ := hBf
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  refine Or.inl ⟨H, q.heads.participants, hH, fun _ h => h, fun k hk' => ?_, ?_⟩
  · obtain ⟨-, -, a, ha, hak, has, hsup, -, ⟨X, hX, hXr⟩, j', hj', hem⟩ := hHa k hk'
    have htime : r.2.cutTime (j' + 1) ≤ z := (hmono (j' + 1) (j + 1) (by omega) hi).trans hjz
    have hla : L.slot < a.slot := by omega
    have hrun := statusPrior_iff.mp hprior L n hL hst a j' hj' hem htime hla
      (hBA L n hL (hQz L n hL) a j' hem htime hla)
    refine Or.inr ⟨a, ha, hak, hsup, ?_⟩
    rw [hfr] at hB hX ⊢
    exact frame_extends_of_runExtends hinj hr hsub ⟨B, hB, hBr⟩ ⟨X, hX, hXr⟩ hrun
  · have hempty : (H.filter fun i =>
        1 < (q.heads.held.filter fun v => v.signer = i).card) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun k hk' hlt' => ?_
      obtain ⟨-, -, a, -, -, -, -, huniq, -⟩ := hHa k hk'
      have : (q.heads.held.filter fun v => v.signer = k).card ≤ 1 :=
        Finset.card_le_one.mpr fun x hx y hy =>
          (huniq x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2).trans
            (huniq y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2).symm
      omega
    rw [hempty, Finset.card_empty, Nat.add_zero]
    exact hHc

/-- The view cover from finalized ancestry at all queried slots and cuts. -/
theorem statusCoverInput_of_views (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} {g z : Time}
    (hM : HonestViewMajority r g z)
    (hFirst : StatusFirstCover r Q z) (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b)
    (hFB : ∀ L n, Q L n → ∀ v j s, L.slot < s → r.2.point.HonestAt v (r.2.cutTime (j + 1)) →
      ∀ a j', EmittedAt r a j' → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B) :
    StatusCoverInput r Q z := by
  refine statusCoverInput_of_views_by hv hnc hM hFirst hQg hQz hBA ?_
  intro L n hL c j hc _ hs
  obtain ⟨q, hq, -, hh⟩ := emittedAt_iff.mp hc
  have ht := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j
    (emittedAt_lt_length hv hc) q hq).1
  exact hFB L n hL _ j _ (by omega) (ht ▸ hh)

end Consensus.EpbsGoldilocks

end
