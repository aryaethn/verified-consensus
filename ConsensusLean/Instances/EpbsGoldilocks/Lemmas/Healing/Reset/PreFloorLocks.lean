module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.GapCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.AcceptTime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusVote
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastFrameAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The recorded anchor from an older lock in a seeded window -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: a recorded anchor below an unexpired pre-floor cut lock** is comparable
with the family lock's PENDING node in the cast frame. -/
def PreFloorCasterLocks (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time)
    (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩ →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
        ∀ L ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, L.slot < σ →
          a.slot ≤ L.expiry → RunExtends r aq L.target →
          Extends q.frame aq ⟨l.target.root, .pending⟩ ∨
            Extends q.frame ⟨l.target.root, .pending⟩ aq

theorem preFloorCasterLocks_iff {σ : Nat} {z : Time} {Q : Lock → Nat → Prop} :
    PreFloorCasterLocks r σ z Q ↔ ∀ l n, Q l n → ∀ P ∈ HonestBlocks r,
      P.root = l.target.root → ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z →
      l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩ →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
        ∀ L ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, L.slot < σ →
          a.slot ≤ L.expiry → RunExtends r aq L.target →
          Extends q.frame aq ⟨l.target.root, .pending⟩ ∨
            Extends q.frame ⟨l.target.root, .pending⟩ aq := Iff.rfl

/-- **Named input: a recorded anchor from a caster lock below the floor is comparable with the
lock's target** (`PreFloorCasterLocks` at `l.target` instead of its PENDING node). -/
def PreFloorCasterLocksNode (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time)
    (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩ →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
        ∀ L ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, L.slot < σ →
          a.slot ≤ L.expiry → RunExtends r aq L.target →
          Extends q.frame aq l.target ∨ Extends q.frame l.target aq

theorem preFloorCasterLocksNode_iff {σ : Nat} {z : Time} {Q : Lock → Nat → Prop} :
    PreFloorCasterLocksNode r σ z Q ↔ ∀ l n, Q l n → ∀ P ∈ HonestBlocks r,
      P.root = l.target.root → ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z →
      l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩ →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
        ∀ L ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, L.slot < σ →
          a.slot ≤ L.expiry → RunExtends r aq L.target →
          Extends q.frame aq l.target ∨ Extends q.frame l.target aq := Iff.rfl

private theorem run_slot_mono (hI : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root)
    (HonestBlocks r)) {x y : Node} {A B : Beacon (Fintype.card V)}
    (hA : A ∈ HonestBlocks r) (ha : A.root = x.root) (hB : B ∈ HonestBlocks r)
    (hb : B.root = y.root) (h : RunExtends r x y) : A.slot ≤ B.slot := by
  obtain ⟨F, -, h⟩ := runExtends_iff.mp h
  obtain ⟨C, hC, hc, hAC⟩ := slot_le_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hI h hA ha
  obtain rfl := hI hC hB (hc.trans hb.symm)
  exact hAC

private theorem supported_target_slot {n : Nat} {A : State n} {Φ : Frame n} {s : Nat}
    {cut : Goldilocks.AC.ETime} {a : HeadVote n} (ha : a ∈ (A.headView Φ s cut).support) :
    ∃ B ∈ Φ.tree, B.root = a.target.root ∧ B.slot ≤ s := by
  have hmem : a ∈ (A.headView Φ s cut).held ∧ A.headStamp Φ a < cut := Finset.mem_filter.mp ha
  obtain ⟨B, hB, hBr, hBs, -⟩ := (headStamp_lt_iff_parts.mp hmem.2).1
  have hh := hmem.1
  unfold State.headView Pool.read at hh
  dsimp only at hh
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hh
  obtain ⟨⟨b, u⟩, ⟨-, hs, -⟩, rfl⟩ := hh
  exact ⟨B, hB, hBr, hs ▸ hBs⟩

private theorem written_target_slot (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {L : Lock} {n i : Nat} {v : V}
    {q : Tally (Fintype.card V)} {x : Node} (hW : WrittenBy r L n v i q x)
    {A : Beacon (Fintype.card V)} (hA : A ∈ HonestBlocks r) (ha : A.root = L.target.root) :
    A.slot ≤ L.slot := by
  classical
  obtain ⟨-, hi, hvh, hq, hqs, -, hConf, hLx⟩ := writtenBy_iff.mp hW
  have hI := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  obtain ⟨hqt, hRet⟩ := tally_frame_retained r.2 hv v i hi q hq
  have hSub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hi) hvh
  have finish {B : Beacon (Fintype.card V)} {y : Node} (hB : B ∈ q.frame.tree)
      (hr : B.root = y.root) (hs : B.slot ≤ q.slot) (hxy : Extends q.frame x y) :
      A.slot ≤ L.slot := by
    obtain ⟨C, hC, rfl⟩ := hRet hB
    exact (run_slot_mono hI hA ha (hSub hC) hr
      (runExtends_trans hLx (runExtends_of_tally hv hi hvh hq hxy))).trans (hqs ▸ hs)
  rcases Compat.confirms_iff.mp hConf with ⟨hk, hc⟩ | ⟨hk, _, _, hc⟩
  · obtain ⟨S, hSc, -, hSV⟩ := Compat.exists_score_set (D := q.heads) (P := Extends q.frame x)
    have hScore : q.heads.participants.card < 2 * S.card := hSc ▸ (Confirmation.deepest_spec hc).1.2
    obtain ⟨k, hkS⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    obtain ⟨a, -, -, hSup, hxa, -⟩ := hSV k hkS
    obtain ⟨t, s, -, -, -, -, he⟩ := regularTally_native
      (by simpa only [tallyDelta_eq] using (mem_talliesAt_iff hv (y := v) (j := i) (q := q)))
      (eventLog_ac_step r hv) hq hk
    revert finish hSup hxa
    rw [he]
    intro finish hSup hxa
    dsimp only at hSup finish hxa
    obtain ⟨B, hB, hBr, hBs⟩ := supported_target_slot hSup
    exact finish hB hBr hBs hxa
  · unfold Confirmation.optimisticSelect at hc
    dsimp only at hc
    split at hc <;> try contradiction
    obtain ⟨B, hB, -, hBr, -⟩ := (Confirmation.deepest_spec hc).1.1
    obtain ⟨C, hC, hCe⟩ := hRet hB
    have ht : q.time < slotStart r q.slot + 2 * r.1.ΔAC :=
      (AC.optTally_iff.mp (Family.optimistic_event hv v hq hk)).2.1
    have htime : slotStart r C.slot ≤ q.time := by
      rw [hqt]
      rcases held_atCut_source v (i + 1) hC with hgen | ⟨k, hk, hacc⟩
      · have hzero : C.slot = 0 := by rw [hgen]; rfl
        simpa only [slotStart, hzero, Nat.cast_zero, mul_zero, Model.Run.cutTime] using
          cutTime_le hv (Nat.zero_le _) hi
      · exact (slotStart_le_of_accept hv hacc).trans (cutTime_le hv (by omega) hi)
    have hCs : C.slot ≤ q.slot := by
      by_contra! h
      have h' : (q.slot : Int) + 1 ≤ C.slot := by exact_mod_cast h
      have hm := mul_le_mul_of_nonneg_left h'
        (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) r.1.ΔAC_pos.le)
      simp only [slotStart, mul_add, mul_one] at htime ht hm
      linarith only [hm, htime, ht, r.1.ΔAC_pos]
    exact finish hB hBr (hCe.symm ▸ hCs) .refl

private theorem emitted_pending_below_walk {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n}
    (hFt : Φ.F ∈ Φ.tree)
    (hF : Extends Φ ⟨Φ.F.root, .pending⟩ (AC.walk sp A Φ t false).2.1)
    {e : AC.Em sp} (he : e ∈ (AC.tryHead sp A Φ t self).2) {a : HeadVote sp.n}
    (ha : e.msg = .head a) :
    Extends Φ ⟨a.target.root, .pending⟩ (AC.walk sp A Φ t false).2.1 := by
  classical
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  generalize AC.walk sp A Φ t false = w at he hF ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at he hF ⊢
  split at he
  · cases he
  split at he
  · cases he
  obtain rfl := List.mem_singleton.mp he
  cases ha
  have pending {x : Node} (hx : Extends Φ ⟨Φ.F.root, .pending⟩ x)
      (hw : Extends Φ x H) (keep : Bool) :
      Extends Φ ⟨(AC.present x keep).root, .pending⟩ H := by
    have hr : (AC.present x keep).root = x.root := by unfold AC.present; split <;> rfl
    rw [hr]
    have hpx : Extends Φ ⟨x.root, .pending⟩ x := by
      obtain ⟨B, hB, hBr⟩ := root_of_extends ⟨Φ.F, hFt, rfl⟩ hx
      by_cases hp : x.status = .pending
      · cases x; subst_vars; exact .refl
      · exact Relation.ReflTransGen.single ⟨B, hB, hBr, Or.inl ⟨rfl, hBr.symm, hp⟩⟩
    exact hpx.trans hw
  dsimp only
  rw [relabel_root]
  split_ifs with hReady
  · exact pending hF .refl _
  · cases h : Confirmation.deepest Φ _ with
    | none => exact pending .refl hF _
    | some y =>
      exact pending (Confirmation.deepest_spec h).1.1 (Confirmation.deepest_spec h).1.2.1 _

/-- The anchor and seed reach the raw walk tip, even if the emitted vote retreats. The older
lock's writer bounds its target's slot, so the anchor is below the seed. Compare it with each
endpoint below the written lock's counted ballot. -/
private theorem preFloor_comparisons {g b z : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon) (hz : z ≤ slotStart r N + 2 * r.1.ΔAC)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hBs : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B) {l L : Lock} {n j : Nat}
    (hl : WrittenAny r B.slot z l n) {a : HeadVote (Fintype.card V)}
    (ha : EmittedAt r a j) (haj : r.2.cutTime (j + 1) ≤ z) (hlas : l.slot < a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a)
    (hFP : Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩)
    {aq : Node} {dq : Node → Prop} (hqd : q.walkDomain = some (aq, dq))
    (hL : L ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks) (hLs : L.slot < B.slot)
    (haL : RunExtends r aq L.target) :
    (Extends q.frame aq ⟨l.target.root, .pending⟩ ∨
      Extends q.frame ⟨l.target.root, .pending⟩ aq) ∧
    (Extends q.frame aq l.target ∨ Extends q.frame l.target aq) := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have htpos : 0 < 4 * r.1.ΔAC := by positivity
  have hmono {u v : Nat} (h : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) htpos.le
  have hBpos : 1 ≤ B.slot := by
    by_contra! h
    have h0 : B.slot = 0 := by omega
    have hm := hmono hBs
    rw [h0] at hm
    simp only [slotStart, Nat.cast_zero, mul_zero] at hm hg
    linarith only [hg, hm, le_max_right g 0, hΔ]
  have hgB : g ≤ slotStart r (B.slot - 1) := by
    have hstep : slotStart r B.slot = slotStart r (B.slot - 1) + 4 * r.1.ΔAC := by
      conv_lhs => rw [show B.slot = B.slot - 1 + 1 by omega]
      simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith only [hg, hmono hBs, hstep, le_max_left g 0]
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hBpos
  have seed {c : HeadVote (Fintype.card V)} {k : Nat} (hc : EmittedAt r c k)
      (hck : r.2.cutTime (k + 1) ≤ z) (hBc : B.slot ≤ c.slot) :
      RunExtends r ⟨B.root, .pending⟩ c.target := by
    by_cases h : B.slot = c.slot
    · rw [headsTargetProposal_iff.mp hcasts c k hc h.symm]
      exact ⟨B, hBH, .refl⟩
    have hcN : c.slot ≤ N := by
      by_contra! h'
      have h' : (N : Int) + 1 ≤ c.slot := by exact_mod_cast h'
      have hm := mul_le_mul_of_nonneg_left h' htpos.le
      have ht := (emittedAt_time hv hc).1
      simp only [slotStart, mul_add, mul_one] at hz hm
      linarith only [hz, hm, ht, hck, hΔ]
    exact emittedGapBallotsAbove_of_frameWindow hh hnet hb hW hg hNb hB hBs hcasts c k hc
      (by omega) hcN
  have hj := emittedAt_lt_length hv ha
  have hy : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := by
    obtain ⟨p, hp, hpa, hph⟩ := emittedAt_iff.mp ha
    obtain ⟨e, he, het⟩ := cast_event r hv hp hpa
    have ht : r.2.cutTime (j + 1) = p.time := by simp only [Model.Run.cutTime, he]; exact het
    exact ht ▸ hph
  have hB_a := seed ha haj (hl.2.1.trans hlas.le)
  have hF := castFrame_F_mem hv hq hqa
  obtain ⟨A, -, -, -, -, -, hA, -, -, -, -, ⟨self, e, he, hea⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hqa
  let sp := params (Reads.atCut r (r.2.key a.signer) j)
  obtain ⟨-, haq, hw⟩ := walk_head_eq hA hqd
  have har : ∃ C ∈ q.frame.tree, C.root = aq.root := by
    rw [haq]; exact AC.anchor_root (sp := sp) hF
  have h_atip : Extends q.frame aq (AC.walk sp A q.frame q.time false).2.1 := by
    obtain ⟨hm, hr⟩ := AC.beacon_spec (sp := sp) (Φ := q.frame) har
    rw [hw]
    have h := headWalk_extends (Φ := q.frame) aq (sp.slot q.time) q.heads q.heads
      (AC.splitCount sp A q.frame (sp.slot q.time) false) dq A.holds
      q.frame.tree.ncard _ aq.status hm
    rwa [hr] at h
  have hI := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  have hBap : RunExtends r ⟨B.root, .pending⟩ ⟨a.target.root, .pending⟩ := by
    obtain ⟨F, -, h⟩ := runExtends_iff.mp hB_a
    obtain ⟨T, -, hTr, hBT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hI hBH h
    rw [← hTr]
    exact runExtends_pending_of_anc (honestChildBinds hv hnc) hBH hBT .pending
  have hBtip := runExtends_trans hBap
    (runExtends_of_tally hv hj hy hq
      (emitted_pending_below_walk hF (walk_above_castRoot hv hq hqa hA hqd) he hea))
  have hQaB : RunExtends r aq ⟨B.root, .pending⟩ := by
    rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc
      (runExtends_of_tally hv hj hy hq h_atip) hBtip) with h | h
    · exact h
    · exfalso
      have hyj : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime j) :=
        fun hf => hy (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hj) hf)
      obtain ⟨w, k, p, x, hW, -⟩ := lock_writer_atCut hv hj.le hyj hL
      obtain ⟨C, hC, hCr⟩ := (AC.nodeChain_iff.mp
        (Family.nodeChain_atCut r (r.2.key a.signer) j)).2.2.1 L hL
      have hCH := store_subset_honestBlocks hv hj.le hyj hC
      have hcL := written_target_slot hv hnc hW hCH hCr
      exact (not_le_of_gt (hcL.trans_lt hLs))
        (run_slot_mono hI hBH rfl hCH hCr (runExtends_trans h haL))
  have hzb := hz.trans hNb
  have hnet' : NetService r g z := ⟨hnet.deltaF,
    fun x i m hx hm y j hy hc hj hd => hnet.message x i m hx hm y j hy hc (hj.trans hzb) hd,
    fun x i B hx hB y j hy hc hj hd ha => hnet.block x i B hx hB y j hy hc (hj.trans hzb) hd ha,
    fun x i a hx ha y j hy hc hj hd => hnet.signedRow x i a hx ha y j hy hc (hj.trans hzb) hd⟩
  have hzH := hz.trans (hNb.trans hb)
  let _ : Nonempty V := ⟨r.2.key B.proposer⟩
  have hCH := committeeHonestHalf_of_healthy_gst hv hh.2.2 (σ := B.slot)
    (hgB.trans (hmono (Nat.sub_le B.slot 1)))
  obtain ⟨-, c, k, hkn, hc, hcs, hLc, hcAbove, -⟩ :=
    writtenAny_counted hv hnc hnet' hzH hh.2.2 hCH hBpos hgB hl
  have hBc := seed hc ((cutTime_le hv (by omega) hl.2.2.1).trans hl.2.2.2) (hcs ▸ hl.2.1)
  obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hcAbove
  have hPc := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT c.target.status
  rw [hRr, hTr] at hPc
  have hPc' : RunExtends r ⟨l.target.root, .pending⟩ c.target := by
    cases h : c.target
    rw [h] at hPc
    exact hPc
  have hpr : ∃ C ∈ q.frame.tree, C.root = l.target.root :=
    root_of_extends (b := ⟨l.target.root, .pending⟩) ⟨_, hF, rfl⟩ hFP
  have compare {x : Node} (hr : x.root = l.target.root) (hxc : RunExtends r x c.target) :
      Extends q.frame aq x ∨ Extends q.frame x aq := by
    have hxr := hr.symm ▸ hpr
    rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc (runExtends_trans hQaB hBc) hxc)
      with h | h
    · exact Or.inl (runExtends_in_cast hv hnc hq hqa (Nat.succ_le_of_lt hj) hy h har hxr)
    · exact Or.inr (runExtends_in_cast hv hnc hq hqa (Nat.succ_le_of_lt hj) hy h hxr har)
  exact ⟨compare rfl hPc', compare rfl hLc⟩

/-- The pre-floor anchor is comparable with a written lock's PENDING node. -/
theorem preFloorCasterLocks_of_frameWindow {g b z : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon) (hz : z ≤ slotStart r N + 2 * r.1.ΔAC)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hBs : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B) :
    PreFloorCasterLocks r B.slot z (WrittenAny r B.slot z) := by
  rw [preFloorCasterLocks_iff]
  intro l n hl P hP hPr a j ha haj hlas _ _ _ q hq hqa hFP aq dq hqd L hL hLs _ haL
  exact (preFloor_comparisons hh hnet hb hz hW hg hNb hB hBs hcasts hl ha haj hlas
    hq hqa hFP hqd hL hLs haL).1

/-- The same pre-floor anchor is comparable with the written lock's full target node. -/
theorem preFloorCasterLocksNode_of_frameWindow {g b z : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon) (hz : z ≤ slotStart r N + 2 * r.1.ΔAC)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hBs : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B) :
    PreFloorCasterLocksNode r B.slot z (WrittenAny r B.slot z) := by
  rw [preFloorCasterLocksNode_iff]
  intro l n hl P hP hPr a j ha haj hlas _ _ _ q hq hqa hFP aq dq hqd L hL hLs _ haL
  exact (preFloor_comparisons hh hnet hb hz hW hg hNb hB hBs hcasts hl ha haj hlas
    hq hqa hFP hqd hL hLs haL).2

end Consensus.EpbsGoldilocks

end
