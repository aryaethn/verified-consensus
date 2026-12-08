module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HonestHead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot

/-! # An honest logged HEAD is an emitted HEAD

The Sleepy prefix kernel states votes as `HonestHeadAt` (an AC call in the event log emits the
HEAD), the joint carry as `EmittedAt` (a tally appended in the event records it). This file proves
the bridge `HonestHeadAt → EmittedAt` (`emittedAt_of_honestHeadAt`), the converse of
`honestHeadAt_of_recorded`: the emitting `tryHead` appends the tally of its walk on top of its
input state, whose tallies extend the call's pre-state tallies (only prepended by receipt,
admission and the optimistic read), so the tally is among the tallies the entry appends. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- The optimistic read only prepends tallies. -/
private theorem optimistic_tallies (S : State sp.n) (Φ : Frame sp.n) (t : Time) :
    ∃ qs, (_root_.Consensus.EpbsGoldilocks.AC.optimistic sp S Φ t).tallies = qs ++ S.tallies := by
  classical
  unfold _root_.Consensus.EpbsGoldilocks.AC.optimistic _root_.Consensus.EpbsGoldilocks.AC.record
  dsimp only
  split_ifs <;> split <;> (try split_ifs) <;> first | exact ⟨[], rfl⟩ | exact ⟨[_], rfl⟩

/-- **The emitting call's HEAD input extends the call's pre-state tallies.** A call that emits a
HEAD is a `tryHead` from a state whose tallies extend the pre-state's. -/
theorem head_input_tallies {pre : State sp.n} {Ψ : Frame sp.n} {t : Time} {self : Fin sp.n}
    {c : (epbsAC sp).Call} {em : Em sp} {v : HeadVote sp.n}
    (hem : em ∈ ((epbsAC sp).step self pre Ψ t c).2) (hv : em.msg = .head v) :
    ∃ A, (epbsAC sp).step self pre Ψ t c =
        _root_.Consensus.EpbsGoldilocks.AC.tryHead sp A (eraseFrame Ψ) t self ∧
      ∃ ys, A.tallies = ys ++ pre.tallies := by
  have opt (S : State sp.n) (hT : S.tallies = pre.tallies)
      (hstep : (epbsAC sp).step self pre Ψ t c =
        _root_.Consensus.EpbsGoldilocks.AC.tryHead sp
          (_root_.Consensus.EpbsGoldilocks.AC.optimistic sp S (eraseFrame Ψ) t)
          (eraseFrame Ψ) t self) :
      ∃ A, (epbsAC sp).step self pre Ψ t c =
          _root_.Consensus.EpbsGoldilocks.AC.tryHead sp A (eraseFrame Ψ) t self ∧
        ∃ ys, A.tallies = ys ++ pre.tallies := by
    obtain ⟨qs, hq⟩ := optimistic_tallies S (eraseFrame Ψ) t
    exact ⟨_, hstep, qs, hq.trans (by rw [hT])⟩
  cases c with
  | message m =>
    refine opt (_root_.Consensus.EpbsGoldilocks.AC.receive sp (eraseState pre) t m) ?_ rfl
    cases m <;> dsimp only [_root_.Consensus.EpbsGoldilocks.AC.receive] <;> (try split) <;> rfl
  | block B =>
    classical
    let S := eraseState pre
    let B' := eraseBlock B
    let U := if ∃ C u, (C,u) ∈ S.blocks ∧ C.root = B'.root then S else
        {S with blocks := (B',t) :: S.blocks}
    have hT : U.tallies = pre.tallies := by unfold U; split <;> rfl
    exact opt U hT rfl
  | proposal | toFG | restart => cases hem
  | tick =>
    classical
    change em ∈ (_root_.Consensus.EpbsGoldilocks.AC.tick sp (eraseState pre) (eraseFrame Ψ) t
      self).2 at hem
    change ∃ A, _root_.Consensus.EpbsGoldilocks.AC.tick sp (eraseState pre) (eraseFrame Ψ) t self =
      _root_.Consensus.EpbsGoldilocks.AC.tryHead sp A (eraseFrame Ψ) t self ∧ _
    unfold _root_.Consensus.EpbsGoldilocks.AC.tick at hem ⊢
    dsimp only at hem ⊢
    by_cases hj : ¬_root_.Consensus.EpbsGoldilocks.AC.joined sp (eraseState pre) t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)] at hem
      cases hem
    by_cases hd : t = sp.ts (sp.slot t) + sp.Δ
    · refine ⟨eraseState pre, ?_, [], rfl⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hj), ite_eq_left_of_eq_true _ _ (eq_true hd)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hj),
      ite_eq_right_of_eq_false _ _ (eq_false hd)] at hem
    split at hem
    · generalize (if sp.slot t = 0 then eraseState pre else
        _root_.Consensus.EpbsGoldilocks.AC.regular sp (eraseState pre) (eraseFrame Ψ) t
          (sp.slot t - 1)) = U at hem
      split at hem
      · obtain rfl := List.mem_singleton.mp hem
        cases hv
      · cases hem
    · cases hem

/-- **The emitted HEAD's tally sits on top of the `tryHead` input.** -/
theorem tryHead_head_tally {A : State sp.n} {Φ : Frame sp.n} {t : Time} {self : Fin sp.n}
    {em : Em sp} {v : HeadVote sp.n}
    (hem : em ∈ (_root_.Consensus.EpbsGoldilocks.AC.tryHead sp A Φ t self).2)
    (hv : em.msg = .head v) :
    ∃ q, em.readPoint.tallies = q :: A.tallies ∧ q.emittedHead = some v ∧ q.time = t := by
  classical
  unfold _root_.Consensus.EpbsGoldilocks.AC.tryHead at hem
  dsimp only at hem
  split at hem
  · cases hem
  generalize hw : _root_.Consensus.EpbsGoldilocks.AC.walk sp A Φ t false = w at hem
  obtain ⟨U, H, d⟩ := w
  dsimp only at hem
  split at hem
  · cases hem
  split at hem
  · cases hem
  obtain rfl := List.mem_singleton.mp hem
  cases hv
  have hT := congrArg (fun w : State sp.n × Node × _ => w.1.tallies) hw
  have hshape : ∃ q, U.tallies = q :: A.tallies ∧ q.time = t := by
    rw [← hT]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨q, hU, ht⟩ := hshape
  refine ⟨{q with emittedHead := some _}, ?_, rfl, ht⟩
  change U.tallies.modifyHead _ = _
  rw [hU]
  rfl

end AC

/-- **An honest logged HEAD is recorded by a tally appended in its event** (the converse of
`honestHeadAt_of_recorded`). -/
theorem tally_of_honestHeadAt (hv : (epbsSystem ep V).Valid r) {y : V} {i p : Nat}
    {v : HeadVote (Fintype.card V)} (h : HonestHeadAt r y i p v) :
    ∃ q ∈ Reads.talliesAt r y i, q.emittedHead = some v ∧ q.time = evtTime r i := by
  obtain ⟨-, -, e, he, ℓ, hcut, em, hem, hm⟩ := honestHeadAt_iff.mp h
  have heL := List.mem_of_getElem? he
  obtain ⟨self, hs⟩ := eventLog_ac_step r hv heL hcut
  have hem' : em ∈ ((epbsAC (Family.params (Reads.atCut r y i))).step self e.acPre ℓ.frame
      (evtTime r i) ℓ.call).2 := by rw [hs]; exact hem
  obtain ⟨A, hA, ys, hys⟩ := AC.head_input_tallies hem' hm
  rw [hA] at hem' hs
  obtain ⟨q, hrp, hqv, hqt⟩ := AC.tryHead_head_tally hem' hm
  obtain ⟨qs, hqs⟩ := tryHead_tallies_append hem'
  have hpost : e.acPost.tallies = (qs ++ q :: ys) ++ e.acPre.tallies := by
    rw [← congrArg (fun w => w.1.tallies) hs, hqs, hrp, hys]
    simp
  have hq : q ∈ tallyDelta e := by
    rw [tallyDelta_eq, hpost, List.length_append, Nat.add_sub_cancel, List.take_left]
    simp
  exact ⟨q, (mem_talliesAt_iff hv).mpr ⟨p, e, he, hq⟩, hqv, hqt⟩

/-- **An honest logged HEAD is an emitted HEAD** (`EmittedAt`), at the same event. -/
theorem emittedAt_of_honestHeadAt (hv : (epbsSystem ep V).Valid r) {y : V} {i p : Nat}
    {v : HeadVote (Fintype.card V)} (h : HonestHeadAt r y i p v) : EmittedAt r v i := by
  obtain ⟨q, hq, hqv, hqt⟩ := tally_of_honestHeadAt hv h
  have hk := emitted_signer_key hv hq hqv
  obtain ⟨-, hy, -⟩ := honestHeadAt_iff.mp h
  refine emittedAt_iff.mpr ⟨q, hk ▸ hq, hqv, ?_⟩
  rw [hk, hqt]
  exact hy

end Consensus.EpbsGoldilocks

end
