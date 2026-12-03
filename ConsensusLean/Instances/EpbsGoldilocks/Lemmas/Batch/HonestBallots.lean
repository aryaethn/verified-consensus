module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Disclosed ballots of a Healthy batch

The run-level side of the reader's pool invariant for obligation O1 of G4(b): every disclosed
HEAD ballot of the batch's slot whose signer is honest names the candidate's beacon root. It
follows from the batch's prompt honest votes, uniqueness of an honest signer's released ballot
of a slot (`Family.released_heads_unique`), and unforgeability of honest ballots, a hypothesis
here until its lemma lands. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat} {Φ : Frame n}

/-- A refined path from a beacon to a node whose beacon has no later slot stays at that beacon. -/
theorem root_eq_of_extends_slot (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {b : Beacon n} (hb : b ∈ Φ.tree) {i : Status} {y : Node} (h : Extends Φ ⟨b.root, i⟩ y)
    {Y : Beacon n} (hY : Y ∈ Φ.tree) (hYr : Y.root = y.root) (hslot : Y.slot ≤ b.slot) :
    y.root = b.root := by
  induction h generalizing Y with
  | refl => rfl
  | @tail x z hx he ih =>
    obtain ⟨A, hA, hAr, he | ⟨-, C, hC, hCr, hbind⟩⟩ := he
    · obtain rfl := hRoot hY hA (hYr.trans he.2.1)
      exact he.2.1.trans (hAr.trans (ih hA hAr (hslot)))
    · obtain rfl := hRoot hY hC (hYr.trans hCr.symm)
      have hxb := ih hA hAr (le_trans (Nat.le_of_lt hbind.2.1) hslot)
      obtain rfl := hRoot hA hb (hAr.trans hxb)
      exact (Nat.lt_irrefl _ (lt_of_lt_of_le hbind.2.1 hslot)).elim

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **A disclosed ballot has an assigned signer.** Its authentic carrier is in the view of the
honest node that released or received it, and observed signed votes are selected. -/
theorem disclosed_head_assigned {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} (hd : Disclosed ep r (.head a)) :
    a.signer ∈ r.2.sel (.c1 a.slot) := by
  obtain ⟨v, t, outer, hcomm, x, hx, hm, ha⟩ := hd
  have hauth : x.auth = .signed a.signer (.c1 a.slot) := ha
  have observe (i : Nat) (e : Model.Event V (Wire.Object (Fintype.card V)))
      (he : r.2.events[i]? = some e) (hw : e.node = v)
      (hc : x ∈ r.2.ViewIdx v (i + 1)) : x ∈ r.2.Observed := by
    have ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp he
    refine ⟨v, i + 1, hlt, ?_, hc⟩
    change v ∉ r.2.faultyAt (r.2.cutTime (i + 1))
    have hh := hv.honest_only e (hget ▸ List.getElem_mem hlt)
    have ht : r.2.cutTime (i + 1) = e.time := by simp only [Model.Run.cutTime, he]; rfl
    exact fun hf => hh (hw.symm ▸ (ht ▸ hf))
  have hObs : x ∈ r.2.Observed := by
    rcases hcomm with ⟨i, hs, ho⟩ | ⟨i, hi⟩
    · have hc : x ∈ r.2.ViewIdx v (i + 1) :=
        r.2.mem_viewIdx_iff.mpr ⟨i, outer, Nat.lt_succ_self _, Or.inl ⟨t, hs, ho⟩, hx⟩
      rcases hs with he | ⟨y, he⟩
      · exact observe i (.tick v t) he rfl hc
      · exact observe i (.deliver v y t) he rfl hc
    · exact observe i (.deliver v outer t) hi rfl
        (r.2.mem_viewIdx_iff.mpr ⟨i, outer, Nat.lt_succ_self _, Or.inr ⟨t, hi⟩, hx⟩)
  apply r.2.selected_of_observed hv hObs (Model.Obj.Contains.refl _) hauth
  intro b hb
  have hbm := hb.symm.trans hm
  cases hbm
  rfl

/-- A ballot of slot `s` is assigned, and names `b`'s root when its signer is honest. -/
def BallotOK (r : (epbsSystem ep V).Run) (s : Nat) (b : Beacon (Fintype.card V))
    (v : HeadVote (Fintype.card V)) : Prop :=
  v.signer ∈ r.2.sel (.c1 s) ∧
    (r.2.point.HonestAt (r.2.key v.signer) r.2.horizon → v.target.root = b.root)

/-- **Every disclosed ballot of a Healthy batch's slot is OK.** -/
theorem disclosed_ballot_ok {r : (epbsSystem ep V).Run} {b : Beacon (Fintype.card V)}
    {full : Option (Beacon (Fintype.card V))} {den : Nat} (hValid : (epbsSystem ep V).Valid r)
    (h : HealthyBatch ep r b.slot den ⟨b.root, .pending⟩ full)
    (hH : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon)
    -- unforgeability: an honest signer's disclosed ballot was released by that signer
    (hUnforge : ∀ v : HeadVote (Fintype.card V), Disclosed ep r (.head v) →
      r.2.point.HonestAt (r.2.key v.signer) r.2.horizon →
      ∃ j t o, r.2.SendsAt (r.2.key v.signer) j t ∧ o ∈ r.2.releasesAt j ∧
        o.msg = .data (.ac (.head v)))
    -- the frame of an honest prompt cast of the batch (a voter tally emitting a slot-`b.slot`
    -- HEAD above `b`) holds no beacon of a later slot, has injective roots, and holds `b`
    (hFrame : ∀ (w : V) i, ∀ q ∈ Reads.talliesAt r w i, q.kind = .voter →
      (∃ a : HeadVote (Fintype.card V), q.emittedHead = some a ∧ a.slot = b.slot ∧
        Extends q.frame ⟨b.root, .pending⟩ a.target) →
      r.2.point.HonestAt w q.time →
      (∀ B ∈ q.frame.tree, 4 * r.1.ΔAC * B.slot ≤ q.time) ∧
        Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) q.frame.tree ∧ b ∈ q.frame.tree)
    (v : HeadVote (Fintype.card V)) (hv : Disclosed ep r (.head v)) (hs : v.slot = b.slot) :
    BallotOK r b.slot b v := by
  refine ⟨hs ▸ disclosed_head_assigned hValid hv, fun hon => ?_⟩
  obtain ⟨-, -, hP⟩ := h
  obtain ⟨j, t, o, hsend, ho, hm⟩ := hUnforge v hv hon
  have honT : r.2.point.HonestAt (r.2.key v.signer) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) :=
    fun hf => hon (r.2.point.faultyAt_mono hH hf)
  obtain ⟨i, u, o', a, htu, hu, hsend', ho', hm', -, hka, has, q, hq, hkind, hem, hqu, hext, -⟩ :=
    hP v.signer (hs ▸ disclosed_head_assigned hValid hv) honT
  have hva : v = a :=
    Family.released_heads_unique r hValid hsend hsend' ho ho' hm hm' (hs.trans has.symm)
  subst hva
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have huH : u ≤ r.2.horizon := by linarith
  have hHon : r.2.point.HonestAt (r.2.key v.signer) q.time := by
    rw [hqu]; exact fun hf => hon (r.2.point.faultyAt_mono huH hf)
  obtain ⟨hSlots, hRoot, hb⟩ := hFrame _ i q hq hkind ⟨_, hem, has, hext⟩ hHon
  obtain ⟨Y, hY, hYr⟩ := root_of_extends ⟨b, hb, rfl⟩ hext
  have hYs : Y.slot ≤ b.slot := by
    have h1 := hSlots Y hY
    rw [hqu] at h1
    by_contra hlt
    push Not at hlt
    have h2 : (4 * r.1.ΔAC * (b.slot + 1 : Nat) : Time) ≤ 4 * r.1.ΔAC * Y.slot :=
      Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hlt) (by linarith)
    push_cast at h2
    linarith
  exact root_eq_of_extends_slot hRoot hb hext hY hYr hYs

end Consensus.EpbsGoldilocks

end
