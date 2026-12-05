module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.SlowLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.HonestBallots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The reader's locks of recent slots are on the candidate's line

Obligation O1 of G4(b), slots `s` and later. At a cut before the regular read of slot `s`
(`ts(s+1) + 2Δ`), an honest reader holds no slow lock of slot `s` or later (`SlowLocks`), and
each of its fast locks of such a slot has a counted ballot of its slot above its target, signed
by a seat honest at the horizon (`refinedCountedBefore_of_run_horizon`). When every ballot of
slots `s` and later emitted before the cut by such a signer is comparable with the candidate `b`,
so is the lock's target: below a ballot above `b` it is a second ancestor of that ballot, and
below a ballot below `b` it is below `b`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A fast lock of a recent slot is on the candidate's line.** -/
theorem fastLock_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {s : Nat} (hF : CommitteeHonestHalf r s) {b : Node}
    {v : V} {n : Nat}
    (hLine : ∀ a j, j < n → EmittedAt r a j →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.signer ∈ r.2.sel (.c1 a.slot) →
      s ≤ a.slot → NodesComparable r b a.target)
    (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks) (hf : l.fast = true)
    (hs : s ≤ l.slot) : NodesComparable r b l.target := by
  have hJ : JointLock r s l n := jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr
    ⟨hn, v, hvn, hl, hf, hs⟩))
  obtain ⟨-, a, j, hj, ha, has, hext, hah, hseat⟩ :=
    refinedCountedBefore_of_run_horizon hv hF l n hJ
  rcases nodesComparable_iff.mp (hLine a j hj ha hah (has ▸ hseat) (has ▸ hs)) with h | h
  · exact nodesComparable_of_common hv hnc h hext
  · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans hext h))

/-- **Every lock of a recent slot is on the candidate's line**, at a cut of an honest reader
whose ticks and deliveries before it are all before the regular read `ts(s+1) + 2Δ`. -/
theorem recentLock_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {s : Nat} (hF : CommitteeHonestHalf r s) {b : Node}
    {v : V} {n : Nat}
    (hLine : ∀ a j, j < n → EmittedAt r a j →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.signer ∈ r.2.sel (.c1 a.slot) →
      s ≤ a.slot → NodesComparable r b a.target)
    (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hT : ∀ j < n, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)
    {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks) (hs : s ≤ l.slot) :
    NodesComparable r b l.target := by
  cases hf : l.fast with
  | true => exact fastLock_comparable hv hnc hF hLine hn hvn hl hf hs
  | false =>
    have := AC.slowBelow_iff.mp (Family.slowBelow_atCut r hv v hn s hT) l hl hf
    omega

/-- **An honest ballot of a Healthy batch's slot names the candidate's root.** A ballot of slot
`b.slot` emitted by a seat honest at the horizon is that seat's prompt HEAD (`PromptHeads`, one
emission per honest seat and slot), which is released, so it names `b`'s root
(`disclosed_ballot_ok`). -/
theorem healthyBallot_root (hValid : (epbsSystem ep V).Valid r) {b : Beacon (Fintype.card V)}
    {full : Option (Beacon (Fintype.card V))} {den : Nat}
    (h : HealthyBatch ep r b.slot den ⟨b.root, .pending⟩ full)
    (hH : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hFrame : ∀ (w : V) i, ∀ q ∈ Reads.talliesAt r w i, q.kind = .voter →
      (∃ a : HeadVote (Fintype.card V), q.emittedHead = some a ∧ a.slot = b.slot ∧
        Extends q.frame ⟨b.root, .pending⟩ a.target) →
      r.2.point.HonestAt w q.time →
      (∀ B ∈ q.frame.tree, 4 * r.1.ΔAC * B.slot ≤ q.time) ∧
        Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) q.frame.tree ∧ b ∈ q.frame.tree)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hah : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon)
    (hseat : a.signer ∈ r.2.sel (.c1 b.slot)) (has : a.slot = b.slot) :
    a.target.root = b.root := by
  have honT : r.2.point.HonestAt (r.2.key a.signer) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) :=
    fun hf => hah (r.2.point.faultyAt_mono hH hf)
  have hP := h.2.2
  obtain ⟨i, u, o, a', -, hu, hsend, ho, hm, hauth, hka, has', q, hq, -, hem, hqu, -, -⟩ :=
    hP a.signer hseat honT
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have huH : u ≤ r.2.horizon := by linarith
  have ha' : EmittedAt r a' i := by
    refine emittedAt_iff.mpr ⟨q, hka ▸ hq, hem, ?_⟩
    rw [hka, hqu]
    exact fun hf => hah (r.2.point.faultyAt_mono huH hf)
  obtain rfl : a = a' := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hValid) a a' j i ha ha'
    hka.symm (has.trans has'.symm)
  have hdisc : Disclosed ep r (.head a) :=
    ⟨r.2.key a.signer, u, o, Or.inl ⟨i, hsend, ho⟩, o, Model.Obj.Contains.refl o, hm, hauth⟩
  exact (ballotOK_iff.mp (disclosed_ballot_ok hValid h hH hFrame a hdisc has)).2 hah

/-- **An honest ballot of a Healthy batch's slot is above the candidate**: it names `b`'s root
(`healthyBallot_root`), and `b` is an honest block. -/
theorem healthyBallot_above (hValid : (epbsSystem ep V).Valid r) {b : Beacon (Fintype.card V)}
    {full : Option (Beacon (Fintype.card V))} {den : Nat}
    (h : HealthyBatch ep r b.slot den ⟨b.root, .pending⟩ full)
    (hH : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hFrame : ∀ (w : V) i, ∀ q ∈ Reads.talliesAt r w i, q.kind = .voter →
      (∃ a : HeadVote (Fintype.card V), q.emittedHead = some a ∧ a.slot = b.slot ∧
        Extends q.frame ⟨b.root, .pending⟩ a.target) →
      r.2.point.HonestAt w q.time →
      (∀ B ∈ q.frame.tree, 4 * r.1.ΔAC * B.slot ≤ q.time) ∧
        Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) q.frame.tree ∧ b ∈ q.frame.tree)
    (hb : b ∈ HonestBlocks r) {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hah : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon)
    (hseat : a.signer ∈ r.2.sel (.c1 b.slot)) (has : a.slot = b.slot) :
    RunExtends r ⟨b.root, .pending⟩ a.target := by
  have hroot := healthyBallot_root hValid h hH hFrame ha hah hseat has
  have key : ∀ x : Node, x.root = b.root → RunExtends r ⟨b.root, .pending⟩ x := by
    rintro ⟨tr, ts⟩ hx
    change tr = b.root at hx
    subst hx
    cases ts with
    | pending => exact ⟨b, hb, .refl⟩
    | full => exact ⟨b, hb, .single ⟨b, hb, rfl, Or.inl ⟨rfl, rfl, nofun⟩⟩⟩
    | empty => exact ⟨b, hb, .single ⟨b, hb, rfl, Or.inl ⟨rfl, rfl, nofun⟩⟩⟩
  exact key _ hroot

end Consensus.EpbsGoldilocks

end
