module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderObligations
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce

/-! # The in-window outage reader head

The raw head at a post-recovery read cut extends the source read `a` when the scored
declaration's voting deadline is inside the arming window: the walk follows a strict, unique,
resolved majority above `a` (`headReadAtCut_extends_of_majority`). Every honest ballot of the
scored slot is cast by its deadline and served, with its block, strictly before the support
cutoff, so it is held and resolved at the cut; counting at the read time, the participants are
ready holders or outage opponents with fewer opponents than holders, and each holder's cast
extends `a` by the slot-indexed carry (`OutagePostWindowCarry`; at the first restored slot
through its awake clause, from readiness at the cast deadline). The anchor comparison, the
domain along the anchor-to-`a` path and the split clause are the named input
`OutageReaderHeadDomain`. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Named input: the raw head's anchor and domain at a post-recovery read cut.** Above the
floor, `a` is comparable with the read cut's anchor, every node between the anchor and `a` is in
the walk domain, and every non-PENDING split on that path is of an earlier slot (a fresh FULL
split held) — the non-majority conditions of `headReadAtCut_extends_of_majority`. -/
def OutageReaderHeadDomain (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t},
    CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
    b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
    let k := ((epbsSystem ep V).trace r).endCut t
    let a := confirmedRead r x T
    let L := Reads.atCut r y k
    let sp := Family.params L
    let Φ := Goldilocks.Node.frame L.node
    let s := sp.slot L.time
    let an := AC.anchor sp L.node.ac Φ L.time
    Extends Φ ⟨Φ.F.root, .pending⟩ a →
    (Extends Φ a an ∨ Extends Φ an a) ∧
      (∀ u, Extends Φ an u → Extends Φ u a → AC.domain sp L.node.ac Φ Φ.tree u) ∧
      (∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ an ⟨C.root, st⟩ →
        Extends Φ ⟨C.root, st⟩ a → C.slot < s ∧
          (s = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C))

open Classical in
/-- **A strict unique resolved majority above `a` from the holders' votes.** In a slot-`σ` ⊤
view of a reader's pool at cut `k`, when the participants are holders `H` (honest at the cut) or
opponents `O`, fewer opponents than holders, and every holder has a resolved vote above `a`,
the holders are a strict majority, each with a unique held ballot, resolved and above `a`. -/
theorem head_majority_of_resolved_holders {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {y : V} {k σ : Nat} (hk : k ≤ r.2.events.length)
    {Φ : Frame (Fintype.card V)} {a : Node} {H O : Finset (Fin (Fintype.card V))}
    (hcount : O.card < H.card)
    (honest : ∀ q ∈ H, r.2.point.HonestAt (r.2.key q) (r.2.cutTime k))
    (hcover : ((Reads.atCut r y k).node.ac.headView Φ σ ⊤).participants ⊆ H ∪ O)
    (votes : ∀ q ∈ H, ∃ v ∈ ((Reads.atCut r y k).node.ac.headView Φ σ ⊤).support,
      v.signer = q ∧ Extends Φ a v.target) :
    let W := (Reads.atCut r y k).node.ac.headView Φ σ ⊤
    ∃ S : Finset (Fin (Fintype.card V)), S ⊆ W.participants ∧
      W.participants.card < 2 * S.card ∧
      ∀ q ∈ S, ∃ c ∈ W.held, c.signer = q ∧ c ∈ W.support ∧ Extends Φ a c.target ∧
        ∀ d ∈ W.held, d.signer = q → d = c := by
  intro W
  have supp_held : ∀ v ∈ W.support, v ∈ W.held := by
    intro v hv'
    exact Finset.mem_of_mem_filter v hv'
  have hsub : H ⊆ W.participants := by
    intro q hq
    obtain ⟨v, hvs, hvq, -⟩ := votes q hq
    exact Finset.mem_image.mpr ⟨v, supp_held v hvs, hvq⟩
  refine ⟨H, hsub, ?_, fun q hq => ?_⟩
  · have h1 : W.participants.card ≤ (H ∪ O).card := Finset.card_le_card hcover
    have h2 := Finset.card_union_le H O
    omega
  · obtain ⟨v, hvs, hvq, hva⟩ := votes q hq
    refine ⟨v, supp_held v hvs, hvq, hvs, hva, fun w hw hwq => ?_⟩
    obtain ⟨u, hu, hws⟩ := AC.mem_headView_held hw
    obtain ⟨u', hu', hvs'⟩ := AC.mem_headView_held (supp_held v hvs)
    obtain ⟨i, -, hi⟩ := pool_ballot_emitted hv hk hu (hwq.symm ▸ honest q hq)
    obtain ⟨i', -, hi'⟩ := pool_ballot_emitted hv hk hu' (hvq.symm ▸ honest q hq)
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) w v i i' hi hi'
      (hwq.trans hvq.symm) (hws.trans hvs'.symm)

/-- **The raw head's score view is the scored slot's ⊤ view**: after the support cutoff the
current slot's, before it the previous slot's (`AC.views … true`), at a nonzero slot. -/
theorem head_scoreView_eq (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (hs : sp.slot t ≠ 0) :
    (if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
      else AC.views sp A Φ t true) =
    A.headView Φ (if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then sp.slot t else sp.slot t - 1) ⊤ := by
  split_ifs
  · rfl
  · unfold AC.views; simp only [hs, ↓reduceDIte, ↓reduceIte]

end Consensus.EpbsGoldilocks.Correct

end
