module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # A fast lock trims every incompatible older lock at a later honest cast

The FAST branch of route (C) (adversarial checks §18). A fast lock `l` of the joint family
(slot at least `σ`, with `g ≤ ts σ` and the committee bound from `σ`) has, at every later honest
cast whose earlier ballots of later slots are above its beacon `P`, a cover of `P` in the voter's
unlock view of at least half of the committee (`castVoterCover_holds`): at the first successor
its counted supporters, resolved and relayed by the freeze (the writer's regular `c ≤ 2·score`
or, under (a′), its optimistic ¾ of resolved votes); at later casts the honest seats of the
batch committee. So `unlock` moves every lock older than the batch onto `P`'s line
(`AC.unlock_comparable_of_opposed`): an incompatible older lock is trimmed. Stock's
`locks_compatibleU` (Goldilocks/Lemmas/AC/Steps/Unlock.lean:115) is the same cut. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A fast lock trims every incompatible older lock at a later honest cast.** In a drained run
from `g ≤ ts σ`, with the committee bound from `σ`: for a joint lock `l` held by `z` with beacon
`P`, at an honest cast by `z` of a later slot whose earlier ballots of later slots are above
`P`, every lock of the voter's state after the unlock that is older than the batch slot is on
the line of every frame block `b` naming `P` above the frame's root. -/
theorem fastLock_trims (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {σ : Nat} {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r σ) (hgσ : g ≤ 4 * r.1.ΔAC * σ)
    {l : Lock} {n : Nat} (hl : JointLock r σ l n) (hn : n ≤ r.2.events.length)
    (hnz : r.2.cutTime n ≤ z) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hPr : P.root = l.target.root) {a : HeadVote (Fintype.card V)} {j : Nat}
    (ha : EmittedAt r a j) (hjz : r.2.cutTime (j + 1) ≤ z) (hlt : l.slot < a.slot)
    (hprior : ∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot →
      BallotAbove r l.target.root b)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root)
    (hFb : Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨b.root, .pending⟩) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    ∀ l' ∈ (AC.unlock sp A q.frame q.time (AC.views sp A q.frame q.time false)
        (sp.slot q.time - 1)).locks, l'.slot < sp.slot q.time - 1 →
      Extends q.frame ⟨b.root, .pending⟩ l'.target ∨
        Extends q.frame l'.target ⟨b.root, .pending⟩ := by
  intro sp l' hl' hs
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hσl := jointLock_slot_ge hl
  have hga : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := by
    have hle : ((σ : Nat) : Int) ≤ ((a.slot - 1 : Nat) : Int) := by exact_mod_cast (by omega)
    have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
    linarith
  obtain ⟨S, hc, hS, -⟩ := castVoterCover_iff.mp (castVoterCover_holds hv hnc) aR u hD hF hgσ
    l n hl hn hnz P hP hPr a j ha hjz hlt hprior
    (headRelay_iff.mp (headRelay_of_drained hv hD) a j ha (by omega) hga hjz)
    (resolvedRelay_iff.mp (resolvedRelay_of_drained hv hnc hD) a j ha (by omega) hga hjz)
    q hq hqa hqh A hA b hb hbr hFb
  obtain ⟨-, -, -, -, -, hRoot, -, -⟩ := castFrame_facts hv hq hqa
  exact AC.unlock_comparable_of_opposed hRoot hFb S hc
    (fun k hk => (hS k hk).imp_right fun h => h.imp_right fun ⟨c, _, hck, hcs, hcb⟩ =>
      ⟨c, hcs, hck, hcb⟩) hl' hs

end Consensus.EpbsGoldilocks

end
