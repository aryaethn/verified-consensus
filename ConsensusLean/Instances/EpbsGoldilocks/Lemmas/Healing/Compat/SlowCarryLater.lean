module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The later-slot majority for a slow source -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- After the first successor, the honest strict majority of the preceding
batch supports the slow source in the cast's actual walk. Unlike the first
successor, this transfer does not use a regular writer's particular tally. -/
theorem slowCarry_laterMajority (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ)
    {L : Lock} {n : Nat} (hL : SourceLock r σ L n)
    {j : Nat} {b : HeadVote (Fintype.card V)} {Q : Tally (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r (r.2.key b.signer) j) (hQb : Q.emittedHead = some b)
    (hHon : r.2.point.HonestAt (r.2.key b.signer) Q.time) (hjz : r.2.cutTime (j + 1) ≤ z)
    (hGap : L.slot + 1 < b.slot)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = L.target.root)
    (hPQ : ∃ B ∈ Q.frame.tree, B.root = P.root)
    (hPrior : ∀ a i, i < j → EmittedAt r a i → a.slot = b.slot - 1 →
      BallotAbove r L.target.root a)
    (hFinal : ∀ a i, EmittedAt r a i → a.slot = b.slot - 1 → ∀ B ∈ HonestBlocks r,
      B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key b.signer) (j + 1)).node.fg.F B)
    (hShape : ∀ a i, EmittedAt r a i → a.slot = b.slot - 1 → ∀ B ∈ HonestBlocks r,
      B.root = a.target.root → B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending))
    {A : State (Fintype.card V)}
    (hWalk : WalkInput (params (Reads.atCut r (r.2.key b.signer) j)) Q false A) :
    let M := AC.views (params (Reads.atCut r (r.2.key b.signer) j)) A Q.frame Q.time false
    ∃ S : Finset (Fin (Fintype.card V)), M.participants.card < 2 * S.card ∧
      ∀ k ∈ S, ∃ a ∈ M.held, a.signer = k ∧ a ∈ M.support ∧
        Extends Q.frame ⟨P.root, .pending⟩ a.target ∧
        ∀ c ∈ M.held, c.signer = k → c = a := by
  intro M
  have hb : EmittedAt r b j := emittedAt_iff.mpr ⟨Q, hQ, hQb, hHon⟩
  have hj := emittedAt_lt_length hv hb
  have hcut : r.2.cutTime (j + 1) = Q.time := by
    obtain ⟨e, he, ht⟩ := cast_event r hv hQ hQb
    simp only [Model.Run.cutTime, he]; exact ht
  have hHon' := hcut ▸ hHon
  obtain ⟨A', hkind, hslot, -, -⟩ := walkInput_of_head_cast r hv hQ hQb
  obtain ⟨-, -, -, -, W, hW, -⟩ := voter_event hv _ hQ hkind
  have hQs : Q.slot = b.slot - 1 := (AC.voterTally_iff.mp hW).2.1.trans (by rw [← hslot])
  have hg := (slowSource_window_after_gst hD hσ hL
    (show (L.slot : Int) - ep.k < (b.slot - 1 - 1 : Nat) by
      have := ep.two_le_k
      omega)).2
  have hz : 4 * r.1.ΔAC * (b.slot - 1 : Nat) + 3 * r.1.ΔAC ≤ z := by
    have hΔ := r.1.ΔAC_pos
    have ht := (emittedAt_time hv hb).1.trans hjz
    rw [show ((b.slot - 1 : Nat) : Int) = (b.slot : Int) - 1 by omega]
    linarith
  have hMaj := honestViewMajority_iff.mp (honestViewMajority_of_drained hv hnc hD)
  obtain ⟨S, -, hS, -, hVotes⟩ :=
    hMaj _ j Q (b.slot - 1) hj hHon' hQ hkind hQs (by omega) hg hz hFinal hShape
  have hM : Q.heads = M := (congrArg Tally.heads (List.cons.inj hWalk).1).symm
  refine ⟨S, hM ▸ hS, fun k hk => ?_⟩
  obtain ⟨-, -, a, ha, hak, has, hsup, hu, hT, i, hij, hi⟩ := hVotes k hk
  obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp (hPrior a i hij hi has)
  have hRP : R = P := (heldBlocks_coherent hv hnc).1
    (honestBlocks_subset_held hR) (honestBlocks_subset_held hP) (hRr.trans hPr.symm)
  have hExt : RunExtends r ⟨P.root, .pending⟩ a.target := by
    rw [← hRP]
    rw [show a.target = ⟨a.target.root, a.target.status⟩ by cases a.target; rfl, ← hTr]
    exact runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT _
  exact ⟨a, hM ▸ ha, hak, hM ▸ hsup, runExtends_in_cast hv hnc hQ hQb hj hHon' hExt hPQ hT,
    fun c hc hck => hu c (hM.symm ▸ hc) hck⟩

end Consensus.EpbsGoldilocks

end
