module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.ExpiryFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Honest-cast anchors relative to a pivot

The anchor of an honest cast of slot `u` is the finalized root or the viable ancestor of a live
lock. A current-slot lock has an earlier supporter honest at its own vote, so it is below the
unanimous proposal `P`; the finalized root and the older live locks are bounded by the caller.
The kernel needs only the AC run and its committee membership, for any block law. -/

namespace Consensus.Goldilocks.Healing.Growing.Outcome

open AC (ACParams Payload)

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {proposer : Nat → Fin sp.n} {ini : Fin sp.n → AC.ACState sp.n}

/-- **The anchor dichotomy at an honest cast.** Given the AC run with committee membership, a
cast of slot `u` whose finalized root is below `D`, whose older live locks are below `Q`, and
before which every honest slot-`u` vote heads `P` (the child of `Q`, with `D` below `Q`): under
the slot's committee count, the cast's anchor is below `D`, or above `D` and below `P`. -/
theorem vote_anchor_cases_of
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {K : AC.CommitteeDict sp.n} (hPK : AC.CommitteePAt K tr.projAC H)
    (hpos : 0 < sp.committeeSize)
    {u j : Nat} {P Q D : AC.Blk sp.n (List (FG.Att sp.n))}
    (hPU : P ∈ tr.HonestBlocksAt H) (hPQ : P.parent = some Q.root)
    (hQU : Q ∈ tr.HonestBlocksAt H) (hDQ : Anc (tr.HonestBlocksAt H) D Q)
    {y : Fin sp.n} (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j ell e) (hes : e.msg.slot = u)
    (hPhi : FrameOK ell.frame) (hPhiU : ell.frame.tree ⊆ tr.HonestBlocksAt H)
    (hfin : Anc (tr.HonestBlocksAt H) ell.frame.F D)
    (hf : 2 * (K.committee u ∩ (H (tr.time j))ᶜ).ncard < sp.committeeSize)
    (hE : ∀ x j' e', x ∈ H (tr.time j') → j' < j → AC.VoteAt tr.projAC x j' e' →
      e'.msg.slot = u → e'.msg.head = P.root)
    (hlocks : ∀ l ∈ e.readPoint.locks, l.slot ≠ u →
      sp.slot (tr.time j) ≤ l.slot + sp.k →
      ∀ L ∈ ell.frame.tree, L.root = l.block →
        Anc (tr.HonestBlocksAt H) (ell.frame.viableAncestor L) Q) :
    Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ell.frame (tr.time j)) D ∨
      (Anc (tr.HonestBlocksAt H) D (AC.getAnchor sp e.readPoint ell.frame (tr.time j)) ∧
        Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ell.frame (tr.time j)) P) := by
  have hr := hac.upTo (hac.localRun.time_nonneg j)
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hcy)
  have hU := hac.localRun.coherent
  have hDP : Anc (tr.HonestBlocksAt H) D P := hDQ.trans (.single ⟨hQU, hPU, hPQ⟩)
  have hat := Compose.anchor_tree hPhi e.readPoint (tr.time j)
  have haS := Compose.anchor_mem ell.frame e.readPoint (tr.time j)
  generalize AC.getAnchor sp e.readPoint ell.frame (tr.time j) = an at hat haS ⊢
  rcases haS with ⟨_, l', hl', hl'r⟩ | haf
  swap
  · rw [Set.mem_singleton_iff.1 haf]
    exact Or.inl hfin
  obtain ⟨l, hl, B, hB, hBr, hlive, rfl⟩ := hl'
  obtain rfl : an = ell.frame.viableAncestor B :=
    hPhi.coherent.1 hat (AC.viableAncestor_anc hPhi hB).1 hl'r.symm
  have haB : Anc (tr.HonestBlocksAt H) (ell.frame.viableAncestor B) B :=
    Anc.mono hPhiU (AC.anc_viableAncestor _ B)
  by_cases hls : l.slot = u
  · obtain ⟨Phi', A', D', _, hPhi'U, _, h34, hpool, hsubA, L, hLU, hLr, hLD'⟩ :=
      AC.lock_origin_readPoint hr hy hc' l hl (by rw [hes, hls]; omega)
    obtain rfl : L = B := hU.1 hLU (hPhiU hB) (hLr.trans hBr.symm)
    obtain ⟨k, hkj, hsubk⟩ := hsubA
    have hK : AC.optimisticVoters sp A' Phi' l.slot D' ⊆ K.committee l.slot := by
      rintro x ⟨v, hv, rfl, -⟩
      have hv' := hsubk hv
      rw [Trace.upTo_state tr.projAC y (fun _ hk' => hac.localRun.time_mono (by omega))] at hv'
      exact hPK.1 _ y hy (k + 1) (fun _ hk' => hac.localRun.time_mono (by omega)) l.slot v hv'
    rw [← hls] at hf
    obtain ⟨x, hxOV, hxH⟩ :=
      Set.exists_mem_notMem_of_ncard_lt_ncard
        (s := K.committee l.slot ∩ (H (tr.time j))ᶜ)
        (t := AC.optimisticVoters sp A' Phi' l.slot D') (by omega)
    obtain ⟨v, hv, rfl, R, hRt, hRr, hDR⟩ := hxOV
    have hvH : v.val ∈ H (tr.time j) := by
      by_contra hvH
      exact hxH ⟨hK ⟨v, hv, rfl, R, hRt, hRr, hDR⟩, hvH⟩
    obtain ⟨hvs, j', hj', e', hv', rfl⟩ := hpool v hv hvH
    have hvote := AC.upTo_voteAt.mp hv'
    have hvHon : e'.msg.val ∈ H (tr.time j') :=
      hac.localRun.antitone (hac.localRun.time_mono hj'.le) hvH
    have hRP : R = P := hU.1 (hPhi'U hRt) hPU
      (hRr.trans (hE _ _ _ hvHon hj' hvote.2 (hvs.trans hls)))
    rw [hRP] at hDR
    have haP := haB.trans (hLD'.trans (Anc.mono hPhi'U hDR))
    rcases Anc.total hU haP hDP with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, haP⟩
  · have haQ := hlocks l hl hls
      (hlive.trans ((AC.castAt_readPoint_locksWFU (hr := hr.localRun.toU) hr.vstart hy
        hc').cap hl)) B hB hBr
    rcases Anc.total hU haQ hDQ with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, haQ.trans (.single ⟨hQU, hPU, hPQ⟩)⟩

end Consensus.Goldilocks.Healing.Growing.Outcome

end
