module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Compatibility
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFGRun
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal

public section

/-! # Native own-proposal placement at the accepted cut -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem accepted_native_fields {y : Fin (Fintype.card V)} {k : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    (hc : (projectedTrace S epochOf rho hn).CallAt y k (.fg (.block B true))) :
    ∃ full next : Store (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))
        (canonicalRegistry (Fintype.card V) epochOf),
      full.toStore = ((projectedTrace S epochOf rho hn).state y k).fg ∧
      full.onBlock AsChainShape.encodeAC B = some next ∧
      next.toStore = ((projectedTrace S epochOf rho hn).state y (k + 1)).fg := by
  have hcn := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  obtain ⟨next, ha, _, _⟩ := timedMicroState_accept_next S epochOf rho hn e.node i j _ B hg
  have ht := nativeTrace_at S epochOf rho hn he hg
  refine ⟨(timedMicroState S epochOf rho hn e.node i j).fg, next, ?_, ha, ?_⟩
  · rw [projectedTrace_state, project_eq, ← hcn.1, hnode, hk,
      nativeTrace_state_at S epochOf rho hn he (List.getElem?_eq_some_iff.mp hg).1.le]
  · rw [projectedTrace_state, project_eq, Trace.state,
      ite_eq_left ⟨hcn.1, by rw [hcn.2]; simp⟩, hk, ht.2.2.2.2.2,
      timedMicroState_succ S epochOf rho hn e.node i j hg, Node.cutPost_fg_store]
    simp only [ha, Option.getD_some]

/-- Native admission retains a held parent, adds the block, and never decreases
the fork-local height from its parent to the accepted block. -/
theorem projected_accept_parent_height {y : Fin (Fintype.card V)} {k : Nat}
    {B D : Blk (S.params (pubOf E) hn)}
    (hc : (projectedTrace S epochOf rho hn).CallAt y k (.fg (.block B true)))
    (hp : B.parent = some D.root)
    (hd : D ∈ ((projectedTrace S epochOf rho hn).state y k).fg.tree) :
    D ∈ ((projectedTrace S epochOf rho hn).state y (k + 1)).fg.tree ∧
    B ∈ ((projectedTrace S epochOf rho hn).state y (k + 1)).fg.tree ∧
    (((projectedTrace S epochOf rho hn).state y (k + 1)).fg.σ D.root).h ≤
      (((projectedTrace S epochOf rho hn).state y (k + 1)).fg.σ B.root).h := by
  obtain ⟨full, next, he, ha, he'⟩ := accepted_native_fields S epochOf rho hn hc
  obtain ⟨pr, cs, hnB, hpr, hpar, hstep, hblocks, hsig, _⟩ :=
    Goldilocks.Store.onBlock_fieldsWith (OnBlockLaw.dynasty_accept ha)
  have hr : pr = D.root := Option.some.inj (hpar.symm.trans hp)
  subst pr
  have hd' : D ∈ full.toStore.tree := he ▸ hd
  have hne : D.root ≠ B.root := by
    intro h
    change full.blocks D.root = some D at hd'
    rw [h, hnB] at hd'
    cases hd'
  rw [← he']
  refine ⟨?_, ?_, ?_⟩
  · rw [Store.onBlock_tree ha]
    exact Or.inr hd'
  · rw [Store.onBlock_tree ha]
    exact Or.inl rfl
  · rw [hsig, Function.update_of_ne hne, Function.update_self]
    obtain ⟨pr, out, hpar', _, _, _, ht, hout⟩ := Store.onBlock_eq_some ha
    have hr : pr = D.root := Option.some.inj (hpar'.symm.trans hp)
    subst pr
    have hcs : cs = out.toChainState := by
      have h := congrFun hsig B.root
      rw [Function.update_self] at h
      obtain ⟨atts, heq⟩ := Goldilocks.Store.addAtts_eq
        (Goldilocks.Store.updateFinality
          { full.toStore with
            blocks := Function.update full.blocks B.root (some B)
            σ := Function.update full.σ B.root out.toChainState } out.toChainState) B.fgPayload
      have hσ := (Goldilocks.Store.updateFinality_spec
        { full.toStore with
          blocks := Function.update full.blocks B.root (some B)
          σ := Function.update full.σ B.root out.toChainState } out.toChainState).2.1
      rw [hout, heq] at h
      change (Goldilocks.Store.updateFinality _ _).σ B.root = cs at h
      rw [hσ] at h
      change Function.update full.σ B.root out.toChainState B.root = cs at h
      rw [Function.update_self] at h
      exact h.symm
    rw [hcs]
    rcases stateTransition_height _ ht with h | h
    · change out.h = (full.σ D.root).h at h
      exact h.ge
    · change out.h = (full.σ D.root).h + 1 at h
      change (full.σ D.root).h ≤ out.h
      omega

/-- The native own pair supplies all placement facts other than parent viability.
The latter is an AC geometric fact, supplied by the full-frame witness bridge. -/
theorem ownProposalAt_placement (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {q k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) y q k B)
    (hh : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    ∃ ell d pay,
      (projectedTrace S epochOf rho hn).projAC.CallAt y q ell ∧ ell.call = .proposal ∧
      (AC.acProposal (S.params (pubOf E) hn)
        ((projectedTrace S epochOf rho hn).projAC.state y q) ell.frame
        ((projectedTrace S epochOf rho hn).time q)).2 = some (d, pay) ∧
      ell.frame = Node.frame ((projectedTrace S epochOf rho hn).state y q) ∧
      B.parent = some d.head.root ∧
      d.head ∈ ((projectedTrace S epochOf rho hn).state y (k + 1)).fg.tree ∧
      B ∈ ((projectedTrace S epochOf rho hn).state y (k + 1)).fg.tree ∧
      ((projectedTrace S epochOf rho hn).state y q).fg.σ d.head.root =
        ((projectedTrace S epochOf rho hn).state y (k + 1)).fg.σ d.head.root ∧
      (((projectedTrace S epochOf rho hn).state y (k + 1)).fg.σ d.head.root).h ≤
        (((projectedTrace S epochOf rho hn).state y (k + 1)).fg.σ B.root).h := by
  obtain ⟨ell, hq, hl, hf, hqk, hc, htime, hfg, d, p, hr, hB⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hac : (projectedTrace S epochOf rho hn).projAC.state y q =
      ((projectedTrace S epochOf rho hn).state y q).ac := by
    rw [projectedTrace_projAC, nativeACTrace_state, projectedTrace_state, project_eq]
  have hr' : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state y q) ell.frame
      ((projectedTrace S epochOf rho hn).time q)).2 = some (d, p) := by
    rw [hac]; exact hr
  have hd : d.head ∈ ((projectedTrace S epochOf rho hn).state y q).fg.tree := by
    have hcn := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hq
    have hfok := nativeACTrace_frame_ok S epochOf rho hn
      ((nativeACTrace_callAt S epochOf rho hn _ _ _).mpr hcn)
    have hm := AC.acProposal_head_mem hfok hr'
    rw [hf, Node.frame_eq, Goldilocks.Store.toFrame_tree] at hm
    exact hm.1
  have hp : B.parent = some d.head.root := by rw [hB, Goldilocks.Node.mkBlock]
  obtain ⟨hD, hBheld, hheight⟩ := projected_accept_parent_height S epochOf rho hn hc hp (hfg ▸ hd)
  have ht := (projected_accept_ac_next S epochOf rho hn hc).2
  have hqhon : rho.key y ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time q) := by
    simpa only [← projectedTrace_time, htime] using hh
  have hkHon : rho.key y ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time (k + 1)) := by
    simpa only [← projectedTrace_time, ht] using hh
  have hsigma := native_stores_shared_sigma S epochOf rho hn hv hcol y y q (k + 1)
    hqhon hkHon (B := d.head)
    (by rw [projectedTrace_state S epochOf rho hn y q, project_eq] at hd; exact hd)
    (by rw [projectedTrace_state S epochOf rho hn y (k + 1), project_eq] at hD; exact hD)
  exact ⟨ell, d, p, Compose.projAC_callAt.mpr hq, hl, hr', hf, hp,
    hD, hBheld, by
      rw [projectedTrace_state S epochOf rho hn y q,
        projectedTrace_state S epochOf rho hn y (k + 1), project_eq, project_eq]
      exact hsigma, hheight⟩

/-- Exact own-slot placement from the native accepted pair and a full-frame
viable witness. All store conjuncts come from native admission and shared replay. -/
theorem ownProposalAt_window_placement (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {proposer : Nat → Fin (Fintype.card V)} {ini}
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC
      (fun t => {y | rho.key y ∉ rho.faultyAt t})
      ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) ini)
    {y : Fin (Fintype.card V)} {q k : Nat} {lo hi : Time}
    {B : Blk (S.params (pubOf E) hn)}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) y q k B)
    (hh : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hslot : (projectedTrace S epochOf rho hn).time k = (S.params (pubOf E) hn).ts B.slot)
    (hlo : lo ≤ (projectedTrace S epochOf rho hn).time k)
    (hhi : (projectedTrace S epochOf rho hn).time k ≤ hi)
    (hfull : ∃ Q ∈ (Node.frame ((projectedTrace S epochOf rho hn).state y q)).tree,
      Q ∈ (Node.frame ((projectedTrace S epochOf rho hn).state y q)).viableHeads ∧
      (Node.frame ((projectedTrace S epochOf rho hn).state y q)).Anc
        (Node.frame ((projectedTrace S epochOf rho hn).state y q)).F Q) :
    ∃ ip ell d pay,
      rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time ip) ∧
      lo ≤ (projectedTrace S epochOf rho hn).time ip ∧
      (projectedTrace S epochOf rho hn).time ip ≤ hi ∧
      (projectedTrace S epochOf rho hn).projAC.CallAt y ip ell ∧ ell.call = .proposal ∧
      (AC.acProposal (S.params (pubOf E) hn)
        ((projectedTrace S epochOf rho hn).projAC.state y ip) ell.frame
        ((projectedTrace S epochOf rho hn).time ip)).2 = some (d, pay) ∧
      ell.frame = Node.frame ((projectedTrace S epochOf rho hn).state y ip) ∧
      d.head ∈ ell.frame.viableHeads ∧ B.parent = some d.head.root ∧
      rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k) ∧
      (projectedTrace S epochOf rho hn).CallAt y k (.fg (.block B true)) ∧
      d.head ∈ ((projectedTrace S epochOf rho hn).state y (k + 1)).fg.tree ∧
      B ∈ ((projectedTrace S epochOf rho hn).state y (k + 1)).fg.tree ∧
      ((projectedTrace S epochOf rho hn).state y ip).fg.σ d.head.root =
        ((projectedTrace S epochOf rho hn).state y (k + 1)).fg.σ d.head.root ∧
      (((projectedTrace S epochOf rho hn).state y (k + 1)).fg.σ d.head.root).h ≤
        (((projectedTrace S epochOf rho hn).state y (k + 1)).fg.σ B.root).h := by
  obtain ⟨ell, d, p, hc, hp, hr, hf, hb, hD, hB, hsigma, hheight⟩ :=
    ownProposalAt_placement S epochOf rho hn hv hcol ho hh
  obtain ⟨_, _, _, _, _, hacc, htime, _⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hhon : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time q) := htime ▸ hh
  have hviable := Healing.Growing.proposal_parent_viable_full_frame_atWith hac
    hhon hc hf hp (s := B.slot)
    (htime.trans (hslot.trans ((S.params (pubOf E) hn).slotTime_eq B.slot).symm)) hr hfull
  exact ⟨q, ell, d, p, hhon, htime ▸ hlo, htime ▸ hhi, hc, hp, hr, hf,
    hviable, hb, hh, hacc, hD, hB, hsigma, hheight⟩

end Consensus.Goldilocks.Dynasty
end
