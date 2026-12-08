module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.GrowingPremises
import ConsensusLean.Lemmas.Model.Credentials

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem projected_held_auth (hv : rho.ExecutionValid)
    {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    B.root = taggedRoot S.genesisRoot (rho.hash (headerOf (S.params (pubOf E) hn) B)) ∧
      B.parent ≠ none ∧ blockObj (S.params (pubOf E) hn) B ∈ rho.Observed := by
  obtain ⟨y, k, t, _, ht, hh, hb⟩ := hb
  rw [projectedTrace_state, project_eq] at hb
  exact nativeTrace_held_authenticated S epochOf rho hn hv y k t
    (fun j hj => by simpa only [projectedTrace_time] using ht j hj) hh hb hg

/-- Acceptance at an honest native label carries the slot's proposer credential. -/
theorem nativeTrace_block_proposer_credential (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true)))
    (hh : rho.key y ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k)) :
    B.proposer ∈ rho.sel (.proposer B.slot) := by
  have ho := (nativeTrace_block_observed S epochOf rho hn hv hc hh).2.2
  apply rho.selected_of_observed hv ho (Model.Obj.Contains.refl _) rfl
  intro b hb
  cases hb

/-- Held non-genesis proposals at honest micro-prefixes retain their credentials. -/
theorem projectedTrace_held_proposer_credential (hv : rho.ExecutionValid)
    {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    B.proposer ∈ rho.sel (.proposer B.slot) := by
  have ho := (projected_held_auth S epochOf rho hn hv hb hg).2.2
  apply rho.selected_of_observed hv ho (Model.Obj.Contains.refl _) rfl
  intro b hb
  cases hb

/-- An AC frame is the native store's frame at that very micro cut. -/
theorem nativeACTrace_frame_eq {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S epochOf rho hn).CallAt y k l) :
    l.frame = ((nativeTrace S epochOf rho hn).state y k).fg.toStore.toFrame := by
  have hnativ := (nativeACTrace_callAt S epochOf rho hn y k l).mp hc
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hnativ.2
  rw [← hnativ.1, hnode, hk, nativeTrace_state_at S epochOf rho hn he
    (List.getElem?_eq_some_iff.mp hg).1.le]
  exact (timedMicroState_ac_law S epochOf rho hn e.node i j _ l hg).1

/-- Frame membership at an honest call supplies the same native proposer credential. -/
theorem nativeACTrace_frame_proposer_credential (hv : rho.ExecutionValid)
    {B : Blk (S.params (pubOf E) hn)}
    (hb : AC.HonestFrameBlockAt (nativeACTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) B)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    B.proposer ∈ rho.sel (.proposer B.slot) := by
  obtain ⟨y, k, l, hh, hc, hb⟩ := hb
  rw [nativeACTrace_frame_eq S epochOf rho hn hc] at hb
  have ho := (nativeTrace_held_authenticated S epochOf rho hn hv y k
    ((nativeTrace S epochOf rho hn).time k)
    (fun j hj => nativeTrace_time_mono S epochOf rho hn hv hj.le)
    (by simpa only [Set.mem_ofPred_eq, nativeACTrace_time_eq] using hh) hb.1 hg).2.2
  apply rho.selected_of_observed hv ho (Model.Obj.Contains.refl _) rfl
  intro b hb
  cases hb

/-- Root identity is global across honest projected micro-readers, including
genesis and prefixes inside an engine event. -/
theorem projectedTrace_honest_blocks_root_injective
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) :
    Set.InjOn Block.root ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t})) := by
  intro B hB C hC hr
  by_cases hg : B.root = (S.params (pubOf E) hn).genesisRoot
  · have gen {A : Blk (S.params (pubOf E) hn)}
        (ha : A ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t}))
        (hg : A.root = (S.params (pubOf E) hn).genesisRoot) :
        A = (S.params (pubOf E) hn).toParams.genesisBlock
          (goldilocksNode (S.params (pubOf E) hn)).genesisPayload := by
      obtain ⟨y, k, _, _, _, _, ha⟩ := ha
      rw [projectedTrace_state, project_eq] at ha
      have h := genesis_held (nativeTrace_store_reachable S epochOf rho hn y k)
      change ((nativeTrace S epochOf rho hn).state y k).fg.blocks _ = some _ at ha h
      rw [hg] at ha
      exact Option.some.inj (ha.symm.trans h)
    exact (gen hB hg).trans (gen hC (hr ▸ hg)).symm
  · have hgC : C.root ≠ (S.params (pubOf E) hn).genesisRoot := hr ▸ hg
    obtain ⟨hb, hpB, hoB⟩ := projected_held_auth S epochOf rho hn hv hB hg
    obtain ⟨hc, hpC, hoC⟩ := projected_held_auth S epochOf rho hn hv hC hgC
    have hh : headerOf (S.params (pubOf E) hn) B = headerOf (S.params (pubOf E) hn) C := by
      have he := congrArg (rawRoot S.genesisRoot) (hb.symm.trans (hr.trans hc))
      simp only [Goldilocks.Simulation.rawRoot_taggedRoot] at he
      by_contra hn'
      exact hcol ⟨_, _, hn', ⟨_, hoB, rfl⟩, ⟨_, hoC, rfl⟩, he⟩
    have credential {A : Blk (S.params (pubOf E) hn)}
        (ho : blockObj (S.params (pubOf E) hn) A ∈ rho.Observed) :
        A.proposer ∈ rho.sel (.proposer A.slot) := by
      apply rho.selected_of_observed hv ho (Model.Obj.Contains.refl _) rfl
      intro b hb
      cases hb
    have hs : B.slot = C.slot := congrArg Blocks.Header.pos hh
    obtain ⟨key, hk⟩ := Finset.card_eq_one.mp
      (proposer_selection_card S epochOf rho hn hv B.slot)
    have hkB := credential hoB
    have hkC := credential hoC
    rw [← hs, hk, Finset.mem_singleton] at hkC
    rw [hk, Finset.mem_singleton] at hkB
    have hp : B.proposer = C.proposer := hkB.trans hkC.symm
    have hpar := congrArg (fun h => parentRoot (S.params (pubOf E) hn).genesisRoot h.parent) hh
    simp only [headerOf_eq] at hpar
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hpB
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hpC
    simp only [hb, hc, Goldilocks.Simulation.parentRoot_parentRef, Option.some.injEq] at hpar
    have hi := congrArg Blocks.Header.input hh
    have he := congrArg (fun h => decodeInfo (Fintype.card V) h.info) hh
    simp only [headerOf_eq, Goldilocks.Simulation.decodeInfo_encodeInfo,
      Option.some.injEq, Prod.mk.injEq] at he
    cases B
    cases C
    simp_all only [headerOf_eq]

/-- The native projected honest universe is coherent under exactly the run's
execution-validity and observed-hash collision premises. -/
theorem projectedTrace_honest_blocks_coherent
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) :
    Coherent ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t})) := by
  have hinj := projectedTrace_honest_blocks_root_injective S epochOf rho hn hv hcol
  refine ⟨hinj, ?_⟩
  intro B hB C hC hp
  obtain ⟨y, k, t, ht, htimes, hh, hc⟩ := hC
  rw [projectedTrace_state, project_eq] at hc
  have hr := nativeTrace_store_reachable S epochOf rho hn y k
  have hcoh := (Store.tree_coherent hr).2.1
  obtain he | ⟨Q, _, e⟩ :=
    (Relation.ReflTransGen.cases_tail_iff _ _ _).mp (Store.genesis_anc hr hc)
  · subst C
    cases hp
  · have hQ : Q ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t}) := by
      refine ⟨y, k, t, ht, htimes, hh, ?_⟩
      rw [projectedTrace_state, project_eq]
      exact e.1
    have hQB : Q = B := hinj hQ hB (Option.some.inj (e.2.2.symm.trans hp))
    subst Q
    exact hcoh.2 B e.1 C hc hp

end Consensus.Goldilocks.Dynasty.Simulation

end
