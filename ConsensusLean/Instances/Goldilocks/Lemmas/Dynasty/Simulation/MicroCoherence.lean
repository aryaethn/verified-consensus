module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
import ConsensusLean.Lemmas.Model.Credentials

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

private theorem projected_held_auth (hv : rho.ExecutionValid)
    {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ (projectedTrace S P rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    B.root = taggedRoot S.genesisRoot (rho.hash (headerOf (S.params (pubOf E) hn) B)) ∧
      B.parent ≠ none ∧ blockObj (S.params (pubOf E) hn) B ∈ rho.Observed := by
  obtain ⟨y, k, t, _, ht, hh, hb⟩ := hb
  rw [projectedTrace_state, project_eq] at hb
  exact nativeTrace_held_authenticated S P rho hn hv y k t
    (fun j hj => by simpa only [projectedTrace_time] using ht j hj) hh hb hg

/-- Root identity is global across honest projected micro-readers, including
genesis and prefixes inside an engine event. -/
theorem projectedTrace_honest_blocks_root_injective
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) :
    Set.InjOn Block.root ((projectedTrace S P rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t})) := by
  intro B hB C hC hr
  by_cases hg : B.root = (S.params (pubOf E) hn).genesisRoot
  · have gen {A : Blk (S.params (pubOf E) hn)}
        (ha : A ∈ (projectedTrace S P rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t}))
        (hg : A.root = (S.params (pubOf E) hn).genesisRoot) :
        A = (S.params (pubOf E) hn).toParams.genesisBlock
          (goldilocksNode (S.params (pubOf E) hn)).genesisPayload := by
      obtain ⟨y, k, _, _, _, _, ha⟩ := ha
      rw [projectedTrace_state, project_eq] at ha
      have h := genesis_held (nativeTrace_store_reachable S P rho hn y k)
      change ((nativeTrace S P rho hn).state y k).fg.blocks _ = some _ at ha h
      rw [hg] at ha
      exact Option.some.inj (ha.symm.trans h)
    exact (gen hB hg).trans (gen hC (hr ▸ hg)).symm
  · have hgC : C.root ≠ (S.params (pubOf E) hn).genesisRoot := hr ▸ hg
    obtain ⟨hb, hpB, hoB⟩ := projected_held_auth S P rho hn hv hB hg
    obtain ⟨hc, hpC, hoC⟩ := projected_held_auth S P rho hn hv hC hgC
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
      (proposer_selection_card S P rho hn hv B.slot)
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
    Coherent ((projectedTrace S P rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t})) := by
  have hinj := projectedTrace_honest_blocks_root_injective S P rho hn hv hcol
  refine ⟨hinj, ?_⟩
  intro B hB C hC hp
  obtain ⟨y, k, t, ht, htimes, hh, hc⟩ := hC
  rw [projectedTrace_state, project_eq] at hc
  have hr := nativeTrace_store_reachable S P rho hn y k
  have hcoh := (Store.tree_coherent hr).2.1
  obtain he | ⟨Q, _, e⟩ :=
    (Relation.ReflTransGen.cases_tail_iff _ _ _).mp (Store.genesis_anc hr hc)
  · subst C
    cases hp
  · have hQ : Q ∈ (projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t}) := by
      refine ⟨y, k, t, ht, htimes, hh, ?_⟩
      rw [projectedTrace_state, project_eq]
      exact e.1
    have hQB : Q = B := hinj hQ hB (Option.some.inj (e.2.2.symm.trans hp))
    subst Q
    exact hcoh.2 B e.1 C hc hp

end Consensus.Goldilocks.Dynasty.Simulation

end
