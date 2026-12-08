module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Authentication
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Engine
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Tree
import ConsensusLean.Lemmas.Model.Credentials

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Held proposal objects inherit the actual run's membership credentials. -/
theorem held_proposer_credential (hv : rho.ExecutionValid) (v : V) (i : Nat)
    (hi : i ≤ rho.events.length) (hh : rho.point.HonestAt v (rho.cutTime i))
    {B : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ (stateAt S epochOf rho hn v i).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    B.proposer ∈ rho.sel (.proposer B.slot) := by
  have ho : blockObj (S.params (pubOf E) hn) B ∈ rho.Observed :=
    ⟨v, i, hi, hh, held_in_view_at S epochOf rho hn v i hB hg⟩
  apply rho.selected_of_observed hv ho (Model.Obj.Contains.refl _) rfl
  intro b hb
  cases hb

include hn in
/-- Admitted proposer selections contain exactly one key at each slot. -/
theorem proposer_selection_card (hv : rho.ExecutionValid) (s : Nat) :
    (rho.sel (.proposer s)).card = 1 := by
  have h := hv.selValid (.proposer s)
  change Model.SelSpec.Admits (.sized 1) (rho.sel (.proposer s)) at h
  simpa only [Model.SelSpec.Admits, min_eq_left hn] using h

/-- Equal-slot held blocks in honest views have the same credentialed proposer. -/
theorem held_proposer_eq (hv : rho.ExecutionValid)
    (v w : V) (i j : Nat) (hi : i ≤ rho.events.length) (hj : j ≤ rho.events.length)
    (hv' : rho.point.HonestAt v (rho.cutTime i))
    (hw : rho.point.HonestAt w (rho.cutTime j))
    {B C : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ (stateAt S epochOf rho hn v i).fg.tree)
    (hC : C ∈ (stateAt S epochOf rho hn w j).fg.tree)
    (hgB : B.root ≠ (S.params (pubOf E) hn).genesisRoot)
    (hgC : C.root ≠ (S.params (pubOf E) hn).genesisRoot) (hs : B.slot = C.slot) :
    B.proposer = C.proposer := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (proposer_selection_card S epochOf rho hn hv B.slot)
  have hb := held_proposer_credential S epochOf rho hn hv v i hi hv' hB hgB
  have hc := held_proposer_credential S epochOf rho hn hv w j hj hw hC hgC
  rw [← hs, hk, Finset.mem_singleton] at hc
  rw [hk, Finset.mem_singleton] at hb
  exact hb.trans hc.symm

private theorem block_eq_of_fields {sp : AC.ACParams} {B C : Blk sp}
    (hb : B.parent ≠ none) (hc : C.parent ≠ none)
    (hr : B.root = C.root) (hp : B.proposer = C.proposer)
    (hh : headerOf sp B = headerOf sp C) : B = C := by
  have hpar := congrArg (fun h => parentRoot sp.genesisRoot h.parent) hh
  simp only [headerOf_eq] at hpar
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hb
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hc
  simp only [hb, hc, Goldilocks.Simulation.parentRoot_parentRef, Option.some.injEq] at hpar
  have hs := congrArg Blocks.Header.pos hh
  have hi := congrArg Blocks.Header.input hh
  simp only [headerOf_eq] at hs hi
  have he := congrArg (fun h => decodeInfo sp.n h.info) hh
  simp only [headerOf_eq, Goldilocks.Simulation.decodeInfo_encodeInfo,
    Option.some.injEq, Prod.mk.injEq] at he
  cases B
  cases C
  simp_all only [headerOf_eq]

/-- Root collision freedom and membership credentials identify the entire held block. -/
theorem held_block_eq (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    (v w : V) (i j : Nat) (hi : i ≤ rho.events.length) (hj : j ≤ rho.events.length)
    (hv' : rho.point.HonestAt v (rho.cutTime i))
    (hw : rho.point.HonestAt w (rho.cutTime j))
    {B C : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ (stateAt S epochOf rho hn v i).fg.tree)
    (hC : C ∈ (stateAt S epochOf rho hn w j).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) (hr : B.root = C.root) : B = C := by
  have hgC : C.root ≠ (S.params (pubOf E) hn).genesisRoot := hr ▸ hg
  have hh := held_header_eq S epochOf rho hn hcol v w i j hi hj hv' hw hB hC hg hr
  have hs : B.slot = C.slot := congrArg Blocks.Header.pos hh
  exact block_eq_of_fields (held_root_auth S epochOf rho hn v i hB hg).2
    (held_root_auth S epochOf rho hn w j hC hgC).2 hr
    (held_proposer_eq S epochOf rho hn hv v w i j hi hj hv' hw hB hC hg hgC hs) hh

/-- Dynasty admission retains the distinguished genesis block in every reachable tree. -/
theorem genesis_held {p : Params} {ACP : Type} {R : Registry p.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store p ACP R}
    (hr : Store.Reachable encode acp₀ st) : p.genesisBlock acp₀ ∈ st.tree := by
  classical
  induction hr with
  | refl => simp [Store.init, Goldilocks.Store.init, Goldilocks.Store.tree, Params.genesisBlock]
  | @tail pre post _ step ih =>
    rcases step with ⟨B, hb⟩ | ⟨a, rfl⟩
    · rw [Store.onBlock_tree hb]
      exact Set.mem_insert_of_mem _ ih
    · change (pre.toStore.onAttestation a).blocks p.genesisRoot = _
      rwa [(Goldilocks.Store.onAttestation_fields _ _).1]

/-- At the distinguished root, every actual store holds precisely the genesis block. -/
theorem held_genesis_eq (v : V) (i : Nat) {B : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ (stateAt S epochOf rho hn v i).fg.tree)
    (hg : B.root = (S.params (pubOf E) hn).genesisRoot) :
    B = (S.params (pubOf E) hn).toParams.genesisBlock
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload := by
  have h := genesis_held (engine_reachable S epochOf rho hn v i)
  change (stateAt S epochOf rho hn v i).fg.blocks _ = some _ at hB h
  rw [hg] at hB
  exact Option.some.inj (hB.symm.trans h)

/-- Roots identify held blocks also in the genesis case. -/
theorem held_root_injective (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    (v w : V) (i j : Nat) (hi : i ≤ rho.events.length) (hj : j ≤ rho.events.length)
    (hv' : rho.point.HonestAt v (rho.cutTime i))
    (hw : rho.point.HonestAt w (rho.cutTime j))
    {B C : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ (stateAt S epochOf rho hn v i).fg.tree)
    (hC : C ∈ (stateAt S epochOf rho hn w j).fg.tree) (hr : B.root = C.root) : B = C := by
  by_cases hg : B.root = (S.params (pubOf E) hn).genesisRoot
  · exact (held_genesis_eq S epochOf rho hn v i hB hg).trans
      (held_genesis_eq S epochOf rho hn w j hC (hr ▸ hg)).symm
  · exact held_block_eq S epochOf rho hn hv hcol v w i j hi hj hv' hw hB hC hg hr

/-- Blocks actually held at bounded honest engine cuts. -/
def HonestBlocks : Set (Blk (S.params (pubOf E) hn)) :=
  {B | ∃ v i, i ≤ rho.events.length ∧ rho.point.HonestAt v (rho.cutTime i) ∧
    B ∈ (stateAt S epochOf rho hn v i).fg.tree}

theorem honestBlocks_iff {B : Blk (S.params (pubOf E) hn)} :
    B ∈ HonestBlocks S epochOf rho hn ↔
      ∃ v i, i ≤ rho.events.length ∧ rho.point.HonestAt v (rho.cutTime i) ∧
        B ∈ (stateAt S epochOf rho hn v i).fg.tree := by rfl

/-- The cross-reader universe has injective roots independently of local frame invariants. -/
theorem honest_blocks_root_injective (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) :
    Set.InjOn Block.root (HonestBlocks S epochOf rho hn) := by
  intro B hB C hC hr
  obtain ⟨v, i, hi, hh, hb⟩ := (honestBlocks_iff S epochOf rho hn).mp hB
  obtain ⟨w, j, hj, hw, hc⟩ := (honestBlocks_iff S epochOf rho hn).mp hC
  exact held_root_injective S epochOf rho hn hv hcol v w i j hi hj hh hw hb hc hr

/-- Native tree invariants lift slot order to the common honest held universe. -/
theorem honest_blocks_coherent (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) :
    Coherent (HonestBlocks S epochOf rho hn) := by
  have hinj := honest_blocks_root_injective S epochOf rho hn hv hcol
  refine ⟨hinj, ?_⟩
  intro B hB C hC hp
  obtain ⟨v, i, hi, hh, hc⟩ := (honestBlocks_iff S epochOf rho hn).mp hC
  have hr := engine_reachable S epochOf rho hn v i
  have hcoh := (Store.tree_coherent hr).2.1
  obtain he | ⟨Q, _, e⟩ :=
    (Relation.ReflTransGen.cases_tail_iff _ _ _).mp (Store.genesis_anc hr hc)
  · subst C
    cases hp
  · have hQ : Q ∈ HonestBlocks S epochOf rho hn :=
      (honestBlocks_iff S epochOf rho hn).mpr ⟨v, i, hi, hh, e.1⟩
    have hQB : Q = B := hinj hQ hB (Option.some.inj (e.2.2.symm.trans hp))
    subst Q
    exact hcoh.2 B e.1 C hc hp

end Consensus.Goldilocks.Dynasty.Simulation

end
