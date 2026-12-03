module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Coherent
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Unforgeable
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Reads
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run

public section

/-! # FG store facts at the event cuts of an ePBS run

The FG store of a node at an event cut (`Reads.atCut`) is the store of the run trace's FG
projection at the cut's offset, so the projection's facts hold at the event cuts, for every node:
the blocks the nodes hold are coherent (`held_coherent`), and two attestations in held blocks whose
signer is honest at the horizon are not slashable (`held_atts_not_slashable`): the signer signed
both, in one client run. -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model Consensus.EpbsGoldilocks.Family Calls

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- The blocks that some node holds at some event cut. -/
def HeldBlocks (r : (epbsSystem ep V).Run) : Set (Beacon (Fintype.card V)) :=
  {B | ∃ y i, B ∈ (Reads.atCut r y i).node.fg.tree}

theorem mem_heldBlocks {r : (epbsSystem ep V).Run} {B : Beacon (Fintype.card V)} :
    B ∈ HeldBlocks r ↔ ∃ y i, B ∈ (Reads.atCut r y i).node.fg.tree := Iff.rfl

variable (r : (epbsSystem ep V).Run)

/-- The store at an event cut is the projection's store at the cut's offset. -/
private theorem mem_atCut_tree (hn : 0 < (pubOf r.1).n) {y : V} {i : Nat}
    {B : Beacon (Fintype.card V)} : B ∈ (Reads.atCut r y i).node.fg.tree ↔
      B ∈ ((runTrace r.2 hn).projFG.store (r.2.ownKey y)
        (offs r.2 hn (min i r.2.events.length))).tree := by
  have hs : r.2.stateBefore (min i r.2.events.length) = r.2.stateBefore i := by
    by_cases h : i ≤ r.2.events.length
    · rw [Nat.min_eq_left h]
    · have h' : r.2.events.length ≤ i := by omega
      rw [Nat.min_eq_right h']
      simp only [Model.Run.stateBefore, List.take_of_length_le h', List.take_of_length_le le_rfl]
  change _ ↔ B ∈ ((runTrace r.2 hn).projFG.state (r.2.ownKey y)
    (offs r.2 hn (min i r.2.events.length))).1.tree
  rw [state_offs r.2 hn (Nat.min_le_right _ _), hs,
    show r.2.key (r.2.ownKey y) = y from r.2.key.apply_symm_apply y]
  rfl

/-- A held block is in its holder's final tree. -/
private theorem final_of_held {B : Beacon (Fintype.card V)} (hB : B ∈ HeldBlocks r) :
    ∃ v, B ∈ (r.2.stateBefore r.2.events.length v).st.node.fg.tree := by
  obtain ⟨y, i, hB⟩ := hB
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  refine ⟨r.2.key (r.2.ownKey y), fg_tree_final r.2 hn _ _ ((mem_atCut_tree r hn).mp hB)⟩

/-- **The held blocks are coherent.** Without an observed hash collision, roots are injective on
the blocks the nodes hold, and slots increase along their parent edges. -/
theorem held_coherent (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {S : Set (Beacon (Fintype.card V))} (hS : S ⊆ HeldBlocks r) : Coherent S := by
  have hroot := final_root_injOn r hv hnc
  refine ⟨hroot.mono fun B hB => final_of_held r (hS hB), fun B hB C hC hp => ?_⟩
  obtain ⟨y, i, hCt⟩ := hS hC
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  have hCs := (mem_atCut_tree r hn).mp hCt
  obtain ⟨-, hcoh, -, hanc⟩ := Store.accepted_tree _ _ _ _ (fg_reachable r.2 hn (r.2.ownKey y)
    (offs r.2 hn (min i r.2.events.length)))
  rcases Relation.ReflTransGen.cases_tail (hanc C hCs) with hG | ⟨X, -, hX, -, hXC⟩
  · rw [hG] at hp; cases hp
  · have hXr : X.root = B.root := Option.some.inj (hXC.symm.trans hp)
    have hXH : X ∈ HeldBlocks r := ⟨y, i, (mem_atCut_tree r hn).mpr hX⟩
    have hXB : X = B := hroot (final_of_held r hXH) (final_of_held r (hS hB)) hXr
    subst hXB
    exact hcoh.2 X hX C hCs hXC

/-- A block of the projection's store is genesis or was accepted by the node at an earlier cut.
Every node of the projection executes its calls, honest or not. -/
private theorem proj_tree_accepted (hn : 0 < (pubOf r.1).n) (k : Fin (Fintype.card V))
    {c : Nat} {B : Beacon (Fintype.card V)}
    (hB : B ∈ ((runTrace r.2 hn).projFG.store k c).tree) :
    B = (sp ep r.1 hn).toParams.genesisBlock (epbsAC (sp ep r.1 hn)).genesisPayload ∨
      ∃ m < c, (runTrace r.2 hn).projFG.AcceptAt k m B := by
  induction c generalizing B with
  | zero =>
    left
    change ((runTrace r.2 hn).projFG.init k).1.blocks B.root = some B at hB
    rw [fg_init r.2 hn k] at hB
    change (if B.root = (sp ep r.1 hn).toParams.genesisRoot then some _ else none) = some B at hB
    split_ifs at hB
    exact (Option.some.inj hB).symm
  | succ c ih =>
    have hR := fg_reachable r.2 hn k c
    have old (h : B ∈ ((runTrace r.2 hn).projFG.store k c).tree) :
        B = (sp ep r.1 hn).toParams.genesisBlock (epbsAC (sp ep r.1 hn)).genesisPayload ∨
          ∃ m < c + 1, (runTrace r.2 hn).projFG.AcceptAt k m B :=
      (ih h).imp_right fun ⟨m, hm, h⟩ => ⟨m, hm.trans (Nat.lt_succ_self c), h⟩
    change B ∈ ((runTrace r.2 hn).projFG.state k (c + 1)).1.tree at hB
    erw [Trace.state.eq_2] at hB
    split_ifs at hB with hnode
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hnode.2
      have hs := fg_exec r.2 hn c ℓ hℓ
      rw [hnode.1] at hs
      cases ℓ with
      | block X acc =>
        rcases hs with ⟨rfl, h, -⟩ | ⟨-, -, he⟩
        · rw [(Store.tree_grows _ _ _ _ hR).1 X _ h] at hB
          rcases hB with rfl | hB
          exacts [Or.inr ⟨c, Nat.lt_succ_self c, hnode.1, hℓ⟩, old hB]
        · rw [he] at hB
          exact old hB
      | attestation a =>
        rw [hs] at hB
        exact old ((Store.tree_grows _ _ _ _ hR).2 a ▸ hB)
      | attest src signed =>
        rw [hs.1] at hB
        exact old hB
    · exact old hB

/-- An attestation in a held block, with a signer honest at the horizon, was signed by that
signer at a cut of the projection. -/
private theorem held_att_signed (hv : (epbsSystem ep V).Valid r) (hn : 0 < (pubOf r.1).n)
    {B : Beacon (Fintype.card V)} (hB : B ∈ HeldBlocks r) {a : FG.Att (Fintype.card V)}
    (ha : a ∈ B.fgPayload) (hk : r.2.point.HonestAt (r.2.key a.val) r.2.horizon) :
    ∃ j, (runTrace r.2 hn).projFG.SignAt a.val j a := by
  obtain ⟨y, i, hBt⟩ := hB
  rcases proj_tree_accepted r hn _ ((mem_atCut_tree r hn).mp hBt) with rfl | ⟨m, -, hacc⟩
  · cases ha
  have htime : (runTrace r.2 hn).projFG.time m ≤ r.2.horizon := by
    change (runTrace r.2 hn).time m ≤ _
    rcases hc : (cuts r.2 hn)[m]? with _ | c
    · rw [time_none hc]
    · rw [time_of hc]
      exact evTime_le_horizon r.2 hv _
  have hh : a.val ∈ honestAt r.2 ((runTrace r.2 hn).projFG.time m) :=
    (mem_honestAt r.2).mpr fun hf => hk (r.2.faultyAt_mono htime hf)
  obtain ⟨j, -, hj⟩ := fg_unforgeable r.2 hn hv _ m a ⟨_, hacc, ha⟩ hh
  exact ⟨j, hj⟩

/-- **Held attestations are not slashable.** Two attestations in blocks the nodes hold, whose
signer is honest at the horizon, are not a slashable pair. -/
theorem held_atts_not_slashable (hv : (epbsSystem ep V).Valid r)
    {S : Set (Beacon (Fintype.card V))} (hS : S ⊆ HeldBlocks r) {a b : FG.Att (Fintype.card V)}
    (ha : ∃ B ∈ S, a ∈ B.fgPayload) (hb : ∃ B ∈ S, b ∈ B.fgPayload)
    (hk : r.2.point.HonestAt (r.2.key a.val) r.2.horizon) : ¬ FG.slashable a b := fun hab => by
  obtain ⟨A, hA, haA⟩ := ha
  obtain ⟨C, hC, hbC⟩ := hb
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨r.2.key a.val⟩
  obtain ⟨j, hj⟩ := held_att_signed r hv hn (hS hA) haA hk
  obtain ⟨l, hl⟩ := held_att_signed r hv hn (hS hC) hbC (hab.1 ▸ hk)
  rw [← hab.1] at hl
  obtain ⟨inputs, hin, hrun⟩ := Store.signed_run_of_exec (H := Set.univ)
    ⟨fun y _ => fg_init r.2 hn y, fun i ℓ hl _ => fg_exec r.2 hn i ℓ hl⟩ (Set.mem_univ a.val)
    (j + l + 1)
  exact FG.client_safety _ a.val inputs hin a (hrun j (by omega) a hj) b
    (hrun l (by omega) b hl) hab

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

end
