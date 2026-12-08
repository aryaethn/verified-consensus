module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.TallyFrames
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun

/-! # The store behind a cast

A HEAD cast reads the erased frame of the voter's store at the call, inside a node event. This
file names that store: a reachable store with bound parent edges whose erased frame is the
cast's frame, between the voter's stores at the cuts before and after the event
(`castStore_of_cast`). Store obligations of the next-slot vote step (the FG reset obligations
H1/H2) are stated for such a store. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Model Wire

section Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st st' : Goldilocks.Store P ACP}

/-- **Ancestry in a larger store between blocks of a reachable smaller store is ancestry in the
smaller store.** -/
theorem Store.anc_of_sub (hr : st.Reachable acp₀) (hr' : st'.Reachable acp₀)
    (hsub : st.tree ⊆ st'.tree) {X Y : NodeBlock P ACP} (hY : Y ∈ st.tree)
    (h : st'.Anc X Y) : st.Anc X Y := by
  have hcoh := (Store.accepted_tree P ACP acp₀ st' hr').2.1.1
  induction h with
  | refl => exact .refl
  | @tail W Z _ he ih =>
    obtain ⟨hW, -, hp⟩ := he
    obtain ⟨Q, hQ, hQr⟩ := Store.parent_held hr hY hp
    obtain rfl : Q = W := hcoh (hsub hQ) hW hQr
    exact (ih hQ).tail ⟨hQ, hY, hp⟩

/-- **A block's FG state agrees between a reachable store and a larger one.** -/
theorem Store.σ_of_sub (hr : st.Reachable acp₀) (hr' : st'.Reachable acp₀)
    (hsub : st.tree ⊆ st'.tree) {B : NodeBlock P ACP} (hB : B ∈ st.tree) :
    st.σ B.root = st'.σ B.root := by
  have hchain := (Store.accepted_tree P ACP acp₀ st hr).2.2.2 B hB
  clear hB
  induction hchain with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, Store.Reachable.σ_genesis hr,
      Store.Reachable.σ_genesis hr']
  | @tail W C _ he ih =>
    obtain ⟨hW, hC, hp⟩ := he
    obtain ⟨-, -, -, hs⟩ := Store.Reachable.step_σ hr hC hp
    obtain ⟨-, -, -, hs'⟩ := Store.Reachable.step_σ hr' (hsub hC) hp
    rw [ih] at hs
    exact Option.some.inj (hs.symm.trans hs')

end Store

namespace Family

variable {ep : EpbsParams} {p : Public}

/-- A store explains the frame of a tally, between `P0`'s and `L`'s stores. -/
def CastStoreOK (P0 L : Local ep p) (q : Tally p.n) : Prop :=
  ∃ st : Goldilocks.Store (params L).toParams (Header p.n),
    st.Reachable (epbsAC (params L)).genesisPayload ∧ BoundTree st.tree ∧
    q.frame = eraseFrame st.toFrame ∧ P0.node.fg.tree ⊆ st.tree ∧ st.tree ⊆ L.node.fg.tree ∧
    L.node.fg.Anc st.F L.node.fg.F

/-- **The cast stores of the tallies appended since `P0`**: each emitting one is explained by a
store between `P0`'s and `L`'s, and the store grew. -/
def CastStores (P0 L : Local ep p) : Prop :=
  P0.node.fg.tree ⊆ L.node.fg.tree ∧ ∃ qs, L.node.ac.tallies = qs ++ P0.node.ac.tallies ∧
    ∀ q ∈ qs, q.emittedHead ≠ none → CastStoreOK P0 L q

theorem CastStoreOK.grow {P0 L U : Local ep p} {q : Tally p.n} (h : CastStoreOK P0 L q)
    (hT : L.node.fg.tree ⊆ U.node.fg.tree) (hF : U.node.fg.Anc L.node.fg.F U.node.fg.F) :
    CastStoreOK P0 U q := by
  obtain ⟨st, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨st, h1, h2, h3, h4, h5.trans hT, (Goldilocks.Anc.mono hT h6).trans hF⟩

/-- An AC call on the node state `nd` (store and AC state) appends tallies explained by `nd`'s
store. -/
private theorem castStores_acCall {P0 L : Local ep p} (h : CastStores P0 L)
    (nd : Goldilocks.NodeState (epbsAC (params L))) (hac : nd.ac = L.node.ac)
    (hn : AC.NodeChain nd) (hT : L.node.fg.tree ⊆ nd.fg.tree)
    (hFa : nd.fg.Anc L.node.fg.F nd.fg.F) (t : Time)
    (c : (epbsAC (params L)).Call) (U : Local ep p)
    (hU : U.node = (Goldilocks.Node.acCall L.key nd t c).1) :
    CastStores P0 U := by
  obtain ⟨hP, qs, hqs, hq⟩ := h
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp hn
  obtain ⟨qs', hqs', hf'⟩ := AC.tallyFrames_iff.mp <|
    AC.tallyFrames_step (t := t) nd.ac (Goldilocks.Node.frame nd) L.key c
  have hUfg : U.node.fg = nd.fg := by rw [hU]; rfl
  have hsub : nd.fg.tree ⊆ U.node.fg.tree := by rw [hUfg]
  have hUac : U.node.ac.tallies = qs' ++ nd.ac.tallies := by rw [hU]; exact hqs'
  refine ⟨hP.trans (hT.trans hsub), qs' ++ qs, by rw [hUac, hac, hqs, List.append_assoc],
    fun q hm he => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact ⟨nd.fg, hr, hb, hf' q hm, hP.trans hT, hsub, by rw [hUfg]; exact .refl⟩
  · exact (hq q hm he).grow (hT.trans hsub) (by rw [hUfg]; exact hFa)

/-- **`CastStores` lifts through node events.** -/
theorem castStores_step (P0 : Local ep p) (ok : Object p.n → Prop) (G : Time → Prop) :
    NodeStepOn (ep := ep) ok G (CastStores P0) := by
  refine ⟨fun L U _ _ hq _ hn => ?_, fun L U _ _ hq _ hf ⟨tal, dec, rcp, inp, blk, ha⟩ => ?_,
    fun L m hn _ hq _ _ => ?_, fun L B hn _ hq _ hbind => ?_, fun L a hn _ hq _ => ?_,
    fun L t hn _ hq _ => ?_⟩
  · obtain ⟨hP, qs, hqs, hc⟩ := hq
    exact ⟨by rw [hn]; exact hP, qs, by rw [hn]; exact hqs,
      fun q hm he => (hc q hm he).grow (by rw [hn]) (by rw [hn]; exact .refl)⟩
  · obtain ⟨hP, qs, hqs, hc⟩ := hq
    refine ⟨by rw [hf]; exact hP, List.map (fun q : Tally _ => {q with emittedHead := none}) tal
      ++ qs, by rw [ha]; dsimp only; rw [hqs, List.append_assoc], fun q hm he => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨q₀, -, rfl⟩ := List.mem_map.mp hm
      exact absurd rfl he
    · exact (hc q hm he).grow (by rw [hf]) (by rw [hf]; exact .refl)
  · exact castStores_acCall hq L.node rfl hn (fun _ h => h) .refl L.time (.message m) _ rfl
  · show CastStores P0 {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1}
    unfold Goldilocks.Node.onBlock
    split
    · exact hq
    split
    · exact hq
    · rename_i fg' hfg
      have hr := (AC.nodeChain_iff.mp hn).1
      have hT : fg'.tree = insert B L.node.fg.tree :=
        (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).1 B fg' hfg
      have hs := (Goldilocks.Store.accept_is_frame_step _ _ _ L.node.fg hr).1 B fg' hfg
      have hFa : fg'.Anc L.node.fg.F fg'.F := Goldilocks.Anc.mono
        (fun X hX => by
          rw [hT]
          rcases hX with rfl | hX
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ hX.1) hs.F_anc_F'
      exact castStores_acCall hq { L.node with fg := fg' } rfl (AC.nodeChain_fgBlock hn hfg hbind)
        (by rw [hT]; exact Set.subset_insert _ _) hFa L.time (.block B) _ rfl
  · obtain ⟨hP, qs, hqs, hc⟩ := hq
    have hT : (L.node.fg.onAttestation a).tree = L.node.fg.tree :=
      (Goldilocks.Store.tree_grows _ _ _ L.node.fg (AC.nodeChain_iff.mp hn).1).2 a
    have hFe : (L.node.fg.onAttestation a).F = L.node.fg.F := congrArg (·.F)
      ((Goldilocks.Store.accept_is_frame_step _ _ _ L.node.fg (AC.nodeChain_iff.mp hn).1).2 a)
    refine ⟨?_, qs, hqs, fun q hm he => (hc q hm he).grow ?_ ?_⟩
    · change P0.node.fg.tree ⊆ (L.node.fg.onAttestation a).tree
      rw [hT]; exact hP
    · change L.node.fg.tree ⊆ (L.node.fg.onAttestation a).tree
      rw [hT]
    · change (L.node.fg.onAttestation a).Anc L.node.fg.F (L.node.fg.onAttestation a).F
      rw [hFe]; exact .refl
  · exact castStores_acCall hq L.node rfl hn (fun _ h => h) .refl t .tick _ rfl

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The store behind a cast.** A HEAD that `v` emits at event `j` reads the erased frame of a
reachable store with bound parent edges, between `v`'s stores at the cuts around the event. -/
theorem castStore_of_cast {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    ∃ st : Goldilocks.Store (params (Reads.atCut r v (j + 1))).toParams
        (Header (Fintype.card V)),
      st.Reachable (epbsAC (params (Reads.atCut r v (j + 1)))).genesisPayload ∧
      BoundTree st.tree ∧ q.frame = eraseFrame st.toFrame ∧
      (Reads.atCut r v j).node.fg.tree ⊆ st.tree ∧
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree ∧
      (Reads.atCut r v (j + 1)).node.fg.Anc st.F (Reads.atCut r v (j + 1)).node.fg.F := by
  have hnr : ∀ t, r.2.events[j]? ≠ some (.restart v t) := by
    intro t he
    obtain ⟨-, hn⟩ := Compat.atCut_succ_restart he
    have htal : (Reads.atCut r v (j + 1)).node.ac.tallies =
        [] ++ (Reads.atCut r v j).node.ac.tallies := by rw [hn]; rfl
    exact absurd ((mem_talliesAt_of_append htal).mp hq) (List.not_mem_nil)
  have hS := nodeStepOn_succ r (castStores_step (Reads.atCut r v j) _ fun _ => True) v j
    (fun _ _ _ _ => ⟨trivial, trivial⟩) hnr
    ⟨fun _ h => h, [], rfl, fun _ h => by cases h⟩
  obtain ⟨-, qs, hqs, hc⟩ := hS
  exact hc q ((mem_talliesAt_of_append hqs).mp hq) (by rw [hh]; nofun)

/-- **The cast store inside the next cut's store**, in the form of the FG reset obligations at a
bounded store: ancestry and FG states agree with the cut store on the cast store's blocks. -/
theorem castStore_in_cut {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let L := Reads.atCut r v (j + 1)
    ∃ st : Goldilocks.Store (params L).toParams (Header (Fintype.card V)),
      st.Reachable (epbsAC (params L)).genesisPayload ∧ BoundTree st.tree ∧
      q.frame = eraseFrame st.toFrame ∧ (Reads.atCut r v j).node.fg.tree ⊆ st.tree ∧
      st.tree ⊆ L.node.fg.tree ∧ L.node.fg.Anc st.F L.node.fg.F ∧
      (∀ X ∈ st.tree, ∀ Y ∈ st.tree, L.node.fg.Anc X Y → st.Anc X Y) ∧
      ∀ B ∈ st.tree, st.σ B.root = L.node.fg.σ B.root := by
  intro L
  obtain ⟨st, hr, hb, hf, hlo, hhi, hFF⟩ := castStore_of_cast hq hh
  have hr' := (AC.nodeChain_iff.mp (nodeChain_atCut r v (j + 1))).1
  exact ⟨st, hr, hb, hf, hlo, hhi, hFF, fun _ _ _ hY h => Store.anc_of_sub hr hr' hhi hY h,
    fun _ hB => Store.σ_of_sub hr hr' hhi hB⟩

end Family

end Consensus.EpbsGoldilocks

end
