module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A resolved node on the protected line is in the AC domain if its beacon is a viable head
or has a child on the line binding its status. Only FULL needs local payload readiness. -/
theorem outage_status_live_domain (clean : CleanRun r) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) {v : V} {i : Nat} (hi : HonestCut r v i)
    {p : Node} (locks : OutageLiveFastCompatible r p i) {P B : Beacon (Fintype.card V)}
    {status : Status} :
    let L := Reads.atCut r v i
    let st := L.node.fg
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    P ∈ st.tree → P.root = p.root → B ∈ st.tree → st.Anc st.F B → st.Anc B P →
    (B ∈ st.toFrame.viableHeads ∨ ∃ C ∈ st.tree, ChildBinds B C status ∧ st.Anc C P) →
    (status = .full → ReadyPayload (eraseBlock B) (eraseState L.node.ac).holds
      (eraseState L.node.ac).sampled id) →
    AC.domain (Family.params L) (eraseState L.node.ac) Φ Φ.tree ⟨B.root, status⟩ := by
  intro L st Φ hP hp hB hFB hBP hstop ready
  have mapPath {X Y : Beacon (Fintype.card V)} (hFX : st.Anc st.F X) (path : st.Anc X Y) :
      Φ.Anc (eraseBlock X) (eraseBlock Y) := by
    induction path with
    | refl => exact .refl
    | @tail M N hXM edge ih =>
      exact ih.tail ⟨⟨M, ⟨edge.1, hFX.trans hXM⟩, rfl⟩,
        ⟨N, ⟨edge.2.1, (hFX.trans hXM).tail edge⟩, rfl⟩, edge.2.2⟩
  have viable {X : Beacon (Fintype.card V)} (hX : X ∈ st.tree)
      (hFX : st.Anc st.F X) (hXP : st.Anc X P) : eraseBlock X ∈ Φ.viableTree Φ.tree := by
    obtain ⟨_, _, Y, _, hY, hXY⟩ := outage_fg_viable_of_live_fast clean hout hi locks
      hP hp hX hFX hXP
    exact ⟨⟨X, ⟨hX, hFX⟩, rfl⟩, mapPath .refl hFX,
      eraseBlock Y, ⟨Y, ⟨hY.1, hY.2.1⟩, rfl⟩, ⟨Y, hY, rfl⟩,
      mapPath hFX (Goldilocks.Anc.mono (fun _ h => h.1) hXY)⟩
  refine ⟨eraseBlock B, viable hB hFB hBP, rfl, Or.inr ⟨ready, ?_⟩⟩
  rcases hstop with hhead | ⟨C, hC, hbind, hCP⟩
  · exact Or.inl ⟨B, hhead, rfl⟩
  · exact Or.inr ⟨eraseBlock C, viable hC (hFB.tail ⟨hB, hC, hbind.1⟩) hCP, hbind⟩

/-- A carried resolved status at a different root from the held protected tip has a binding
child in the same store, on the line to that tip. This does not cover a terminal status. -/
theorem outage_status_binding_child_of_runExtends (clean : CleanRun r) {v : V} {i : Nat}
    (hi : HonestCut r v i) {P B : Beacon (Fintype.card V)} {status : Status} {p : Node}
    (hst : status ≠ .pending) :
    let st := (Reads.atCut r v i).node.fg
    P ∈ st.tree → P.root = p.root → B ∈ st.tree → p.root ≠ B.root →
    RunExtends r ⟨B.root, status⟩ p → ∃ C ∈ st.tree, ChildBinds B C status ∧ st.Anc C P := by
  intro st hP hp hB hne hpath
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hHon {X : Beacon (Fintype.card V)} (hX : X ∈ st.tree) : X ∈ HonestBlocks r :=
    honestBlocks_of_cut clean.1 hi hX
  have hcoh := heldBlocks_coherent clean.1 clean.2
  have hRoot := hcoh.1.mono honestBlocks_subset_held
  obtain ⟨G, -, hpath⟩ := runExtends_iff.mp hpath
  obtain ⟨s, C, hC, hb, hs, hCp⟩ := extends_child (Φ := ⟨HonestBlocks r, G, ∅⟩)
    hRoot (hHon hB) hpath hne
  obtain ⟨P', hP', hP'r, hCP⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩)
    hRoot hC hCp
  have hEq : P' = P := hRoot hP' (hHon hP) (hP'r.trans hp.symm)
  have hAnc : st.Anc C P := storeAnc_of_held_anc hcoh hr
    (fun _ hX => honestBlocks_subset_held (hHon hX)) (hEq ▸ hCP.mono honestBlocks_subset_held) hP
  have hCst : C ∈ st.tree := by
    by_cases h : C = P
    · exact h ▸ hP
    · exact (hAnc.mem h).1
  exact ⟨C, hCst, hs.resolve_left hst ▸ hb, hAnc⟩

end Consensus.EpbsGoldilocks

end
