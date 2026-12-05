module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DomainLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable

/-! # Outage viability at an actual AC call

The compatibility premise ranges over the replayed store, including rows first
visible during the event. The outer post-cut is used only to establish that the
replayed beacons belong to the honest tree. -/

public section

namespace Consensus.EpbsGoldilocks

open Family FGProjection.RunCuts Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Under the outage fault bound, a beacon on the protected line is viable in
the exact erased AC frame, provided each honest row in the replayed store
is refined-compatible with the protected node. -/
theorem outage_fg_viable_at_call (clean : CleanRun r) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) {y : V} {i q : Nat}
    {e : LogEntry (params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[q]? = some e) (hc : e.cut = .ac ℓ)
    (hi : HonestCut r y (i + 1)) {a : Node} {P W : Beacon (Fintype.card V)} :
    let st := fgBeforeCall r y i q
    P ∈ st.tree → P.root = a.root → W ∈ st.tree → st.Anc st.F W → st.Anc W P →
    (∀ Y ∈ st.tree, ∀ row ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1)) →
      CompatibleNodes r a ⟨row.T, .pending⟩) →
    eraseBlock W ∈ (eraseFrame ℓ.frame).viableTree (eraseFrame ℓ.frame).tree := by
  intro st hP hPr hW hFW hWP hRows
  rw [acCall_frame_eq_replay he hc]
  have hr := reachable_fgBeforeCall (r := r) y i q
  have hcoh := heldBlocks_coherent clean.1 clean.2
  have hHon : st.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks clean.1 hi.1 hi.2 ((fgBeforeCall_tree_bounds y i q).2 h)
  have hHeld : st.tree ⊆ HeldBlocks r := fun _ h => honestBlocks_subset_held (hHon h)
  let t := r.2.cutTime (i + 1)
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) t}
  have hq : Hᶜ.ncard < (params (Reads.atCut r y i)).toParams.fg.q := by
    have hEq : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt t) : Set V) := by
      ext k
      simp [H, EnvPoint.HonestAt]
    rw [hEq, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · have htrace := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
      exact outage_fg_faults_lt hout (htrace.cutTime_mono 0 (i + 1) (Nat.zero_le _) hi.1)
        (htrace.cutTime_le_horizon (i + 1) hi.1)
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hTargets : ∀ Y ∈ st.tree, ∀ row ∈ Y.fgPayload, row.val ∈ H → 0 < row.h →
      ∀ E ∈ st.tree, E.root = row.T → st.Anc E P ∨ st.Anc P E := by
    intro Y hY row hrow hrowH _ E hE hEr
    have hcmp := rootsComparable_of_nodesComparable clean.1 clean.2 ⟨P, hHon hP, hPr⟩
      ⟨E, hHon hE, hEr⟩ (nodesComparable_iff.mpr (hRows Y hY row hrow hrowH))
    rcases rootsComparable_iff.mp hcmp P (hHeld hP) hPr E (hHeld hE) hEr with h | h
    · exact Or.inr (storeAnc_of_held_anc hcoh hr hHeld h hE)
    · exact Or.inl (storeAnc_of_held_anc hcoh hr hHeld h hP)
  obtain ⟨_, hFW', D, _, hD, hWD⟩ := ProtocolBlocks.mem_viableTree_of_line hr hq 0 hTargets
    hW hFW hWP (Goldilocks.Store.entry_input hr W.root).1
  exact ⟨⟨W, ⟨hW, hFW⟩, rfl⟩, anc_erase hFW', eraseBlock D,
    ⟨D, ⟨hD.1, hD.2.1⟩, rfl⟩, ⟨D, hD, rfl⟩, anc_erase hWD⟩

/-- In the actual pre-call AC state, a top node on the protected line gives a
domain down to each of its refined ancestors. A PENDING top needs no stopping
witness; a refined top must be a viable head or have a binding child on the
protected line. Readiness is checked in the call's own AC state. -/
theorem outage_domain_on_line_at_call (clean : CleanRun r) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) {y : V} {i q : Nat}
    {e : LogEntry (params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[q]? = some e) (hc : e.cut = .ac ℓ)
    (hi : HonestCut r y (i + 1)) {a x : Node} {P W : Beacon (Fintype.card V)} :
    let st := fgBeforeCall r y i q
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    P ∈ st.tree → P.root = a.root → W ∈ st.tree → W.root = x.root → st.Anc st.F W → st.Anc W P →
    (∀ Y ∈ st.tree, ∀ row ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1)) →
      CompatibleNodes r a ⟨row.T, .pending⟩) →
    (∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ x → ReadyPayload B A.holds A.sampled id) →
    (x.status ≠ .pending → W ∈ st.toFrame.viableHeads ∨
      ∃ C ∈ st.tree, ChildBinds (eraseBlock W) (eraseBlock C) x.status ∧ st.Anc C P) →
    ∀ b, Extends Φ b x → AC.domain (params (Reads.atCut r y i)) A Φ Φ.tree b := by
  intro st A Φ hP hPr hW hWr hFW hWP hRows hReady hTop
  have hr := reachable_fgBeforeCall (r := r) y i q
  have hFrame : Φ = eraseFrame st.toFrame := congrArg eraseFrame (acCall_frame_eq_replay he hc)
  have hRoot := hFrame.symm ▸ AC.erase_injOn hr
  have hRooted : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B := by
    rw [hFrame]
    rintro _ ⟨B, hB, rfl⟩
    have hFB := hB.2
    clear hB
    apply anc_erase (Φ := st.toFrame)
    induction hFB with
    | refl => exact .refl
    | tail hFY hYC ih => exact ih.tail ⟨⟨hYC.1, hFY⟩, ⟨hYC.2.1, hFY.tail hYC⟩, hYC.2.2⟩
  have viable {B : Beacon (Fintype.card V)} (hB : B ∈ st.tree) (hFB : st.Anc st.F B)
      (hBP : st.Anc B P) : eraseBlock B ∈ Φ.viableTree Φ.tree :=
    outage_fg_viable_at_call clean hout he hc hi hP hPr hB hFB hBP hRows
  refine AC.domain_on_line_tree hRoot hRooted (viable hW hFW hWP) hWr.symm hReady ?_
  intro hs
  rcases hTop hs with hHead | ⟨C, hC, hBind, hCP⟩
  · exact Or.inl (hFrame.symm ▸ ⟨W, hHead, rfl⟩)
  · exact Or.inr ⟨eraseBlock C, viable hC (hFW.tail ⟨hW, hC, hBind.1⟩) hCP, hBind⟩

end Consensus.EpbsGoldilocks

end
