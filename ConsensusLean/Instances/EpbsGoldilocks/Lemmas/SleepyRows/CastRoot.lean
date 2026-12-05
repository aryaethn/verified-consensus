module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore

/-! # The call-time finalized block of a Sleepy cast is comparable with the proposal

At an honest HEAD cast in a Sleepy run, the finalized block of the cast's frame (the cast store's
`F`, not a cut's) is comparable with a held proposal `B₀` compatible with every event up to the
cast. The store's `F` is below its justified block `J` (`cache_invariants`); `J` is genesis or a
high entry, and an entry incompatible with `B₀` carries no horizon-honest attestation (every such
row, released before the cast, names a block comparable with `B₀`, `released_row_comparable`), so
`entry_kept` would keep its height above `J`'s witness, against `h_j < h` (`J_compatible_of_rows`'
argument, with no height floor). Fewer than an FG quorum are faulty at the horizon
(`sleepy_faults_half`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks in
/-- **The cast frame's finalized block is comparable with the proposal.** Under the premises of
`cast_proposal_viable` without the storage facts: an honest cast of `a` at event `j` (tally `q`),
an honest block `B₀` above genesis, and every event before the cast's event `j` compatible with
`⟨B₀, PENDING⟩` (the rows of the cast store are released before `j`,
`held_att_released_before`). -/
theorem castRoot_comparable (hrun : SleepyRun r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {B₀ : Beacon (Fintype.card V)} (hB₀ : B₀ ∈ HonestBlocks r)
    (hP : ∀ x, EventWithin r j x → CompatibleNodes r x ⟨B₀.root, .pending⟩)
    (hgb : RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨B₀.root, .pending⟩) :
    NodesComparable r ⟨q.frame.F.root, .pending⟩ ⟨B₀.root, .pending⟩ := by
  have hv := hrun.1.1
  have hnc := hrun.1.2
  obtain ⟨st, hr, -, hf, -, hhi, -, -, -⟩ := Family.castStore_in_cut hq ha
  have hsub : st.tree ⊆ HonestBlocks r :=
    hhi.trans (store_subset_honestBlocks hv (Nat.succ_le_of_lt hjl) hvh)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hCB := honestChildBinds_iff.mpr (honestChildBinds_of_run hv hnc)
  -- run ancestry between PENDING nodes of honest blocks is honest-tree ancestry
  have conv : ∀ {X Y : Beacon (Fintype.card V)}, X ∈ HonestBlocks r →
      RunExtends r ⟨X.root, .pending⟩ ⟨Y.root, .pending⟩ → Y ∈ HonestBlocks r →
      Anc (HonestBlocks r) X Y := by
    intro X Y hX h hY
    obtain ⟨F, -, hE⟩ := h
    obtain ⟨C, hC, hCr, hXC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hinj hX hE
    obtain rfl : C = Y := hinj hC hY hCr
    exact hXC
  have back : ∀ {X Y : Beacon (Fintype.card V)}, X ∈ HonestBlocks r →
      Anc (HonestBlocks r) X Y → RunExtends r ⟨X.root, .pending⟩ ⟨Y.root, .pending⟩ :=
    fun hX h => runExtends_pending_of_anc hCB hX h .pending
  -- fewer than an FG quorum are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {x | r.2.point.HonestAt (r.2.key x) r.2.horizon}
  have hq' : Hsᶜ.ncard < (Family.params (Reads.atCut r v (j + 1))).toParams.fg.q := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext x
      simp [Hs, EnvPoint.HonestAt]
    have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
      rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
        Set.ncard_coe_finset]
      · rfl
      · rw [r.2.key.surjective.range_eq]
        exact Set.subset_univ _
    have h0 : 0 ≤ r.2.horizon := by
      have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
      have h1 : r.2.cutTime 0 ≤ r.2.cutTime (j + 1) := hlaws.cutTime_mono 0 (j + 1) (by omega) hjl
      have h2 : r.2.cutTime (j + 1) ≤ r.2.horizon := hlaws.cutTime_le_horizon (j + 1) hjl
      exact (show (0 : Time) ≤ r.2.cutTime 0 from le_refl 0).trans (h1.trans h2)
    have hf2 := sleepy_faults_half hrun h0
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  -- the justified block is comparable with `B₀`
  obtain ⟨hFm, hJm, hFJ, ⟨Bj, hBj, hBjJ, hBjhj⟩, -⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ st hr
  have hstinj := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1
  obtain ⟨E, hE, hEr, hEBj, hcase⟩ := ProtocolBlocks.J_entry_of_reachable hr hBj
  obtain rfl : E = st.J := hstinj hE hJm (hEr.trans hBjJ)
  have hJB : Anc (HonestBlocks r) st.J B₀ ∨ Anc (HonestBlocks r) B₀ st.J := by
    rcases hcase with hg | ⟨hEh, hETh⟩
    · left
      obtain ⟨Fh, -, hE'⟩ := hgb
      have hJr : st.J.root = ep.genesisRoot := by rw [hg]; rfl
      have h := anc_of_extends (Φ := ⟨HonestBlocks r, Fh, ∅⟩) hinj (hsub hJm)
        (i := .pending) (y := ⟨B₀.root, .pending⟩) (by rw [hJr]; exact hE')
      obtain ⟨C, hC, hCr, hJC⟩ := h
      obtain rfl : C = B₀ := hinj hC hB₀ hCr
      exact hJC
    · by_contra hc
      have hrow : ∀ W ∈ st.tree, ∀ a ∈ W.fgPayload, a.T = st.J.root → a.val ∉ Hs := by
        intro W hW a haW haT haH
        have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
        obtain ⟨j', hj', t, o, hs, ho, hom⟩ := held_att_released_before hv hn (hhi hW) haW haH
        have hcmp := released_row_comparable hrun hP hgb (attest_locks_anchored hv) hs ho hom hj'
          haH haT.symm
        rcases nodesComparable_iff.mp hcmp with h | h
        · exact hc (Or.inl (conv (hsub hJm) h hB₀))
        · exact hc (Or.inr (conv hB₀ h (hsub hJm)))
      have h₁ := (ProtocolBlocks.entry_kept hr hq' hrow hEBj hETh).1
      have h₂ := ProtocolBlocks.hj_lt_h hr hBj
      omega
  -- so is the finalized block below it
  have hFJ' : Anc (HonestBlocks r) st.F st.J := Goldilocks.Anc.mono hsub hFJ
  have hFB : Anc (HonestBlocks r) st.F B₀ ∨ Anc (HonestBlocks r) B₀ st.F := by
    rcases hJB with h | h
    · exact Or.inl (hFJ'.trans h)
    · exact anc_comparable_of_common hinj hFJ' h
  have hFr : q.frame.F.root = st.F.root := by rw [hf]; rfl
  rw [hFr, nodesComparable_iff]
  rcases hFB with h | h
  · exact Or.inl (back (hsub hFm) h)
  · exact Or.inr (back hB₀ h)

end Consensus.EpbsGoldilocks

end
