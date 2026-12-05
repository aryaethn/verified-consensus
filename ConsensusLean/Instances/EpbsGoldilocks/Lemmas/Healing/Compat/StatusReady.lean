module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusParts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! # Readiness of the carried line (`StatusReadyInput`)

The readiness retreat of `AC.tryHead` (Spec/AC.lean:289-295) needs every FULL edge at or below
the source sampled before the HEAD deadline. A FULL edge strictly below the source's beacon `P`
is a block `C` whose child `D` towards `P` binds it FULL; `LineSampled` (Joint.lean) gives its
sample at the cut before the cast's event, for blocks of that cut's store. The cast frame may hold
blocks received earlier in the event, but those below `P` are already in the cut's store: the cut
store holds `P` and its parent chain, and the cast store contains the cut store with the same
roots (`castStore_in_cut`, Batch/CastStore.lean). The FULL edge at `P` itself, for a FULL source,
is the named FULL-domain retention `StatusFullRetained`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: the source's line is sampled at the cast** (`LockLineSampled`, Joint.lean, at
the source's beacon): the voter's store before the event holds the source's beacon `P`, and the
FULL edges below `P` are sampled before the HEAD deadline. -/
def StatusLineSampled (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
    ∃ P ∈ (Reads.atCut r (r.2.key c.signer) j).node.fg.tree, P.root = L.target.root ∧
      LineSampled r P c.slot (r.2.key c.signer) j

theorem statusLineSampled_iff {Q : Lock → Nat → Prop} {z : Time} : StatusLineSampled r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
      ∃ P ∈ (Reads.atCut r (r.2.key c.signer) j).node.fg.tree, P.root = L.target.root ∧
        LineSampled r P c.slot (r.2.key c.signer) j := Iff.rfl

/-- **Named input: FULL-domain retention.** For a FULL source, the voter of a later cast above
it has, before the event, sampled the source beacon's payload before the HEAD deadline. Without
sample service it fails (X4: an honest voter without the sample votes EMPTY above a FULL lock). -/
def StatusFullRetained (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status = .full → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      ∀ C ∈ q.frame.tree, C.root = L.target.root →
        ReadyPayload C
          (fun p => ∃ u, (p, u) ∈ (Reads.atCut r (r.2.key c.signer) j).node.ac.envelopes)
          (fun p => ∃ u < (Family.params (Reads.atCut r (r.2.key c.signer) j)).ts c.slot +
            (Family.params (Reads.atCut r (r.2.key c.signer) j)).Δ,
            (⟨p.slot, p.root, p.payload⟩, u) ∈
              (Reads.atCut r (r.2.key c.signer) j).node.ac.observations) id

theorem statusFullRetained_iff {Q : Lock → Nat → Prop} {z : Time} : StatusFullRetained r Q z ↔
    ∀ L n, Q L n → L.target.status = .full → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        ∀ C ∈ q.frame.tree, C.root = L.target.root →
          ReadyPayload C
            (fun p => ∃ u, (p, u) ∈ (Reads.atCut r (r.2.key c.signer) j).node.ac.envelopes)
            (fun p => ∃ u < (Family.params (Reads.atCut r (r.2.key c.signer) j)).ts c.slot +
              (Family.params (Reads.atCut r (r.2.key c.signer) j)).Δ,
              (⟨p.slot, p.root, p.payload⟩, u) ∈
                (Reads.atCut r (r.2.key c.signer) j).node.ac.observations) id := Iff.rfl

/-- In a store containing a reachable store with the same roots, ancestry down to a block of the
smaller store stays in it. -/
private theorem anc_in_sub {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st st' : Goldilocks.Store P ACP} (hr : st.Reachable acp₀) (hsub : st.tree ⊆ st'.tree)
    (hinj : Set.InjOn (fun B : Goldilocks.NodeBlock P ACP => B.root) st'.tree)
    {X Y : Goldilocks.NodeBlock P ACP}
    (h : st'.Anc X Y) (hY : Y ∈ st.tree) : X ∈ st.tree ∧ st.Anc X Y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨hY, .refl⟩
  | head hXE _ ih =>
    obtain ⟨hE, hEA⟩ := ih
    obtain ⟨hX', hE', hpar⟩ := hXE
    obtain ⟨X'', hX'', hX''r⟩ := Consensus.EpbsGoldilocks.Store.parent_held hr hE hpar
    obtain rfl := hinj (hsub hX'') hX' hX''r
    exact ⟨hX'', Relation.ReflTransGen.head ⟨hX'', hE, hpar⟩ hEA⟩

/-- **Readiness of the carried line** from the sampled line and FULL-domain retention. -/
theorem statusReadyInput_of_lineSampled {Q : Lock → Nat → Prop} {z : Time}
    (hLS : StatusLineSampled r Q z)
    (hRet : StatusFullRetained r Q z) : StatusReadyInput r Q z := by
  rw [statusReadyInput_iff]
  intro L n hL hst c j hc hjz hlt hab q hq hqe _ C hC hext
  obtain ⟨st, hr, -, hfr, hcut, -⟩ := Family.castStore_in_cut hq hqe
  have hstinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) st.tree :=
    (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1.1
  have hFinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) q.frame.tree :=
    hfr ▸ AC.erase_injOn hr
  rcases hext.cases_head with he | ⟨w, hw1, hw⟩
  · have hfull : L.target.status = .full := by rw [← he]
    exact statusFullRetained_iff.mp hRet L n hL hfull c j hc hjz hlt hab q hq hqe C hC
      (by rw [← he])
  obtain ⟨A, hA, hAr, h1 | ⟨hwp, D, hD, hDr, hbind⟩⟩ := hw1
  · cases h1.1
  obtain rfl : A = C := hFinj hA hC hAr
  have hw' : Extends q.frame ⟨D.root, .pending⟩ L.target := by
    have : w = ⟨D.root, .pending⟩ := by
      cases w; simp only [Node.mk.injEq]; exact ⟨hDr.symm, hwp⟩
    rw [← this]; exact hw
  obtain ⟨B', hB', hB'r, hDB'⟩ := anc_of_extends hFinj hD hw'
  obtain ⟨P₀, hP₀, hP₀r, hLS'⟩ := statusLineSampled_iff.mp hLS L n hL hst c j hc hjz hlt hab
  have hrj := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key c.signer) j)).1
  rw [hfr] at hD hC hB' hDB'
  obtain ⟨D₀, hD₀, rfl⟩ := hD
  obtain ⟨C₀, hC₀, rfl⟩ := hC
  obtain ⟨B₀, hB₀, rfl⟩ := hB'
  obtain ⟨B₁, hB₁, hB₁e, hDB₁⟩ :=
    anc_of_anc_erase (hstinj.mono (fun _ h => h.1 : st.toFrame.tree ⊆ st.tree)) hD₀ hDB'
  have hB₁st : B₁ ∈ st.tree := hB₁.1
  obtain rfl : P₀ = B₁ := (hstinj hB₁st (hcut hP₀)
    ((root_of_erase hB₁e).trans (hB'r.trans hP₀r.symm))).symm
  have hDP : st.Anc D₀ P₀ := Goldilocks.Anc.mono (fun _ h => h.1) hDB₁
  obtain ⟨hD₀j, hD₀P⟩ := anc_in_sub hrj hcut hstinj hDP hP₀
  obtain ⟨C', hC'j, hC'r⟩ := Consensus.EpbsGoldilocks.Store.parent_held hrj hD₀j hbind.1
  obtain rfl : C' = C₀ := hstinj (hcut hC'j) hC₀.1 hC'r
  obtain ⟨e, ⟨u, hu⟩, hbinds, u', hu', hobs⟩ :=
    lineSampled_iff.mp hLS' C' hC'j D₀ hD₀j hbind.1 hbind.2.2 hD₀P
  exact ⟨e, ⟨u, hu⟩, hbinds, u', hu', hobs⟩

end Consensus.EpbsGoldilocks

end
