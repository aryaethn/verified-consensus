module
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Geometry
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers

public section

/-! # Witnessed timeout: today's stores are witnessed stores

A store of today's rules, with `K` its own tree (`KStore.ofStore`), is reachable under the
witnessed rules (`wReachable_ofStore`): every block today's `fg_on_block` accepts names, in each
timeout at its parent's height, the parent's entry (`gated_eq_Th_of_stateTransition`), which the
tree holds, and is accepted by `stateTransitionW` with the same state
(`stateTransitionW_of_stateTransition`); it extends `Σ.F`, so `keep` and `acceptT` write what
`fg_on_block` writes.

So the witnessed frame lemmas apply to the runs of today's rules with `K = Σ.T`, where the
`occurrence` premise of `WitnessedRead` is the injectivity of the honest blocks. This checks the
instantiation of the witnessed frame argument in the existing outage run; once a run keeps `K` in
its trace, `ofStore` is replaced by the trace's store and `occurrence` by that run's bridge. Under
the witnessed rules this module does not apply: it rests on `gated_eq_Th_of_stateTransition` and
on normalization being the identity for blocks valid today (`stateTransitionW_of_stateTransition`);
A witnessed run replaces it with reachability through the real handler, `keep` and the gate. -/

namespace Consensus.Goldilocks

namespace KStore

variable {P : Params} {ACP : Type}

/-- A store of today's rules as a store with a dependency store: `K` is its tree. -/
abbrev ofStore (st : Store P ACP) : KStore P ACP := { toStore := st, kept := st.blocks }

@[simp] theorem ofStore_toStore (st : Store P ACP) : (ofStore st).toStore = st := by rfl

@[simp] theorem ofStore_kept (st : Store P ACP) : (ofStore st).kept = st.blocks := by rfl

theorem ofStore_keptSet (st : Store P ACP) : (ofStore st).keptSet = st.tree := by
  ext B
  rw [mem_keptSet]
  rfl

/-- Two stores with dependency stores are equal when their FG parts and `K`s are. -/
theorem ext_iff' {a b : KStore P ACP} : a = b ↔ a.toStore = b.toStore ∧ a.kept = b.kept := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    cases a
    cases b
    cases h1
    cases h2
    rfl

/-- **Today's stores are witnessed stores.** A store reachable under today's handlers, with `K`
its tree, is reachable under the witnessed rules. -/
theorem wReachable_ofStore {acp₀ : ACP} {st : Store P ACP} (h : st.Reachable acp₀) :
    WReachable acp₀ (ofStore st) := by
  induction h with
  | refl =>
    have : ofStore (Store.init acp₀ : Store P ACP) = init acp₀ := by
      refine ext_iff'.2 ⟨(init_toStore acp₀).symm, ?_⟩
      rw [ofStore_kept, init_kept]
    rw [this]
    exact Reachable.init
  | @tail st st' hr hs ih =>
    rcases hs with ⟨B, hB⟩ | ⟨a, rfl⟩
    · obtain ⟨pr, σ', hpr, hnew, hpar, hA, hσ', rfl⟩ := Store.onBlock_eq_some hB
      have hR : st.Reachable acp₀ := hr
      set st₁ : KStore P ACP := { ofStore st with
        kept := Function.update st.blocks B.root (some B),
        σ := Function.update st.σ B.root σ' } with hst₁
      have hkeep : keep (P.fg.stateTransitionW) FG.gated (ofStore st) B = some st₁ := by
        refine (keep_eq_some_iff _ _).2 ⟨pr, σ', hpr, hnew, hpar, fun w hw => ?_,
          P.fg.stateTransitionW_of_stateTransition hσ', rfl⟩
        obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 hpar
        have hXr : X.root = pr := Store.Reachable.blocks_root hR hX
        have hXt : X ∈ st.tree := by
          change st.blocks X.root = some X
          rw [hXr]
          exact hX
        obtain ⟨⟨E, hE, hEr, -⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hR X hXt
        change (st.blocks w).isSome
        rw [P.fg.gated_eq_Th_of_stateTransition hσ' hw, ← hXr, ← hEr,
          (hE : st.blocks E.root = some E)]
        rfl
      refine Reachable.block B ih ((onBlock_eq_some_iff _ _).2 ⟨_, hkeep, ?_⟩)
      have hA' : Goldilocks.Anc (insert B st₁.tree) st₁.F B := hA
      refine ext_iff'.2 ⟨?_, ?_⟩
      · have h1 : st₁.σ B.root = σ' := by rw [hst₁]; exact Function.update_self ..
        rw [acceptT_of_anc hA', h1]
      · rw [acceptT_kept]
        obtain ⟨atts, he⟩ := Store.addAtts_eq (Store.updateFinality
          { st with blocks := Function.update st.blocks B.root (some B),
                    σ := Function.update st.σ B.root σ' } σ') B.fgPayload
        rw [ofStore_kept, he]
        exact (Store.updateFinality_spec _ _).1
    · refine Reachable.attestation a ih |> fun h' => ?_
      have : onAttestation (ofStore st) a = ofStore (st.onAttestation a) :=
        ext_iff'.2 ⟨onAttestation_toStore _ _, by
          rw [onAttestation_kept, ofStore_kept, ofStore_kept]
          obtain ⟨atts, he⟩ := Store.onAttestation_eq st a
          rw [he]⟩
      rw [← this]
      exact h'

end KStore

end Consensus.Goldilocks

end
