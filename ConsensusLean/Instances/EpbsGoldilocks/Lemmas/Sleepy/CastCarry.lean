module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # The Sleepy directed carry at one cast

The single-cast step of `prefixKernel_of_steps`' `carry`, for an origin `x` of any status below a
previous-slot block `T₀` the caster stored before the freeze (`sleepy_cast_extends`): every HEAD
the honest caster emits is at or above `x` in the honest refined tree. It composes
* the walk-input locks compatible with `x` (`castLocks_compatible`), hence the recorded anchor
  comparable with `x` in the cast frame (`walk_anchor_comparable`);
* a viable head of the whole frame above `T₀` (`cast_proposal_viable`);
* C-rows' status cast lemma `nextSlot_cast_above_status` and its run form.
The honest majority of the cast view voting at or above `x` (`hVotes`) is a hypothesis: C-inv's
`nextSlot_view_certificate` supplies it at the assembly. So are the strict-cut event safety
(`hEv`, `hP`), the same-event writers (`hSame`) and the cast frame's root below `T₀` (`hFB₀`,
PSP's `castRoot_comparable`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **One cast of the Sleepy directed carry.** -/
theorem sleepy_cast_extends (hrun : SleepyRun r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {x : Node}
    (hgx : RunExtends r ⟨ep.genesisRoot, .pending⟩ x)
    (hAnch : ∀ l ∈ (Reads.atCut r v j).node.ac.locks, Anchored r j l.target)
    (hEv : ∀ c, EventWithin r j c → CompatibleNodes r x c)
    (hSame : ∀ (i i' : Nat) q' c, (Reads.talliesAt r v j)[i]? = some q →
      (Reads.talliesAt r v j)[i']? = some q' → i' < i →
      Compat.Confirms (Family.params (Reads.atCut r v j)) q' c → CompatibleNodes r x c)
    {k : Nat} (hkj : k ≤ j) {T₀ : Beacon (Fintype.card V)}
    (hT₀k : T₀ ∈ (Reads.atCut r v k).node.fg.tree)
    (hkf : r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
      ((Family.params (Reads.atCut r v j)).slot q.time))
    (hTs : T₀.slot + 1 = a.slot)
    (hxT : Extends q.frame x ⟨T₀.root, .pending⟩)
    (hP : ∀ c, EventWithin r j c → CompatibleNodes r c ⟨T₀.root, .pending⟩)
    (hgb : RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨T₀.root, .pending⟩)
    (hFB₀ : RunExtends r ⟨q.frame.F.root, .pending⟩ ⟨T₀.root, .pending⟩)
    (H K : Finset (Fin (Fintype.card V))) (hHK : H ⊆ K) (hPK : q.heads.participants ⊆ K)
    (hMaj : K.card < 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
      Extends q.frame x c.target ∧ ∀ c' ∈ q.heads.held, c'.signer = k → c' = c) :
    RunExtends r x a.target := by
  have hv := hrun.1.1
  have hnc := hrun.1.2
  -- a viable head of the whole frame above `T₀`
  obtain ⟨hTx, W, hW, hWv, hBW⟩ :=
    cast_proposal_viable hrun hjl hvh hq ha hP hgb hkj hT₀k hFB₀
  -- the walk input's locks and the recorded anchor
  obtain ⟨A, hWI, -, hlocks⟩ := castLocks_compatible hrun.1 hjl hvh hq ha hgx hAnch hEv hSame
  obtain ⟨aq, dq, hqd⟩ := recorded_domain_exists hWI
  obtain ⟨st, hr, hbt, hf, -, -, -, -, -⟩ := Family.castStore_in_cut hq ha
  obtain ⟨st', hst', -, hf', -, hhi', -⟩ := Family.castStore_of_cast hq ha
  have hsubH := store_subset_honestBlocks hv (by omega : j + 1 ≤ r.2.events.length) hvh
  have hst'H : st'.tree ⊆ HonestBlocks r := fun _ h => hsubH (hhi' h)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) q.frame.tree := by
    rw [hf']
    rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    exact congrArg eraseBlock (hinj (hst'H hB.1) (hst'H hC.1) he)
  have hTroot : ∃ B ∈ q.frame.tree, B.root = (⟨T₀.root, .pending⟩ : Node).root :=
    ⟨eraseBlock T₀, hTx, rfl⟩
  have hxroot := root_of_extends_left hTroot hxT
  have hFx : Extends q.frame ⟨q.frame.F.root, .pending⟩ x := by
    rw [hf]
    exact AC.erase_anchored hbt _ (hf ▸ hxroot)
  have hcmp := walk_anchor_comparable hWI hqd hRoot hFx fun l hl _ hlr => by
    rcases hlocks l hl with h | h
    · exact Or.inl (hf' ▸ frame_extends_of_runExtends hinj hst' hst'H (hf' ▸ hxroot)
        (hf' ▸ hlr) h)
    · exact Or.inr (hf' ▸ frame_extends_of_runExtends hinj hst' hst'H (hf' ▸ hlr)
        (hf' ▸ hxroot) h)
  have hext := nextSlot_cast_above_status hv hq ha hqd hkj hT₀k hkf hTx rfl
    (by rw [← hTs]; rfl) (by omega) hxT hcmp H K hHK hPK hMaj hVotes hW hWv hBW
  exact nextSlot_cast_above_run hv hjl hvh hq ha hxroot hext

end Consensus.EpbsGoldilocks

end
