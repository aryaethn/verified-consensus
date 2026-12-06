module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined

/-! # A live lock target at an honest AC call is below its stored target

`AC.live` clips each unexpired stored lock rooted in the frame down to the deepest node of its
line in the walk domain (`AC.mem_live`), so a live target extends to its stored target in the
call's erased frame. At an honest logged call that frame is the honest FG store before the call
(`acCall_frame_eq_replay`, `fgBeforeCall_honestBlocks`), so the extension holds in the run
(`live_target_runExtends_stored`). Hence a node compatible with every unexpired stored lock
rooted in the frame is compatible with every live target (`live_compatible_of_stored`), the
premise of a writer's non-veto at the call. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- Honest blocks carry no payment evidence. -/
private theorem erase_honest' {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r) :
    eraseBlock X = X := by
  obtain ⟨y, i, -, -, -, -, -, hXt⟩ := hX
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((Family.store_header_retained r y i X).mp hXt)
  have h := ((Family.headers_iff _).mp (Family.headers_atCut r y i) e he).2.1
  obtain ⟨⟨_, _, _, _, _, _, ⟨_, _, _, ev⟩⟩, _⟩ := e
  change ev = [] at h
  subst h
  rfl

/-- **A path of an honest AC call's erased frame is a run path.** -/
theorem runExtends_of_callFrame (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hy : r.2.point.HonestAt y (evtTime r j)) {a b : Node}
    (h : Extends (eraseFrame ℓ.frame) a b) : RunExtends r a b := by
  have hjl : j < r.2.events.length := by
    by_contra! hj
    simp [eventLog, List.getElem?_eq_none hj] at he
  have hf := acCall_frame_eq_replay he hc
  have hsub := fgBeforeCall_honestBlocks hv hjl hy (p := p)
  have htree : (eraseFrame ℓ.frame).tree ⊆ HonestBlocks r := by
    rintro _ ⟨B, hB, rfl⟩
    rw [hf] at hB
    have hBH := hsub hB.1
    exact (show eraseBlock B = B from erase_honest' hBH) ▸ hBH
  have hF : (eraseFrame ℓ.frame).F ∈ (eraseFrame ℓ.frame).tree := by
    rw [hf]
    have hr := reachable_fgBeforeCall (r := r) y j p
    exact ⟨_, ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hr).1, .refl⟩, rfl⟩
  exact ⟨_, htree hF, extends_mono (Ψ := ⟨HonestBlocks r, _, ∅⟩) htree h⟩

/-- **A live lock target at an honest AC call is below its stored target.** Every lock live at
the call's erased pre-state and frame comes from an unexpired stored lock rooted in the frame, of
its slot and speed, whose target extends the live target in the run. -/
theorem live_target_runExtends_stored (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hy : r.2.point.HonestAt y (evtTime r j)) {t : Time} {l : Lock}
    (hl : l ∈ AC.live (Family.params (Reads.atCut r y j)) (eraseState e.acPre)
      (eraseFrame ℓ.frame) t) :
    ∃ l₀ ∈ (eraseState e.acPre).locks, (Family.params (Reads.atCut r y j)).slot t ≤ l₀.expiry ∧
      (∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = l₀.target.root) ∧
      l.slot = l₀.slot ∧ l.fast = l₀.fast ∧ RunExtends r l.target l₀.target := by
  obtain ⟨l₀, hl₀, hexp, hroot, hs, hf, -, -, hext⟩ := AC.mem_live hl
  exact ⟨l₀, hl₀, hexp, hroot, hs, hf, runExtends_of_callFrame hv he hc hy hext⟩

/-- **Compatibility with the stored locks gives compatibility with the live targets** at an
honest AC call: a node compatible with every unexpired stored lock rooted in the call's frame is
compatible with every live target (`live_target_runExtends_stored`, `nodesComparable_of_common`
when the node is below the stored target). -/
theorem live_compatible_of_stored (clean : CleanRun r) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hy : r.2.point.HonestAt y (evtTime r j)) {t : Time} {a : Node}
    (hstored : ∀ l₀ ∈ (eraseState e.acPre).locks,
      (Family.params (Reads.atCut r y j)).slot t ≤ l₀.expiry →
      (∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = l₀.target.root) →
      CompatibleNodes r a l₀.target) :
    ∀ l ∈ AC.live (Family.params (Reads.atCut r y j)) (eraseState e.acPre)
      (eraseFrame ℓ.frame) t, CompatibleNodes r a l.target := by
  intro l hl
  obtain ⟨l₀, hl₀, hexp, hroot, -, -, hll₀⟩ := live_target_runExtends_stored clean.1 he hc hy hl
  rcases hstored l₀ hl₀ hexp hroot with hal | hla
  · exact nodesComparable_iff.mp (nodesComparable_of_common clean.1 clean.2 hal hll₀)
  · exact Or.inr (runExtends_trans hll₀ hla)

end Consensus.EpbsGoldilocks

end
