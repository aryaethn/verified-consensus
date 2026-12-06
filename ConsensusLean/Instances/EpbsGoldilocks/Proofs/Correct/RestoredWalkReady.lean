module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.EarlierFullReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The restored cast walk: FULL readiness

At a restored cast `v` (slot `s + 1`, reader `y`, emitting entry `p` of event `i`) after an
emitted predecessor `u` of slot `s`, every FULL node of the cast frame below a node `P ⪯ u.target`
has a ready payload in the emitting walk's input state `A`, sampled before `ts (s + 1) + Δ`.

The frame is the erasure of the store before the call, so a FULL frame node below `P` is the
erasure of an honest stored block whose FULL node is below `u.target` in the run. The
predecessor's FULL sources reach the call's pre-state in time (`restored_full_ready_at_call`),
with a sample before the cast's event, which is at most `ts (s + 1) + Δ`; the walk's input state
`A` keeps the pre-state's envelopes and observations (`restored_cast_walk_full_ready`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A FULL frame node below the protected node has a ready payload in the walk's input.** -/
theorem restored_cast_walk_full_ready (clean : CleanRun r) {avail : PayloadId → Time → Prop}
    (adm : Admissible ep r avail) {b₁ : Time} (post : PostStopService r b₁)
    {v u : HeadVote (Fintype.card V)} {i p j : Nat} {q : Tally (Fintype.card V)} {P : Node}
    (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i) (hqv : q.emittedHead = some v)
    (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (prior : EmittedAt r u j) (slot : v.slot = u.slot + 1)
    (restore : b₁ ≤ 4 * r.1.ΔAC * u.slot + r.1.ΔAC) (path : RunExtends r P u.target)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key v.signer) i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r (r.2.key v.signer) i)))}
    (he : (eventLog r (r.2.key v.signer) i)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hqf : q.frame = eraseFrame ℓ.frame)
    {A : State (Family.params (Reads.atCut r (r.2.key v.signer) i)).n}
    (hE : e.acPre.envelopes ⊆ A.envelopes) (hO : e.acPre.observations ⊆ A.observations) :
    let sp := Family.params (Reads.atCut r (r.2.key v.signer) i)
    ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ P →
      ReadyPayload C A.holds (fun E => ∃ t < sp.ts (sp.slot q.time) + sp.Δ,
        (⟨E.slot, E.root, E.payload⟩, t) ∈ A.observations) id := by
  intro sp C hC hCP
  have hv := clean.1
  set y := r.2.key v.signer
  obtain ⟨hi, hy, _⟩ := honestHeadAt_iff.mp cast
  have awake := cast_awakeOnClosed hv hq hqv hy
  rw [slot, Nat.add_sub_cancel] at awake
  have hi' : HonestCut r y (i + 1) := ⟨Nat.succ_le_of_lt hi, hy⟩
  have hframe := acCall_frame_eq_replay he hc
  have sub : (fgBeforeCall r y i p).tree ⊆ HonestBlocks r :=
    fun _ h => honestBlocks_of_cut hv hi' ((fgBeforeCall_tree_bounds y i p).2 h)
  rw [hqf, hframe] at hC hCP
  obtain ⟨D, ⟨hD, -⟩, rfl⟩ := hC
  have hDh := sub hD
  have hrun : RunExtends r ⟨D.root, .full⟩ u.target :=
    RunExtends.trans ⟨D, hDh, extends_of_erase (Ψ := (fgBeforeCall r y i p).toFrame)
      (Φ := ⟨HonestBlocks r, D, ∅⟩) (fun _ h => sub h.1) hCP⟩ path
  obtain ⟨E, ⟨t, ht⟩, bind, τ, hτ, hobs⟩ :=
    restored_full_ready_at_call clean adm post cast prior slot restore awake he hDh hrun
  -- the cast's event is at most the cast slot's vote deadline
  obtain ⟨-, hjt, hlo, hhi⟩ := head_cast_sends hv hq hqv
  have hΔ := r.1.ΔAC_pos
  have hslot : sp.slot q.time = v.slot := by
    apply ProtocolBlocks.slot_of_mem
    · change 4 * r.1.ΔAC * (v.slot : Int) ≤ q.time
      rw [← hjt]; exact hlo
    · change q.time < 4 * r.1.ΔAC * ((v.slot + 1 : Nat) : Int)
      rw [← hjt]; push_cast; linarith
  refine ⟨E, ⟨t, hE ht⟩, bind, τ, ?_, hO hobs⟩
  rw [hslot]
  change τ < 4 * r.1.ΔAC * (v.slot : Int) + r.1.ΔAC
  exact hτ.trans_le hhi

end Consensus.EpbsGoldilocks.Correct

end
