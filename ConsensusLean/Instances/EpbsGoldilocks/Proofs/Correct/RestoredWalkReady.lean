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
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.VoterDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover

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

/-- A path into a node is the node itself or passes through the node's PENDING form. -/
theorem extends_into_cases {n : Nat} {Φ : Frame n} {y : Node} {R : Nat} {st : Status}
    (h : Extends Φ y ⟨R, st⟩) : y = ⟨R, st⟩ ∨ Extends Φ y ⟨R, .pending⟩ := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, hyc, hc⟩
  · exact Or.inl h.symm
  obtain ⟨B, -, hBr, hcase⟩ := hc
  rcases hcase with ⟨hcs, hr, -⟩ | ⟨hp, -⟩
  · right
    obtain ⟨cr, cs⟩ := c
    change cs = .pending at hcs
    change R = B.root at hr
    subst hcs
    change B.root = cr at hBr
    rw [hr, hBr]
    exact hyc
  · change st = .pending at hp
    subst hp
    exact Or.inr h

open Classical in
/-- **The restored cast walk's recorded domain holds every node below the protected node**,
given a frozen viable head on the same refined line. `P` is below the predecessor's target in the
cast frame; the target's block is in the caster's store at a cut before the freeze; the cast
cut's pools are in the walk input `A`; and a viable head `W` above `P` (with `P`'s binding) has
its whole line in the walk's domain set. A FULL target supplies its own readiness and stamp. -/
theorem restored_cast_walk_domain (clean : CleanRun r) {y : V} {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i)
    {v : HeadVote (Fintype.card V)} (hqv : q.emittedHead = some v)
    (hy : r.2.point.HonestAt y (evtTime r i))
    {u : HeadVote (Fintype.card V)} {j : Nat} (prior : EmittedAt r u j)
    (slot : v.slot = u.slot + 1) {A : State (Fintype.card V)}
    (hWI : WalkInput (Family.params (Reads.atCut r y i)) q false A)
    (hKeep : ∀ e ∈ (Reads.atCut r y i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    (hEnv : ∀ e ∈ (Reads.atCut r y i).node.ac.envelopes, e ∈ A.envelopes)
    (hObs : ∀ e ∈ (Reads.atCut r y i).node.ac.observations, e ∈ A.observations)
    {aq : Node} {dq : Node → Prop} (hqd : q.walkDomain = some (aq, dq))
    {k : Nat} (hki : k ≤ i) {B₀ : Beacon (Fintype.card V)}
    (hB₀ : B₀ ∈ (Reads.atCut r y k).node.fg.tree) (hB₀r : B₀.root = u.target.root)
    (hkf : r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r y i))
      ((Family.params (Reads.atCut r y i)).slot q.time))
    {P : Node} (pathF : Extends q.frame P u.target)
    {W : Beacon (Fintype.card V)} (hW : W ∈ q.frame.tree) (hWv : W ∈ q.frame.viableHeads)
    (hPW : Extends q.frame P ⟨W.root, .pending⟩)
    (frozen : ∀ B ∈ q.frame.tree, q.frame.Anc B W →
      B ∈ voterDomainSet (Family.params (Reads.atCut r y i)) A q.frame q.time)
    (fullTarget : u.target.status = .full → ∀ B ∈ q.frame.tree, B.root = u.target.root →
      ReadyPayload B A.holds A.sampled id ∧
      A.targetStamp u.target < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze
        (Family.params (Reads.atCut r y i)) ((Family.params (Reads.atCut r y i)).slot q.time))) :
    ∀ z, Extends q.frame z P → dq z := by
  have hv := clean.1
  let sp := Family.params (Reads.atCut r y i)
  obtain ⟨-, -, -, -, -, -, hinj, -⟩ := walkInput_of_head_cast_lower r hv hq hqv
  obtain ⟨hFrame, -, -⟩ := castFrame_line hv hq hqv
  have hlen : i + 1 ≤ r.2.events.length := (head_cast_sends hv hq hqv).1.2.1
  obtain ⟨st, -, -, hf, -, hhi, -⟩ := Family.castStore_in_cut hq hqv
  -- every frame block is the erasure of an honest block
  have honestFrame : ∀ B ∈ q.frame.tree, ∃ D ∈ HonestBlocks r, eraseBlock D = B := by
    intro B hB
    rw [hf] at hB
    obtain ⟨D, hD, rfl⟩ := hB
    exact ⟨D, honestBlocks_of_cut hv ⟨hlen, hy⟩ (hhi hD.1), rfl⟩
  have hk' : k ≤ r.2.events.length := hki.trans (Nat.le_of_succ_le hlen)
  have hB₀h : B₀ ∈ HonestBlocks r := by
    refine honestBlocks_of_cut hv ⟨hk', fun hf => hy (r.2.faultyAt_mono ?_ hf)⟩ hB₀
    exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono k (i + 1)
      (by omega) hlen
  obtain ⟨hB₀s, hpend⟩ := emitted_target_shape hv clean.2 prior hB₀h hB₀r
  have ha1 : 0 < v.slot := by omega
  have hB₀v : B₀.slot < v.slot := by omega
  have checks := cast_full_checks_of_early_cut hv hq hqv ha1 hki hB₀ hB₀v hKeep hEnv hObs hkf hinj
  -- the line below `P` is viable in the walk's domain set through `W`
  have hWS : W ∈ voterDomainSet sp A q.frame q.time := frozen W hW .refl
  have below {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree) {st' : Status}
      (h : Extends q.frame ⟨B.root, st'⟩ ⟨W.root, .pending⟩) : q.frame.Anc B W := by
    obtain ⟨D, hD, hDr, hBD⟩ := anc_of_extends hinj hB h
    obtain rfl : D = W := hinj hD hW hDr
    exact hBD
  have hx : ∃ B ∈ q.frame.tree, B.root = P.root := root_of_extends_left ⟨W, hW, rfl⟩ hPW
  have hViable : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .pending⟩ P →
      B ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time) := by
    intro B hB hBP
    have hBW := below hB (hBP.trans hPW)
    exact ⟨frozen B hB hBW, hFrame B hB, W, hWS, hWv, hBW⟩
  have hTop : P.status ≠ .pending → ∀ B ∈ q.frame.tree, B.root = P.root →
      B ∈ q.frame.viableHeads ∨
        ∃ C ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time), ChildBinds B C P.status := by
    intro hs B hB hBr
    rcases hPW.cases_head with he | ⟨c, hc, hcW⟩
    · exact (hs (by rw [he])).elim
    obtain ⟨B', hB', hB'r, hcase⟩ := hc
    rcases hcase with ⟨hp, -⟩ | ⟨hcp, C, hC, hCr, hbind⟩
    · exact (hs hp).elim
    obtain rfl : B' = B := hinj hB' hB (hB'r.trans hBr.symm)
    have hc : c = ⟨C.root, .pending⟩ := by
      obtain ⟨cr, cs⟩ := c
      change cs = .pending at hcp
      change C.root = cr at hCr
      rw [hcp, hCr]
    rw [hc] at hcW
    have hCW := below hC hcW
    exact Or.inr ⟨C, ⟨frozen C hC hCW, hFrame C hC, W, hWS, hWv, hCW⟩, hbind⟩
  -- FULL nodes: below the target's PENDING form by the early cut, or the FULL target itself
  have hfull : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ P →
      Extends q.frame ⟨B.root, .full⟩ ⟨B₀.root, .pending⟩ ∨
        (u.target.status = .full ∧ B.root = u.target.root) := by
    intro B hB hBP
    have h : Extends q.frame ⟨B.root, .full⟩ ⟨u.target.root, u.target.status⟩ := hBP.trans pathF
    rcases extends_into_cases h with he | he
    · simp only [Node.mk.injEq] at he
      exact Or.inr ⟨he.2.symm, he.1⟩
    · exact Or.inl (hB₀r ▸ he)
  refine dq_on_line hWI hqd hinj hx hViable ?_ hTop ?_ ?_
  · intro B hB hBP
    rcases hfull B hB hBP with h | ⟨hs, hr⟩
    · exact (checks B hB h).1
    · exact (fullTarget hs B hB hr).1
  · intro z hz hzf
    obtain ⟨B, hB, hBr⟩ := root_of_extends_left hx hz
    have hzB : z = ⟨B.root, .full⟩ := by
      obtain ⟨zr, zs⟩ := z
      change zs = .full at hzf
      change B.root = zr at hBr
      rw [hzf, hBr]
    subst hzB
    rcases hfull B hB hz with h | ⟨hs, hr⟩
    · exact Or.inr (Or.inl (checks B hB h).2.1)
    · have e : (⟨B.root, .full⟩ : Node) = u.target := by rw [hr, ← hs]
      exact Or.inr (Or.inl (e ▸ (fullTarget hs B hB hr).2))
  · intro z hz
    by_cases hzf : z.status = .full
    · obtain ⟨B, hB, hBr⟩ := root_of_extends_left hx hz
      have hzB : z = ⟨B.root, .full⟩ := by
        obtain ⟨zr, zs⟩ := z
        change zs = .full at hzf
        change B.root = zr at hBr
        rw [hzf, hBr]
      subst hzB
      rcases hfull B hB hz with h | ⟨hs, hr⟩
      · exact (checks B hB h).2.2
      · intro D hD hDs hDz
        have hDr : D.root = u.target.root := by
          simp only [Node.mk.injEq] at hDz
          exact hDz.1.symm.trans hr
        obtain ⟨E, hE, rfl⟩ := honestFrame D hD
        obtain ⟨hEs, hEp⟩ := emitted_target_shape hv clean.2 prior hE hDr
        have hne : E.slot ≠ u.slot := fun h => by rw [hEp h] at hs; cases hs
        have hcs : (Family.params (Reads.atCut r y i)).slot q.time = v.slot :=
          (cast_times hv hq hqv ha1).1
        have hDs' : E.slot + 1 = (Family.params (Reads.atCut r y i)).slot q.time := hDs
        omega
    · intro D _ _ hDz
      exact (hzf (by rw [hDz])).elim

end Consensus.EpbsGoldilocks.Correct

end
