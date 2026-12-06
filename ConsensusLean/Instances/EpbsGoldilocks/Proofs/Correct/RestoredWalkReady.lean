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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.OutageCallDomain
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache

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

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section ViableNamed

variable {Pr : Consensus.Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
  {st : Consensus.Goldilocks.Store Pr ACP}

/-- **A block whose line is honestly targeted is viable, or has a viable honestly named block
above it.** With fewer than `q` faulty validators, if every honest attestation names a block
comparable with `Pb`, then `Pb` is viable, or some viable block above `Pb` is the block named by
an honest attestation: the entry of the height below the top (or `Σ.J` when the justification
is at that height), itself a height entry at the height below the top. -/
theorem viable_or_named_above (hr : st.Reachable acp₀) {Hs : Set (Fin Pr.n)}
    (hq : Hsᶜ.ncard < Pr.fg.q) {Pb : NodeBlock Pr ACP} (hPb : Pb ∈ st.tree)
    (hT : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, a.val ∈ Hs → 0 < a.h →
      ∀ E ∈ st.tree, E.root = a.T → st.Anc E Pb ∨ st.Anc Pb E) :
    st.IsViable Pb ∨ ∃ E ∈ st.tree, st.Anc Pb E ∧ st.IsViable E ∧
      (st.σ E.root).h + 1 = st.hmax ∧ (st.σ E.root).Th = E.root ∧
      ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, a.val ∈ Hs ∧ a.T = E.root := by
  have hcoh := (Goldilocks.Store.accepted_tree Pr ACP acp₀ _ hr).2.1
  obtain ⟨-, hJt, -, ⟨K, hK, hKJ, hKj⟩, -, ⟨X, hX, hXh⟩, -⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ _ hr
  by_cases hm : st.hmax ≤ (st.σ Pb.root).h
  · exact Or.inl (Or.inl hm)
  push Not at hm
  have hP1 := hj_lt_h hr hPb
  have hjm := hj_lt_hmax_of_reachable hr
  -- the justification, when it sits at the height below the top
  have tight : st.hj + 1 = st.hmax → (st.σ st.J.root).h + 1 = st.hmax ∧
      (st.σ st.J.root).Th = st.J.root ∧
      ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, a.val ∈ Hs ∧ 0 < a.h ∧ a.T = st.J.root := by
    intro hj
    obtain ⟨J', hJ', hJr, hJK, hcase⟩ := Goldilocks.Store.J_entry_hj Pr ACP hr hK
    obtain rfl : J' = st.J := hcoh.1 hJ' hJt (hJr.trans hKJ)
    rcases hcase with ⟨-, h0⟩ | ⟨hJh, hJT⟩
    · omega
    obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ := J_honest_att hr hq (H := 0) (by omega)
    exact ⟨by omega, hJT, Y, hY, a, ha, haH, hah, haT⟩
  -- `Pb` at the height below the top is viable unless the justification is above it
  have atBelow : (st.σ Pb.root).h + 1 = st.hmax →
      st.IsViable Pb ∨ ∃ E ∈ st.tree, st.Anc Pb E ∧ st.IsViable E ∧
        (st.σ E.root).h + 1 = st.hmax ∧ (st.σ E.root).Th = E.root ∧
        ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, a.val ∈ Hs ∧ a.T = E.root := by
    intro hPh
    by_cases hj : st.hj + 1 < st.hmax
    · exact Or.inl (Or.inr ⟨hPh, Or.inl hj⟩)
    obtain ⟨hJh, hJT, Y, hY, a, ha, haH, ha0, haT⟩ := tight (by omega)
    rcases hT Y hY a ha haH ha0 st.J hJt haT.symm with hJP | hPJ
    · exact Or.inl (Or.inr ⟨hPh, Or.inr hJP⟩)
    · exact Or.inr ⟨st.J, hJt, hPJ, Or.inr ⟨hJh, Or.inr .refl⟩, hJh, hJT, Y, hY, a, ha, haH,
        haT⟩
  -- the honest entry of the height below the top
  obtain ⟨Z, -, hZX, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
    entry_att_of_lt hr hq hX (st.hmax - 1) (by omega) (by omega)
  obtain ⟨E, hE, hEX, hEh, hET⟩ :=
    Goldilocks.Store.entry_at_height Pr ACP hr hX (h := st.hmax - 1) (by omega) (by omega)
  have hZT : (st.σ Z.root).Th = E.root := by
    rcases Anc.total hcoh hZX hEX with h | h
    · exact (Healing.Th_eq_of_anc hr h (by omega)).symm.trans hET
    · exact (Healing.Th_eq_of_anc hr h (by omega)).trans hET
  rcases hT Y hY a ha haH (by omega) E hE (hZT ▸ haT).symm with hEP | hPE
  · have := Healing.h_le_of_store_anc hr hEP
    exact atBelow (by omega)
  · have := Healing.h_le_of_store_anc hr hPE
    by_cases hj : st.hj + 1 < st.hmax
    · exact Or.inr ⟨E, hE, hPE, Or.inr ⟨by omega, Or.inl hj⟩, by omega, hET, Y, hY, a, ha, haH,
        hZT ▸ haT⟩
    obtain ⟨hJh, hJT, Y', hY', a', ha', haH', ha0', haT'⟩ := tight (by omega)
    rcases hT Y' hY' a' ha' haH' ha0' st.J hJt haT'.symm with hJP | hPJ
    · have := Healing.h_le_of_store_anc hr hJP
      exact Or.inl (Or.inr ⟨by omega, Or.inr hJP⟩)
    · exact Or.inr ⟨st.J, hJt, hPJ, Or.inr ⟨hJh, Or.inr .refl⟩, hJh, hJT, Y', hY', a', ha', haH',
        haT'⟩

end ViableNamed

end Consensus.ProtocolBlocks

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
given a frozen viable head on its line. `P` is below the predecessor's target in the cast frame;
the target's block is in the caster's store at a cut before the freeze; the cast cut's pools are
in the walk input `A`; and a viable head `W` above `P`'s block `Bp` (equal to `Bp` or above `P`
with `P`'s binding when `P` is not PENDING) has its whole line in the walk's domain set
(`frozen_viable_line` supplies it). A FULL target supplies its own readiness and stamp. -/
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
    {Bp : Beacon (Fintype.card V)} (hBp : Bp ∈ q.frame.tree) (hBpr : Bp.root = P.root)
    (hBpW : q.frame.Anc Bp W)
    (frozen : ∀ B ∈ q.frame.tree, q.frame.Anc B W →
      B ∈ voterDomainSet (Family.params (Reads.atCut r y i)) A q.frame q.time)
    (hTopW : P.status ≠ .pending → W.root = P.root ∨ Extends q.frame P ⟨W.root, .pending⟩)
    (fullTarget : u.target.status = .full → ∀ B ∈ q.frame.tree, B.root = u.target.root →
      Extends q.frame ⟨B.root, .full⟩ P → ReadyPayload B A.holds A.sampled id ∧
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
  have hx : ∃ B ∈ q.frame.tree, B.root = P.root := ⟨Bp, hBp, hBpr⟩
  have hViable : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .pending⟩ P →
      B ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time) := by
    intro B hB hBP
    obtain ⟨D, hD, hDr, hBD⟩ := anc_of_extends hinj hB hBP
    obtain rfl : D = Bp := hinj hD hBp (hDr.trans hBpr.symm)
    have hBW := hBD.trans hBpW
    exact ⟨frozen B hB hBW, hFrame B hB, W, hWS, hWv, hBW⟩
  have hTop : P.status ≠ .pending → ∀ B ∈ q.frame.tree, B.root = P.root →
      B ∈ q.frame.viableHeads ∨
        ∃ C ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time), ChildBinds B C P.status := by
    intro hs B hB hBr
    rcases hTopW hs with hWr | hPW
    · obtain rfl : B = W := hinj hB hW (hBr.trans hWr.symm)
      exact Or.inl hWv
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
    · exact (fullTarget hs B hB hr hBP).1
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
      exact Or.inr (Or.inl (e ▸ (fullTarget hs B hB hr hz).2))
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

open Classical FGProjection.RunCuts in
/-- **A frozen viable line above a protected node.** At a call `(y, i, p)` of an honest reader,
let every honest FG row of the call store be comparable with `X`, and the blocks below `X`'s
block `Bx` be stamped in `A` before the freeze. Then the call frame has a viable head `W` above
`Bx` whose whole line is in the voter walk's domain set; for a non-PENDING `X`, `W` is `X`'s
block or above `X` with `X`'s binding. `W` is `Bx` when viable; otherwise it is the viable
height entry at the height below the top that an honest row names, above `Bx`
(`viable_or_named_above`), and only then is `timing` needed: either the blocks below that entry
are in the domain set (stamped before the freeze or below a current-slot block), or a viable
current-slot block above `Bx` (with `X` below it when `X` is not PENDING) heads the line
instead. -/
theorem frozen_viable_line (clean : CleanRun r) {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁)
    {y : V} {i p : Nat} (hi : HonestCut r y (i + 1)) {X : Node} {Bx : Beacon (Fintype.card V)}
    (hBx : Bx ∈ (fgBeforeCall r y i p).tree) (hBxr : Bx.root = X.root)
    (hFBx : (fgBeforeCall r y i p).Anc (fgBeforeCall r y i p).F Bx)
    (rows : ∀ Y ∈ (fgBeforeCall r y i p).tree, ∀ row ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1)) →
      CompatibleNodes r X ⟨row.T, .pending⟩)
    {A : State (Fintype.card V)} {t : Time}
    (early : ∀ B ∈ (fgBeforeCall r y i p).tree, (fgBeforeCall r y i p).Anc B Bx →
      A.targetStamp ⟨B.root, .pending⟩ < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze
        (Family.params (Reads.atCut r y i)) ((Family.params (Reads.atCut r y i)).slot t)))
    (timing : ¬ (fgBeforeCall r y i p).IsViable Bx →
      ∀ E ∈ (fgBeforeCall r y i p).tree, (fgBeforeCall r y i p).Anc Bx E →
      (fgBeforeCall r y i p).IsViable E →
      ((fgBeforeCall r y i p).σ E.root).h + 1 = (fgBeforeCall r y i p).hmax →
      ((fgBeforeCall r y i p).σ E.root).Th = E.root →
      (∃ Y ∈ (fgBeforeCall r y i p).tree, ∃ row ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1)) ∧ row.T = E.root) →
      (∀ B ∈ (fgBeforeCall r y i p).tree, (fgBeforeCall r y i p).Anc B E →
        A.targetStamp ⟨B.root, .pending⟩ < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze
          (Family.params (Reads.atCut r y i)) ((Family.params (Reads.atCut r y i)).slot t)) ∨
        ∃ C ∈ (fgBeforeCall r y i p).tree,
          (fgBeforeCall r y i p).Anc (fgBeforeCall r y i p).F C ∧
          C.slot = (Family.params (Reads.atCut r y i)).slot t ∧ (fgBeforeCall r y i p).Anc B C) ∨
      ∃ C ∈ (fgBeforeCall r y i p).tree,
        (fgBeforeCall r y i p).Anc (fgBeforeCall r y i p).F C ∧
        C.slot = (Family.params (Reads.atCut r y i)).slot t ∧
        (fgBeforeCall r y i p).IsViable C ∧ (fgBeforeCall r y i p).Anc Bx C ∧
        (X.status ≠ .pending → RunExtends r X ⟨C.root, .pending⟩)) :
    let st := fgBeforeCall r y i p
    let Φ := eraseFrame st.toFrame
    ∃ W ∈ Φ.tree, W ∈ Φ.viableHeads ∧ Φ.Anc (eraseBlock Bx) W ∧
      (∀ B ∈ Φ.tree, Φ.Anc B W →
        B ∈ voterDomainSet (Family.params (Reads.atCut r y i)) A Φ t) ∧
      (X.status ≠ .pending → W.root = X.root ∨ Extends Φ X ⟨W.root, .pending⟩) := by
  intro st Φ
  let sp := Family.params (Reads.atCut r y i)
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hcoh := heldBlocks_coherent clean.1 clean.2
  have hHon : st.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks clean.1 hi.1 hi.2 ((fgBeforeCall_tree_bounds y i p).2 h)
  have hHeld : st.tree ⊆ HeldBlocks r := fun _ h => honestBlocks_subset_held (hHon h)
  have hstcoh := (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1
  have hinjst : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) st.tree := hstcoh.1
  have hinjF : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) st.toFrame.tree :=
    fun _ h _ h' e => hinjst h.1 h'.1 e
  let tc := r.2.cutTime (i + 1)
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) tc}
  have hq : Hᶜ.ncard < (Family.params (Reads.atCut r y i)).toParams.fg.q := by
    have hEq : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt tc) : Set V) := by
      ext k
      simp [H, EnvPoint.HonestAt]
    rw [hEq, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · have htrace := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
      exact outage_fg_faults_lt hout (htrace.cutTime_mono 0 (i + 1) (Nat.zero_le _) hi.1)
        (htrace.cutTime_le_horizon (i + 1) hi.1)
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hTargets : ∀ Y ∈ st.tree, ∀ row ∈ Y.fgPayload, row.val ∈ H → 0 < row.h →
      ∀ E ∈ st.tree, E.root = row.T → st.Anc E Bx ∨ st.Anc Bx E := by
    intro Y hY row hrow hrowH _ E hE hEr
    have hcmp := rootsComparable_of_nodesComparable clean.1 clean.2 ⟨Bx, hHon hBx, hBxr⟩
      ⟨E, hHon hE, hEr⟩ (nodesComparable_iff.mpr (rows Y hY row hrow hrowH))
    rcases rootsComparable_iff.mp hcmp Bx (hHeld hBx) hBxr E (hHeld hE) hEr with h | h
    · exact Or.inr (storeAnc_of_held_anc hcoh hr hHeld h hE)
    · exact Or.inl (storeAnc_of_held_anc hcoh hr hHeld h hBx)
  -- membership of the domain set from a pre-freeze stamp
  have inS : ∀ B ∈ st.tree, st.Anc st.F B →
      (A.targetStamp ⟨B.root, .pending⟩ < Goldilocks.AC.ETime.of
        (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot t ∧ st.Anc B C) →
      eraseBlock B ∈ voterDomainSet sp A Φ t := by
    intro B hB hFB hs
    have hmem : eraseBlock B ∈ Φ.tree := ⟨B, ⟨hB, hFB⟩, rfl⟩
    have hV : eraseBlock B ∈ voterSet sp A Φ t := by
      refine voterSet_iff.mpr ⟨hmem, ?_⟩
      rcases hs with hs | ⟨C, hC, hFC, hCs, hBC⟩
      · exact Or.inl hs
      · exact Or.inr ⟨eraseBlock C, ⟨C, ⟨hC, hFC⟩, rfl⟩, hCs,
          anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict hFB hBC)⟩
    have e := voterDomainSet_eq (sp := sp) (A := A) (Φ := Φ) (t := t)
    rw [e]
    split
    · exact hmem
    · exact hV
  -- the line below a block of the frame
  have lineBelow : ∀ {Z : Beacon (Fintype.card V)}, Z ∈ st.tree → st.Anc st.F Z →
      (∀ B ∈ st.tree, st.Anc B Z → A.targetStamp ⟨B.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot t ∧ st.Anc B C) →
      ∀ B ∈ Φ.tree, Φ.Anc B (eraseBlock Z) → B ∈ voterDomainSet sp A Φ t := by
    intro Z hZ hFZ hst B hB hBZ
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    have hZF : Z ∈ st.toFrame.tree := ⟨hZ, hFZ⟩
    -- reverse the ancestry through the erasure
    have hrev : st.toFrame.Anc B₀ Z := by
      obtain ⟨Z₀, hZ₀, hZe, hBZ₀⟩ := anc_of_anc_erase hinjF hB₀ hBZ
      obtain rfl : Z₀ = Z := hinjF hZ₀ hZF (root_of_erase hZe)
      exact hBZ₀
    exact inS B₀ hB₀.1 hB₀.2 (hst B₀ hB₀.1 (Goldilocks.Anc.mono (fun _ h => h.1) hrev))
  have hBxF : Bx ∈ st.toFrame.tree := ⟨hBx, hFBx⟩
  by_cases hv : st.IsViable Bx
  · exact ⟨eraseBlock Bx, ⟨Bx, hBxF, rfl⟩, ⟨Bx, ⟨hBx, hFBx, hv⟩, rfl⟩, .refl,
      lineBelow hBx hFBx (fun B hB h => Or.inl (early B hB h)), fun _ => Or.inl hBxr⟩
  rcases viable_or_named_above hr hq hBx hTargets with
    hv' | ⟨E, hE, hBxE, hEv, hEh, hET, Y, hY, a, ha, haH, haT⟩
  · exact (hv hv').elim
  have hsub : st.tree ⊆ HonestBlocks r := hHon
  have hxE : ∃ Z ∈ Φ.tree, Z.root = X.root := ⟨eraseBlock Bx, ⟨Bx, hBxF, rfl⟩, hBxr⟩
  rcases timing hv E hE hBxE hEv hEh hET ⟨Y, hY, a, ha, haH, haT⟩ with
    hline | ⟨C, hC, hFC, hCs, hCv, hBxC, hrun⟩
  swap
  · -- a viable current-slot block above `Bx` heads the line
    have hCF : C ∈ st.toFrame.tree := ⟨hC, hFC⟩
    refine ⟨eraseBlock C, ⟨C, hCF, rfl⟩, ⟨C, ⟨hC, hFC, hCv⟩, rfl⟩,
      anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict hFBx hBxC),
      lineBelow hC hFC (fun B _ hBC => Or.inr ⟨C, hC, hFC, hCs, hBC⟩), fun hs => Or.inr ?_⟩
    exact frame_extends_of_runExtends (honestBlocks_root_inj clean) hr hsub hxE
      ⟨eraseBlock C, ⟨C, hCF, rfl⟩, rfl⟩ (hrun hs)
  have hFE := hFBx.trans hBxE
  have hEF : E ∈ st.toFrame.tree := ⟨hE, hFE⟩
  refine ⟨eraseBlock E, ⟨E, hEF, rfl⟩, ⟨E, ⟨hE, hFE, hEv⟩, rfl⟩,
    anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict hFBx hBxE),
    lineBelow hE hFE hline, fun _ => ?_⟩
  have hyE : ∃ Z ∈ Φ.tree, Z.root = (⟨(eraseBlock E).root, .pending⟩ : Node).root :=
    ⟨eraseBlock E, ⟨E, hEF, rfl⟩, rfl⟩
  have hcmp := rows Y hY a ha haH
  rw [haT] at hcmp
  rcases hcmp with h | h
  · exact Or.inr (frame_extends_of_runExtends (honestBlocks_root_inj clean) hr hsub hxE hyE h)
  · have hf := frame_extends_of_runExtends (honestBlocks_root_inj clean) hr hsub hyE hxE h
    obtain ⟨D, hD, hDr, hED⟩ := anc_of_extends (AC.erase_injOn hr) ⟨E, hEF, rfl⟩ hf
    obtain ⟨D₀, hD₀, hD₀e⟩ := hD
    subst hD₀e
    have hD₀x : D₀ = Bx := hinjF hD₀ hBxF (hDr.trans hBxr.symm)
    subst hD₀x
    obtain ⟨B₀, hB₀, hBe, hEB⟩ := anc_of_anc_erase hinjF hEF hED
    have hB₀x : B₀ = D₀ := hinjF hB₀ hD₀ (root_of_erase hBe)
    subst hB₀x
    have := Goldilocks.Anc.antisymm hstcoh (Goldilocks.Anc.mono (fun _ h => h.1) hEB) hBxE
    subst this
    exact Or.inl hBxr

open Classical in
/-- **Domain and FULL readiness of the restored cast walk** (the two conjuncts of
`restored_cast_walk_domain_ready`). The rows of the call store are comparable with the fixed
origin `P` through the live fast locks (`outage_replayed_row_pending_compatible`), so a frozen
viable line rises above `P`'s block (`frozen_viable_line`) and the recorded domain holds every
node below `P` (`restored_cast_walk_domain`); FULL readiness is `restored_cast_walk_full_ready`.
Inputs beyond the cast: the cast cut's pools in `A`; the predecessor's refined path from `P` and
its target's block in the store before the freeze; the pre-freeze stamps below `P`'s block (`early`)
and, when that block is not viable, below the viable honestly named height entry above it at the
height below the top (`timing`); and a FULL target's stamp. -/
theorem restored_cast_walk_domain_ready_of (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Admissible ep r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    {v u : HeadVote (Fintype.card V)} {i p j : Nat} {q : Tally (Fintype.card V)} {P : Node}
    (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i) (hqv : q.emittedHead = some v)
    (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (prior : EmittedAt r u j) (slot : v.slot = u.slot + 1)
    (restore : b₁ ≤ 4 * r.1.ΔAC * u.slot + r.1.ΔAC)
    (path : RunExtends r P u.target) (fast : OutageLiveFastCompatible r P i)
    (above : Extends q.frame ⟨q.frame.F.root, .pending⟩ P)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key v.signer) i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r (r.2.key v.signer) i)))}
    (he : (eventLog r (r.2.key v.signer) i)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hqf : q.frame = eraseFrame ℓ.frame) {A : State (Fintype.card V)}
    (hWI : WalkInput (Family.params (Reads.atCut r (r.2.key v.signer) i)) q false A)
    (hE : e.acPre.envelopes ⊆ A.envelopes) (hO : e.acPre.observations ⊆ A.observations)
    (hKeep : ∀ x ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      x ∈ A.blocks ∨ (eraseBlock x.1, x.2) ∈ A.blocks)
    (hEnv : ∀ x ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.envelopes, x ∈ A.envelopes)
    (hObs : ∀ x ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.observations,
      x ∈ A.observations)
    {k : Nat} (hki : k ≤ i) {B₀ : Beacon (Fintype.card V)}
    (hB₀ : B₀ ∈ (Reads.atCut r (r.2.key v.signer) k).node.fg.tree)
    (hB₀r : B₀.root = u.target.root)
    (hkf : r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r (r.2.key v.signer) i))
      ((Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time))
    (pathF : Extends q.frame P u.target)
    (early : ∀ Bx ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree, Bx.root = P.root →
      ∀ B ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree,
      (fgBeforeCall r (r.2.key v.signer) i p).Anc B Bx →
      A.targetStamp ⟨B.root, .pending⟩ < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze
        (Family.params (Reads.atCut r (r.2.key v.signer) i))
        ((Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time)))
    (timing : ∀ Bx ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree, Bx.root = P.root →
      ¬ (fgBeforeCall r (r.2.key v.signer) i p).IsViable Bx →
      ∀ E ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree,
      (fgBeforeCall r (r.2.key v.signer) i p).Anc Bx E →
      (fgBeforeCall r (r.2.key v.signer) i p).IsViable E →
      ((fgBeforeCall r (r.2.key v.signer) i p).σ E.root).h + 1 =
        (fgBeforeCall r (r.2.key v.signer) i p).hmax →
      ((fgBeforeCall r (r.2.key v.signer) i p).σ E.root).Th = E.root →
      (∃ Y ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree, ∃ row ∈ Y.fgPayload,
        r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1)) ∧ row.T = E.root) →
      (∀ B ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree,
        (fgBeforeCall r (r.2.key v.signer) i p).Anc B E →
        A.targetStamp ⟨B.root, .pending⟩ < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze
          (Family.params (Reads.atCut r (r.2.key v.signer) i))
          ((Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time)) ∨
        ∃ C ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree,
          (fgBeforeCall r (r.2.key v.signer) i p).Anc
            (fgBeforeCall r (r.2.key v.signer) i p).F C ∧
          C.slot = (Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time ∧
          (fgBeforeCall r (r.2.key v.signer) i p).Anc B C) ∨
      ∃ C ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree,
        (fgBeforeCall r (r.2.key v.signer) i p).Anc (fgBeforeCall r (r.2.key v.signer) i p).F C ∧
        C.slot = (Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time ∧
        (fgBeforeCall r (r.2.key v.signer) i p).IsViable C ∧
        (fgBeforeCall r (r.2.key v.signer) i p).Anc Bx C ∧
        (P.status ≠ .pending → RunExtends r P ⟨C.root, .pending⟩))
    (fullStamp : u.target.status = .full →
      A.targetStamp u.target < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze
        (Family.params (Reads.atCut r (r.2.key v.signer) i))
        ((Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time))) :
    let sp := Family.params (Reads.atCut r (r.2.key v.signer) i)
    (∀ a d, q.walkDomain = some (a, d) → ∀ z, Extends q.frame z P → d z) ∧
      (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ P →
        ReadyPayload C A.holds (fun E => ∃ t < sp.ts (sp.slot q.time) + sp.Δ,
          (⟨E.slot, E.root, E.payload⟩, t) ∈ A.observations) id) := by
  intro sp
  have hv := clean.1
  set y := r.2.key v.signer
  have ready := restored_cast_walk_full_ready clean adm post hq hqv cast prior slot restore path
    he hc hqf hE hO
  refine ⟨fun aq dq hqd => ?_, ready⟩
  obtain ⟨hi, hy, _⟩ := honestHeadAt_iff.mp cast
  have hi' : HonestCut r y (i + 1) := ⟨Nat.succ_le_of_lt hi, hy⟩
  have hframe : q.frame = eraseFrame (fgBeforeCall r y i p).toFrame := by
    rw [hqf, acCall_frame_eq_replay he hc]
  -- `P`'s block in the call store
  have hF : ∃ B ∈ q.frame.tree, B.root = (⟨q.frame.F.root, .pending⟩ : Node).root := by
    have hr := reachable_fgBeforeCall (r := r) y i p
    rw [hframe]
    exact ⟨_, ⟨_, ⟨(Store.cache_invariants _ _ _ _ hr).1, .refl⟩, rfl⟩, rfl⟩
  obtain ⟨Bq, hBq, hBqr⟩ := root_of_extends hF above
  rw [hframe] at hBq
  obtain ⟨Bx, ⟨hBx, hFBx⟩, rfl⟩ := hBq
  have rows : ∀ Y ∈ (fgBeforeCall r y i p).tree, ∀ row ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key row.val) (r.2.cutTime (i + 1)) →
      CompatibleNodes r P ⟨row.T, .pending⟩ :=
    fun Y hY row hrow hon => outage_replayed_row_pending_compatible clean hi'.1 fast hY hrow hon
  obtain ⟨W, hW, hWv, hBW, frozen, hTopW⟩ := frozen_viable_line (t := q.time) clean hout hi' hBx
    hBqr hFBx rows (early Bx hBx hBqr) (timing Bx hBx hBqr)
  rw [← hframe] at hW hWv hBW frozen hTopW
  refine restored_cast_walk_domain clean hq hqv hy prior slot hWI hKeep hEnv hObs hqd hki hB₀
    hB₀r hkf pathF hW hWv (hframe ▸ ⟨Bx, ⟨hBx, hFBx⟩, rfl⟩) hBqr hBW frozen hTopW ?_
  intro hs B hB hBr hBP
  refine ⟨?_, fullStamp hs⟩
  obtain ⟨E, hEh, bind, t, -, hobs⟩ := ready B hB hBP
  exact ⟨E, hEh, bind, t, hobs⟩

end Consensus.EpbsGoldilocks.Correct

end
