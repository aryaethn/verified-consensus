module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeHealthyPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ServiceCarry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.CatchProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Historical selection origins of native proposal-start locks -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem catch_before_call
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    {w y : Fin (Fintype.card V)} {a i : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hw : rho.key w ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a))
    (ha : (projectedTrace S epochOf rho hn).projAC.AcceptAt w a B)
    (hat : (projectedTrace S epochOf rho hn).time a < AC.gbar g)
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y i ell)
    (hti : AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time i)
    (hFB : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t})) ell.frame.F B) :
    ∃ k ≤ i, (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B ∧
      (projectedTrace S epochOf rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ := by
  let tr := projectedTrace S epochOf rho hn
  have hr := projectedTrace_goldilocksRun S epochOf rho hn hv hcol
  apply acCatchAt_of_trace hr.antitone hr.time_mono
    (hc := projectedTrace_catchRun S epochOf rho hn hv hcol hnet hboot)
    (hx := hw) (hi := ha) (hit := hat) (hy := hy) (hj := hc) (hjt := hti) (hF := hFB)
  · intro y j k hy hjk
    exact (heldStoreGeometry S epochOf rho hn (tr.time k) hv hcol).F_mono
      y k (tr.time k) (hr.time_nonneg k) le_rfl (fun q hq => hr.time_mono hq.le) hy j hjk
  · intro y j ell B _ hc hb
    obtain ⟨q, hq, hac⟩ := nativeTrace_block_prev S epochOf rho hn
      ((nativeACTrace_callAt S epochOf rho hn _ _ _).mp
        (by simpa only [tr, projectedTrace_projAC] using Compose.projAC_callAt.mpr hc)) hb
    have hac' : tr.AcceptAt y q B := (projectedTrace_callAt S epochOf rho hn _ _ _).mpr hac
    have ht := (projectedTrace_acceptance_nativeAC_next S epochOf rho hn hac').2
    refine ⟨q, hq, hac', ?_⟩
    simpa only [tr, hq, nativeACTrace_time_eq, projectedTrace_time] using ht.symm
  · intro y j B _ hac
    obtain ⟨ell, hc, hb⟩ := (projectedTrace_acceptance_nativeAC_next S epochOf rho hn hac).1
    refine ⟨ell, Compose.projAC_callAt.mp ?_, hb, ?_⟩
    · simpa only [tr, projectedTrace_projAC] using hc
    · have ht := (projectedTrace_acceptance_nativeAC_next S epochOf rho hn hac).2
      simpa only [tr, nativeACTrace_time_eq, projectedTrace_time] using ht
  · intro y j ell _ hc
    rw [projectedTrace_projAC] at hc
    rw [nativeACTrace_frame_eq S epochOf rho hn hc, projectedTrace_state, project_eq]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- A current optimistic origin forces the receiving prefix using actual
native publication, delivery and catch-up, not a stock FG service premise. -/
theorem projectedTrace_optimistic_prefix_before
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g : Time} {s : Nat} (hnet : rho.log.PSync rho.point g)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hm : AC.gbar g ≤ (S.params (pubOf E) hn).ts s)
    (horizon : (S.params (pubOf E) hn).ts s + 2 * (S.params (pubOf E) hn).Δ ≤ rho.horizon)
    {x y : Fin (Fintype.card V)} {c i : Nat}
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time c))
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {D B : Blk (S.params (pubOf E) hn)} {CV : Set (AC.Vote (Fintype.card V))}
    (hopt : AC.OptimisticLockAt (projectedTrace S epochOf rho hn).projAC x c s D CV)
    (hBD : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t})) B D)
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e)
    (hes : e.msg.slot = s + 1)
    (hFD : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t})) ell.frame.F D)
    (hB : B ∈ ell.frame.viableTree
      (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)))
    (haB : ell.frame.Anc (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ell.frame
      ((projectedTrace S epochOf rho hn).time i)) B)
    (hf : 2 * ((voteK S epochOf rho).committee s ∩
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize) :
    ell.frame.Anc B (AC.getHead (S.params (pubOf E) hn) e.readPoint ell.frame
      ((projectedTrace S epochOf rho hn).time i)
      (ell.frame.viableTree
        (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)))
      (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s) := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hPK : AC.CommitteePAt (voteK S epochOf rho) (projectedTrace S epochOf rho hn).projAC
      (fun t => {x | rho.key x ∉ rho.faultyAt t}) := by
    rw [projectedTrace_projAC]
    refine ⟨?_, ?_⟩
    · intro t y hy j hb s v hp
      exact nativeACTrace_pool_member S epochOf rho hn hv y j s v hp
    · intro y j ell A hy hp s v hvp
      have hr := hac.localRun
      rw [projectedTrace_projAC] at hr
      have hr' := hr.upTo (hr.time_nonneg j)
      have hp' := (AC.upTo_optimisticPoint hr.time_mono).mpr ⟨le_rfl, hp⟩
      have hpost := AC.optimisticPoint_pool_postU hr'.toU hy hp' s hvp
      rw [Trace.upTo_state _ y (i := j + 1)
        (fun k hk => hr.time_mono (Nat.le_of_lt_succ hk))] at hpost
      exact nativeACTrace_pool_member S epochOf rho hn hv y (j + 1) s v hpost
  have hsync := nativeACTrace_syncACAt S epochOf rho hn hv hcol hnet
  rw [← projectedTrace_projAC] at hsync
  have hsync' : SyncACAt (goldilocksNode (S.params (pubOf E) hn))
      (fun t => {x | rho.key x ∉ rho.faultyAt t})
      ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t}))
      g ((S.params (pubOf E) hn).ts s + 2 * (S.params (pubOf E) hn).Δ)
      (projectedTrace S epochOf rho hn).projAC :=
    ⟨fun _ _ _ hx hs hg ht => hsync.1 _ _ _ hx hs hg (ht.trans horizon),
      fun _ _ _ hx hs hg ht => hsync.2 _ _ _ hx hs hg (ht.trans horizon)⟩
  exact Healing.Growing.KernelProof.optimistic_prefix_before_atWith hac hPK
    (projectedTrace_committeeT S epochOf rho hn hv hcol) (voteK_ncard S epochOf rho hn hv)
    hsync' (fun _ _ _ hw ha ht _ _ _ hy hc hi hFB =>
      catch_before_call S epochOf rho hn hv hcol hnet hboot hw ha ht hy hc hi hFB)
    hm hx hy hopt hBD hc hes hFD hB haB hf

/-- A pre-unlock live lock at a native call retains its actual historical
selection candidate. Honesty is charged only at the consuming call. -/
theorem projectedTrace_live_lock_selection_origin
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {x : Fin (Fintype.card V)} {i : Nat}
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt x i ell)
    {l : AC.Lock}
    (hl : l ∈ AC.liveLocks (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state x i).locks ell.frame
      ((projectedTrace S epochOf rho hn).time i))
    {B : Blk (S.params (pubOf E) hn)} (hB : B ∈ ell.frame.tree)
    (hBr : B.root = l.block) :
    ∃ a < i, ∃ ellw D,
      rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a) ∧
      (projectedTrace S epochOf rho hn).projAC.CallAt x a ellw ∧ D ∈ ellw.frame.tree ∧
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) B (ellw.frame.viableAncestor D) ∧
      ((∃ CV, AC.FastUpdateAt (projectedTrace S epochOf rho hn).projAC x a l.slot D CV) ∨
        AC.SlowLockAt (projectedTrace S epochOf rho hn).projAC x a l.slot D ∨
        ∃ CV, AC.OptimisticLockAt (projectedTrace S epochOf rho hn).projAC x a l.slot D CV) := by
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  have hc' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  have hPhi := AC.frameIn_of_callAt hr.localRun hx hc'
  obtain ⟨l₀, hl₀, E, hE, hEr, _, heq⟩ := hl
  have hs : l.slot = l₀.slot := by rw [heq]
  have hBE : ell.frame.Anc B E := by
    have he : B = ell.frame.viableAncestor E := hPhi.1.coherent.1 hB
      (AC.viableAncestor_anc hPhi.1 hE).1 (hBr.trans (congrArg AC.Lock.block heq))
    rw [he]
    exact (AC.viableAncestor_anc hPhi.1 hE).2
  have hstate := Trace.upTo_state tr.projAC x (i := i)
    (fun k hk => hac.localRun.time_mono hk.le)
  rw [← hstate] at hl₀
  obtain ⟨a, hai, ellw, D, ha, hD, ho, M, hM, hMr, hMA⟩ :=
    AC.lock_selection_candidate_provenance hr.localRun hr.vstart hx i l₀ hl₀
  have he : M = E := hr.localRun.coherent.1 hM (hPhi.2 hE) (hMr.trans hEr.symm)
  have hat := hac.localRun.time_mono hai.le
  have hsa := Trace.upTo_state tr.projAC x (d := tr.time i) (i := a)
    (fun k hk => (hac.localRun.time_mono hk.le).trans hat)
  have hcall : ∀ ℓ, (tr.projAC.upTo (tr.time i)).CallAt x a ℓ ↔
      tr.projAC.CallAt x a ℓ := fun _ => Trace.upTo_callAt_of_le _ hat
  rw [← hs] at ho
  refine ⟨a, hai, ellw, D, hac.localRun.antitone hat hx,
    (Trace.upTo_callAt _).mp ha |>.2, hD, (Anc.mono hPhi.2 hBE).trans (he ▸ hMA), ?_⟩
  have horigin : (∃ CV, AC.FastUpdateAt (tr.projAC.upTo (tr.time i)) x a l.slot D CV) ∨
      AC.SlowLockAt (tr.projAC.upTo (tr.time i)) x a l.slot D ∨
      ∃ CV, AC.OptimisticLockAt (tr.projAC.upTo (tr.time i)) x a l.slot D CV := by
    rcases ho with ⟨_, CV, hf | hop⟩ | ⟨_, hslow⟩
    · exact Or.inl ⟨CV, hf⟩
    · exact Or.inr (Or.inr ⟨CV, hop⟩)
    · exact Or.inr (Or.inl hslow)
  simpa only [AC.FastUpdateAt, AC.UpdateAt, AC.SlowLockAt, AC.OptimisticLockAt,
    AC.OptimisticPoint, hcall, hsa, Trace.upTo_time] using horigin

/-- A proposal's older live lock is finalized, has a regular write at least
two labels earlier, or has an optimistic origin with an early viable witness.
The current optimistic case is kept separate from older-label propagation. -/
theorem projectedTrace_proposal_lock_origin_cases
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {z : Fin (Fintype.card V)} {i s : Nat}
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt z i ell)
    (hti : (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts (s + 1 : Nat))
    {l : AC.Lock}
    (hl : l ∈ AC.liveLocks (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state z i).locks ell.frame
      ((projectedTrace S epochOf rho hn).time i))
    (hold : l.slot < s + 1)
    {X B : Blk (S.params (pubOf E) hn)} (hB : B ∈ ell.frame.tree)
    (hBr : B.root = l.block) (hXB : ell.frame.Anc X B) :
    Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t})) X ell.frame.F ∨
    (∃ a < i, ∃ D, rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a) ∧
      l.slot + 2 ≤ s + 1 ∧
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) X D ∧
      ((∃ CV, AC.FastUpdateAt (projectedTrace S epochOf rho hn).projAC z a l.slot D CV) ∨
        AC.SlowLockAt (projectedTrace S epochOf rho hn).projAC z a l.slot D)) ∨
    (∃ a < i, ∃ D CV, rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a) ∧
      AC.OptimisticLockAt (projectedTrace S epochOf rho hn).projAC z a s D CV ∧
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) X D) ∨
    (∃ a < i, ∃ D CV ellw Q,
      rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a) ∧ l.slot < s ∧
      AC.OptimisticLockAt (projectedTrace S epochOf rho hn).projAC z a l.slot D CV ∧
      (projectedTrace S epochOf rho hn).projAC.CallAt z a ellw ∧
      (S.params (pubOf E) hn).ts l.slot ≤ (projectedTrace S epochOf rho hn).time a ∧
      (projectedTrace S epochOf rho hn).time a <
        (S.params (pubOf E) hn).ts l.slot + 2 * (S.params (pubOf E) hn).Δ ∧
      Q ∈ ellw.frame.tree ∧ Q ∈ ellw.frame.viableHeads ∧
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) X D ∧
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) X Q) := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := projectedTrace_goldilocksRun S epochOf rho hn hv hcol
  have hPhi := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg i)).localRun
    hz ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩)
  obtain ⟨a, hai, ellw, D, hza, ha, hD, hBA, ho⟩ :=
    projectedTrace_live_lock_selection_origin S epochOf rho hn hv hcol hz hc hl hB hBr
  have hW := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg a)).localRun
    hza ((Trace.upTo_callAt _).mpr ⟨le_rfl, ha⟩)
  have hXA := (Anc.mono hPhi.2 hXB).trans hBA
  have hAD := (AC.viableAncestor_anc hW.1 hD).2.mono hW.2
  have hXD := hXA.trans hAD
  have hregular (hreg : (∃ CV, AC.FastUpdateAt tr.projAC z a l.slot D CV) ∨
      AC.SlowLockAt tr.projAC z a l.slot D) : l.slot + 2 ≤ s + 1 := by
    obtain ⟨ell', hu⟩ : ∃ ell', AC.UpdateAt tr.projAC z a l.slot ell' := by
      rcases hreg with ⟨CV, ell', C, hu, _⟩ | ⟨ell', C, hu, _⟩ <;> exact ⟨ell', hu⟩
    have ht : tr.time a = sp.ts l.slot + 6 * sp.Δ := hu.2.2.1
    have htime := hac.localRun.time_mono hai.le
    change tr.time a ≤ tr.time i at htime
    rw [hti] at htime
    by_contra hn
    have he : s + 1 = l.slot + 1 := by omega
    rw [he] at htime
    simp only [AC.ACParams.ts] at ht htime
    push_cast at ht htime
    linarith [sp.toParams.hΔ]
  rcases ho with hfast | hslow | ⟨CV, hop⟩
  · exact Or.inr (Or.inl ⟨a, hai, D, hza, hregular (Or.inl hfast), hXD, Or.inl hfast⟩)
  · exact Or.inr (Or.inl ⟨a, hai, D, hza, hregular (Or.inr hslow), hXD, Or.inr hslow⟩)
  by_cases hs : l.slot = s
  · exact Or.inr (Or.inr (Or.inl ⟨a, hai, D, CV, hza, hs ▸ hop, hXD⟩))
  rcases Frame.ancestorCandidate_iff.mp
    (Frame.isViableAncestor_iff.mp (AC.viableAncestor_spec hW.1 hD)).2.1 with hbelow | hAv
  · have hAw := hbelow.mono hW.2
    have hwframe := (hr.cutLaw z a _ (Compose.projAC_callAt.mp ha) hza).1
    have hiframe := (hr.cutLaw z i _ (Compose.projAC_callAt.mp hc) hz).1
    have hbound := hXA.trans hAw
    rw [hwframe] at hbound
    rw [hiframe]
    exact Or.inl (hbound.trans
      ((heldStoreGeometry S epochOf rho hn (tr.time i) hv hcol).F_mono z i (tr.time i)
        (hac.localRun.time_nonneg i) le_rfl
        (fun k hk => hac.localRun.time_mono hk.le) hz a hai.le))
  obtain ⟨Q, hQ, hvQ, hAQ⟩ := Frame.viableTree_witness hAv
  have hat : tr.time a < sp.ts l.slot + 2 * sp.Δ := by
    obtain ⟨ell', A', hp, hsl, hsel, _⟩ := hop
    exact hsl ▸ AC.optimisticSelect_time_lt hsel
  have hlo : sp.ts l.slot ≤ tr.time a := by
    obtain ⟨_, _, _, ht, _⟩ := hop
    exact (AC.ts_le_iff_le_slot sp (hac.localRun.time_nonneg a) _).2 (by rw [ht])
  exact Or.inr (Or.inr (Or.inr ⟨a, hai, D, CV, ellw, Q, hza, by omega, hop, ha,
    hlo, hat, hQ, hvQ, hXD, hXA.trans (Anc.mono hW.2 hAQ)⟩))

end Consensus.Goldilocks.Dynasty.Simulation

end
