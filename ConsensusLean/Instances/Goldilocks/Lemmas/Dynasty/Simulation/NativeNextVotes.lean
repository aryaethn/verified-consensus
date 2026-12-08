module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativePrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedQuorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ProposalCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnProposalWindow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ReceivingWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.WitnessFamily
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The first native vote transfer after an early viable call

An actual early viable call at slot `s` and slot-`s` honest votes extending `X`
give slot-`s + 1` honest votes extending `X`. Native synchrony, catch-up, the
receiving vote batch and the fault bounds are derived; no next-slot proposer is
assumed honest. -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Every native attest call reads a chain-invariant store. -/
theorem projectedTrace_attest_input :
    ∀ v j src att, rho.key v ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).CallAt v j (.fg (.attest src (some att))) →
      let σ := ((projectedTrace S epochOf rho hn).state v j).fg.σ
        (((projectedTrace S epochOf rho hn).state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h := by
  intro v j src att _ _
  have inv := store_chain_invariant (nativeTrace_store_reachable S epochOf rho hn v j)
    ((((projectedTrace S epochOf rho hn).state v j).fg.σ src.root).Th)
  rw [projectedTrace_state, project_eq] at inv
  rw [projectedTrace_state, project_eq]
  exact ⟨inv.one_le_h, inv.hj_lt_h,
    fun p hp => (inv.mem_pending p hp).2.trans_lt inv.hj_lt_h⟩

/-- Slot-`s` honest votes extending `X`, together with an actual honest call
before `ts s + 2Δ` holding a viable descendant `Q` of `X`, make every honest
slot-`s + 1` vote up to `hi` extend `X`. Honesty, restart and committee premises
are scoped to the finite cutoff `hi`. -/
theorem projectedTrace_next_votes_of_early_call
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g hi : Time} (hnet : rho.log.PSync rho.point g) (hb : hi ≤ rho.horizon)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ hi →
      (projectedTrace S epochOf rho hn).awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ hi →
      3 * ({y | rho.key y ∉ rho.faultyAt t}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ t, 0 ≤ t → t ≤ hi → ∀ r : Nat,
      AC.gbar g ≤ (S.params (pubOf E) hn).ts r → (S.params (pubOf E) hn).ts r ≤ t →
      2 * ((voteK S epochOf rho).committee r ∩ {y | rho.key y ∉ rho.faultyAt t}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {lo : Time} {M s : Nat} {top : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) lo hi M top J)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      lo ≤ (projectedTrace S epochOf rho hn).time j → (projectedTrace S epochOf rho
          hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hg : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s)
    (hs1 : (S.params (pubOf E) hn).ts (s + 1 : Nat) ≤ hi)
    (hlo : lo ≤ (S.params (pubOf E) hn).ts (s + 1 : Nat))
    {X Q : Blk (S.params (pubOf E) hn)}
    (hXQ : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t})) X Q)
    {w : Fin (Fintype.card V)} {a : Nat}
    (hw : rho.key w ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a))
    (halo : lo ≤ (projectedTrace S epochOf rho hn).time a)
    (hahi : (projectedTrace S epochOf rho hn).time a ≤ hi)
    {ellw : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (ha : (projectedTrace S epochOf rho hn).projAC.CallAt w a ellw)
    (hat : (projectedTrace S epochOf rho hn).time a <
      (S.params (pubOf E) hn).ts s + 2 * (S.params (pubOf E) hn).Δ)
    (hvi : Q ∈ ellw.frame.viableHeads)
    (hprev : ∀ y i e, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC y i e →
      (projectedTrace S epochOf rho hn).time i ≤ hi → e.msg.slot = s →
      AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) e.msg X) :
    ∀ y i e, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC y i e →
      (projectedTrace S epochOf rho hn).time i ≤ hi → e.msg.slot = s + 1 →
      AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) e.msg X := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  let H := fun t => {y | rho.key y ∉ rho.faultyAt t}
  have hrun := projectedTrace_goldilocksRun S epochOf rho hn hv hcol
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have geometry := heldStoreGeometry S epochOf rho hn hi hv hcol
  have hinput := projectedTrace_attest_input S epochOf rho hn
  have hPK := projectedTrace_committeePAt S epochOf rho hn hv hcol
  have hTK := projectedTrace_committeeT S epochOf rho hn hv hcol
  have hsize := voteK_ncard S epochOf rho hn hv
  have hΔ := sp.toParams.hΔ
  have hnext := AC.ts_succ s (sp := sp)
  have hlimit : sp.ts s + 2 * sp.Δ ≤ rho.horizon := by
    rw [AC.ts_succ] at hs1
    exact (by linarith : sp.ts s + 2 * sp.Δ ≤ hi).trans hb
  have hsn := nativeACTrace_syncACAt S epochOf rho hn hv hcol hnet
  rw [← projectedTrace_projAC] at hsn
  have hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts s + 2 * sp.Δ) tr.projAC := by
    constructor
    · intro x i v hx hi hgi hit y j ell hy hj hdl
      exact hsn.1 x i v hx hi hgi (hit.trans hlimit) y j ell hy hj hdl
    · intro x i B hx hi hgi hit y j ell hy hj hdl hF
      exact hsn.2 x i B hx hi hgi (hit.trans hlimit) y j ell hy hj hdl hF
  have hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + 2 * sp.Δ :=
    fun _ _ _ hw hacc ht _ _ _ hy hc hti hF =>
      projectedTrace_historical_ac_catch S epochOf rho hn hv hcol hnet hboot
        hw hacc ht hy hc hti hF
  have hcast {y i ell} {e : AC.Em sp (List (FG.Att (Fintype.card V)))}
      (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ell e)
      (he : e.msg.slot = s + 1) : sp.ts (s + 1 : Nat) ≤ tr.time i := by
    have ht0 : 0 ≤ tr.time i := hac.localRun.time_nonneg i
    have hr := hac.upTo ht0
    have hslot := (AC.castAt_specU hr.localRun.toU hy
      (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1.symm.trans he
    change sp.slot (tr.time i) = s + 1 at hslot
    exact (AC.ts_le_iff_le_slot sp ht0 (s + 1 : Nat)).mpr
      (by omega)
  apply Healing.Growing.unanimous_next_votes_of_windowWitness_atWith (b := hi) hac hsync
    hcatch (by linarith) hPK hTK hsize hXQ
  · intro y i ell e hy hc he hib
    exact Healing.viableHead_receives_atWith facts crossing hrun hac hinput
      hac.localRun.coherent hframe geometry hhorizon
      (fun y j hy hl hh cfg Q root k hk => hbudget y j hy hl hh cfg Q root k hk)
      hsync hcatch (by linarith) hw hy halo hahi (hlo.trans (hcast hy hc he)) hib ha hat hvi hc he
  · exact hprev
  · intro y i ell e hy hc he hib
    have ht0 : 0 ≤ tr.time i := hac.localRun.time_nonneg i
    have hstart := hcast hy hc he
    have hprev' : AC.gbar g ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) := by
      have hr := hac.upTo ht0
      have hslot := (AC.castAt_specU hr.localRun.toU hy
        (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1.symm.trans he
      change sp.slot (tr.time i) = s + 1 at hslot
      rw [hslot, show ((s + 1 : Nat) : Int) - 1 = s by omega]
      linarith
    refine ⟨projectedTrace_warm_vote_batch S epochOf rho hn hv hcol hnet hb hboot hawake hf hcs
        hnr hg (by linarith) hib,
      projectedTrace_warm_faultBoundK S epochOf rho hn hv hcol hawake hnr hib hprev'
        (by linarith) (hcs _ ht0 hib s (by linarith) (by linarith)),
      hcs _ ht0 hib (s + 1) (by linarith) hstart⟩

/-- The receiving services that warm propagation consumes on `[ts s₀, hi]`:
synchrony from every later start, catch-up, committee half and fault bounds,
the previous-slot vote batch and the proposal-side services. -/
structure WarmWindowServices (g hi : Time) (s₀ N : Nat) : Prop where
  sync : ∀ a b, g ≤ a → b ≤ hi →
    SyncACAt (goldilocksNode (S.params (pubOf E) hn))
      (fun t => {y | rho.key y ∉ rho.faultyAt t})
      ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) a b
      (projectedTrace S epochOf rho hn).projAC
  catchUp : ∀ w kw B, rho.key w ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time kw) →
    (projectedTrace S epochOf rho hn).projAC.AcceptAt w kw B →
    (projectedTrace S epochOf rho hn).time kw < AC.gbar g → ∀ y i ell,
    rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
    (projectedTrace S epochOf rho hn).projAC.CallAt y i ell →
    AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time i →
    Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t})) ell.frame.F B →
    ∃ k ≤ i, (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B ∧
      (projectedTrace S epochOf rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ
  half : ∀ s, s₀ ≤ s → s ≤ N → ∀ (y : Fin (Fintype.card V)) i,
    rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
    (projectedTrace S epochOf rho hn).time i ≤ hi →
    2 * ((voteK S epochOf rho).committee s ∩
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)}ᶜ).ncard <
      (S.params (pubOf E) hn).committeeSize
  faultBound : ∀ s, s₀ ≤ s → s ≤ N → ∀ (y : Fin (Fintype.card V)) i,
    rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
    (S.params (pubOf E) hn).ts (s + 1 : Nat) ≤ (projectedTrace S epochOf rho hn).time i →
    (projectedTrace S epochOf rho hn).time i ≤ hi →
    AC.FaultBoundK (voteK S epochOf rho) s (projectedTrace S epochOf rho hn).projAC
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)}
      ((projectedTrace S epochOf rho hn).time i)
  batch : ∀ s, s₀ ≤ s → s ≤ N → ∀ (y : Fin (Fintype.card V)) i,
    rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
    (S.params (pubOf E) hn).ts (s + 1 : Nat) ≤ (projectedTrace S epochOf rho hn).time i →
    (projectedTrace S epochOf rho hn).time i ≤ hi → ∀ x ∈ (voteK S epochOf rho).committee s ∩
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)}, ∃ q e,
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x q e ∧ e.msg.slot = s ∧
      (projectedTrace S epochOf rho hn).time q ≤
        (S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ
  proposal : ∀ m, s₀ ≤ m → m + 1 ≤ N → ∀ y i ell,
    rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
    (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
    (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts (m + 1 : Nat) →
    (projectedTrace S epochOf rho hn).time i ≤ hi →
    (S.params (pubOf E) hn).committeeSize ≤
      2 * {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) ∧ ∃ j e,
        AC.VoteAt ((projectedTrace S epochOf rho hn).projAC.upTo
          ((projectedTrace S epochOf rho hn).time i)) x j e ∧ e.msg.slot = m}.ncard ∧
    (∀ v ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).pool m,
      v.val ∈ (voteK S epochOf rho).committee m) ∧
    (∀ d pay,
      (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
        ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
      ∀ x, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) → ∀ j e,
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e →
      (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time i →
      e.msg.slot = m →
      ∀ head ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t}), head.root = e.msg.head →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) ell.frame.F head →
      AC.HeldAtProposal ((projectedTrace S epochOf rho hn).projAC.state y i) ell.frame m e.msg)

/-- The native regime supplies the warm receiving services up to the cutoff
`hi`; every premise is scoped to times at most `hi`. -/
theorem projectedTrace_warmWindowServices
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g hi : Time} (hnet : rho.log.PSync rho.point g) (hb : hi ≤ rho.horizon)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ hi →
      (projectedTrace S epochOf rho hn).awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ hi →
      3 * ({y | rho.key y ∉ rho.faultyAt t}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ t, 0 ≤ t → t ≤ hi → ∀ r : Nat,
      AC.gbar g ≤ (S.params (pubOf E) hn).ts r → (S.params (pubOf E) hn).ts r ≤ t →
      2 * ((voteK S epochOf rho).committee r ∩ {y | rho.key y ∉ rho.faultyAt t}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    {s₀ N : Nat}
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s₀)
    (hN : (S.params (pubOf E) hn).ts N + (S.params (pubOf E) hn).Δ ≤ hi) :
    WarmWindowServices S epochOf rho hn g hi s₀ N := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hΔ := sp.toParams.hΔ
  have hts {p q : Nat} (hpq : p ≤ q) : sp.ts p ≤ sp.ts q :=
    (AC.ts_le_iff sp).mpr (by exact_mod_cast hpq)
  have hsn := nativeACTrace_syncACAt S epochOf rho hn hv hcol hnet
  rw [← projectedTrace_projAC] at hsn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b' ha hb'
    constructor
    · intro x i v hx hi hai hib y j ell hy hj hdl
      exact hsn.1 x i v hx hi (ha.trans hai) ((hib.trans hb').trans hb) y j ell hy hj hdl
    · intro x i B hx hi hai hib y j ell hy hj hdl hF
      exact hsn.2 x i B hx hi (ha.trans hai) ((hib.trans hb').trans hb) y j ell hy hj hdl hF
  · exact fun _ _ _ hw hacc ht _ _ _ hy hc hti hF =>
      projectedTrace_historical_ac_catch S epochOf rho hn hv hcol hnet hboot hw hacc ht hy hc hti hF
  · intro s hs hsN y i _ hib
    have ht0 : 0 ≤ tr.time i := hac.localRun.time_nonneg i
    have hsl : sp.ts s ≤ hi := by linarith [hts hsN]
    have hgs : AC.gbar g ≤ sp.ts s := by linarith [hts hs]
    have hmax := hcs (max (tr.time i) (sp.ts s)) (le_max_of_le_left ht0)
      (max_le hib hsl) s hgs (le_max_right _ _)
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard ?_ (Set.toFinite _))) hmax
    intro x hx
    exact ⟨hx.1, fun h => hx.2 fun hf => h (rho.faultyAt_mono (le_max_left _ _) hf)⟩
  · intro s hs _ y i hy hsi hib
    have ht0 : 0 ≤ tr.time i := hac.localRun.time_nonneg i
    have hgs : AC.gbar g ≤ sp.ts s := by linarith [hts hs]
    have hnext := AC.ts_succ s (sp := sp)
    have hprev : AC.gbar g ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) := by
      have hsl := (AC.ts_le_iff_le_slot sp ht0 (s + 1 : Nat)).mp hsi
      have := (AC.ts_le_iff sp).mpr (show (s : Int) ≤ (sp.slot (tr.time i) : Int) - 1 by
        push_cast at hsl; omega)
      linarith
    exact projectedTrace_warm_faultBoundK S epochOf rho hn hv hcol hawake hnr hib hprev
      (by linarith) (hcs _ ht0 hib s hgs (by linarith))
  · intro s hs _ y i _ hsi hib
    have hnext := AC.ts_succ s (sp := sp)
    exact projectedTrace_warm_vote_batch S epochOf rho hn hv hcol hnet hb hboot hawake hf hcs hnr
      (by linarith [hts hs]) (by linarith) hib
  · intro m hm' _ y i ell hy hc hcall hti hib
    exact projectedTrace_proposal_receiving_services S epochOf rho hn hv hcol hnet hb hboot hawake
      hf hcs hnr (by linarith [hts hm']) hy hc hcall hti hib

/-- Native instance of `Dynasty.regular_later_heads_of_lock_origin_window`: an
honest regular lock written in the warm window is extended by every later honest
vote and proposal head up to the cutoff `hi`. -/
theorem projectedTrace_regular_later_heads_of_lock_origin
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g hi : Time} (hnet : rho.log.PSync rho.point g) (hb : hi ≤ rho.horizon)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ hi →
      (projectedTrace S epochOf rho hn).awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ hi →
      3 * ({y | rho.key y ∉ rho.faultyAt t}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ t, 0 ≤ t → t ≤ hi → ∀ r : Nat,
      AC.gbar g ≤ (S.params (pubOf E) hn).ts r → (S.params (pubOf E) hn).ts r ≤ t →
      2 * ((voteK S epochOf rho).committee r ∩ {y | rho.key y ∉ rho.faultyAt t}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {s₀ N M : Nat} {top : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) ((S.params (pubOf E) hn).ts s₀) hi M top J)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s₀)
    (hN : (S.params (pubOf E) hn).ts N + (S.params (pubOf E) hn).Δ ≤ hi)
    {x : Fin (Fintype.card V)} {a j : Nat} {D : Blk (S.params (pubOf E) hn)}
    (hxa : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a))
    (hahi : (projectedTrace S epochOf rho hn).time a ≤ hi)
    (horigin : (∃ CV, AC.FastUpdateAt (projectedTrace S epochOf rho hn).projAC x a j D CV) ∨
      AC.SlowLockAt (projectedTrace S epochOf rho hn).projAC x a j D)
    (hjwarm : s₀ + (S.params (pubOf E) hn).k ≤ j) (hjN : j + 1 ≤ N) :
    ∀ r, j + 1 ≤ r → r ≤ N →
      (∀ y i e, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC y i e →
        (projectedTrace S epochOf rho hn).time i ≤ hi → e.msg.slot = r →
        AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) e.msg D) ∧
      (j + 2 ≤ r → ∀ y i ell, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
        (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
        (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts r →
        (projectedTrace S epochOf rho hn).time i ≤ hi → ∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) D d.head) := by
  have svc := projectedTrace_warmWindowServices S epochOf rho hn hv hcol hnet hb hboot hawake hf
    hcs hnr hm hN
  exact Dynasty.regular_later_heads_of_lock_origin_window S epochOf rho hn hv (fun _ _ h => h)
    facts crossing (projectedTrace_goldilocksRun S epochOf rho hn hv hcol)
    (projectedTrace_acRun S epochOf rho hn hv rfl hcol) (projectedTrace_committeePAt S epochOf rho
        hn hv hcol)
    (projectedTrace_committeeT S epochOf rho hn hv hcol) (voteK_ncard S epochOf rho hn hv)
    (projectedTrace_attest_input S epochOf rho hn) hframe (heldStoreGeometry S epochOf rho hn hi hv
        hcol)
    hhorizon hbudget
    svc.sync svc.catchUp hm hN hawake hnr svc.half svc.faultBound svc.batch svc.proposal
    hxa hahi horigin hjwarm hjN

/-- Native instance of `Dynasty.optimistic_later_heads_of_lock_origin_window`: an
honest optimistic lock in the warm window, with an actual early viable witness
above `X`, is extended by every later honest vote and proposal head up to `hi`. -/
theorem projectedTrace_optimistic_later_heads_of_lock_origin
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g hi : Time} (hnet : rho.log.PSync rho.point g) (hb : hi ≤ rho.horizon)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ hi →
      (projectedTrace S epochOf rho hn).awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ hi →
      3 * ({y | rho.key y ∉ rho.faultyAt t}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ t, 0 ≤ t → t ≤ hi → ∀ r : Nat,
      AC.gbar g ≤ (S.params (pubOf E) hn).ts r → (S.params (pubOf E) hn).ts r ≤ t →
      2 * ((voteK S epochOf rho).committee r ∩ {y | rho.key y ∉ rho.faultyAt t}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {s₀ N M : Nat} {top : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) ((S.params (pubOf E) hn).ts s₀) hi M top J)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s₀)
    (hN : (S.params (pubOf E) hn).ts N + (S.params (pubOf E) hn).Δ ≤ hi)
    {x : Fin (Fintype.card V)} {c j : Nat} {X D Q : Blk (S.params (pubOf E) hn)}
    {CV : Set (AC.Vote (Fintype.card V))}
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time c))
    (hopt : AC.OptimisticLockAt (projectedTrace S epochOf rho hn).projAC x c j D CV)
    (hXD : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) X D)
    (hXQ : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) X Q)
    (hjwarm : s₀ ≤ j) (hjN : j + 1 ≤ N)
    {w : Fin (Fintype.card V)} {a : Nat}
    (hw : rho.key w ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a))
    (halo : (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time a)
    (hahi : (projectedTrace S epochOf rho hn).time a ≤ hi)
    {ellw : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (ha : (projectedTrace S epochOf rho hn).projAC.CallAt w a ellw)
    (hat : (projectedTrace S epochOf rho hn).time a <
      (S.params (pubOf E) hn).ts j + 2 * (S.params (pubOf E) hn).Δ)
    (hvi : Q ∈ ellw.frame.viableHeads) :
    ∀ r, j + 1 ≤ r → r ≤ N →
      (∀ y i e, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC y i e →
        (projectedTrace S epochOf rho hn).time i ≤ hi → e.msg.slot = r →
        AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) e.msg X) ∧
      (∀ y i ell, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
        (projectedTrace S epochOf rho hn).projAC.CallAt y i ell → ell.call = .proposal →
        (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts r →
        (projectedTrace S epochOf rho hn).time i ≤ hi → ∀ d pay,
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state y i)
          ell.frame ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay) →
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) X d.head) := by
  have svc := projectedTrace_warmWindowServices S epochOf rho hn hv hcol hnet hb hboot hawake hf
    hcs hnr hm hN
  exact Dynasty.optimistic_later_heads_of_lock_origin_window S epochOf rho hn hv
    facts crossing (projectedTrace_goldilocksRun S epochOf rho hn hv hcol)
    (projectedTrace_acRun S epochOf rho hn hv rfl hcol) (projectedTrace_committeePAt S epochOf rho
        hn hv hcol)
    (projectedTrace_committeeT S epochOf rho hn hv hcol) (voteK_ncard S epochOf rho hn hv)
    (projectedTrace_attest_input S epochOf rho hn) hframe (heldStoreGeometry S epochOf rho hn hi hv
        hcol)
    hhorizon hbudget
    svc.sync svc.catchUp hm hN svc.half svc.faultBound svc.batch svc.proposal
    hx hopt hXD hXQ hjwarm hjN hw halo hahi ha hat hvi

/-- Native instance of `Dynasty.toFG_later_proposal_head_of_window`: a warm
`ac_to_fg` result `R` above a slot-`u` block lies below every later honest proposal
head up to the cutoff `hi`. All regime premises are scoped to `hi`. -/
theorem projectedTrace_toFG_later_proposal_head
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g hi : Time} (hnet : rho.log.PSync rho.point g) (hb : hi ≤ rho.horizon)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ hi →
      (projectedTrace S epochOf rho hn).awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ hi →
      3 * ({y | rho.key y ∉ rho.faultyAt t}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ t, 0 ≤ t → t ≤ hi → ∀ r : Nat,
      AC.gbar g ≤ (S.params (pubOf E) hn).ts r → (S.params (pubOf E) hn).ts r ≤ t →
      2 * ((voteK S epochOf rho).committee r ∩ {y | rho.key y ∉ rho.faultyAt t}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {s₀ u N r M : Nat} {top : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) ((S.params (pubOf E) hn).ts s₀) hi M top J)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s₀)
    (hN : (S.params (pubOf E) hn).ts N + (S.params (pubOf E) hn).Δ ≤ hi)
    (hwarm : s₀ + 2 * (S.params (pubOf E) hn).k ≤ u)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {B R : Blk (S.params (pubOf E) hn)}
    (hto : AC.ToFGAt (projectedTrace S epochOf rho hn).projAC y i ell R) (hBs : B.slot = u)
    (hBR : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t})) B R)
    (hihi : (projectedTrace S epochOf rho hn).time i ≤ hi)
    (ht : (projectedTrace S epochOf rho hn).time i < (S.params (pubOf E) hn).ts r) (hrN : r ≤ N)
    {z : Fin (Fintype.card V)} {c : Nat}
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time c))
    {ellp : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcp : (projectedTrace S epochOf rho hn).projAC.CallAt z c ellp) (hcall : ellp.call = .proposal)
    (hti : (projectedTrace S epochOf rho hn).time c = (S.params (pubOf E) hn).ts r)
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))}
    {pay : AC.Payload (Fintype.card V)}
    (hd :
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state z c)
      ellp.frame ((projectedTrace S epochOf rho hn).time c)).2 = some (d, pay)) :
    Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t})) R d.head := by
  have svc := projectedTrace_warmWindowServices S epochOf rho hn hv hcol hnet hb hboot hawake hf
    hcs hnr hm hN
  exact Dynasty.toFG_later_proposal_head_of_window S epochOf rho hn hv (fun _ _ h => h)
    facts crossing (projectedTrace_goldilocksRun S epochOf rho hn hv hcol)
    (projectedTrace_acRun S epochOf rho hn hv rfl hcol) (projectedTrace_committeePAt S epochOf rho
        hn hv hcol)
    (projectedTrace_committeeT S epochOf rho hn hv hcol) (voteK_ncard S epochOf rho hn hv)
    (projectedTrace_attest_input S epochOf rho hn) hframe (heldStoreGeometry S epochOf rho hn hi hv
        hcol)
    hhorizon hbudget svc.sync svc.catchUp hm hwarm hN hawake hnr svc.half
    svc.faultBound svc.batch svc.proposal hy hto hBs hBR hihi ht hrN hz hcp hcall hti hd

/-- An honest regular or optimistic lock written in the warm window (or a block
below an honest call's finality there) lies below every later honest proposal
head up to the cutoff `hi`. All regime premises are scoped to `hi`. -/
theorem projectedTrace_later_proposal_head_of_lock_origin
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g hi : Time} (hnet : rho.log.PSync rho.point g) (hb : hi ≤ rho.horizon)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ hi →
      (projectedTrace S epochOf rho hn).awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ hi →
      3 * ({y | rho.key y ∉ rho.faultyAt t}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ t, 0 ≤ t → t ≤ hi → ∀ r : Nat,
      AC.gbar g ≤ (S.params (pubOf E) hn).ts r → (S.params (pubOf E) hn).ts r ≤ t →
      2 * ((voteK S epochOf rho).committee r ∩ {y | rho.key y ∉ rho.faultyAt t}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {s₀ N r M : Nat} {top : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) ((S.params (pubOf E) hn).ts s₀) hi M top J)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s₀)
    (hN : (S.params (pubOf E) hn).ts N + (S.params (pubOf E) hn).Δ ≤ hi)
    {x : Fin (Fintype.card V)} {a j : Nat} {X D : Blk (S.params (pubOf E) hn)}
    (hxa : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a))
    (hahi : (projectedTrace S epochOf rho hn).time a ≤ hi)
    (hat : (projectedTrace S epochOf rho hn).time a < (S.params (pubOf E) hn).ts r) (hrN : r ≤ N)
    (horigin : (((∃ CV, AC.FastUpdateAt (projectedTrace S epochOf rho hn).projAC x a j D CV) ∨
        AC.SlowLockAt (projectedTrace S epochOf rho hn).projAC x a j D) ∧
        s₀ + (S.params (pubOf E) hn).k ≤ j ∧
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) X D) ∨
      (∃ ellw CV, (projectedTrace S epochOf rho hn).projAC.CallAt x a ellw ∧ D ∈ ellw.frame.tree ∧
        AC.OptimisticLockAt (projectedTrace S epochOf rho hn).projAC x a j D CV ∧
        s₀ + (S.params (pubOf E) hn).k ≤ j ∧
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) X (ellw.frame.viableAncestor D)) ∨
      (∃ ellx, (projectedTrace S epochOf rho hn).projAC.CallAt x a ellx ∧
        (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time a ∧
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) X ellx.frame.F))
    {z : Fin (Fintype.card V)} {c : Nat}
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time c))
    {ellp : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcp : (projectedTrace S epochOf rho hn).projAC.CallAt z c ellp) (hcall : ellp.call = .proposal)
    (hti : (projectedTrace S epochOf rho hn).time c = (S.params (pubOf E) hn).ts r)
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))}
    {pay : AC.Payload (Fintype.card V)}
    (hd :
        (AC.acProposal (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).projAC.state z c)
      ellp.frame ((projectedTrace S epochOf rho hn).time c)).2 = some (d, pay)) :
    Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t})) X d.head := by
  have svc := projectedTrace_warmWindowServices S epochOf rho hn hv hcol hnet hb hboot hawake hf
    hcs hnr hm hN
  exact Dynasty.later_proposal_head_of_lock_origin_window S epochOf rho hn hv (fun _ _ h => h)
    facts crossing (projectedTrace_goldilocksRun S epochOf rho hn hv hcol)
    (projectedTrace_acRun S epochOf rho hn hv rfl hcol) (projectedTrace_committeePAt S epochOf rho
        hn hv hcol)
    (projectedTrace_committeeT S epochOf rho hn hv hcol) (voteK_ncard S epochOf rho hn hv)
    (projectedTrace_attest_input S epochOf rho hn) hframe (heldStoreGeometry S epochOf rho hn hi hv
        hcol)
    hhorizon hbudget
    svc.sync svc.catchUp hm hN hawake hnr svc.half svc.faultBound svc.batch svc.proposal
    hxa hahi hat hrN horigin hz hcp hcall hti hd

end Consensus.Goldilocks.Dynasty.Simulation

end
