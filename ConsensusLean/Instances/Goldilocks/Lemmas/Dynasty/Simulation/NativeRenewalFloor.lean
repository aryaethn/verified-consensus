module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeFloorTransport
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeUnlock
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.FastLockWrite
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockFloorStep
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.ExpiryFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- An actual honest native update has the update-confirmation post-state. -/
theorem native_post_of_update (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {j r : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hu : AC.UpdateAt (projectedTrace S epochOf rho hn).projAC y j r ell) :
    (projectedTrace S epochOf rho hn).projAC.post j =
      AC.updateConfirmation (S.params (pubOf E) hn)
        ((projectedTrace S epochOf rho hn).projAC.state y j) ell.frame
        ((projectedTrace S epochOf rho hn).time j) r := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have he := hac.localRun.exec j ell hu.1.2 (hu.1.1 ▸ hy)
  rw [hu.1.1, hu.2.1] at he
  have ht : tr.time j = sp.ts r + 6 * sp.Δ := hu.2.2.1
  have hs : sp.slot (tr.time j) = r + 1 := by
    rw [ht]
    apply AC.slot_of_mem sp (r + 1)
    all_goals simp only [AC.ACParams.ts]; push_cast; linarith [sp.toParams.hΔ]
  rw [show tr.projAC.post j =
      (AC.acOnTick sp y (tr.projAC.state y j) ell.frame (tr.time j)).1 from
      (congrArg Prod.fst he).symm]
  unfold AC.acOnTick
  dsimp only
  rw [hs]
  have ht1 : ¬ tr.time j = sp.ts (r + 1 : Nat) + sp.Δ := by
    rw [ht]; simp only [AC.ACParams.ts]; push_cast; linarith [sp.toParams.hΔ]
  have ht2 : tr.time j = sp.ts (r + 1 : Nat) + 2 * sp.Δ := by
    rw [ht]; simp only [AC.ACParams.ts]; push_cast; ring
  have hj : AC.joined sp (tr.projAC.state y j) (tr.time j) := hu.2.2.2
  rw [ite_eq_right (not_not.mpr hj), ite_eq_right ht1,
    ite_eq_left ⟨ht2, Nat.succ_pos r⟩]
  simp only [Nat.add_sub_cancel]
  rfl

/-- An actual native fast update supplies a moving fast floor through its
two-slot lifetime. All-cut membership and viable-ancestor fixedness remain
explicit; next-slot vote extensions derive unlock preservation internally. -/
theorem native_floor_of_fast_update (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {j i r : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hji : j < i) {B D : Blk (S.params (pubOf E) hn)} {CV}
    (hfu : AC.FastUpdateAt (projectedTrace S epochOf rho hn).projAC y j r D CV)
    (hBD : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {z | rho.key z ∉ rho.faultyAt t})) B D)
    (hframe : ∀ q, j ≤ q → q ≤ i →
      B ∈ ((projectedTrace S epochOf rho hn).state y q).fg.toFrame.tree ∧
        ((projectedTrace S epochOf rho hn).state y q).fg.toFrame.viableAncestor B = B)
    (hslot : (S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time i) ≤ r + 2)
    (hf : 2 * ((voteK S epochOf rho).committee (r + 1) ∩
      {z | rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)}ᶜ).ncard <
      (S.params (pubOf E) hn).committeeSize)
    (hext : ∀ x q e, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time q) →
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x q e →
      (projectedTrace S epochOf rho hn).time q ≤ (projectedTrace S epochOf rho hn).time i →
      e.msg.slot = r + 1 → AC.VoteExtends
        ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {z | rho.key z ∉ rho.faultyAt t})) e.msg B) :
    ∃ l ∈ ((projectedTrace S epochOf rho hn).state y i).ac.locks,
      l.slot = r ∧ l.fast = true ∧ r + 2 ≤ l.expiry ∧
      ∃ X ∈ ((projectedTrace S epochOf rho hn).state y i).fg.toFrame.tree,
        X.root = l.block ∧ ((projectedTrace S epochOf rho hn).state y i).fg.toFrame.Anc B X := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hm := hac.localRun.time_mono
  have hstate (q) : (tr.state y q).ac = tr.projAC.state y q := by
    rw [projectedTrace_projAC]
    exact projectedTrace_ac_state S epochOf rho hn y q
  have hyq (q) (hqi : q ≤ i) : rho.key y ∉ rho.faultyAt (tr.time q) :=
    fun hf => hy (rho.faultyAt_mono (hm hqi) hf)
  obtain ⟨ell, C, hu, hconf, hD, -⟩ := hfu
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg j)
  have hPhi := AC.frameIn_of_callAt hr (hyq j hji.le)
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hu.1⟩)
  have hfr := projectedTrace_call_frame S epochOf rho hn (Compose.projAC_callAt.mp hu.1)
  rw [Node.frame_eq] at hfr
  have hB : B ∈ ell.frame.tree := by rw [hfr]; exact (hframe j le_rfl hji.le).1
  have hva : ell.frame.viableAncestor B = B := by rw [hfr]; exact (hframe j le_rfl hji.le).2
  have hDt := (AC.deepest_mem hD).1.1.1
  have hs : sp.slot (tr.time j) = r + 1 := by
    have ht : tr.time j = sp.ts r + 6 * sp.Δ := hu.2.2.1
    rw [ht]
    apply AC.slot_of_mem sp (r + 1)
    all_goals simp only [AC.ACParams.ts]; push_cast; linarith [sp.toParams.hΔ]
  have hwf := AC.locksWF_state hr hac.vstart (hyq j hji.le) j
  rw [Trace.upTo_state tr.projAC y (fun q hq => hm hq.le)] at hwf
  obtain ⟨e, he, hl⟩ := Healing.Growing.fastLock_mem_updateConfirmation_of_select
    hconf hD hDt (by change sp.slot (tr.time j) ≤ r + 2; omega)
    (fun l hl => hwf.cap hl) (by change r ≤ sp.slot (tr.time j); omega)
  change _ ∈ (AC.updateConfirmation sp (tr.projAC.state y j) ell.frame (tr.time j) r).locks at hl
  rw [← native_post_of_update S epochOf rho hn hv hcol (hyq j hji.le) hu] at hl
  have hnext : tr.projAC.state y (j + 1) = tr.projAC.post j := by
    have hc : tr.projAC.CallAt y j ell := hu.1
    simp only [Trace.state, hc.1, hc.2, ne_eq, reduceCtorEq, not_false_eq_true,
      and_self, ite_true]
  have hPD : ell.frame.Anc B D := ProtocolBlocks.Frame.anc_tree_of_anc_U
    hac.localRun.coherent hPhi.1 hPhi.2 hB hBD hDt
  have hPB := AC.anc_viableAncestor_of_floor hPhi.1 hB hva hDt hPD
  have hVB := (AC.viableAncestor_anc hPhi.1 hDt).1
  rw [hfr] at hPB hVB
  obtain ⟨hVB', hPB'⟩ := projectedTrace_floor_frame_transport S epochOf rho hn
    (Nat.le_succ j) (hframe (j + 1) (by omega) hji).1 hVB hPB
  have hbase : ∃ l ∈ (tr.state y (j + 1)).ac.locks,
      l.slot = r ∧ l.fast = true ∧ r + 2 ≤ l.expiry ∧
      ∃ X ∈ (tr.state y (j + 1)).fg.toFrame.tree,
        X.root = l.block ∧ (tr.state y (j + 1)).fg.toFrame.Anc B X := by
    refine ⟨⟨(ell.frame.viableAncestor D).root, r, true, e⟩, ?_, rfl, rfl, he,
      _, hVB', ?_, hPB'⟩
    · rw [hstate, hnext]
      exact hl
    · rw [hfr]
  refine projectedTrace_fast_floor_interval S epochOf rho hn hv hcol hji hy hbase
    (fun q _ hqi => (AC.slot_mono sp (hac.localRun.time_nonneg q) (hm hqi.le)).trans hslot)
    (fun q hjq hqi => (hframe q (by omega) hqi).1)
    (fun q hjq hqi => (hframe q (by omega) hqi.le).2) ?_
  intro q hjq hqi label hc
  by_cases hs' : (sp.slot (tr.time q) : Int) - 1 ≤ r
  · exact Or.inl hs'
  have hsmax := (AC.slot_mono sp (hac.localRun.time_nonneg q) (hm hqi.le)).trans hslot
  change sp.slot (tr.time q) ≤ r + 2 at hsmax
  have hsq : sp.slot (tr.time q) = r + 2 := by omega
  have hcall := Compose.projAC_callAt.mpr hc
  have hfrq := projectedTrace_call_frame S epochOf rho hn hc
  rw [Node.frame_eq] at hfrq
  have hBq : B ∈ label.frame.tree := by
    rw [hfrq]; exact (hframe q (by omega) hqi.le).1
  apply Or.inr
  rw [hstate]
  refine projectedTrace_unlock_of_vote_compat S epochOf rho hn hv hcol
    (hyq q hqi.le) hcall hBq (G := {z | rho.key z ∉ rho.faultyAt (tr.time i)})
    (fun x hx hf => hx (rho.faultyAt_mono (hm hqi.le) hf)) (by
      change 2 * ((voteK S epochOf rho).committee (sp.slot (tr.time q) - 1) ∩ _).ncard < _
      rw [hsq, show r + 2 - 1 = r + 1 by omega]
      exact hf) ?_
  intro x hx a vote hvote htime hvslot
  change (vote.msg.slot : Int) = (sp.slot (tr.time q) : Int) - 1 at hvslot
  have hxq : rho.key x ∉ rho.faultyAt (tr.time a) :=
    fun hf => hx (rho.faultyAt_mono (htime.trans (hm hqi.le)) hf)
  obtain ⟨X, hX, hrX, hBX⟩ := hext x a vote hxq hvote (htime.trans (hm hqi.le)) (by omega)
  exact ⟨X, hX, hrX, Or.inr hBX⟩

/-- A recent native fast update supplies the exact actual-reader renewal
witness. Historical vote extensions and frame persistence are hypotheses,
not an assertion that the healthy regime already supplies those histories. -/
theorem native_reader_witness_of_fast_update (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {j i r : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hji : j < i) {B D : Blk (S.params (pubOf E) hn)} {CV}
    (hfu : AC.FastUpdateAt (projectedTrace S epochOf rho hn).projAC y j r D CV)
    (hBD : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {z | rho.key z ∉ rho.faultyAt t})) B D)
    (hframe : ∀ q, j ≤ q → q ≤ i →
      B ∈ ((projectedTrace S epochOf rho hn).state y q).fg.toFrame.tree ∧
        ((projectedTrace S epochOf rho hn).state y q).fg.toFrame.viableAncestor B = B)
    (hslot : (S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time i) ≤ r + 2)
    (hf : 2 * ((voteK S epochOf rho).committee (r + 1) ∩
      {z | rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)}ᶜ).ncard <
      (S.params (pubOf E) hn).committeeSize)
    (hext : ∀ x q e, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time q) →
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x q e →
      (projectedTrace S epochOf rho hn).time q ≤ (projectedTrace S epochOf rho hn).time i →
      e.msg.slot = r + 1 → AC.VoteExtends
        ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {z | rho.key z ∉ rho.faultyAt t})) e.msg B)
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y i ell)
    (hvi : B ∈ ell.frame.viableTree ell.frame.tree) :
    ∃ C X l, C ∈ ell.frame.viableTree ell.frame.tree ∧
      l ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).locks ∧
      X ∈ ell.frame.tree ∧ X.root = l.block ∧
      (ell.frame.viableAncestor X).root = C.root ∧
      l.fast = true ∧ r ≤ l.slot ∧
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t})) B C := by
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg i)
  have hPhi := AC.frameIn_of_callAt hr hy ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩)
  have hfr := projectedTrace_call_frame S epochOf rho hn (Compose.projAC_callAt.mp hc)
  rw [Node.frame_eq] at hfr
  obtain ⟨l, hl, hls, hlf, -, X, hX, hXr, hBX⟩ :=
    native_floor_of_fast_update S epochOf rho hn hv hcol hy hji hfu hBD hframe hslot hf hext
  rw [← hfr] at hX hBX
  have hPV := AC.anc_viableAncestor_of_ancestorCandidate hPhi.1
    (Frame.ancestorCandidate_iff.mpr (Or.inr hvi)) hX hBX
  have hCv : ell.frame.viableAncestor X ∈ ell.frame.viableTree ell.frame.tree := by
    rcases Frame.ancestorCandidate_iff.mp
      (Frame.isViableAncestor_iff.mp (AC.viableAncestor_spec hPhi.1 hX)).2.1 with hroot | hvt
    · have hFB := (Frame.mem_viableTree_iff.mp hvi).2.1
      rw [Anc.antisymm hPhi.1.coherent (hroot.trans hFB) hPV]
      exact hvi
    · exact hvt
  have hstate : (tr.state y i).ac = tr.projAC.state y i := by
    rw [projectedTrace_projAC]
    exact projectedTrace_ac_state S epochOf rho hn y i
  rw [hstate] at hl
  exact ⟨_, X, l, hCv, hl, hX, hXr, rfl, hlf, hls.ge, hPV.mono hPhi.2⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
