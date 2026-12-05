module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant

/-! # The FG fault bound of a Sleepy run

Sleepy participation at the horizon makes the ready validators more than the compromised ones
there, so fewer than half the validators are faulty at the horizon (`sleepy_faults_half`), hence
fewer than an FG quorum `⌈2n/3⌉`. At an honest cut whose events are all compatible with a PENDING
node `b` above genesis, the finalized block is comparable with `b` (`finalized_comparable`): it
is genesis or below such an event (`AnchoredFrames`). Every FG row released before such a cut by
a horizon-honest signer names a block comparable with `b` (`released_row_comparable`), given
that every lock of an honest attest-time state is anchored: the row's entry is below a fast lock
target of its attest-time state (`attest_source_lock`), which is genesis or below an earlier
event. Then a
block stored early by a next-slot caster and above its cast frame's root has a viable head of the
whole cast frame above it (`cast_proposal_viable`, `ProtocolBlocks.mem_viableTree_of_line` at
height `0`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Fewer than half the validators are faulty at the horizon of a Sleepy run.** -/
theorem sleepy_faults_half (hrun : SleepyRun r) (h0 : 0 ≤ r.2.horizon) :
    2 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
  classical
  have hs := hrun.2.2.2.1 r.2.horizon h0 le_rfl
  let W := (epbsSystem ep V).aheadDur (epbsContract ep) r
  let q := r.2.point.retain (r.2.point.lookAhead W r.2.horizon)
  let c := (epbsSystem ep V).cDur (epbsContract ep) r
  change (1 / 2 : ℚ) * ((q.readyAt c r.2.horizon).card + q.faultCount r.2.horizon : ℚ) <
    (q.readyAt c r.2.horizon).card at hs
  have hW : (0 : Time) ≤ W := by
    change (0 : Time) ≤ ((5 : Nat) : Time) * r.1.ΔAC
    have := r.1.ΔAC_pos
    positivity
  have hd : r.2.point.lookAhead W r.2.horizon = r.2.horizon := by
    change min (r.2.horizon + W) r.2.point.horizon = r.2.horizon
    exact min_eq_right (by change r.2.horizon ≤ r.2.horizon + W; linarith)
  have hf : q.faultyAt r.2.horizon = r.2.point.faultyAt r.2.horizon := by
    change r.2.point.faultyAt (r.2.point.lookAhead W r.2.horizon) = _
    rw [hd]
  have hdisj : Disjoint (q.readyAt c r.2.horizon) (q.faultyAt r.2.horizon) := by
    rw [Finset.disjoint_left]
    intro v hv hvf
    exact (Finset.mem_filter.mp hv).2.1 hvf
  have hcard := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_univ (q.readyAt c r.2.horizon ∪ q.faultyAt r.2.horizon)
  have hfc : q.faultCount r.2.horizon = r.2.point.faultCount r.2.horizon := by
    change (q.faultyAt r.2.horizon).card = _
    rw [hf]; rfl
  rw [hfc] at hs
  have hR : (q.readyAt c r.2.horizon).card + r.2.point.faultCount r.2.horizon ≤
      Fintype.card V := by
    rw [← hfc]; change _ + (q.faultyAt r.2.horizon).card ≤ _; omega
  have h2 : r.2.point.faultCount r.2.horizon < (q.readyAt c r.2.horizon).card := by
    have : ((r.2.point.faultCount r.2.horizon : Nat) : ℚ) <
        ((q.readyAt c r.2.horizon).card : ℚ) := by linarith
    exact_mod_cast this
  omega

/-- **The finalized block is comparable with a node compatible with every earlier event.** -/
theorem finalized_comparable (hrun : SleepyRun r) (hfr : AnchoredFrames r) {v : V} {j : Nat}
    (hj : HonestCut r v j) {b : Node}
    (hP : ∀ x, EventWithin r j x → CompatibleNodes r x b)
    (hgb : RunExtends r ⟨ep.genesisRoot, .pending⟩ b) :
    NodesComparable r ⟨(Reads.atCut r v j).node.fg.F.root, .pending⟩ b := by
  rcases (hfr v j hj).1 with hg | ⟨x, hx, hFx⟩
  · rw [hg]; exact nodesComparable_iff.mpr (Or.inl hgb)
  · rcases hP x hx with hxb | hbx
    · exact nodesComparable_iff.mpr (Or.inl (runExtends_trans hFx hxb))
    · exact nodesComparable_of_common hrun.1.1 hrun.1.2 hFx hbx

open Goldilocks in
/-- **An FG row released by a horizon-honest signer at an event before `N` names a block
comparable with `b`**, when every event before `N` is compatible with `b` and every lock of an
honest attest-time state is anchored. -/
theorem released_row_comparable (hrun : SleepyRun r) {b : Node} {N : Nat}
    (hP : ∀ x, EventWithin r N x → CompatibleNodes r x b)
    (hgb : RunExtends r ⟨ep.genesisRoot, .pending⟩ b)
    (hLock : ∀ (w : V) (j : Nat) (t : Time) (pre post : List Duty),
      r.2.events[j]? = some (.tick w t) → r.1.awake w t = true →
      (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post →
      r.2.point.HonestAt w t →
      ∀ l ∈ (Family.tickPre r w j t pre).1.st.node.ac.locks, Anchored r (j + 1) l.target)
    {w : V} {j : Nat} {t : Time} {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hs : r.2.SendsAt w j t) (ho : o ∈ r.2.releasesAt j) {a : FG.Att (Fintype.card V)}
    (hom : o.msg = .data (.fg a)) (hjN : j < N) (haH : r.2.point.HonestAt w r.2.horizon)
    {E : Beacon (Fintype.card V)} (hEr : E.root = a.T) :
    NodesComparable r ⟨E.root, .pending⟩ b := by
  have hv := hrun.1.1
  obtain ⟨pre, post, hds, he, hw, l, hl, -, -, E', hE', hE'r, -, X, hX, hXr, hE'X⟩ :=
    attest_source_lock r hs ho hom
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hct : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
  have hth : t ≤ r.2.horizon := by
    have h : r.2.cutTime (j + 1) ≤ r.2.horizon := hlaws.cutTime_le_horizon (j + 1) hjl
    rwa [hct] at h
  have hwt : r.2.point.HonestAt w t :=
    fun hf => haH (r.2.point.faultyAt_mono hth hf)
  have hcut : HonestCut r w (j + 1) := ⟨hjl, by rw [hct]; exact hwt⟩
  have hsub : (Family.tickPre r w j t pre).1.st.node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => honestBlocks_of_cut hv hcut (tickPre_store_sub hv he hw hds h)
  have hEl : RunExtends r ⟨E'.root, .pending⟩ l.target := by
    have h := runExtends_pending_of_anc
      (honestChildBinds_iff.mpr (honestChildBinds_of_run hv hrun.1.2)) (hsub hE')
      (Goldilocks.Anc.mono hsub hE'X) l.target.status
    rwa [hXr] at h
  rw [hEr, ← hE'r]
  rcases hLock _ j t pre post he hw hds hwt l hl with hg | ⟨x, hx, hlx⟩
  · rw [hg] at hEl
    exact nodesComparable_iff.mpr (Or.inl (runExtends_trans hEl hgb))
  · obtain ⟨y', i, p, hi, hy', hc⟩ := hx
    have hxN : EventWithin r N x := ⟨y', i, p, by omega, hy', hc⟩
    have hEx := runExtends_trans hEl hlx
    rcases hP x hxN with hxb | hbx
    · exact nodesComparable_iff.mpr (Or.inl (runExtends_trans hEx hxb))
    · exact nodesComparable_of_common hv hrun.1.2 hEx hbx

/-- **The lock premise of `released_row_comparable` and `cast_proposal_viable` holds in every
valid run** (the Sleepy invariant lane's `tickPre_locks_anchored`). -/
theorem attest_locks_anchored (hv : (epbsSystem ep V).Valid r) :
    ∀ (w : V) (j : Nat) (t : Time) (pre post : List Duty),
      r.2.events[j]? = some (.tick w t) → r.1.awake w t = true →
      (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post →
      r.2.point.HonestAt w t →
      ∀ l ∈ (Family.tickPre r w j t pre).1.st.node.ac.locks, Anchored r (j + 1) l.target := by
  intro w j t pre post he hw hd hwt l hl
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hct : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
  exact tickPre_locks_anchored hv ⟨hjl, by rw [hct]; exact hwt⟩ he hw hd hl

open Goldilocks in
/-- **The viable-head witness at a next-slot cast** (premise (i) of `nextSlot_walkDomain`). Let
`B₀` be stored by the caster at a cut `k ≤ j`, above the cast frame's root, every event before
the cast's event `j` be compatible with `⟨B₀, PENDING⟩`. Then the cast frame holds `B₀`'s copy
and a viable head of the whole frame above it. -/
theorem cast_proposal_viable (hrun : SleepyRun r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {B₀ : Beacon (Fintype.card V)}
    (hP : ∀ x, EventWithin r j x → CompatibleNodes r x ⟨B₀.root, .pending⟩)
    (hgb : RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨B₀.root, .pending⟩)
    {k : Nat} (hkj : k ≤ j) (hB₀k : B₀ ∈ (Reads.atCut r v k).node.fg.tree)
    (hFB₀ : RunExtends r ⟨q.frame.F.root, .pending⟩ ⟨B₀.root, .pending⟩) :
    eraseBlock B₀ ∈ q.frame.tree ∧ ∃ W ∈ q.frame.tree, W ∈ q.frame.viableHeads ∧
      q.frame.Anc (eraseBlock B₀) W := by
  have hv := hrun.1.1
  have hnc := hrun.1.2
  obtain ⟨st, hr, -, hf, hlo, hhi, -, hanc, -⟩ := Family.castStore_in_cut hq ha
  have hcut1 : HonestCut r v (j + 1) := ⟨hjl, hvh⟩
  have hR1 := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1
  have hinj1 : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root)
      (Reads.atCut r v (j + 1)).node.fg.tree := (Goldilocks.Store.accepted_tree _ _ _ _ hR1).2.1.1
  -- run ancestry between PENDING nodes of cast-store blocks is cast-store ancestry
  have conv : ∀ {X Y : Beacon (Fintype.card V)}, X ∈ st.tree → Y ∈ st.tree →
      RunExtends r ⟨X.root, .pending⟩ ⟨Y.root, .pending⟩ → st.Anc X Y := by
    intro X Y hX hY h
    have he := extends_store_of_run_valid hv hnc hcut1 h ⟨Y, hhi hY, rfl⟩
    obtain ⟨C, hC, hCr, hXC⟩ := anc_of_extends hinj1 (hhi hX) he
    obtain rfl : C = Y := hinj1 hC (hhi hY) hCr
    exact hanc X hX C hY hXC
  have hB₀st : B₀ ∈ st.tree := hlo (Family.fg_blocks_mono hv v hkj hB₀k)
  have hFm : st.F ∈ st.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hFst : st.Anc st.F B₀ := by
    rw [hf] at hFB₀
    exact conv hFm hB₀st hFB₀
  -- fewer than an FG quorum are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {x | r.2.point.HonestAt (r.2.key x) r.2.horizon}
  have hq' : Hsᶜ.ncard < (Family.params (Reads.atCut r v (j + 1))).toParams.fg.q := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext x
      simp [Hs, EnvPoint.HonestAt]
    have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
      rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
        Set.ncard_coe_finset]
      · rfl
      · rw [r.2.key.surjective.range_eq]
        exact Set.subset_univ _
    have h0 : 0 ≤ r.2.horizon := by
      have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
      have h1 : r.2.cutTime 0 ≤ r.2.cutTime (j + 1) := hlaws.cutTime_mono 0 (j + 1) (by omega) hjl
      have h2 : r.2.cutTime (j + 1) ≤ r.2.horizon := hlaws.cutTime_le_horizon (j + 1) hjl
      exact (show (0 : Time) ≤ r.2.cutTime 0 from le_refl 0).trans (h1.trans h2)
    have hf2 := sleepy_faults_half hrun h0
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  have hV := ProtocolBlocks.mem_viableTree_of_line hr hq' 0 (Pb := B₀)
    (fun Y hY a ha haH _ E hE hEr => by
      obtain ⟨j', hj', t, o, hs, ho, hom⟩ := held_att_released_before hv
        (Fintype.card_pos_iff.mpr ⟨v⟩) (hhi hY) ha haH
      rcases nodesComparable_iff.mp (released_row_comparable hrun hP hgb (attest_locks_anchored hv)
        hs ho hom hj' haH hEr) with h | h
      · exact Or.inl (conv hE hB₀st h)
      · exact Or.inr (conv hB₀st hE h))
    hB₀st hFst .refl (by have := ProtocolBlocks.hj_lt_h hr hB₀st; omega)
  obtain ⟨-, -, W, hW, hWv, hBW⟩ := hV
  rw [hf]
  exact ⟨⟨B₀, ⟨hB₀st, hFst⟩, rfl⟩, eraseBlock W, ⟨W, ⟨hWv.1, hWv.2.1⟩, rfl⟩,
    ⟨W, hWv, rfl⟩, anc_erase (Φ := st.toFrame) hBW⟩

/-- **Run ancestry between nodes of a cast frame is cast-frame ancestry**: the cast store is
root-keyed and parent-closed (`extends_of_run_in_store`), and a store path from a block above the
frame root stays above it. -/
theorem castFrame_extends_of_run (hrun : SleepyRun r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {x y : Node}
    (hx : ∃ X ∈ q.frame.tree, X.root = x.root) (hy : ∃ Y ∈ q.frame.tree, Y.root = y.root)
    (h : RunExtends r x y) : Extends q.frame x y := by
  have hv := hrun.1.1
  obtain ⟨st, hr, -, hf, -, hhi, -, -, -⟩ := Family.castStore_in_cut hq ha
  have hsub : st.tree ⊆ HonestBlocks r := fun _ hB =>
    honestBlocks_of_cut hv ⟨hjl, hvh⟩ (hhi hB)
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have hok : Compat.StoreOk st := by
    refine Compat.storeOk_iff.mpr ⟨fun ρ X hX => Goldilocks.Store.Reachable.blocks_root hr hX,
      fun C hC pr hp => ?_⟩
    rcases (hacc.2.2.2 C hC).cases_tail with hg | ⟨P, _, hP⟩
    · subst hg
      simp [Goldilocks.Params.genesisBlock] at hp
    · exact ⟨P, hP.1, Option.some.inj (hP.2.2.symm.trans hp)⟩
  rw [hf] at hx hy ⊢
  obtain ⟨-, ⟨X, hX, rfl⟩, hXr⟩ := hx
  obtain ⟨-, ⟨Y, hY, rfl⟩, hYr⟩ := hy
  have hst := extends_of_run_in_store hv hrun.1.2 hok hsub h ⟨Y, hY.1, hYr⟩
  refine extends_erase (extends_transport (Ψ := st.toFrame) ?_ ?_ ⟨X, hX, hXr⟩ hst).1
  · intro B hB C hC he
    exact hacc.2.1.1 hB hC.1 he
  · intro B hB C hC hp
    exact ⟨hC, hB.2.tail ⟨hB.1, hC, hp⟩⟩

end Consensus.EpbsGoldilocks

end
