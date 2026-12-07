module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.H2Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Writer
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ResultAnc
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Views
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
public import ConsensusLean.Instances.Goldilocks.Spec.Run.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Model
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingEdges
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameWindowCore
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.PreAdvance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Store
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameKey
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.StoreCache
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.HeldSafety
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Inclusion
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.M1.FrameLag
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.SideCount

public section

/-! # Classification and historical supporters of regular writes -/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
variable {hold : Time}

/-- Native committee vote batches and service give a result an earlier honest supporter.
The committee budget and the writer's pool are read at the actual update cut. -/
theorem result_honest_supporter_before_atWith
    {K : AC.CommitteeDict sp.n} {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {g : Time} {s : Nat}
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts s + sp.Δ) tr.projAC)
    (hg : g ≤ sp.ts s)
    {x : Fin sp.n} {c : Nat} (hx : x ∈ H (tr.time c))
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hres : AC.ResultAt tr.projAC x c s C CV)
    (hbatch : ∀ y ∈ K.committee s ∩ H (tr.time c), ∃ q e,
      AC.VoteAt tr.projAC y q e ∧ e.msg.slot = s ∧ tr.time q ≤ sp.ts s + sp.Δ)
    (hpool : ∀ v ∈ (tr.projAC.state x c).pool s, v.val ∈ K.committee s)
    (hf : 2 * (K.committee s ∩ (H (tr.time c))ᶜ).ncard < (K.committee s).ncard) :
    ∃ z q, z ∈ H (tr.time q) ∧ q < c ∧ ∃ e, AC.VoteAt tr.projAC z q e ∧ e.msg ∈ CV ∧
      e.msg.slot = s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg C := by
  have hr := hac.upTo (hac.localRun.time_nonneg c)
  have hres' := (AC.upTo_resultAt hac.localRun.time_mono).mpr ⟨le_rfl, hres⟩
  have hstate : (tr.projAC.upTo (tr.projAC.time c)).state x c = tr.projAC.state x c :=
    Trace.upTo_state tr.projAC x fun _ hk => hac.localRun.time_mono hk.le
  obtain ⟨ell, hu, _, _⟩ := hres
  have hpart : K.committee s ∩ H (tr.time c) ⊆
      AC.voters {v | v ∈ (tr.projAC.state x c).pool s} := by
    intro y hy
    obtain ⟨q, e, hv, hs, hqt⟩ := hbatch y hy
    have hΔ := sp.toParams.hΔ
    have ht : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
    have hqc : tr.time q ≤ tr.time c := by linarith
    have hyq := hac.localRun.antitone hqc hy.2
    obtain ⟨ellq, hcq, heq⟩ := hv
    have hcast := (AC.castAt_specU
      (hac.upTo (hac.localRun.time_nonneg q)).localRun.toU hyq
      (AC.upTo_castAt.mpr ⟨le_rfl, hcq, heq⟩))
    have hslotq : e.msg.slot = sp.slot (tr.time q) := hcast.2.1
    have hlo : sp.ts s ≤ tr.time q :=
      (AC.ts_le_iff_le_slot sp (hac.localRun.time_nonneg q) _).mpr
        (by change (s : Int) ≤ sp.slot (tr.time q); rw [← hslotq, hs])
    have hp := AC.Growing.sync_forward hac.localRun hsync hyq
      (show tr.projAC.SendOrAdmit y q e.msg from ⟨ellq, hcq, Or.inl ⟨e, heq, rfl⟩⟩)
      (hg.trans hlo) hqt hx hu.1
      (fun k hk hrestart =>
        (Compose.update_restarts hr.localRun hx
          ((AC.upTo_updateAt hac.localRun.time_mono).mpr ⟨le_rfl, hu⟩) k hk
          (ACTrace.upTo_restartAt.mpr ⟨hac.localRun.time_mono hk, hrestart⟩)).trans hlo)
      (by change tr.time q + sp.Δ ≤ tr.time c; linarith)
      (fun t htlo hthi => by
        change tr.time q ≤ t at htlo
        change t < tr.time q + sp.Δ at hthi
        have hslot : sp.slot t = s := AC.CompatibleSides.slot_of_lt
          (hlo.trans htlo) (by linarith)
        rw [hslot, hs]; omega)
    rw [hs] at hp
    exact hcast.1 ▸ AC.voter_of_backed hp
  set V := AC.voters {v | v ∈ (tr.projAC.state x c).pool s}
  have hVK : V ⊆ K.committee s := by
    rintro y ⟨v, hv, rfl⟩
    exact hpool v hv
  have hcount := Set.ncard_le_ncard
    (show K.committee s ∩ H (tr.time c) ⊆ V ∩ H (tr.time c) from
      fun y hy => ⟨hpart hy, hy.2⟩)
  have hcountF := Set.ncard_le_ncard
    (show (H (tr.time c))ᶜ ∩ V ⊆ K.committee s ∩ (H (tr.time c))ᶜ from
      fun y hy => ⟨hVK hy.2, hy.1⟩)
  have hsplitK := Set.ncard_inter_add_ncard_sdiff_eq_ncard
    (K.committee s) (H (tr.time c)) (Set.toFinite _)
  have hsplitV := Set.ncard_inter_add_ncard_sdiff_eq_ncard V (H (tr.time c)) (Set.toFinite _)
  rw [Set.sdiff_eq_compl_inter] at hsplitK hsplitV
  rw [Set.inter_comm (H (tr.time c))ᶜ] at hsplitK
  have hparticipants : 2 * ((H (tr.time c))ᶜ ∩ V).ncard ≤ V.ncard := by omega
  obtain ⟨z, hz, q, hqc, e, he, hmem, hes, hC⟩ :=
    AC.result_honest_supporter_of_participants sp hr hx hres' (B := C) .refl
      (by rw [hstate]; exact hparticipants)
  obtain ⟨hqt, he⟩ := AC.upTo_voteAt.mp he
  exact ⟨z, q, hac.localRun.antitone hqt hz, hqc, e, he, hmem, hes, hC⟩

/-- A result has an earlier counted vote signed while its validator was honest, at the slot
committees `K` of a run from `K`'s committee start. The writer pool and participation bound
are read only at the update cut, where the honest members of the slot committee vote. -/
theorem result_honest_supporter_before_at
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time} (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ sp.n - 1)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    {s : Nat} (hm : gbar g + 4 * sp.Δ ≤ sp.ts s)
    {x : Fin sp.n} {c : Nat} (hx : x ∈ H (tr.time c))
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hres : AC.ResultAt tr.projAC x c s C CV) (hcb : tr.time c ≤ b)
    (hK : CommitteeHalfUpTo tr H K g b) :
    ∃ z q, z ∈ H (tr.time q) ∧ q < c ∧ ∃ e, AC.VoteAt tr.projAC z q e ∧ e.msg ∈ CV ∧
      e.msg.slot = s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg C := by
  have hΔ := sp.toParams.hΔ
  have hd0 := hrun.time_nonneg c
  have hm' := hrun.time_mono
  have hpre := hrun.upTo hd0
  have hS := hK.healthy_base_before_at hrun hnc hsvc hawake hf hcatch hd0 hcb
  have hres' := (AC.upTo_resultAt hm').mpr ⟨le_rfl, hres⟩
  obtain ⟨ell, hu, hconf, hCV⟩ := hres'
  have ht : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have hsb : sp.ts s + sp.Δ ≤ tr.time c := by rw [ht]; linarith
  have hgs : gbar g ≤ sp.ts s := by linarith
  have hs0 : 0 < s := by
    by_contra hn
    have he : s = 0 := by omega
    rw [he] at hm
    simp only [ACParams.ts, Nat.cast_zero, mul_zero] at hm
    linarith [AC.gbar_nonneg g]
  have hsl : sp.slot (sp.ts s + sp.Δ) = s :=
    AC.slot_of_mem sp s (by linarith) (by simp only [ACParams.ts]; push_cast; linarith)
  -- every honest member of the slot-`s` committee is a voter of the update's pool
  have hready : ∀ y ∈ H (tr.time c), (tr.upTo (tr.time c)).awake y (sp.ts s + sp.Δ) ∧
      (tr.upTo (tr.time c)).JoinedAt y (sp.ts s + sp.Δ) := by
    intro y hy
    refine ⟨(Trace.upTo_awake _ _ _).mpr
      ⟨hawake y _ (hrun.antitone hsb hy) (by linarith) (hsb.trans hcb), hsb⟩, ?_⟩
    intro k hk hkt
    have hk₀ := (RunTrace.upTo_restartAt tr).mp hk |>.2
    have hyt := hrun.antitone (hkt.trans hsb) hy
    change 0 < sp.slot (sp.ts s + sp.Δ) ∧
      tr.time k ≤ sp.toParams.slotTime (sp.slot (sp.ts s + sp.Δ) - 1)
    rw [hsl, sp.slotTime_eq]
    refine ⟨hs0, (hnr y k hyt hk₀).trans ?_⟩
    have hcast : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
    rw [hcast]
    simp only [ACParams.ts] at hm
    linarith
  have hparts := Compose.honest_participants_window_before hpre (hnc.upTo _) (K := K)
    (by rw [RunTrace.upTo_projAC]; exact AC.serviceWindowBefore_of_sync hS.sync)
    hgs hx (by rwa [RunTrace.upTo_projAC]) le_rfl hready
    (fun y hy hyK i => by
      rw [← Compose.projAC_state hpre.toLocalRun hy i]
      exact (AC.trace_mayVote_iff (Compose.goldilocks_ac_projection_from hpre
        (hnc.upTo _)).localRun hy i s).2 hyK)
    (fun v hv => hK.facts.hP.1 _ x hx c (fun _ hk => hm' hk.le) s v (by
      rwa [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC x (fun _ hk => hm' hk.le)] at hv))
    (by
      rw [hK.facts.hsize s]
      exact hK.cs2 s hgs (by linarith) _ hd0 hcb)
  rw [RunTrace.upTo_projAC] at hparts
  obtain ⟨z, hz, q, hqc, e, he, hmem, hes, R, hR, hroot, hCR⟩ :=
    AC.result_honest_supporter_of_participants sp hS.run hx ⟨ell, hu, hconf, hCV⟩
      (B := C) .refl hparts.le
  obtain ⟨hqt, he⟩ := AC.upTo_voteAt.mp he
  have hsub := RunTrace.honestBlocks_upTo_subset (H := H) hrun.time_mono (hrun.time_nonneg c)
  exact ⟨z, q, hrun.antitone hqt hz, hqc, e, he, hmem, hes,
    R, hsub hR, hroot, hCR.mono hsub⟩

/-- **CS at a slot committee from the service**: at a healthy observation `t ≤ b` whose previous
slot starts from `ḡ`, the faulty members of a slot committee from `ḡ` by `b` are fewer than its
members honest, awake and joined at `t`. Every validator honest at `t` is awake and joined then,
and the committee half bound leaves more than half of the committee honest at `t`. -/
theorem faultBoundK_of_service_at {K : AC.CommitteeDict sp.n} {g b : Time}
    (hK : CommitteeHalfUpTo tr H K g b) {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hnr : NoRestartAfter tr H (gbar g)) {s : Nat} (hgs : gbar g ≤ sp.ts s) (hsb : sp.ts s ≤ b)
    {t : Time} (ht0 : 0 ≤ t) (hprev : gbar g ≤ sp.ts ((sp.slot t : Int) - 1)) (htb : t ≤ b) :
    AC.FaultBoundK K s tr.projAC (H t) t := by
  have hts : sp.ts ((sp.slot t : Int) - 1) ≤ t :=
    (AC.ts_le_iff_le_slot sp ht0 _).mpr (by omega)
  have hsub : K.committee s ∩ H t ⊆ K.committee s ∩
      {y | y ∈ H t ∧ tr.projAC.awake y t ∧ AC.JoinedAt tr.projAC y t} := by
    rintro y ⟨hyK, hy⟩
    refine ⟨hyK, hy, hawake y t hy (hprev.trans hts) htb, ?_⟩
    intro k hk hkt
    exact (hnr y k (hrun.antitone hkt hy) (Compose.projAC_restartAt.mp hk)).trans hprev
  have hf := hK.cs2 s hgs hsb t ht0 htb
  have hsplit : (K.committee s ∩ H t).ncard + (K.committee s ∩ (H t)ᶜ).ncard =
      sp.committeeSize := by
    rw [← hK.facts.hsize s]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _)
  unfold AC.FaultBoundK
  exact lt_of_lt_of_le (by omega) (Set.ncard_le_ncard hsub)

end Consensus.Goldilocks.Healing.Growing.KernelProof

namespace Consensus.Goldilocks.Healing

/-! ## P-U window persistence

A write-frame viable head stays a viable head through a P-U window (fixed maximum height and top
status), and an earlier call supplies a frozen viable descendant of the current `F` root. -/

variable {P : Params} {A : NodeAC P}

/-- A P-U viable held block is above finality. In the predecessor-height top case use
`F ⪯ J ⪯ Q`; all other cases are strictly above `hj` and use the existing G1.2 proof. -/
private theorem finalized_below_viable {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hR : st.Reachable acp₀) {U : Set (NodeBlock P ACP)} (hU : Coherent U)
    (hsub : st.tree ⊆ U) {V : Set (Fin P.n)}
    (hV : Vᶜ.ncard < 2 * P.fg.q - P.n)
    (hsafe : ∀ a b, (∃ Y ∈ st.tree, a ∈ Y.fgPayload) →
      (∃ Y ∈ st.tree, b ∈ Y.fgPayload) → a.val ∈ V → ¬ FG.slashable a b)
    {Q : NodeBlock P ACP} (hQ : Q ∈ st.tree) (hv : st.IsViable Q) : st.Anc st.F Q := by
  have hj := Healing.Store.hj_lt_hmax_of_reachable hR
  rcases (Store.isViable_iff st Q).mp hv with hh | ⟨hh, hgap | hJ⟩
  · exact Healing.Store.F_anc_of_hj_lt_of_safe hR hR hU hsub hsub hV hsafe hQ (by omega)
  · exact Healing.Store.F_anc_of_hj_lt_of_safe hR hR hU hsub hsub hV hsafe hQ (by omega)
  · exact (Store.cache_invariants _ _ _ _ hR).2.2.1.trans hJ

/-- Viability transport within fixed numerical frame data. The caller separately supplies
finalized ancestry at the receiving cut, using `finalized_below_viable`. -/
private theorem isViable_of_window_data {ACP : Type} {a b : Store P ACP} {Q : NodeBlock P ACP}
    (hm : a.hmax = b.hmax) (ht : (a.hmax = a.hj + 1) ↔ (b.hmax = b.hj + 1))
    (hJ : a.hmax = a.hj + 1 → a.J = b.J) (hb : b.hj < b.hmax)
    (hσ : a.σ Q.root = b.σ Q.root)
    (hanc : a.Anc a.J Q → b.Anc a.J Q) (hv : a.IsViable Q) : b.IsViable Q := by
  rw [Store.isViable_iff] at hv ⊢
  rcases hv with hh | ⟨hh, hgap | hAQ⟩
  · exact Or.inl (by rw [← hm, ← hσ]; exact hh)
  · refine Or.inr ⟨by rw [← hm, ← hσ]; exact hh, Or.inl ?_⟩
    have hnot : ¬ b.hmax = b.hj + 1 := fun h => by
      have := ht.mpr h
      omega
    omega
  · refine Or.inr ⟨by rw [← hm, ← hσ]; exact hh, ?_⟩
    by_cases htop : a.hmax = a.hj + 1
    · exact Or.inr (hJ htop ▸ hanc hAQ)
    · exact Or.inl (by have := ht.not.mp htop; omega)

open AC (ACParams Payload)

section Persistence

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- V-B4: a write-frame viable head remains a viable head at later cuts in the P-U window.
The only new geometric step is `finalized_below_viable`; the rest is the stock persistence
argument, with fixed maximum height and top status in place of the old merged floor. -/
private theorem viableHead_persists_of_window
    {lo hi : Time} {M : Nat} {isTop : Prop} {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr (fun _ => H) lo hi M isTop J)
    (hrun : GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
    (hf : Hᶜ.ncard < 2 * sp.toParams.fg.q - sp.n)
    {y : Fin sp.n} (hy : y ∈ H) {a i : Nat} (hai : a ≤ i)
    (halo : lo ≤ tr.time a) (hihi : tr.time i ≤ hi)
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y a ell)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hv : Q ∈ ell.frame.viableHeads) :
    Q ∈ (Node.frame (tr.state y i)).tree ∧
      (Node.frame (tr.state y i)).Anc (Node.frame (tr.state y i)).F Q ∧
      Q ∈ (Node.frame (tr.state y i)).viableHeads := by
  have htime := hrun.time_mono hai
  rw [Compose.frame_of_projAC hrun hy hc, Node.frame_eq,
    Store.toFrame_viableHeads] at hv
  have hQa : Q ∈ (tr.state y a).fg.tree := hv.1
  have hQi := Compose.tree_mono hrun.toLocalRun hy hai hQa
  have hsub : (tr.state y i).fg.tree ⊆ tr.HonestBlocks H := fun B hB => ⟨y, hy, i, hB⟩
  have hvi : (tr.state y i).fg.IsViable Q := by
    apply isViable_of_window_data
      ((hframe.M_eq y a hy halo (htime.trans hihi)).trans
        (hframe.M_eq y i hy (halo.trans htime) hihi).symm)
      ((hframe.top_iff y a hy halo (htime.trans hihi)).trans
        (hframe.top_iff y i hy (halo.trans htime) hihi).symm)
      (fun ht => (hframe.root_eq y a hy halo (htime.trans hihi)
        ((hframe.top_iff y a hy halo (htime.trans hihi)).mp ht)).trans
        (hframe.root_eq y i hy (halo.trans htime) hihi
          ((hframe.top_iff y a hy halo (htime.trans hihi)).mp ht)).symm)
      (hj_lt_hmax hrun hy i)
      (Healing.Store.σ_eq_of_mem
        (Compose.fg_reachable hrun.toLocalRun hy a)
        (Compose.fg_reachable hrun.toLocalRun hy i)
        (Compose.honest_blocks_coherent hrun.toLocalRun hnc).1
        (fun _ hB => ⟨y, hy, a, hB⟩) hsub hQa hQi)
      (fun h => h.mono (Compose.tree_mono hrun.toLocalRun hy hai)) hv.2.2
  have hFQ := finalized_below_viable (Compose.fg_reachable hrun.toLocalRun hy i)
    (Compose.honest_blocks_coherent hrun.toLocalRun hnc) hsub hf
    (fun a b ha hb hv => held_atts_safe (Compose.projFG_localRun hrun hnc) hy hy i i a b
      (by simpa only [Compose.store_eq hrun hy] using ha)
      (by simpa only [Compose.store_eq hrun hy] using hb) hv) hQi hvi
  have hQt : Q ∈ (tr.state y i).fg.toFrame.tree := by
    rw [Store.toFrame_tree]
    exact ⟨hQi, hFQ⟩
  refine ⟨?_, ?_, ?_⟩
  · rwa [Node.frame_eq]
  · rw [Node.frame_eq, Store.toFrame_F]
    change Anc (tr.state y i).fg.toFrame.tree _ _
    rw [Store.toFrame_tree]
    exact Anc.restrict .refl hFQ
  · rw [Node.frame_eq, Store.toFrame_viableHeads]
    exact ⟨hQi, hFQ, hvi⟩

/-- An earlier action supplies a frozen viable descendant of the current F-root, in both
top and gap windows. No non-top premise or common-J fallback is needed. -/
private theorem root_witness_of_earlier_call
    {lo hi g : Time} {M : Nat} {isTop : Prop} {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr (fun _ => H) lo hi M isTop J)
    (hrun : GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
    (hf : Hᶜ.ncard < 2 * sp.toParams.fg.q - sp.n)
    (hnr : NoRestartAfter tr H (AC.gbar g))
    {y : Fin sp.n} (hy : y ∈ H) {a i : Nat} (hai : a ≤ i)
    {ell₀ ell : ACLabel (goldilocksNode sp)}
    (ha : tr.projAC.CallAt y a ell₀) {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e)
    (halo : lo ≤ tr.time a) (hihi : tr.time i ≤ hi)
    (hat : tr.time a < AC.freeze sp e.msg.slot)
    (hgf : AC.gbar g < AC.freeze sp e.msg.slot) :
    ∃ Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
      Q ∈ ell.frame.viableHeads ∧ ell.frame.Anc ell.frame.F Q := by
  have hr := (Compose.goldilocks_ac_projection_from hrun hnc).localRun
  have hR := Compose.fg_reachable hrun.toLocalRun hy a
  obtain ⟨-, -, -, -, -, ⟨Q, hQ, hQh⟩, -⟩ := Store.cache_invariants _ _ _ _ hR
  have hv : (tr.state y a).fg.IsViable Q :=
    (Store.isViable_iff _ _).mpr (Or.inl hQh.ge)
  have hFQ := finalized_below_viable hR
    (Compose.honest_blocks_coherent hrun.toLocalRun hnc)
    (fun B hB => ⟨y, hy, a, hB⟩) hf
    (fun b c h₁ h₂ hv => held_atts_safe (Compose.projFG_localRun hrun hnc) hy hy a a b c
      (by simpa only [Compose.store_eq hrun hy] using h₁)
      (by simpa only [Compose.store_eq hrun hy] using h₂) hv) hQ hv
  have hQt : Q ∈ ell₀.frame.tree := by
    rw [Compose.frame_of_projAC hrun hy ha, Node.frame_eq,
      Store.toFrame_tree]
    exact ⟨hQ, hFQ⟩
  have hv₀ : Q ∈ ell₀.frame.viableHeads := by
    rw [Compose.frame_of_projAC hrun hy ha, Node.frame_eq,
      Store.toFrame_viableHeads]
    exact ⟨hQ, hFQ, hv⟩
  obtain ⟨hQi, hrooti, hvi⟩ :=
    viableHead_persists_of_window hframe hrun hnc hf hy hai halo hihi ha hv₀
  rw [← Compose.frame_of_projAC hrun hy hc.1] at hQi hrooti hvi
  refine ⟨Q, ⟨hQi, Or.inl ?_⟩, hvi, hrooti⟩
  apply AC.readPoint_blockStamp_lt_of_earlier_frame hr hrun.vstart hy ha hc hQt hQi hat
  intro r _ hrs
  exact (hnr y hy r (Compose.projAC_restartAt.mp hrs)).trans_lt hgf

end Persistence

end Consensus.Goldilocks.Healing

namespace Consensus.Goldilocks.Healing.PU

open AC (Blk Frm)

open AC (ACParams Payload gbar)
open _root_.Consensus.Goldilocks.Growing
open _root_.Consensus.Goldilocks.Healing.Growing

section Static

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State} {g : Time}

/-- Stored-lock provenance needs only AC execution, monotone finalized roots and
persistence of viable write-frame heads through the receiving window. -/
theorem old_lock_witness_withPersistence
    {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    {acini : Fin sp.n → AC.ACState sp.n} {s₀ : Nat}
    (hr : ACLocalRun (AC.goldilocksAC sp (List (FG.Att sp.n))) H U tr.projAC acini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (acini y))
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e)
    (hroots : ∀ a ≤ i, ∀ ell₀, tr.projAC.CallAt y a ell₀ →
      Anc U ell₀.frame.F ell.frame.F)
    (hpersist : ∀ a ≤ i, ∀ ell₀, tr.projAC.CallAt y a ell₀ →
      sp.ts s₀ ≤ tr.time a → ∀ Q ∈ ell₀.frame.viableHeads,
      Q ∈ ell.frame.tree ∧ Q ∈ ell.frame.viableHeads)
    (hrs : ∀ r ≤ i, tr.projAC.RestartAt y r → tr.time r < AC.freeze sp e.msg.slot)
    {l : AC.Lock} (hl : l ∈ (tr.projAC.state y i).locks)
    (hlabel : s₀ ≤ l.slot) (hold : l.slot < e.msg.slot)
    {L : AC.Blk sp.n (List (FG.Att sp.n))} (hL : L ∈ ell.frame.tree)
    (hLr : L.root = l.block) (hstrict : ¬ Anc U L ell.frame.F) :
    ∃ a < i, ∃ ell₀ D Q,
      tr.projAC.CallAt y a ell₀ ∧ sp.ts s₀ ≤ tr.time a ∧
      tr.time a < AC.freeze sp e.msg.slot ∧
      ((∃ CV, AC.OptimisticLockAt tr.projAC y a l.slot D CV) ∨
        ∃ ell', AC.UpdateAt tr.projAC y a l.slot ell') ∧
      Q ∈ ell₀.frame.viableHeads ∧ Anc U L Q ∧ Q ∈ ell.frame.viableHeads ∧
      Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot := by
  have htvote := AC.vote_time_leU hr.toU hy ⟨ell, hc⟩
  change tr.time i ≤ sp.ts (sp.slot (tr.time i)) + sp.Δ at htvote
  have hslot : e.msg.slot = sp.slot (tr.time i) := (AC.castAt_specU hr.toU hy hc).2.1
  rw [← hslot] at htvote
  obtain ⟨a, hai, ell₀, D, A, ha, hD, hAeq, ho, ⟨B, hB, hBr, hBA⟩, hcase⟩ :=
    AC.lock_write_witness hr hini hy hl
  have hPhiU := (AC.frameIn_of_callAt hr hy hc.1).2
  have hPhi₀ := AC.frameIn_of_callAt hr hy ha
  obtain rfl : B = L := hr.coherent.1 hB (hPhiU hL) (hBr.trans hLr.symm)
  have htime : sp.ts s₀ ≤ tr.time a ∧ tr.time a < AC.freeze sp e.msg.slot := by
    rcases ho with ⟨CV, ell', B, hp, hs, hsel, -⟩ | ⟨ell', hu⟩
    · have hlo := (AC.ts_le_iff_le_slot sp (hr.time_nonneg a) (s₀ : Int)).mpr
        (by rw [hs]; exact_mod_cast hlabel)
      have hlt : tr.time a < sp.ts l.slot + 2 * sp.Δ :=
        hs ▸ AC.optimisticSelect_time_lt hsel
      have hts := (AC.ts_le_iff sp).mpr (show (l.slot : Int) ≤ (e.msg.slot : Int) - 1 by omega)
      refine ⟨hlo, ?_⟩
      unfold AC.freeze
      exact hlt.trans_le
        (add_le_add hts (mul_le_mul_of_nonneg_right (by norm_num) sp.toParams.hΔ.le))
    · have ht := hu.2.2.1
      change tr.time a = _ at ht
      have hts₀ := (AC.ts_le_iff sp).mpr (show (s₀ : Int) ≤ l.slot by exact_mod_cast hlabel)
      have hlabel' : l.slot + 2 ≤ e.msg.slot :=
        Compose.ts_add_two_le ((ht.symm.trans_le (hr.time_mono hai.le)).trans htvote)
      refine ⟨hts₀.trans ((le_add_of_nonneg_right
        (mul_nonneg (by norm_num) sp.toParams.hΔ.le)).trans_eq ht.symm), ?_⟩
      have hts := (AC.ts_le_iff sp).mpr
        (show (l.slot : Int) + 1 ≤ (e.msg.slot : Int) - 1 by omega)
      unfold AC.freeze
      simp only [ACParams.ts] at ht hts ⊢
      linarith [sp.toParams.hΔ]
  rcases hcase with hbelow | ⟨Q, hQ, hv, hAQ⟩
  · exact False.elim (hstrict (hBA.trans
      ((hbelow.mono hPhi₀.2).trans (hroots a hai.le ell₀ ha))))
  · obtain ⟨hQt, hvQ⟩ := hpersist a hai.le ell₀ ha htime.1 Q hv
    refine ⟨a, hai, ell₀, D, Q, ha, htime.1, htime.2, ho, hv,
      hBA.trans (hAQ.mono hPhi₀.2), hvQ, hQt, Or.inl ?_⟩
    exact AC.readPoint_blockStamp_lt_of_earlier_frame hr hini hy ha hc hQ hQt htime.2 hrs

/-- The old stored-lock argument uses only F-root monotonicity and persistence of a
write-frame viable witness; its AC write provenance is unchanged. -/
private theorem old_lock_witness {s₀ M : Nat} {hi : Time}
    {isTop : Prop} {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr (fun _ => H) (sp.ts s₀) hi M isTop J)
    (hrun : Consensus.Goldilocks.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) (hf : Hᶜ.ncard < 2 * sp.toParams.fg.q - sp.n)
    (hnr : Healing.NoRestartAfter tr H (gbar g))
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hihi : tr.time i ≤ hi)
    (hgf : gbar g < AC.freeze sp e.msg.slot)
    {l : AC.Lock} (hl : l ∈ (tr.projAC.state y i).locks)
    (hlabel : s₀ ≤ l.slot) (hold : l.slot < e.msg.slot)
    {L : AC.Blk sp.n (List (FG.Att sp.n))} (hL : L ∈ ell.frame.tree)
    (hLr : L.root = l.block) (hstrict : ¬ Anc (tr.HonestBlocks H) L ell.frame.F) :
    ∃ a < i, ∃ ell₀ D Q,
      tr.projAC.CallAt y a ell₀ ∧ sp.ts s₀ ≤ tr.time a ∧
      tr.time a < AC.freeze sp e.msg.slot ∧
      ((∃ CV, AC.OptimisticLockAt tr.projAC y a l.slot D CV) ∨
        ∃ ell', AC.UpdateAt tr.projAC y a l.slot ell') ∧
      Q ∈ ell₀.frame.viableHeads ∧ Anc (tr.HonestBlocks H) L Q ∧
      Q ∈ ell.frame.viableHeads ∧
      Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot := by
  have hr := (Compose.goldilocks_ac_projection_from hrun hnc).localRun
  refine old_lock_witness_withPersistence hr hrun.vstart hy hc ?_ ?_ ?_
    hl hlabel hold hL hLr hstrict
  · intro a hai ell₀ ha
    rw [Compose.frame_of_projAC hrun hy ha, Compose.frame_of_projAC hrun hy hc.1,
      Node.frame_eq, Node.frame_eq, Store.toFrame_F, Store.toFrame_F]
    exact run_F_mono hrun.toLocalRun hy hai
  · intro a hai ell₀ ha halo Q hv
    obtain ⟨hQt, -, hvQ⟩ :=
      Healing.viableHead_persists_of_window hframe hrun hnc hf hy hai halo hihi ha hv
    rw [← Compose.frame_of_projAC hrun hy hc.1] at hQt hvQ
    exact ⟨hQt, hvQ⟩
  · intro r _ hrs
    exact (hnr y hy r (Compose.projAC_restartAt.mp hrs)).trans_lt hgf

/-- A live read-point lock inherits its stored origin's persistent viable witness. -/
theorem live_old_lock_witness_withPersistence
    {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    {acini : Fin sp.n → AC.ACState sp.n} {s₀ : Nat}
    (hr : ACLocalRun (AC.goldilocksAC sp (List (FG.Att sp.n))) H U tr.projAC acini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (acini y))
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e)
    (hroots : ∀ a ≤ i, ∀ ell₀, tr.projAC.CallAt y a ell₀ →
      Anc U ell₀.frame.F ell.frame.F)
    (hpersist : ∀ a ≤ i, ∀ ell₀, tr.projAC.CallAt y a ell₀ →
      sp.ts s₀ ≤ tr.time a → ∀ Q ∈ ell₀.frame.viableHeads,
      Q ∈ ell.frame.tree ∧ Q ∈ ell.frame.viableHeads)
    (hrs : ∀ r ≤ i, tr.projAC.RestartAt y r → tr.time r < AC.freeze sp e.msg.slot)
    (hwarm : s₀ + sp.k ≤ e.msg.slot) (hpos : 0 < e.msg.slot)
    {l : AC.Lock} (hl : l ∈ AC.liveLocks sp e.readPoint.locks ell.frame (tr.time i))
    (hold : l.slot < e.msg.slot)
    {L : AC.Blk sp.n (List (FG.Att sp.n))} (hL : L ∈ ell.frame.tree)
    (hLr : L.root = l.block) (hstrict : ¬ Anc U L ell.frame.F) :
    ∃ Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
      Q ∈ ell.frame.viableHeads ∧ ell.frame.Anc L Q := by
  have hs := (AC.castAt_specU hr.toU hy hc).2.1
  change e.msg.slot = sp.slot (tr.time i) at hs
  obtain ⟨l₀, hl₀, B, hB, hBr, hlive, heq⟩ := hl
  have hrecent : sp.slot (tr.time i) ≤ l₀.slot + sp.k :=
    hlive.trans ((AC.castAt_readPoint_locksWF hr hini hy hc).cap hl₀)
  have hsl : l.slot = l₀.slot := by simpa only using congrArg AC.Lock.slot heq
  have hne : l₀.slot ≠ sp.slot (tr.time i) := by rw [← hs]; omega
  obtain ⟨l₁, hl₁, hs₁, C, hC, hCr, B', hB', hB'r, hBC⟩ :=
    AC.readPoint_locks_below_stored hr hy hc
      (by change 0 < sp.slot (tr.time i); rwa [← hs]) l₀ hl₀ hne
  have hPhi := AC.frameIn_of_callAt hr hy hc.1
  have hBB : B' = B := hPhi.1.coherent.1 hB' hB (hB'r.trans hBr.symm)
  rw [hBB] at hBC
  have hLB : ell.frame.Anc L B := by
    have he : L = ell.frame.viableAncestor B := hPhi.1.coherent.1 hL
      (AC.viableAncestor_anc hPhi.1 hB).1 (hLr.trans (congrArg AC.Lock.block heq))
    rw [he]
    exact (AC.viableAncestor_anc hPhi.1 hB).2
  have hlabel : s₀ ≤ l₁.slot := by rw [← hs₁, ← hsl]; rw [← hs] at hrecent; omega
  have hstrictC : ¬ Anc U C ell.frame.F := by
    intro h
    exact hstrict ((Anc.mono hPhi.2 (hLB.trans hBC)).trans h)
  obtain ⟨a, hai, ell₀, D, Q, -, -, -, -, -, hCQ, hvQ, hQv⟩ :=
    old_lock_witness_withPersistence hr hini hy hc hroots hpersist hrs hl₁ hlabel
      (by rw [← hs₁, ← hsl]; exact hold) hC hCr hstrictC
  exact ⟨Q, hQv, hvQ, hLB.trans (hBC.trans
    (ProtocolBlocks.Frame.anc_tree_of_anc_U hr.coherent hPhi.1 hPhi.2 hC hCQ hQv.1))⟩

/-- A live old read-point lock inherits the frozen viable witness of its stored origin. -/
private theorem live_old_lock_witness {s₀ M : Nat} {hi : Time}
    {isTop : Prop} {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr (fun _ => H) (sp.ts s₀) hi M isTop J)
    (hrun : Consensus.Goldilocks.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) (hf : Hᶜ.ncard < 2 * sp.toParams.fg.q - sp.n)
    (hnr : Healing.NoRestartAfter tr H (gbar g))
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hihi : tr.time i ≤ hi)
    (hwarm : s₀ + sp.k ≤ e.msg.slot) (hpos : 0 < e.msg.slot)
    (hgf : gbar g < AC.freeze sp e.msg.slot)
    {l : AC.Lock} (hl : l ∈ AC.liveLocks sp e.readPoint.locks ell.frame (tr.time i))
    (hold : l.slot < e.msg.slot)
    {L : AC.Blk sp.n (List (FG.Att sp.n))} (hL : L ∈ ell.frame.tree)
    (hLr : L.root = l.block) (hstrict : ¬ Anc (tr.HonestBlocks H) L ell.frame.F) :
    ∃ Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
      Q ∈ ell.frame.viableHeads ∧ ell.frame.Anc L Q := by
  have hr := (Compose.goldilocks_ac_projection_from hrun hnc).localRun
  have hs := (AC.castAt_specU hr.toU hy hc).2.1
  change e.msg.slot = sp.slot (tr.time i) at hs
  obtain ⟨l₀, hl₀, B, hB, hBr, hlive, heq⟩ := hl
  have hrecent : sp.slot (tr.time i) ≤ l₀.slot + sp.k :=
    hlive.trans ((AC.castAt_readPoint_locksWF hr hrun.vstart hy hc).cap hl₀)
  have hsl : l.slot = l₀.slot := by simpa only using congrArg AC.Lock.slot heq
  have hne : l₀.slot ≠ sp.slot (tr.time i) := by rw [← hs]; omega
  obtain ⟨l₁, hl₁, hs₁, C, hC, hCr, B', hB', hB'r, hBC⟩ :=
    AC.readPoint_locks_below_stored hr hy hc
      (by change 0 < sp.slot (tr.time i); rwa [← hs]) l₀ hl₀ hne
  have hPhi := AC.frameIn_of_callAt hr hy hc.1
  have hBB : B' = B := hPhi.1.coherent.1 hB' hB (hB'r.trans hBr.symm)
  rw [hBB] at hBC
  have hLB : ell.frame.Anc L B := by
    have he : L = ell.frame.viableAncestor B := hPhi.1.coherent.1 hL
      (AC.viableAncestor_anc hPhi.1 hB).1 (hLr.trans (congrArg AC.Lock.block heq))
    rw [he]; exact (AC.viableAncestor_anc hPhi.1 hB).2
  have hlabel : s₀ ≤ l₁.slot := by rw [← hs₁, ← hsl]; rw [← hs] at hrecent; omega
  have hstrictC : ¬ Anc (tr.HonestBlocks H) C ell.frame.F := by
    intro h
    exact hstrict ((Anc.mono hPhi.2 (hLB.trans hBC)).trans h)
  obtain ⟨a, hai, ell₀, D, Q, -, -, -, -, -, hCQ, hvQ, hQv⟩ :=
    old_lock_witness hframe hrun hnc hf hnr hy hc hihi hgf hl₁ hlabel
      (by rw [← hs₁, ← hsl]; exact hold) hC hCr hstrictC
  refine ⟨Q, hQv, hvQ, ?_⟩
  exact hLB.trans (hBC.trans
    (ProtocolBlocks.Frame.anc_tree_of_anc_U hr.coherent hPhi.1 hPhi.2 hC hCQ hQv.1))

/-- Vote classification needs AC lock provenance and receiving witnesses, not a stock FG run. -/
theorem vote_head_classification_withWitness
    {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    {acini : Fin sp.n → AC.ACState sp.n}
    (hr : ACLocalRun (AC.goldilocksAC sp (List (FG.Att sp.n))) H U tr.projAC acini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (acini y))
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e)
    (hpos : 0 < e.msg.slot)
    (hrootWitness : ∃ Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
      Q ∈ ell.frame.viableHeads ∧ ell.frame.Anc ell.frame.F Q)
    (holdWitness : ∀ l ∈ AC.liveLocks sp e.readPoint.locks ell.frame (tr.time i),
      l.slot < e.msg.slot → ∀ L ∈ ell.frame.tree, L.root = l.block →
      ¬ Anc U L ell.frame.F →
      ∃ Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
        Q ∈ ell.frame.viableHeads ∧ ell.frame.Anc L Q) :
    ∃ Hd ∈ ell.frame.tree, Hd.root = e.msg.head ∧
      ((Hd ∈ AC.voteDomain sp e.readPoint ell.frame e.msg.slot ∧
        Hd ∈ ell.frame.viableHeads) ∨
      (Hd = AC.getAnchor sp e.readPoint ell.frame (tr.time i) ∧
        ∃ l ∈ e.readPoint.locks, l.slot = e.msg.slot ∧
        ∃ a ≤ i, ∃ D CV, AC.OptimisticLockAt tr.projAC y a e.msg.slot D CV ∧
          sp.ts e.msg.slot ≤ tr.time a ∧
          ∃ L ∈ U, L.root = l.block ∧
            ell.frame.Anc Hd L ∧ Anc U L D)) := by
  classical
  have hPhi := AC.frameIn_of_callAt hr hy hc.1
  let A := AC.getAnchor sp e.readPoint ell.frame (tr.time i)
  let S := AC.voteDomain sp e.readPoint ell.frame e.msg.slot
  let Hd := AC.getHead sp e.readPoint ell.frame (tr.time i) (ell.frame.viableTree S)
    (AC.mergedVoteView sp e.readPoint ell.frame e.msg.slot) ((e.msg.slot : Int) - 1)
  obtain ⟨hAt, hanc⟩ := AC.anc_getAnchor hPhi.1
    (AC.castAt_liveLockBlocks_chain hr hini hy hc _)
  have hroot := hanc _ (Or.inr rfl)
  have hwalk := AC.getHead_viable_dichotomy hPhi.1 (fun _ h => AC.voteDomain_subset_tree h)
    (AC.voteDomain_ancU hr.toU hini hy hc) e.readPoint (tr.time i)
    (AC.mergedVoteView sp e.readPoint ell.frame e.msg.slot) ((e.msg.slot : Int) - 1) hAt hroot
  refine ⟨Hd, AC.getHead_mem hPhi.1 (fun _ h => AC.voteDomain_subset_tree h.1) _ _ _ _,
    (AC.castAt_specU hr.toU hy hc).2.2.2.symm, ?_⟩
  by_cases hd : ∃ Q ∈ S, Q ∈ ell.frame.viableHeads ∧ ell.frame.Anc A Q
  · exact Or.inl (hwalk.1 hd)
  have hHd : Hd = A := hwalk.2 hd
  apply Or.inr
  by_cases heq : A = ell.frame.F
  · exfalso
    obtain ⟨Q, hQ, hv, hrQ⟩ := hrootWitness
    exact hd ⟨Q, AC.voterBlockTree_subset_voteDomain hQ, hv, heq ▸ hrQ⟩
  have hAm : A ∈ AC.liveLockBlocks sp e.readPoint.locks ell.frame (tr.time i) :=
    (AC.getAnchor_mem_union e.readPoint (tr.time i)).resolve_right heq
  obtain ⟨hA, l, hl, hlr⟩ := hAm
  have hstrict : ¬ Anc U A ell.frame.F := by
    intro h
    apply heq
    exact Anc.antisymm hr.coherent h (hroot.mono hPhi.2)
  by_cases hold : l.slot < e.msg.slot
  · exfalso
    obtain ⟨Q, hQ, hv, hAQ⟩ := holdWitness l hl hold A hA hlr.symm hstrict
    exact hd ⟨Q, AC.voterBlockTree_subset_voteDomain hQ, hv, hAQ⟩
  obtain ⟨l₀, hl₀, B, hB, hBr, -, hleq⟩ := hl
  have hsl : l.slot = l₀.slot := by simpa only using congrArg AC.Lock.slot hleq
  obtain ⟨hs, c, hci, D, CV, ho, ht, L, hL, hLr, hLD⟩ :=
    AC.current_lock_write_readPoint hr hini hy hc hpos hl₀ (by omega)
  have hBL : B = L := hr.coherent.1 (hPhi.2 hB) hL (hBr.trans hLr.symm)
  refine ⟨hHd, l₀, hl₀, hs, c, hci, D, CV, ho, ht, L, hL, hLr, ?_, hLD⟩
  have hAB : A = ell.frame.viableAncestor B := hPhi.1.coherent.1 hA
    (AC.viableAncestor_anc hPhi.1 hB).1 (hlr.symm.trans (congrArg AC.Lock.block hleq))
  rw [hHd, hAB, ← hBL]
  exact (AC.viableAncestor_anc hPhi.1 hB).2

private theorem vote_head_classification_core
    (hrun : Consensus.Goldilocks.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e)
    (hpos : 0 < e.msg.slot)
    (hrootWitness : ∃ Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
      Q ∈ ell.frame.viableHeads ∧ ell.frame.Anc ell.frame.F Q)
    (holdWitness : ∀ l ∈ AC.liveLocks sp e.readPoint.locks ell.frame (tr.time i),
      l.slot < e.msg.slot → ∀ L ∈ ell.frame.tree, L.root = l.block →
      ¬ Anc (tr.HonestBlocks H) L ell.frame.F →
      ∃ Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
        Q ∈ ell.frame.viableHeads ∧ ell.frame.Anc L Q) :
    ∃ Hd ∈ ell.frame.tree, Hd.root = e.msg.head ∧
      ((Hd ∈ AC.voteDomain sp e.readPoint ell.frame e.msg.slot ∧
        Hd ∈ ell.frame.viableHeads) ∨
      (Hd = AC.getAnchor sp e.readPoint ell.frame (tr.time i) ∧
        ∃ l ∈ e.readPoint.locks, l.slot = e.msg.slot ∧
        ∃ a ≤ i, ∃ D CV, AC.OptimisticLockAt tr.projAC y a e.msg.slot D CV ∧
          sp.ts e.msg.slot ≤ tr.time a ∧
          ∃ L ∈ tr.HonestBlocks H, L.root = l.block ∧
            ell.frame.Anc Hd L ∧ Anc (tr.HonestBlocks H) L D)) :=
  vote_head_classification_withWitness
    (Compose.goldilocks_ac_projection_from hrun hnc).localRun hrun.vstart hy hc hpos
    hrootWitness holdWitness

/-- Prefix driving supplies the earlier action used to stamp a receiving root witness. -/
theorem prior_vote_call_before_freeze_withDriven
    {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    {acini : Fin sp.n → AC.ACState sp.n}
    (hr : ACLocalRun (AC.goldilocksAC sp (List (FG.Att sp.n))) H U tr.projAC acini)
    (hdriven : AC.Driven proposer tr.projAC H)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hpos : 0 < e.msg.slot)
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts ((e.msg.slot - 1 : Nat) : Int))
    (hawake : tr.awake y (sp.ts ((e.msg.slot - 1 : Nat) : Int) + sp.Δ))
    {s₀ : Nat} (hs₀ : s₀ ≤ e.msg.slot - 1) :
    ∃ a ≤ i, ∃ ell₀, tr.projAC.CallAt y a ell₀ ∧
      sp.ts s₀ ≤ tr.time a ∧ tr.time a < AC.freeze sp e.msg.slot := by
  have hDelta := sp.toParams.hΔ
  have hg0 := AC.gbar_nonneg g
  have hcast : ((e.msg.slot - 1 : Nat) : Int) = (e.msg.slot : Int) - 1 := by omega
  obtain ⟨a, ell₀, ha, -, ht⟩ := hdriven.tick y hy
    (sp.ts ((e.msg.slot - 1 : Nat) : Int) + sp.Δ) (by linarith)
    ⟨4 * ((e.msg.slot - 1 : Nat) : Int) + 1, by simp only [AC.ACParams.ts]; ring⟩
    hawake
  change tr.time a = _ at ht
  have hislot := (AC.castAt_specU hr.toU hy hc).2.1
  have hti := (AC.ts_le_iff_le_slot sp (hr.time_nonneg i) (e.msg.slot : Int)).mpr
    (by rw [hislot])
  change sp.ts (e.msg.slot : Int) ≤ tr.time i at hti
  have hlt : tr.time a < tr.time i := by
    simp only [AC.ACParams.ts] at ht hti
    rw [hcast] at ht
    linarith
  refine ⟨a, (le_of_not_gt fun h => hlt.not_ge (hr.time_mono h.le)), ell₀, ha, ?_, ?_⟩
  · rw [ht]
    have := (AC.ts_le_iff sp).mpr (show (s₀ : Int) ≤ ((e.msg.slot - 1 : Nat) : Int) by
      exact_mod_cast hs₀)
    linarith
  · unfold AC.freeze
    rw [ht, hcast]
    linarith

private theorem prior_vote_call_before_freeze {K : AC.CommitteeDict sp.n} {b : Time}
    (hS : AC.HealthyBaseUpTo K tr.projAC H (tr.HonestBlocks H) proposer g b)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hpos : 0 < e.msg.slot)
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts ((e.msg.slot - 1 : Nat) : Int))
    (hmb : sp.ts ((e.msg.slot - 1 : Nat) : Int) + sp.Δ ≤ b)
    {s₀ : Nat} (hs₀ : s₀ ≤ e.msg.slot - 1) :
    ∃ a ≤ i, ∃ ell₀, tr.projAC.CallAt y a ell₀ ∧
      sp.ts s₀ ≤ tr.time a ∧ tr.time a < AC.freeze sp e.msg.slot :=
  prior_vote_call_before_freeze_withDriven hS.run.localRun hS.driven hy hc hpos hm
    (hS.awake y hy _ (by linarith [sp.toParams.hΔ]) hmb) hs₀

end Static

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {hold : Time}

/-- At an actual native vote, classify its head using only the retained AC run and
the receiving frame's root and old-lock witnesses. The optimistic origin is honest
at its own call, even when honesty changes after that call. -/
theorem vote_head_classification_withWitness_atWith
    {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hpos : 0 < e.msg.slot)
    (hrootWitness : ∃ Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
      Q ∈ ell.frame.viableHeads ∧ ell.frame.Anc ell.frame.F Q)
    (holdWitness : ∀ l ∈ AC.liveLocks sp e.readPoint.locks ell.frame (tr.time i),
      l.slot < e.msg.slot → ∀ L ∈ ell.frame.tree, L.root = l.block →
      ¬ Anc (tr.HonestBlocksAt H) L ell.frame.F →
      ∃ Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
        Q ∈ ell.frame.viableHeads ∧ ell.frame.Anc L Q) :
    ∃ Hd ∈ ell.frame.tree, Hd.root = e.msg.head ∧
      ((Hd ∈ AC.voteDomain sp e.readPoint ell.frame e.msg.slot ∧
        Hd ∈ ell.frame.viableHeads) ∨
      (Hd = AC.getAnchor sp e.readPoint ell.frame (tr.time i) ∧
        ∃ l ∈ e.readPoint.locks, l.slot = e.msg.slot ∧
        ∃ a ≤ i, ∃ D CV, y ∈ H (tr.time a) ∧
          AC.OptimisticLockAt tr.projAC y a e.msg.slot D CV ∧
          sp.ts e.msg.slot ≤ tr.time a ∧
          ∃ L ∈ tr.HonestBlocksAt H, L.root = l.block ∧
            ell.frame.Anc Hd L ∧ Anc (tr.HonestBlocksAt H) L D)) := by
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  have hc' : AC.CastAt (tr.upTo (tr.time i)).projAC y i ell e := by
    rw [RunTrace.upTo_projAC]
    exact AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hr' := hr.localRun
  rw [← RunTrace.upTo_projAC] at hr'
  obtain ⟨Hd, hHd, hHDr, hv | ⟨hA, l, hl, hs, a, hai, D, CV, ho, ht,
      L, hL, hLr, hHL, hLD⟩⟩ :=
    vote_head_classification_withWitness hr' hac.vstart hy hc' hpos
      hrootWitness holdWitness
  · exact ⟨Hd, hHd, hHDr, Or.inl hv⟩
  rw [RunTrace.upTo_projAC] at ho
  obtain ⟨hat, ho⟩ := (AC.upTo_optimisticLockAt hac.localRun.time_mono).mp ho
  exact ⟨Hd, hHd, hHDr, Or.inr ⟨hA, l, hl, hs, a, hai, D, CV,
    hac.localRun.antitone hat hy, ho, ht, L, hL, hLr, hHL, hLD⟩⟩

theorem vote_head_classification_of_service_at {s₀ M : Nat} {hi : Time}
    {isTop : Prop} {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) hi M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Growing.GoldilocksRun proposer dg H tr (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time}
    (hsvc : Healing.Growing.ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ sp.n - 1)
    (hcatch : Healing.Growing.CatchRun tr H g (2 * sp.Δ))
    (hnr : Healing.Growing.NoRestartAfter tr H (gbar g))
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hihi : tr.time i ≤ hi) (hib : tr.time i ≤ b)
    (hwarm : s₀ + sp.k ≤ e.msg.slot) (hpos : 0 < e.msg.slot)
    (hs₀ : s₀ ≤ e.msg.slot - 1)
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts ((e.msg.slot - 1 : Nat) : Int))
    (hgf : gbar g < AC.freeze sp e.msg.slot) (hK : CommitteeHalfUpTo tr H K g b) :
    ∃ Hd ∈ ell.frame.tree, Hd.root = e.msg.head ∧
      ((Hd ∈ AC.voteDomain sp e.readPoint ell.frame e.msg.slot ∧ Hd ∈ ell.frame.viableHeads) ∨
      (Hd = AC.getAnchor sp e.readPoint ell.frame (tr.time i) ∧
        ∃ l ∈ e.readPoint.locks, l.slot = e.msg.slot ∧
        ∃ a ≤ i, ∃ D CV, y ∈ H (tr.time a) ∧
          AC.OptimisticLockAt tr.projAC y a e.msg.slot D CV ∧
          sp.ts e.msg.slot ≤ tr.time a ∧ tr.time a < sp.ts e.msg.slot + 2 * sp.Δ ∧
          3 * sp.committeeSize ≤ 4 * (AC.voters CV).ncard ∧ ell.frame.Anc Hd D)) := by
  have hd := hrun.time_nonneg i
  have hS := hK.healthy_base_before_at hrun hnc hsvc hawake hf hcatch hd hib
  have hr := hrun.upTo hd
  have hframe' : Generic.FrameWindow (tr.upTo (tr.time i)) (fun _ => H (tr.time i))
      (sp.ts s₀) (tr.time i) M isTop J := by
    refine ⟨?_, ?_, ?_⟩
    · intro z j hz hlo hhi
      rw [RunTrace.upTo_state_of_le hrun.time_mono hhi]
      exact hframe.M_eq z j (hrun.antitone hhi hz) hlo (hhi.trans hihi)
    · intro z j hz hlo hhi
      rw [RunTrace.upTo_state_of_le hrun.time_mono hhi]
      exact hframe.top_iff z j (hrun.antitone hhi hz) hlo (hhi.trans hihi)
    · intro z j hz hlo hhi hk
      rw [RunTrace.upTo_state_of_le hrun.time_mono hhi]
      exact hframe.root_eq z j (hrun.antitone hhi hz) hlo (hhi.trans hihi) hk
  have hc' : AC.CastAt (tr.upTo (tr.time i)).projAC y i ell e := by
    rw [RunTrace.upTo_projAC]
    exact AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hS' : AC.HealthyBaseUpTo K (tr.upTo (tr.time i)).projAC
      (H (tr.time i)) ((tr.upTo (tr.time i)).HonestBlocks (H (tr.time i)))
      proposer g (tr.time i) := by
    rwa [RunTrace.upTo_projAC]
  have hmargin : (H (tr.time i))ᶜ.ncard < 2 * sp.toParams.fg.q - sp.n := by
    have hbound := hf _ hd hib
    have hn : 0 < sp.n := sp.toParams.hn
    change (H (tr.time i))ᶜ.ncard < 2 * ((2 * sp.n + 2) / 3) - sp.n
    omega
  have hAC := hS'.run
  have hslot := (AC.castAt_specU hAC.localRun.toU hy hc').2.1
  change e.msg.slot = sp.slot (tr.time i) at hslot
  have hprev : sp.ts ((e.msg.slot - 1 : Nat) : Int) + sp.Δ ≤ tr.time i := by
    have hti := (AC.ts_le_iff_le_slot sp hd (e.msg.slot : Int)).mpr (by rw [hslot])
    have hpred : ((e.msg.slot - 1 : Nat) : Int) = (e.msg.slot : Int) - 1 := by omega
    rw [hpred, AC.ts_sub_one]
    linarith only [hti, sp.toParams.hΔ]
  obtain ⟨a, hai, ell₀, ha, halo, hat⟩ :=
    prior_vote_call_before_freeze hS' hy hc' hpos hm hprev hs₀
  have hnr' : Healing.NoRestartAfter (tr.upTo (tr.time i)) (H (tr.time i)) (gbar g) := by
    intro z hz j hj
    obtain ⟨hjt, hj⟩ := (RunTrace.upTo_restartAt tr).mp hj
    exact hnr z j (hrun.antitone hjt hz) hj
  obtain ⟨Hd, hHd, hHDr, hv | ⟨hA, l, hl, hs, c, hci, D, CV, ho, ht,
      L, hL, hLr, hHL, hLD⟩⟩ :=
    vote_head_classification_core hr (hnc.upTo _) hy hc' hpos
      (Healing.root_witness_of_earlier_call hframe' hr (hnc.upTo _) hmargin hnr'
        hy hai ha hc' halo le_rfl hat hgf)
      (fun l hl hold L hL hLr hstrict => live_old_lock_witness hframe' hr
        (hnc.upTo _) hmargin hnr' hy hc' le_rfl hwarm hpos hgf hl hold hL hLr hstrict)
  · exact ⟨Hd, hHd, hHDr, Or.inl hv⟩
  obtain ⟨htop, hcount, -⟩ := AC.optimisticLockAt_spec hAC hy ho K
    (fun σ v hv => hS'.hP.1 y hy _ σ v hv)
  have hPhi := AC.frameIn_of_callAt hAC.localRun hy hc'.1
  have hD : D ∈ ell.frame.tree := by
    obtain ⟨ellw, Aw, hp, hslots, hsel, -⟩ := ho
    have hDw := AC.optimisticSelect_mem_tree hsel
    rw [Compose.frame_of_projAC hr hy hp.1,
      Node.frame_eq, Store.toFrame_tree] at hDw
    have hDi := Compose.tree_mono hr.toLocalRun hy hci hDw.1
    have hHD := (hHL.mono hPhi.2).trans hLD
    have hHdi := hHd
    rw [Compose.frame_of_projAC hr hy hc'.1,
      Node.frame_eq, Store.toFrame_tree] at hHdi
    have hFD : Anc ((tr.upTo (tr.time i)).HonestBlocks (H (tr.time i)))
        ((tr.upTo (tr.time i)).state y i).fg.F D :=
      (Anc.mono (show ((tr.upTo (tr.time i)).state y i).fg.tree ⊆
        (tr.upTo (tr.time i)).HonestBlocks (H (tr.time i)) from
        fun B hB => ⟨y, hy, i, hB⟩) hHdi.2).trans hHD
    rw [Compose.frame_of_projAC hr hy hc'.1,
      Node.frame_eq, Store.toFrame_tree]
    exact ⟨hDi, Compose.honest_held_anc hr (hnc.upTo _) hy hFD hDi⟩
  have hLt : L ∈ ell.frame.tree := by
    by_cases he : Hd = L
    · exact he ▸ hHd
    · exact (Anc.mem hHL he).2
  have hanc := hHL.trans (ProtocolBlocks.Frame.anc_tree_of_anc_U hAC.localRun.coherent
    hPhi.1 hPhi.2 hLt hLD hD)
  rw [RunTrace.upTo_projAC] at ho
  obtain ⟨hct, ho⟩ := (AC.upTo_optimisticLockAt hrun.time_mono).mp ho
  exact ⟨Hd, hHd, hHDr, Or.inr ⟨hA, l, hl, hs, c, hci, D, CV,
    hrun.antitone hct hy, ho, ht, htop, hcount, hanc⟩⟩

end Consensus.Goldilocks.Healing.PU

end
