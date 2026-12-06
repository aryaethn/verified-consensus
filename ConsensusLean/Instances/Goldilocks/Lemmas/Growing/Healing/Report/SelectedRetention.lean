module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FastLockRenewal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Fast candidate retention for selected executions

The AC run supplies lock transitions and honest vote provenance. Held-store
geometry transports their frame witnesses without stock FG reachability.
-/

namespace Consensus.Goldilocks.Healing.Growing
open AC (ACParams Payload)
open Compose (VoteCompat voteCompat_iff)

variable {sp : ACParams} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}
  {ini : Fin sp.n → (goldilocksNode sp).State} {horizon : Time}
  {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}

private theorem selected_ac_state
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    tr.projAC.state y i = (tr.state y i).ac := by
  have hs := Compose.projAC_stateWith (hrun.upTo ht).toLocalRun hy i
  rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC y hi,
    Trace.upTo_state tr y hi] at hs
  exact hs

private theorem selected_floor_transport
    (geometry : Generic.HeldStoreGeometry horizon tr H)
    {y : Fin sp.n} {i i' : Nat} {t : Time} (ht : 0 ≤ t) (hth : t ≤ horizon)
    (hi : ∀ k < i', tr.time k ≤ t) (hy : y ∈ H t) (hii' : i ≤ i')
    {P B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ (Node.frame (tr.state y i')).tree)
    (hB : B ∈ (Node.frame (tr.state y i)).tree)
    (ha : (Node.frame (tr.state y i)).Anc P B) :
    B ∈ (Node.frame (tr.state y i')).tree ∧ (Node.frame (tr.state y i')).Anc P B := by
  have hsub := geometry.tree_mono y i' t ht hth hi hy i hii'
  have h1 : Anc (tr.state y i').fg.tree P B := (ha.mono fun X hX => hX.1).mono hsub
  exact ⟨⟨hsub hB.1, hP.2.trans h1⟩, Anc.restrict hP.2 h1⟩

/-- Selected AC execution preserves a fast floor while the held frame grows. -/
theorem native_fastFloor_step_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (geometry : Generic.HeldStoreGeometry horizon tr H)
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k)) (hkh : tr.time k ≤ horizon)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {j m : Nat}
    (hfl : Compose.FastFloorAt tr y k P j m) (hk : sp.slot (tr.time k) ≤ m)
    (hP : P ∈ (Node.frame (tr.state y k)).tree)
    (hP' : P ∈ (Node.frame (tr.state y (k + 1))).tree)
    (hva : (Node.frame (tr.state y k)).viableAncestor P = P)
    (hu : (sp.slot (tr.time k) : Int) - 1 ≤ j ∨ Compose.UnlockKeeps tr y k P) :
    Compose.FastFloorAt tr y (k + 1) P j m := by
  have ht := hrun.time_nonneg k
  have pre := selected_ac_state hrun ht (fun q hq => hrun.time_mono hq.le) hy
  have post := selected_ac_state hrun ht
    (i := k + 1) (fun q hq => hrun.time_mono (by omega)) hy
  have hold : ∃ l ∈ (tr.state y (k + 1)).ac.locks, l.slot = j ∧ l.fast = true ∧
      m ≤ l.expiry ∧ ∃ B ∈ (Node.frame (tr.state y k)).tree, B.root = l.block ∧
        (Node.frame (tr.state y k)).Anc P B := by
    by_cases hc : ∃ ell, tr.projAC.CallAt y k ell
    · obtain ⟨ell, hc⟩ := hc
      have hfr := (hrun.cutLaw y k _ (Compose.projAC_callAt.mp hc) hy).1
      have he := hac.localRun.exec k ell hc.2 (hc.1 ▸ hy)
      have hs : ((AC.goldilocksAC sp (List (FG.Att sp.n))).step y
          (tr.state y k).ac (Node.frame (tr.state y k)) (tr.time k) ell.call).1 =
            (tr.state y (k + 1)).ac := by
        rw [← pre, ← hfr, ← post, Trace.state_succ_of_call tr.projAC hc]
        rw [hc.1] at he
        exact congrArg Prod.fst he
      have hu' : (sp.slot (tr.time k) : Int) - 1 ≤ j ∨
          AC.unlockTarget sp (Node.frame (tr.state y k))
            (AC.unlockView (tr.state y k).ac (Node.frame (tr.state y k)) (tr.time k)
              ell.call) ((sp.slot (tr.time k) : Int) - 1) P = P := by
        rcases hu with hu | hu
        · exact Or.inl hu
        · exact Or.inr (hu ell (Compose.projAC_callAt.mp hc))
      have h := AC.exists_step_locks_fastFloor y ell.call
        (geometry.frameOK y k (tr.time k) ht hkh
          (fun q hq => hrun.time_mono hq.le) hy) ht hP hva hk hu' hfl
      rwa [hs] at h
    · rw [← post, Trace.state_succ_of_not tr.projAC (fun ell hc' => hc ⟨ell, hc'⟩), pre]
      exact hfl
  obtain ⟨l, hl, hls, hlf, hle, B, hB, hBr, hPB⟩ := hold
  obtain ⟨hB', hPB'⟩ := selected_floor_transport geometry ht hkh
    (fun q hq => hrun.time_mono (show q ≤ k by omega)) hy (Nat.le_succ k) hP' hB hPB
  exact ⟨l, hl, hls, hlf, hle, B, hB', hBr, hPB'⟩

private theorem selected_held_vote {FGP : Type} {sp : ACParams}
    {proposer : Nat → Fin sp.n} {tr : AC.GTrace sp FGP}
    {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n FGP)} {ini}
    (hrun : AC.ACRun proposer tr H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat} {Phi : AC.Frm sp.n FGP}
    {v : AC.Vote sp.n}
    (hv : v ∈ AC.heldVotes (tr.state y j) (tr.state y (j + 1)) Phi)
    (hvH : v.val ∈ H) :
    ∃ k e, AC.VoteAt tr v.val k e ∧ e.msg = v := by
  have hr := hrun.localRun
  rcases AC.mem_heldVotes.mp hv with ⟨s, hv⟩ | ⟨s, hv⟩ | hv
  · obtain ⟨k, _, e, he, hm⟩ := hrun.honest.pool_vote y hy j s v hv hvH
    exact ⟨k, e, he, hm⟩
  · obtain ⟨k, _, e, he, hm⟩ := hrun.honest.pool_vote y hy (j + 1) s v hv hvH
    exact ⟨k, e, he, hm⟩
  · obtain ⟨_, x, hx, x', hx', hne, hxv, hx'v⟩ := hv
    have hxs := AC.state_pool_slotU sp hr.toU hrun.vstart hy (j + 1) _ x hx
    have hx's := AC.state_pool_slotU sp hr.toU hrun.vstart hy (j + 1) _ x' hx'
    obtain ⟨k, _, e, he, rfl⟩ := hrun.honest.pool_vote y hy (j + 1) _ x hx (hxv ▸ hvH)
    obtain ⟨k', _, e', he', rfl⟩ := hrun.honest.pool_vote y hy (j + 1) _ x' hx' (hx'v ▸ hvH)
    rw [hx'v, ← hxv] at he'
    exact False.elim (hne (congrArg (fun e : AC.Em sp FGP => e.msg)
      (AC.one_vote_per_slotU sp _ H _ _ hr.toU _ (hxv ▸ hvH) k k' e e' he he'
        (hxs.trans hx's.symm)).2))

private theorem selected_unlock_of_votes {FGP : Type} {sp : ACParams}
    {proposer : Nat → Fin sp.n} {tr : AC.GTrace sp FGP}
    {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n FGP)} {ini}
    (hrun : AC.ACRun proposer tr H U ini)
    {K : AC.CommitteeDict sp.n} (hK : AC.CommitteeP K tr H)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat}
    {ell : ACLabel (AC.goldilocksAC sp FGP)} (hc : tr.CallAt y j ell)
    {B : AC.Blk sp.n FGP} (hB : B ∈ ell.frame.tree)
    (hf : 2 * (K.committee (sp.slot (tr.time j) - 1) ∩ Hᶜ).ncard < sp.committeeSize)
    (hcompat : ∀ x ∈ H, ∀ k e, AC.VoteAt tr x k e →
      (e.msg.slot : Int) = (sp.slot (tr.time j) : Int) - 1 → VoteCompat U e.msg B) :
    AC.unlockTarget sp ell.frame (AC.unlockView (tr.state y j) ell.frame (tr.time j)
      ell.call) ((sp.slot (tr.time j) : Int) - 1) B = B := by
  have hr := hrun.localRun
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt hr hy hc
  have hstep := congrArg Prod.fst (hr.exec j ell hc.2 (hc.1 ▸ hy))
  rw [hc.1] at hstep
  rw [← Trace.state_succ_of_call tr hc] at hstep
  have pool (i s : Nat) (v : AC.Vote sp.n) (hv : v ∈ (tr.state y i).pool s) :=
    AC.state_pool_slotU sp hr.toU hrun.vstart hy i s v hv
  have mem (v : AC.Vote sp.n)
      (hv : v ∈ AC.heldVotes (tr.state y j) (tr.state y (j + 1)) ell.frame) :
      v.val ∈ K.committee v.slot := by
    rcases AC.mem_heldVotes.mp hv with ⟨s, hv⟩ | ⟨s, hv⟩ | hv
    · rw [pool j s v hv]; exact hK.1 y hy j s v hv
    · rw [pool (j + 1) s v hv]; exact hK.1 y hy (j + 1) s v hv
    · obtain ⟨_, w, hw, _, _, _, hwv, _⟩ := hv
      rw [← hwv]
      exact hK.1 y hy (j + 1) _ w hw
  let G := H ∪ {x | x ∉ K.committee (sp.slot (tr.time j) - 1)}
  have honest (v : AC.Vote sp.n)
      (hv : v ∈ AC.heldVotes (tr.state y j) (tr.state y (j + 1)) ell.frame)
      (hg : v.val ∈ G) (hs : (v.slot : Int) = (sp.slot (tr.time j) : Int) - 1) :
      v.val ∈ H := by
    exact hg.resolve_right (fun hn => hn (by
      rw [← show v.slot = sp.slot (tr.time j) - 1 by omega]
      exact mem v hv))
  refine AC.unlockTarget_unlockView_held_of_honest_slot (Hn := G) y ell.call hstep hPhi _ hB
    (pool j) (pool (j + 1)) (AC.frame_validPayloadU sp hr.toU hy hc) ?_ ?_ ?_
  · intro x hx x' hx' hxG hval hs hslot
    have hxH := honest x hx hxG hslot
    obtain ⟨k, e, he, rfl⟩ := selected_held_vote hrun hy hx hxH
    obtain ⟨k', e', he', rfl⟩ := selected_held_vote hrun hy hx' (hval ▸ hxH)
    rw [hval] at he'
    exact congrArg (fun e : AC.Em sp FGP => e.msg)
      (AC.one_vote_per_slotU sp _ H _ _ hr.toU _ hxH k k' e e' he he' hs).2
  · intro x hx hxG hs D hD hDr
    have hxH := honest x hx hxG hs
    obtain ⟨k, e, he, rfl⟩ := selected_held_vote hrun hy hx hxH
    obtain ⟨D', hD', hD'r, hcomp⟩ := voteCompat_iff.mp (hcompat _ hxH k e he hs)
    obtain rfl : D = D' := hr.coherent.1 (hPhiU hD) hD' (hDr.trans hD'r.symm)
    rcases hcomp with h | h
    · exact Or.inl (ProtocolBlocks.Frame.anc_tree_of_anc_U hr.coherent hPhi hPhiU hD h hB)
    · exact Or.inr (ProtocolBlocks.Frame.anc_tree_of_anc_U hr.coherent hPhi hPhiU hB h hD)
  · have hG : Gᶜ = K.committee (sp.slot (tr.time j) - 1) ∩ Hᶜ := by
      ext x
      simp only [G, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_inter_iff, not_or, not_not]
      tauto
    rwa [hG]

private theorem selected_post_update
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {k s : Nat} (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC y k s ell) :
    tr.projAC.post k =
      AC.updateConfirmation sp (tr.projAC.state y k) ell.frame (tr.time k) s := by
  have he := hac.localRun.exec k ell hu.1.2 (hu.1.1 ▸ hy)
  rw [hu.1.1, hu.2.1] at he
  have hkt : tr.time k = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have hslot : sp.slot (tr.time k) = s + 1 := by
    rw [hkt]
    apply AC.slot_of_mem sp (s + 1)
    all_goals simp only [ACParams.ts]; push_cast; linarith [sp.toParams.hΔ]
  rw [show tr.projAC.post k =
    (AC.acOnTick sp y (tr.projAC.state y k) ell.frame (tr.time k)).1 from
      (congrArg Prod.fst he).symm]
  unfold AC.acOnTick
  dsimp only
  rw [hslot]
  have ht1 : ¬ tr.time k = sp.ts (s + 1 : Nat) + sp.Δ := by
    rw [hkt]; simp only [ACParams.ts]; push_cast; linarith [sp.toParams.hΔ]
  have ht2 : tr.time k = sp.ts (s + 1 : Nat) + 2 * sp.Δ := by
    rw [hkt]; simp only [ACParams.ts]; push_cast; ring
  have hj : AC.joined sp (tr.projAC.state y k) (tr.time k) := hu.2.2.2
  rw [ite_eq_right (not_not.mpr hj), ite_eq_right ht1,
    ite_eq_left ⟨ht2, Nat.succ_pos s⟩]
  simp only [Nat.add_sub_cancel]

/-- A selected fast update keeps a viable head available through its two-slot lifetime.
Only the selected node cut law, AC execution and held-store geometry are used. -/
theorem native_toFG_candidate_of_viable_head_at {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (geometry : Generic.HeldStoreGeometry horizon tr H)
    {g b : Time} (hK : CommitteeHalfUpTo tr H K g b)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {r : Nat}
    (hgr : AC.gbar g ≤ sp.ts (r + 1 : Nat))
    {y : Fin sp.n} {j : Nat} {D : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hfu : AC.FastUpdateAt tr.projAC y j r D CV) (hPD : Anc (tr.HonestBlocksAt H) P D)
    {i : Nat} (hy : y ∈ H (tr.time i)) {ell : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt y i ell) (hji : j < i)
    (hext : ∀ x k e, x ∈ H (tr.time k) → AC.VoteAt tr.projAC x k e → e.msg.slot = r + 1 →
      tr.time k ≤ tr.time i → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    (hPk : ∀ k, j ≤ k → k ≤ i → P ∈ (Node.frame (tr.state y k)).tree ∧
      (Node.frame (tr.state y k)).Anc (Node.frame (tr.state y k)).F P ∧
      P ∈ (Node.frame (tr.state y k)).viableHeads)
    (hib : tr.time i ≤ b) (hih : tr.time i ≤ horizon)
    (hslot : sp.slot (tr.time i) ≤ r + 2) :
    ∃ B ∈ AC.toFGCandidates sp (tr.projAC.state y i) ell.frame (tr.time i),
      Anc (tr.HonestBlocksAt H) P B := by
  have hm := hrun.time_mono
  have ht := hrun.time_nonneg
  have hU := hac.localRun.coherent
  have state (k : Nat) (hk : k ≤ i) : tr.projAC.state y k = (tr.state y k).ac :=
    selected_ac_state hrun (ht i) (fun q hq => hm (by omega)) hy
  have frame (k : Nat) (hk : k ≤ i) {l : ACLabel (goldilocksNode sp)}
      (hc : tr.projAC.CallAt y k l) : l.frame = Node.frame (tr.state y k) :=
    (hrun.cutLaw y k _ (Compose.projAC_callAt.mp hc) (hrun.antitone (hm hk) hy)).1
  have hPhi (k : Nat) (hk : k ≤ i) : FrameOK (Node.frame (tr.state y k)) :=
    geometry.frameOK y k (tr.time i) (ht i) hih (fun q hq => hm (by omega)) hy
  have hvak (k : Nat) (hjk : j ≤ k) (hki : k ≤ i) :
      (Node.frame (tr.state y k)).viableAncestor P = P := by
    obtain ⟨hPt, hroot, hv⟩ := hPk k hjk hki
    exact Frame.viableAncestor_self_of_candidate (hPhi k hki) (Frame.ancestorCandidate_iff.mpr
      (Or.inr (Frame.mem_viableTree_iff.mpr ⟨hPt, hroot, P, hPt, hv, .refl⟩)))
  obtain ⟨ellj, C, hu, hconf, hD, _⟩ := hfu
  have hyj := hrun.antitone (hm hji.le) hy
  have hfrj := frame j hji.le hu.1
  have hPhiJ := hPhi j hji.le
  have hPhiJU : ellj.frame.tree ⊆ tr.HonestBlocksAt H := by
    intro X hX
    rw [hfrj] at hX
    exact ⟨y, j, tr.time i, ht i, fun q hq => hm (by omega), hy, hX.1⟩
  rw [← hfrj] at hPhiJ
  have hDt := (AC.deepest_mem hD).1.1.1
  have hPj : P ∈ ellj.frame.tree := by rw [hfrj]; exact (hPk j le_rfl hji.le).1
  have hjslot : sp.slot (tr.time j) = r + 1 := by
    have hjt : tr.time j = sp.ts r + 6 * sp.Δ := hu.2.2.1
    rw [hjt]
    apply AC.slot_of_mem sp (r + 1)
    all_goals simp only [ACParams.ts]; push_cast; linarith [sp.toParams.hΔ]
  obtain ⟨e, he, hl⟩ := fastLock_mem_updateConfirmation_of_select
    (t := tr.time j) hconf hD hDt (by omega) (by
      have hr := (hac.upTo (ht j)).localRun
      have hwf := AC.locksWF_state hr hac.vstart hyj j
      rw [Trace.upTo_state tr.projAC y (fun q hq => hm hq.le)] at hwf
      exact fun l hl => hwf.cap hl) (by omega)
  rw [← selected_post_update hac hyj hu] at hl
  have hl1 : (⟨(ellj.frame.viableAncestor D).root, r, true, e⟩ : AC.Lock) ∈
      (tr.state y (j + 1)).ac.locks := by
    rw [← state (j + 1) hji, Trace.state_succ_of_call tr.projAC hu.1]
    exact hl
  have hPDj : ellj.frame.Anc P D :=
    ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhiJ hPhiJU hPj hPD hDt
  have hvaj : ellj.frame.viableAncestor P = P := by rw [hfrj]; exact hvak j le_rfl hji.le
  have hbase : Compose.FastFloorAt tr y (j + 1) P r (r + 2) := by
    have hB := (AC.viableAncestor_anc hPhiJ hDt).1
    have hPB := AC.anc_viableAncestor_of_floor hPhiJ hPj hvaj hDt hPDj
    rw [hfrj] at hB hPB
    obtain ⟨hB', hPB'⟩ := selected_floor_transport geometry (ht i) hih
      (fun q hq => hm (by omega)) hy (Nat.le_succ j)
      (hPk (j + 1) (Nat.le_succ j) hji).1 hB hPB
    exact ⟨_, hl1, rfl, rfl, he, _, hB', by rw [hfrj], hPB'⟩
  have hfloor : ∀ k, j + 1 ≤ k → k ≤ i → Compose.FastFloorAt tr y k P r (r + 2) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => hbase
    | succ k hjk ih =>
      intro hki
      have hkt := hm (show k ≤ i by omega)
      have hyk := hrun.antitone hkt hy
      have hsk : sp.slot (tr.time k) ≤ r + 2 := (AC.slot_mono sp (ht k) hkt).trans hslot
      refine native_fastFloor_step_at hrun hac geometry hyk (hkt.trans hih)
        (ih (by omega)) hsk (hPk k (by omega) (by omega)).1
        (hPk (k + 1) (by omega) hki).1 (hvak k (by omega) (by omega)) ?_
      by_cases hs : (sp.slot (tr.time k) : Int) - 1 ≤ r
      · exact Or.inl hs
      have hslk : sp.slot (tr.time k) = r + 2 := by omega
      refine Or.inr (fun l hcl => ?_)
      have hclAC := Compose.projAC_callAt.mpr hcl
      have hr := hac.upTo (ht k)
      have hcl' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hclAC⟩
      have hst (q : Nat) (hq : q ≤ k + 1) :
          (tr.projAC.upTo (tr.time k)).state y q = tr.projAC.state y q :=
        Trace.upTo_state _ y (fun a ha => hm (by omega))
      have h := selected_unlock_of_votes (K := K) hr
        (AC.CommitteePAt.upTo hm hrun.antitone hK.facts.hP _) hyk hcl'
        (by rw [frame k (by omega) hclAC]; exact (hPk k (by omega) (by omega)).1) (by
          change 2 * (K.committee (sp.slot (tr.time k) - 1) ∩ (H (tr.time k))ᶜ).ncard < _
          rw [hslk, show r + 2 - 1 = r + 1 by omega]
          exact hK.cs2 (r + 1) hgr (by
            have := (AC.ts_le_iff_le_slot sp (ht k) ((r + 1 : Nat) : Int)).2 (by omega)
            linarith) (tr.time k) (ht k) (hkt.trans hib)) (by
          intro x hx q e hv hes
          obtain ⟨hqd, hv⟩ := AC.upTo_voteAt.mp hv
          exact (hext x q e (hrun.antitone hqd hx) hv (by
            change (e.msg.slot : Int) = (sp.slot (tr.time k) : Int) - 1 at hes
            rw [hslk] at hes
            omega) (hqd.trans hkt)).voteCompat)
      rw [hst k (by omega), frame k (by omega) hclAC, state k (by omega)] at h
      exact h
  obtain ⟨l, hl, hls, hlf, hle, B, hB, hBr, hPB⟩ := hfloor i hji le_rfl
  have hfri := frame i le_rfl hc
  have hPhiI := hPhi i le_rfl
  rw [← hfri] at hPhiI
  have hPhiIU : ell.frame.tree ⊆ tr.HonestBlocksAt H := by
    intro X hX
    rw [hfri] at hX
    exact ⟨y, i, tr.time i, ht i, fun q hq => hm hq.le, hy, hX.1⟩
  obtain ⟨hPti, hrooti, hvi⟩ := hPk i hji.le le_rfl
  rw [← hfri] at hPti hrooti hvi
  have hB' : B ∈ ell.frame.tree := by rw [hfri]; exact hB
  have hPB' : ell.frame.Anc P B := by rw [hfri]; exact hPB
  have hPv : P ∈ ell.frame.viableTree ell.frame.tree :=
    Frame.mem_viableTree_iff.mpr ⟨hPti, hrooti, P, hPti, hvi, .refl⟩
  have hPV := AC.anc_viableAncestor_of_ancestorCandidate hPhiI
    (Frame.ancestorCandidate_iff.mpr (Or.inr hPv)) hB' hPB'
  have hVv : ell.frame.viableAncestor B ∈ ell.frame.viableTree ell.frame.tree := by
    rcases Frame.ancestorCandidate_iff.mp
      (Frame.isViableAncestor_iff.mp (AC.viableAncestor_spec hPhiI hB')).2.1 with hroot | hvt
    · rw [Anc.antisymm hPhiI.coherent (hroot.trans hrooti) hPV]
      exact hPv
    · exact hvt
  have hl' : l ∈ (tr.projAC.state y i).locks := by rw [state i le_rfl]; exact hl
  refine ⟨_, ⟨hVv, { l with block := (ell.frame.viableAncestor B).root },
    ⟨l, hl', B, hB', hBr, ?_, rfl⟩, rfl, hlf, ?_⟩, hPV.mono hPhiIU⟩
  · change sp.slot (tr.time i) ≤ l.expiry
    omega
  · change sp.slot (tr.time i) ≤ l.slot + 2
    omega

end Consensus.Goldilocks.Healing.Growing
end
