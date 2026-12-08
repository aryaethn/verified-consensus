module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlotLockCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReselectCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionOverlap
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StateTrace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # A recent optimistic writer's lock survives the reader's pre-cutoff calls

An honest reader `y` writes, at its AC call `p` of event `e` in slot `m`, the optimistic selection
`q` above a high node `x` held in its store, and so stores a fast seed of slot `m` above `x`. Every
later call of `y` before the optimistic cutoff `ts(m) + 2Δ` runs optimistic selection first and
writes `⟨sel, m, fast⟩` in front of the live locks; `x` keeps at least three quarters of the
committee in the growing slot-`m` view, there is no veto, and no node incomparable with `x` has
three quarters, so each re-selection is above `x` (`reselect_of_select`). A HEAD attempt of
a reader outside the slot's committee passes the locks through `live` without selecting; it runs
at most once in the slot (`voted` is set before the committee check), and for that call the live
projection keeps a lock above `x` (`hclip`, the clip premise of `AC.lockP_step`). So at every
later cut up to `k` a slot-`m` lock above `x` is stored (`recentHealedLock_of_pre_cutoff`). -/

public section

namespace Consensus.EpbsGoldilocks

open Family Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The recent optimistic writer's slot-`m` lock above `x` survives to every pre-cutoff cut.** -/
theorem recentHealedLock_of_pre_cutoff (clean : CleanRun r) {g aR z : Time} {u : Nat}
    (drained : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (_hAdm : Relayed r avail) {y : V} {e k p : Nat}
    {en : LogEntry (params (Reads.atCut r y e))}
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y e)))}
    {U : State (Fintype.card V)} {x q : Node}
    (hek : e < k) (hk : HonestCut r y k) (_hkz : r.2.cutTime k ≤ z)
    (he : (eventLog r y e)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hcut : resetCut r g < evtTime r e)
    (hU : OptimisticInput en ℓ (evtTime r e) U)
    (hsel : Confirmation.optimisticSelect (params (Reads.atCut r y e))
      (eraseFrame ℓ.frame) (evtTime r e) (AC.joined (params (Reads.atCut r y e)) U (evtTime r e))
      (AC.veto (params (Reads.atCut r y e)) U (eraseFrame ℓ.frame) (evtTime r e))
      (U.headView (eraseFrame ℓ.frame)
        ((params (Reads.atCut r y e)).slot (evtTime r e)) ⊤) = some q)
    (hxq : RunExtends r x q) (_hHigh : HighAt r (resetHeight r g) x.root)
    {X : Beacon (Fintype.card V)} (hX : X ∈ (fgBeforeCall r y e p).tree) (hXr : X.root = x.root)
    (hFX : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F X)
    (hXk : X ∈ (Reads.atCut r y k).node.fg.tree)
    (hseed : let m := (params (Reads.atCut r y e)).slot (evtTime r e)
      ∃ seed ∈ (Reads.atCut r y (e + 1)).node.ac.locks, seed.slot = m ∧ m + 2 ≤ seed.expiry ∧
        RunExtends r x seed.target)
    (hclip : let m := (params (Reads.atCut r y e)).slot (evtTime r e)
      ∀ j, e < j → j < k → ∀ (p' : Nat) (en' : LogEntry (params (Reads.atCut r y j)))
        (ℓ' : ACLabel (epbsAC (params (Reads.atCut r y j)))),
        (eventLog r y j)[p']? = some en' → en'.cut = .ac ℓ' →
        ¬ en'.acPre.mayHead m →
        AC.joined (params (Reads.atCut r y j)) (eraseState en'.acPre) (evtTime r j) →
        evtTime r j ≤ (params (Reads.atCut r y j)).ts m + (params (Reads.atCut r y j)).Δ →
        en'.acPre.voted ≠ m →
        ∀ A' : State (params (Reads.atCut r y j)).n, AC.GrowsPayload (eraseState en'.acPre) A' →
          (∃ l ∈ A'.locks, l.slot = m ∧ m ≤ l.expiry ∧ RunExtends r x l.target ∧
            ∃ B ∈ (eraseFrame ℓ'.frame).tree, B.root = l.target.root) →
          ∃ l ∈ AC.live (params (Reads.atCut r y j)) A' (eraseFrame ℓ'.frame) (evtTime r j),
            l.slot = m ∧ m ≤ l.expiry ∧ RunExtends r x l.target)
    (hpre : ∀ j, e < j → j < k → r.2.events[j]?.map (·.node) = some y →
      evtTime r j < 4 * r.1.ΔAC * ((params (Reads.atCut r y e)).slot (evtTime r e) : Nat) +
        2 * r.1.ΔAC) :
    let m := (params (Reads.atCut r y e)).slot (evtTime r e)
    ∃ l ∈ (Reads.atCut r y k).node.ac.locks, l.slot = m ∧ m ≤ l.expiry ∧
      RunExtends r x l.target := by
  intro m
  classical
  have hv := clean.1
  have hnc := clean.2
  have hΔ := r.1.ΔAC_pos
  have : Nonempty V := ⟨y⟩
  have hH := drained.2.2.1
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hcoh := honestBlocks_coherent clean
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hel : e < r.2.events.length := lt_length_of_mem_eventLog (List.mem_of_getElem? he)
  have hkl : k ≤ r.2.events.length := hk.1
  -- honesty at every event before `k`
  have honest : ∀ n, n < k → r.2.point.HonestAt y (evtTime r n) := fun n hn hf =>
    hk.2 (r.2.point.faultyAt_mono (hlaws.cutTime_mono (n + 1) k hn hkl) hf)
  -- the writer's slot and the committee bound
  let sp := params (Reads.atCut r y e)
  have h0 := evtTime_nonneg hv e
  have hts : 4 * r.1.ΔAC * (m : Int) ≤ evtTime r e :=
    (ProtocolBlocks.ts_le_iff_le_slot sp h0 (sp.slot (evtTime r e) : Int)).mpr le_rfl
  have hσ : (g / (4 * r.1.ΔAC)).toNat + 3 ≤ m := by
    have h := (ProtocolBlocks.ts_le_iff_le_slot sp h0
      (((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Int)).mp (by
        change 4 * r.1.ΔAC * _ ≤ evtTime r e
        rw [resetCut_eq] at hcut
        exact hcut.le)
    exact_mod_cast h
  have hF := committeeHonestHalf_of_healthy_gst hv hH
    (g_le_floor g _ (Int.mul_pos (by decide) hΔ))
  have hehor : evtTime r e ≤ r.2.horizon := hlaws.cutTime_le_horizon (e + 1) hel
  have hHalf := committeeHonestHalf_iff.mp hF m hσ (hts.trans hehor)
  -- no restart after the write: restarts are before the reset cut
  have hnores : ∀ n, e < n → n < k → ∀ t, r.2.events[n]? ≠ some (.restart y t) := by
    intro n hen hnk t hev
    have hmem := List.mem_of_getElem? hev
    have h1 := restart_event_le_gst_of_healthy hv hH hmem
    have h2 : evtTime r n = t := Family.evtTime_of hev
    have h3 : evtTime r e ≤ evtTime r n :=
      Family.evtTime_le_evtTime hv hen.le (lt_of_lt_of_le hnk hkl)
    have h4 : max g 0 ≤ resetCut r g := by
      unfold resetCut
      exact g_le_floor (max g 0) (4 * r.1.ΔAC) (by linarith)
    linarith
  -- `x`'s beacon is in every call frame from the write to `k`
  have hLsub := store_subset_honestBlocks hv hkl hk.2
  have frameX : ∀ n q', e ≤ n → n < k → (n = e → p ≤ q') →
      ∃ X' ∈ (eraseFrame (fgBeforeCall r y n q').toFrame).tree, X'.root = x.root := by
    intro n q' hen hnk hq
    have hnl : n < r.2.events.length := lt_of_lt_of_le hnk hkl
    have hsub := fgBeforeCall_honestBlocks hv (p := q') hnl (honest n hnk)
    have hXst : X ∈ (fgBeforeCall r y n q').tree := by
      rcases hen.lt_or_eq with hlt | heq
      · exact (fgBeforeCall_tree_bounds (r := r) y n q').1 (atCut_tree_mono y
          (Nat.succ_le_of_lt hlt) ((fgBeforeCall_tree_bounds (r := r) y e p).2 hX))
      · subst heq
        exact (fgBeforeCall_mono (r := r) y e (hq rfl)).1 hX
    have hFk := ((fgBeforeCall_F_anc (r := r) y q' hnk).2.mono hLsub).trans hFX
    have hanc := ProtocolBlocks.anc_of_anc_universe (reachable_fgBeforeCall (r := r) y n q') hcoh
      hsub hFk hXst
    exact ⟨eraseBlock X, ⟨X, ⟨hXst, hanc⟩, rfl⟩, hXr⟩
  -- the write's selection is above `x` in its frame
  have hΦe := acCall_frame_eq_replay he hc
  have hxc : Extends (eraseFrame ℓ.frame) x q := by
    have hq := AC.select_rooted hsel
    rw [hΦe] at hq ⊢
    exact frame_extends_of_runExtends hinj (reachable_fgBeforeCall y e p)
      (fgBeforeCall_honestBlocks hv hel (honest e hek)) (frameX e p le_rfl hek fun _ => le_rfl)
      hq hxq
  let P0 : Lock → Prop := fun l => l.slot = m ∧ m ≤ l.expiry ∧ RunExtends r x l.target
  -- one entry of a later event keeps a lock with `P0`
  have entryStep : ∀ n, e < n → n < k → ∀ (q' : Nat) (en' : LogEntry (params (Reads.atCut r y n))),
      (eventLog r y n)[q']? = some en' → (∃ l ∈ en'.acPre.locks, P0 l) →
      ∃ l ∈ en'.acPost.locks, P0 l := by
    intro n hen hnk q' en' he' hpre0
    have hem' := List.mem_of_getElem? he'
    cases hc' : en'.cut with
    | fg f =>
      rw [(eventLog_fg_fields hem' hc').1]
      exact hpre0
    | ac ℓ' =>
    have hnl : n < r.2.events.length := lt_length_of_mem_eventLog hem'
    have hyn := honest n hnk
    have hnode : r.2.events[n]?.map (·.node) = some y := by
      by_contra hne
      have h := (atCut_succ_other (r := r) y (i := n) (fun ev hev hn => hne (by
        rw [hev]; simp [hn]))).2
      rw [h] at hem'
      cases hem'
    have htn := hpre n hen hnk hnode
    have htle : evtTime r e ≤ evtTime r n := Family.evtTime_le_evtTime hv hen.le hnl
    let spn := params (Reads.atCut r y n)
    have hslot : spn.slot (evtTime r n) = m := by
      apply le_antisymm
      · by_contra hlt
        have h := (ProtocolBlocks.ts_le_iff_le_slot spn (h0.trans htle) ((m + 1 : Nat) : Int)).mpr
          (by exact_mod_cast (Nat.succ_le_of_lt (not_le.mp hlt)))
        change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) ≤ evtTime r n at h
        push_cast at h
        linarith
      · have h := (ProtocolBlocks.ts_le_iff_le_slot spn (h0.trans htle) (m : Int)).mp
          (by change 4 * r.1.ΔAC * (m : Int) ≤ evtTime r n; linarith)
        exact_mod_cast h
    have hΦn := acCall_frame_eq_replay he' hc'
    have hsubn := fgBeforeCall_honestBlocks hv (p := q') hnl hyn
    have hGn := frameX n q' hen.le hnk (fun h => absurd h (Nat.ne_of_gt hen))
    have hGl : ∃ X' ∈ (eraseFrame ℓ'.frame).tree, X'.root = x.root := by rw [hΦn]; exact hGn
    have hsubΦ : ℓ'.frame.tree ⊆ HonestBlocks r := by
      rw [hΦn]; exact fun _ h => hsubn h.1
    have hne : (HonestBlocks r).Nonempty := ⟨X, hLsub hXk⟩
    have hres := reselect_of_select hv hnc he hc hU hsel hxc (j := n) (p := q') hen.le
      (fun h => absurd h (Nat.ne_of_gt hen)) he' hc' hyn hslot (by
        change evtTime r n < 4 * r.1.ΔAC * (m : Int) + 2 * r.1.ΔAC
        exact htn)
      (fun j' h₁ h₂ => hnores j' h₁ (lt_of_le_of_lt h₂ hnk)) hGl
      (d := r.2.horizon) (hlaws.cutTime_le_horizon (n + 1) hnl) hHalf
    let P : Lock → Prop := fun l =>
      P0 l ∧ ∃ B ∈ (eraseFrame ℓ'.frame).tree, B.root = l.target.root
    have hcarry := acEntry_slotLock_carry hv he' hc' P
    dsimp only at hcarry
    obtain ⟨l, hl, hP, -⟩ := hcarry
      (by rw [hslot]; change evtTime r n < 4 * r.1.ΔAC * (m : Int) + 2 * r.1.ΔAC; exact htn)
      (fun U hU' => by
        obtain ⟨-, y', hy', hxy'⟩ := hres U hU'
        refine ⟨y', hy', fun ex hex => ⟨⟨hslot, by change m ≤ ex; rw [hslot] at hex; omega,
          runExtends_of_erase hsubΦ hne hxy'⟩, AC.select_rooted hy'⟩⟩)
      (fun hm hjo hdl hvo A' hg hA' => by
        rw [hslot] at hm hdl hvo
        obtain ⟨l', hl', ⟨h1, h2, h3⟩, h4⟩ := hA'
        obtain ⟨l, hl, hP0⟩ := hclip n hen hnk q' en' ℓ' he' hc' hm hjo hdl hvo A' hg
          ⟨l', hl', h1, h2, h3, h4⟩
        obtain ⟨l₀, -, -, hr₀, hs₀, -, -, -, hext⟩ := AC.mem_live hl
        exact ⟨l, hl, ⟨hP0, AC.rooted_of_extends hext hr₀⟩, hslot ▸ hP0.1⟩)
      (by
        obtain ⟨l, hl, hP0⟩ := hpre0
        obtain ⟨Z, hZ, hZr⟩ := (entry_lockChain hv y n q' en' he').1 l hl
        have hmem := frame_mem_of_runExtends hinj (reachable_fgBeforeCall y n q') hsubn hZ hGn
          hZr.symm hP0.2.2
        exact ⟨l, hl, hP0, eraseBlock Z, by rw [hΦn]; exact hmem, hZr⟩)
    exact ⟨l, hl, hP⟩
  -- induction over the cuts from the write to `k`
  have main : ∀ n, e + 1 ≤ n → n ≤ k → ∃ l ∈ (Reads.atCut r y n).node.ac.locks, P0 l := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨seed, hs, hsl, hex, hx⟩ := hseed
      exact ⟨seed, hs, hsl, by omega, hx⟩
    | succ n hn ih =>
      intro hnk
      have hfold := eventLog_ac_forward (r := r) (y := y) (j := n)
        (P := fun _ A => ∃ l ∈ A.locks, P0 l)
        (fun _ A B hl _ _ _ _ _ h => by rw [← hl]; exact h) (ih (by omega))
        (fun q' en' he' hpre0 => entryStep n (by omega) (by omega) q' en' he' hpre0)
      exact hfold.1
  exact main k (Nat.succ_le_of_lt hek) le_rfl

end Consensus.EpbsGoldilocks

end
