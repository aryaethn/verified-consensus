module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedReads
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedAnchor
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ConfWalkDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastViewCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusReadinessRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusParts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCoverLater
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSources
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The healed carry with every per-cast input discharged

The carry step of the confirmation pseudo-locks in a drained run, from the pending-line walk
domain (`confLineDomain_confLock_of_prior`), the pending anchor (`confAnchorPending_confLock`)
and the cast finality (`fgAtCast_confLock`); the status step from `statusDomainInput_confLock`
and `statusAnchorGood_confLock` on the global beacon carry. The only remaining named input of
the healed readers' agreement is the pre-base tip coverage. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A node of a frame block's root extends the block's PENDING node. -/
private theorem extends_rootPending_p {n : Nat} {Φ : Frame n} {b : Beacon n} (hb : b ∈ Φ.tree)
    {y : Node} (hy : b.root = y.root) : Extends Φ ⟨b.root, .pending⟩ y := by
  by_cases hs : y.status = .pending
  · have : y = ⟨b.root, .pending⟩ := by cases y; simp_all
    rw [this]
  · exact Relation.ReflTransGen.single ⟨b, hb, rfl, Or.inl ⟨rfl, hy.symm, hs⟩⟩

/-- A confirmation pseudo-lock after the base is of a slot above the GST floor. -/
private theorem confLock_slot_floor_p (hv : (epbsSystem ep V).Valid r) {g z b : Time}
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) {P : Node → Nat → Prop} {l : Lock} {n : Nat}
    (hl : ConfLock r b z P l n) : (g / (4 * r.1.ΔAC)).toNat + 1 ≤ l.slot := by
  have hΔ := r.1.ΔAC_pos
  have hm : max g 0 + 4 * r.1.ΔAC < 4 * r.1.ΔAC * l.slot := by
    linarith [confLock_base_lt hv hl]
  have h4 : (0 : Time) < 4 * r.1.ΔAC := by positivity
  have hq0 : 0 ≤ max g 0 / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right _ _) h4.le
  have hfl : 4 * r.1.ΔAC * (max g 0 / (4 * r.1.ΔAC)) ≤ max g 0 := Int.mul_ediv_self_le h4.ne'
  have heq : ((g / (4 * r.1.ΔAC)).toNat : Int) = max g 0 / (4 * r.1.ΔAC) := by
    rw [← toNat_max_ediv g _ h4, Int.toNat_of_nonneg hq0]
  by_contra! hlt
  have hle : (l.slot : Int) ≤ ((g / (4 * r.1.ΔAC)).toNat : Int) := by exact_mod_cast (by omega)
  rw [heq] at hle
  nlinarith

/-- The joint-induction family inputs of the confirmation pseudo-locks in a drained run. -/
private theorem confLock_jointInputs_p (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) (hb : max g 0 + 10 * r.1.ΔAC ≤ b) :
    CountedBefore r (ConfLock r b z fun _ _ => True) ∧
      SameSlotComparable r (ConfLock r b z fun _ _ => True) z := by
  have hb6 : g + 6 * r.1.ΔAC ≤ b := by linarith [le_max_left g 0, r.1.ΔAC_pos]
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have sup : ∀ {l n}, ConfLock r b z (fun _ _ => True) l n → ∃ c j, j < n ∧ EmittedAt r c j ∧
      c.slot = l.slot ∧ (∃ X ∈ HonestBlocks r, X.root = l.target.root) ∧
      BallotAbove r l.target.root c := by
    intro l n hl
    obtain ⟨⟨X, hX, hXr⟩, c, j, hjn, hc, hcs, hxc⟩ :=
      refinedCountedBefore_iff.mp (refinedCountedBefore_confLock hv hnc hD hb) l n hl
    obtain ⟨B0, -, hE⟩ := runExtends_iff.mp hxc
    have hxe : l.target = ⟨X.root, l.target.status⟩ := by
      cases h : l.target; simp only [h] at hXr ⊢; rw [hXr]
    rw [hxe] at hE
    obtain ⟨Y, hY, hYr, hXY⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hX hE
    exact ⟨c, j, hjn, hc, hcs, ⟨X, hX, hXr⟩,
      ballotAbove_iff.mpr ⟨X, hX, hXr, Y, hY, hYr, hXY⟩⟩
  refine ⟨countedBefore_iff.mpr fun l n hl =>
    let ⟨c, j, hjn, hc, hcs, _, hab⟩ := sup hl
    ⟨c, j, hjn, hc, hcs, hab⟩, ?_⟩
  refine sameSlotComparable_iff.mpr fun l₁ n₁ l₂ n₂ h₁ h₂ hs _ => ?_
  obtain ⟨-, -, -, -, -, hr₁, -⟩ := sup h₁
  obtain ⟨-, -, -, -, -, hr₂, -⟩ := sup h₂
  obtain ⟨v₁, e₁, p₁, -, hx₁, hb₁, hz₁, hon₁, hP₁⟩ := confLock_iff.mp h₁
  obtain ⟨v₂, e₂, p₂, -, hx₂, hb₂, hz₂, hon₂, hP₂⟩ := confLock_iff.mp h₂
  rw [hs] at hx₁
  exact rootsComparable_of_nodesComparable hv hnc hr₁ hr₂
    (sameSlotConfirmationsComparable_iff.mp
      (sameSlotConfirmationsComparable_of_drained hv hnc hD hb6 (fun _ _ => True)) v₁ e₁ p₁
      l₁.target v₂ e₂ p₂ l₂.target l₂.slot hx₁ hx₂ hb₁ hz₁ hon₁ hP₁ hb₂ hz₂
      hon₂ hP₂)

set_option backward.isDefEq.respectTransparency false in
/-- **The carry step of the confirmation pseudo-locks in a drained run**, with no named input:
`lockCarryCore_of_majorityCover_before`'s argument, with the walk domain on the pending line
(`confLineDomain_confLock_of_prior`), the anchor against the pending root
(`confAnchorPending_confLock`), the cast finality (`fgAtCast_confLock`) and the majority cover
(`majorityCastCover_confLock`). -/
theorem lockCarryCore_confLock_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b) :
    LockCarryCore r z (ConfLock r b z fun _ _ => True) := by
  have hΔ := r.1.ΔAC_pos
  set σ := (g / (4 * r.1.ΔAC)).toNat + 1
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_ts_of_floor hΔ (le_refl σ))
  have hC := majorityCastCover_confLock (P := fun _ _ => True) hv hnc hD.2.2.2.1.1 hD.2.2.2.2.2
    hD.2.2.1 hF
    (fun l n hl => confLock_slot_floor_p hv hb hl) (fun l n hl => confLock_gst_le hv hb hl)
  have hFG := fgAtCast_confLock hv hnc hD hAdm hb hbu
  refine lockCarryCore_iff.mpr ?_
  intro l n hl P hP hPr a j ha hjz hlt hlinesQ hprior hRH hRR hLR
  by_cases hg0 : l.target.root = ep.genesisRoot
  · rw [hg0]; exact ballotAbove_genesis hv ha
  have hFGa := fgAtCast_iff.mp hFG l n hl P hP hPr a j ha hjz hlt hlinesQ hprior
  rw [← hPr]
  set v := r.2.key a.signer
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  obtain ⟨X, hX, hXr, hPX⟩ := hFGa q hq hqa hqh
  have hcoh := heldBlocks_coherent hv hnc
  have hjl := emittedAt_lt_length hv ha
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)) := hcut ▸ hqh
  have hsubH : (Reads.atCut r v (j + 1)).node.fg.tree ⊆ HonestBlocks r :=
    store_subset_honestBlocks hv hjl hvh
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  obtain ⟨st, hst, -, hfr, hlo, hhi, -⟩ := Family.castStore_of_cast hq hqa
  have hXs : st.F = X := hinj (hsubH (hhi (Goldilocks.Store.cache_invariants _ _ _ st hst).1)) hX
    (show st.F.root = X.root by rw [hXr, hfr]; rfl)
  subst hXs
  by_cases hnPF : Goldilocks.Anc (HonestBlocks r) P st.F
  · exact ballotAbove_of_le_castF hv hq hqa hqh hfr hhi hP hnPF
  have hFP' := hPX.resolve_left hnPF
  have hRj := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1
  obtain ⟨st₀, hfr₀, -, hF₀, -, -, -, -⟩ := castFrame_facts hv hq hqa
  have hFj := store_tree_mono_atCut r v hjl (Goldilocks.Store.cache_invariants _ _ _ _ hRj).1
  have hst₀F : st₀.F ∈ (Reads.atCut r v (j + 1)).node.fg.tree := by
    by_cases he : (Reads.atCut r v j).node.fg.F = st₀.F
    · exact he ▸ hFj
    · exact (Goldilocks.Anc.mem hF₀ he).2
  have h₀ : st₀.F = st.F := hinj (hsubH hst₀F)
    (hsubH (hhi (Goldilocks.Store.cache_invariants _ _ _ st hst).1))
    (show st₀.F.root = st.F.root by
      have h1 : q.frame.F.root = st₀.F.root := by rw [hfr₀]; rfl
      have h2 : q.frame.F.root = st.F.root := by rw [hfr]; rfl
      exact h1.symm.trans h2)
  have hFP : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F P :=
    (h₀ ▸ hF₀.mono hsubH).trans hFP'
  obtain ⟨hPs, hPj, hready⟩ := castLineReady_iff.mp (hLR hFP)
  obtain ⟨A, hA'⟩ := castState_of_tally hv hq hqa
  obtain ⟨⟨-, -, hE, hO⟩, -, h2, -, -, -, hWI, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ :=
    castState_iff.mp hA'
  have hPst := hlo hPj
  have hheldS : ∀ B ∈ st.tree, B ∈ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, j + 1, hhi h⟩
  have hFPst : st.Anc st.F P :=
    storeAnc_of_held_anc hcoh hst hheldS (hFP'.mono honestBlocks_subset_held) hPst
  obtain ⟨-, -, -, -, hTree, hRoot, hF', hAnch⟩ := castFrame_facts hv hq hqa
  have hb' : eraseBlock P ∈ q.frame.tree := by rw [hfr]; exact ⟨P, ⟨hPst, hFPst⟩, rfl⟩
  have hFb := hAnch ⟨(eraseBlock P).root, .pending⟩ ⟨_, hb', rfl⟩
  have hprior' : ∀ c i, i < j → EmittedAt r c i → l.slot < c.slot →
      BallotAbove r l.target.root c := fun c i hi hc hlc => hPr ▸ hprior c i hi hc hlc
  obtain ⟨aq, dq, hqd⟩ : ∃ aq dq, q.walkDomain = some (aq, dq) := by
    have hw := congrArg (fun l : List (Tally _) => l.head?.bind Tally.walkDomain) hWI
    unfold AC.walk at hw
    simp only [List.head?_cons, Option.bind_some] at hw
    exact ⟨_, _, hw.symm⟩
  have hAq := walkInput_anchor hWI hqd
  have hAnchor := confAnchorPending_confLock hv hnc hD hAdm hb hbu hl ha hjz hlt hprior' hq hqa
    hqd ⟨eraseBlock P, hb', hPr⟩
  rw [hAq] at hAnchor
  have hWalk : ∀ a' d, (AC.walk (Family.params (Reads.atCut r v j)) A q.frame q.time
      false).1.tallies.head?.bind Tally.walkDomain = some (a', d) →
      ∀ x, Extends q.frame ⟨q.frame.F.root, .pending⟩ x →
        Extends q.frame x ⟨(eraseBlock P).root, .pending⟩ → d x := by
    intro a' d hd x hFx hxb
    rw [hWI] at hd
    simp only [List.head?_cons, Option.bind_some] at hd
    change q.walkDomain = some (a', d) at hd
    exact confLineDomain_confLock_of_prior hv hnc hD hAdm hb hbu hl ha hjz hlt hprior' hq hqa hd
      hFx (show Extends q.frame x ⟨l.target.root, .pending⟩ from hPr ▸ hxb)
  have hbs : (eraseBlock P).slot < (Family.params (Reads.atCut r v j)).slot q.time :=
    h2 ▸ hPs
  obtain ⟨S, hS, hCount⟩ := majorityCastCover_iff.mp hC l n hl hg0 P hP hPr a j ha hjz hlt hlinesQ
    hprior hRH hRR q hq hqa hqh A hA' (eraseBlock P) hb' rfl
  refine ballotAbove_of_cast hv hnc hq hqa hqh hP hb' rfl ?_
  exact AC.tryHead_carry_of_anchor hTree hRoot hF' hb' hbs hFb S hS hCount
    (by rw [show (eraseBlock P).root = l.target.root from hPr]; exact hAnchor.symm.imp id id)
    hWalk hAnch (hready q hq hqa A hE hO) self e he a hm

/-- **`CarriedOn` from the base `b` in a drained run, with no named input** (as
`carriedOn_confLock_of_drained`): the carry step `lockCarryCore_confLock_drained`; the status
step from the global beacon carry (`ballotAbove_of_joint_sources`) through
`statusDomainInput_confLock` and `statusAnchorGood_confLock`, with `statusFinalCase_confLock`. -/
theorem carriedOn_confLock_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b) :
    CarriedOn r g z b z fun _ _ => True := by
  have hΔ := r.1.ΔAC_pos
  set σ := (g / (4 * r.1.ΔAC)).toNat + 1
  have hnet : NetService r g z := hD.2.2.2.1.1
  have hzH : z ≤ r.2.horizon := hD.2.2.2.2.2
  have hH := hD.2.2.1
  have hF := committeeHonestHalf_of_healthy_gst hv hH (g_le_ts_of_floor hΔ (le_refl σ))
  have hσ : ∀ l n, ConfLock r b z (fun _ _ => True) l n → σ ≤ l.slot :=
    fun l n hl => confLock_slot_floor_p hv hb hl
  have hQg : ∀ l n, ConfLock r b z (fun _ _ => True) l n → g ≤ 4 * r.1.ΔAC * l.slot :=
    fun l n hl => confLock_gst_le hv hb hl
  obtain ⟨hC₀, hS⟩ := confLock_jointInputs_p hv hnc hD hb
  have hK := lockCarryCore_confLock_drained hv hnc hD hAdm hb hbu
  have hC := refinedCountedBefore_confLock hv hnc hD hb (P := fun _ _ => True)
  have hQz : ∀ l n, ConfLock r b z (fun _ _ => True) l n → r.2.cutTime n ≤ z := by
    intro l n hl
    obtain ⟨v, e, p, rfl, -, -, hez, -⟩ := confLock_iff.mp hl
    exact hez
  have hBA := ballotAbove_of_joint_sources hv hnc (headRelay_of_drained hv hD) hC₀ hQg hS
    (resolvedRelay_of_drained hv hnc hD) (lockLineSampled_of_drained hv hD _) hK
  have hSt : StatusCarryStep r (ConfLock r b z fun _ _ => True) z :=
    statusCarryStep_of_cast hv hnc (castFrameStore_of_run hv) hC (honestTargetSlot_of_run hv hnc)
      (statusFinalCase_confLock hv hnc hD hAdm hb hbu)
      (statusCast_of_parts
        (statusWalkInput_of_good (statusAnchorGood_confLock hv hnc hD hAdm hb hbu hBA)
          (statusDomainInput_confLock hv hnc hD hAdm hb hbu hBA))
        (statusCoverInput_of_first_later
          (statusFirstCover_confLock hv hnc hnet hzH hH hF hσ hQg)
          (statusCoverLater_iff.mpr (statusCoverLater_of_drained hv hnc hD hQg hQz
            (fun l n hl _ => hBA l n hl))))
        (statusReadyInput_of_lineSampled (statusLineSampled_of_drained_cast hv hnc hD hC hQg)
          (statusFullRetained_of_drained hv hnc hD hAdm hC hQg)))
  exact carriedOn_of_laterCarry hv hnc hD hAdm hb (laterCarry_of_steps hv hnc hD hb hK hSt)

/-- **The healed readers agree in a drained run** (as `healedReads_compatible`), with the walk
domain and the anchor discharged: for a base `b ≤ d ≤ z` after the drain slot
(`4Δu ≤ b`) with `max g 0 + 10Δ ≤ b`, the only named input is the pre-base tip coverage. -/
theorem healedReads_compatible_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b d : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b) (hbd : b ≤ d) (hdz : d ≤ z)
    {b' : Time} {P' : Node → Nat → Prop} (hb'b : b' ≤ b) (hE' : CarriedOn r g z b' b P')
    (hS' : PreSameSlotComparable r b' b z P' fun _ _ => True)
    (hPre : PreBaseTipCovered r g b z d (fun _ _ => True) b' P') {y w : V} {j k : Nat}
    (hyj : ReadyCut r y j) (hwk : ReadyCut r w k) (hj : d < r.2.cutTime j)
    (hk : d < r.2.cutTime k) (hjz : r.2.cutTime j ≤ z) (hkz : r.2.cutTime k ≤ z) :
    CompatibleNodes r (confirmedReadAtCut r y j) (confirmedReadAtCut r w k) := by
  have hCO := carriedOn_confLock_drained hv hnc hD hAdm hb hbu
  exact confirmedReads_compatible_of_healedQ hv hnc hD (effStatusCarried_of_drained hv hnc hD hAdm)
    (confirmationCarried_iff.mpr (hCO.mono hbd le_rfl))
    (hCO.mono le_rfl hdz)
    (sameSlotConfirmationsComparable_of_drained hv hnc hD
      (by linarith [le_max_left g 0, r.1.ΔAC_pos]) _)
    hb'b hbd hdz hE' hS' (fun _ _ _ _ _ _ _ _ _ => trivial) hPre hyj hwk hj hk hjz hkz

end Consensus.EpbsGoldilocks

end
