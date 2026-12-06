module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedInvariant
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockFloorStep
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.OpponentsHonest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPointLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.HeadLock
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected-law transport of an outage lock floor

The AC step preserves the lock floor. The selected FG transition changes no AC
state, and bounded held-store geometry transports the carried block's ancestry.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

/-- Unlocking uses the AC slot committee, independently of the selected FG law.
Only votes of the previous slot require compatibility with the carried block. -/
theorem unlockKeeps_of_voteCompat_with {G : Set (Fin sp.n)} {y : Fin sp.n} {j : Nat}
    (hy : y ∈ H (tr.time j)) (hG : G ⊆ H (tr.time j))
    (hf : 2 * (D.K.committee (sp.slot (tr.time j) - 1) ∩ Gᶜ).ncard < sp.committeeSize)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ (tr.state y j).fg.toFrame.tree)
    (hcompat : ∀ x ∈ G, ∀ k < j, ∀ e, HVoteAt tr H x k e →
      (e.msg.slot : Int) = (sp.slot (tr.time j) : Int) - 1 →
      VoteCompat (tr.HonestBlocksAt H) e.msg B) :
    UnlockKeeps tr y j B := by
  intro ℓ hc
  have hd := D.hrun.time_nonneg j
  have hh := D.call_le_horizon y j ⟨_, hc⟩
  have ht : ∀ k < j + 1, tr.time k ≤ tr.time j :=
    fun k hk => D.hrun.time_mono (Nat.lt_succ_iff.mp hk)
  have hr := D.acRun.upTo hd
  have hproj : ∀ m ≤ j + 1,
      (tr.projAC.upTo (tr.time j)).state y m = (tr.state y m).ac := by
    intro m hm
    have hb : ∀ k < m, tr.time k ≤ tr.time j := fun k hk => ht k (hk.trans_le hm)
    rw [Trace.upTo_state tr.projAC y hb]
    have hp := projAC_stateWith (D.hrun.upTo hd).toLocalRun hy m
    rwa [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC y hb,
      Trace.upTo_state tr y hb] at hp
  have hΦ := D.geometry.frameOK y j (tr.time j) hd hh
    (fun k hk => ht k (by omega)) hy
  have hΦU : (Node.frame (tr.state y j)).tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨y, j, tr.time j, hd, fun k hk => ht k (by omega), hy, hX.1⟩
  have hP := AC.CommitteePAt.upTo D.hrun.time_mono D.hrun.antitone D.facts.hP (tr.time j)
  have hpool : ∀ m ≤ j + 1, ∀ s, ∀ v ∈ (tr.state y m).ac.pool s, v.slot = s := by
    intro m hm s v hv
    rw [← hproj m hm] at hv
    exact AC.state_pool_slotU sp hr.localRun.toU hr.vstart hy m s v hv
  have hem : ∀ v ∈ AC.heldVotes (tr.state y j).ac (tr.state y (j + 1)).ac
      (Node.frame (tr.state y j)), v.val ∈ H (tr.time j) →
      ∃ k e, AC.VoteAt (tr.projAC.upTo (tr.time j)) v.val k e ∧ e.msg = v := by
    intro v hv hvH
    rcases AC.mem_heldVotes.mp hv with ⟨s, hv⟩ | ⟨s, hv⟩ | ⟨_, v₁, hv₁, v₂, hv₂, hne, h₁, h₂⟩
    · rw [← hproj j (by omega)] at hv
      obtain ⟨k, _, e, he, hev⟩ := hr.honest.pool_vote y hy j s v hv hvH
      exact ⟨k, e, he, hev⟩
    · rw [← hproj (j + 1) le_rfl] at hv
      obtain ⟨k, _, e, he, hev⟩ := hr.honest.pool_vote y hy (j + 1) s v hv hvH
      exact ⟨k, e, he, hev⟩
    · have hs₁ := hpool (j + 1) le_rfl _ v₁ hv₁
      have hs₂ := hpool (j + 1) le_rfl _ v₂ hv₂
      rw [← hproj (j + 1) le_rfl] at hv₁ hv₂
      obtain ⟨k₁, _, e₁, he₁, rfl⟩ := hr.honest.pool_vote y hy _ _ v₁ hv₁ (h₁ ▸ hvH)
      obtain ⟨k₂, _, e₂, he₂, rfl⟩ := hr.honest.pool_vote y hy _ _ v₂ hv₂ (h₂ ▸ hvH)
      rw [h₂, ← h₁] at he₂
      exact absurd (congrArg (fun e : AC.Em sp (List (FG.Att sp.n)) => e.msg)
        (AC.one_vote_per_slotU sp _ _ _ _ hr.localRun.toU _ (h₁ ▸ hvH) k₁ k₂ e₁ e₂ he₁ he₂
          (hs₁.trans hs₂.symm)).2) hne
  have hmem : ∀ v ∈ AC.heldVotes (tr.state y j).ac (tr.state y (j + 1)).ac
      (Node.frame (tr.state y j)), v.val ∈ D.K.committee v.slot := by
    intro v hv
    rcases AC.mem_heldVotes.mp hv with ⟨s, hv⟩ | ⟨s, hv⟩ | ⟨_, w, hw, _, _, _, hwv, _⟩
    · rw [hpool j (by omega) s v hv, ← hproj j (by omega)] at *
      exact hP.1 y hy j s v hv
    · rw [hpool (j + 1) le_rfl s v hv]
      rw [← hproj (j + 1) le_rfl] at hv
      exact hP.1 y hy (j + 1) s v hv
    · rw [← hwv]
      rw [← hproj (j + 1) le_rfl] at hw
      exact hP.1 y hy (j + 1) _ w hw
  let Good := G ∪ {x | x ∉ D.K.committee (sp.slot (tr.time j) - 1)}
  have good : ∀ v ∈ AC.heldVotes (tr.state y j).ac (tr.state y (j + 1)).ac
      (Node.frame (tr.state y j)), v.val ∈ Good →
      (v.slot : Int) = (sp.slot (tr.time j) : Int) - 1 → v.val ∈ G := by
    intro v hv hg hs
    exact hg.resolve_right fun hn => hn (by
      rw [← show v.slot = sp.slot (tr.time j) - 1 by omega]
      exact hmem v hv)
  have hlaw := D.hrun.cutLaw y j _ hc hy
  have hstep := hlaw.2.1
  rw [hlaw.1] at hstep
  have hA' : ((AC.goldilocksAC sp (List (FG.Att sp.n))).step y (tr.state y j).ac
      (Node.frame (tr.state y j)) (tr.time j) ℓ.call).1 = (tr.state y (j + 1)).ac := by
    rw [tr.state_succ_of_call hc, hstep]
  refine AC.unlockTarget_unlockView_held_of_honest_slot (Hn := Good) y ℓ.call hA' hΦ _ hB
    (hpool j (by omega)) (hpool (j + 1) le_rfl)
    (fun C hC => AC.frame_validPayloadU sp hr.localRun.toU hy
      ((Trace.upTo_callAt_of_le _ le_rfl).mpr (projAC_callAt.mpr hc)) C (hlaw.1 ▸ hC))
    (fun v hv w hw hg hwv hs hslot => ?_) (fun v hv hg hs Hd hHd hHdr => ?_) ?_
  · have hvH := hG (good v hv hg hslot)
    obtain ⟨k, e, he, rfl⟩ := hem v hv hvH
    obtain ⟨k', e', he', rfl⟩ := hem w hw (hwv ▸ hvH)
    rw [hwv] at he'
    exact congrArg (fun e : AC.Em sp (List (FG.Att sp.n)) => e.msg)
      (AC.one_vote_per_slotU sp _ _ _ _ hr.localRun.toU _ hvH k k' e e' he he' hs).2
  · have hvG := good v hv hg hs
    obtain ⟨k, e, he, rfl⟩ := hem v hv (hG hvG)
    obtain ⟨hkd, he₀⟩ := AC.upTo_voteAt.mp he
    have hk : k < j := by
      by_contra hn
      obtain ⟨ℓ', hc', hem'⟩ := he
      have hslot := (AC.castAt_specU hr.localRun.toU (hG hvG) ⟨hc', hem'⟩).2.1
      have hk' : tr.time j ≤ tr.time k := D.hrun.time_mono (by omega)
      rw [Trace.upTo_time] at hslot
      change e.msg.slot = sp.slot (tr.time k) at hslot
      have hm := AC.slot_mono sp hd hk'
      omega
    obtain ⟨Hd', hHd', hHd'r, hcomp⟩ := voteCompat_iff.mp
      (hcompat _ hvG k hk e (hVoteAt_iff.mpr ⟨D.hrun.antitone hkd (hG hvG), he₀⟩) hs)
    obtain rfl : Hd = Hd' := D.coherent.1 (hΦU hHd) hHd' (hHdr.trans hHd'r.symm)
    rcases hcomp with h | h
    · exact Or.inl (ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU hHd h hB)
    · exact Or.inr (ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU hB h hHd)
  · have heq : Goodᶜ = D.K.committee (sp.slot (tr.time j) - 1) ∩ Gᶜ := by
      ext x
      simp only [Good, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_inter_iff, not_or, not_not]
      tauto
    rwa [heq]

/-- The retained holders outnumber their opponents in each AC band committee. -/
theorem two_mul_lt_K_with {m : Nat} (h₁ : D.j₀ ≤ m) (h₂ : m ≤ D.j₀ + sp.k)
    (hr : ∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧ sp.ts m ≤ tr.time i) :
    2 * (D.K.committee m ∩ ((H D.z)ᶜ ∪ D.W)).ncard < sp.committeeSize := by
  have hdisj : Disjoint (D.K.committee m ∩ D.A₀)
      (D.K.committee m ∩ ((H D.z)ᶜ ∪ D.W)) := by
    refine Disjoint.mono Set.inter_subset_right Set.inter_subset_right ?_
    rw [Set.disjoint_union_right]
    exact ⟨Set.disjoint_left.mpr fun x hx hxc => hxc (D.hA₀ hx), D.hW.2⟩
  have h1 := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  have h2 : (D.K.committee m ∩ D.A₀ ∪ D.K.committee m ∩ ((H D.z)ᶜ ∪ D.W)).ncard ≤
      (D.K.committee m).ncard :=
    Set.ncard_le_ncard (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  rw [D.facts.hsize m] at h2
  have := D.hopponentsK m h₁ h₂ hr
  omega

/-- The vote invariant excludes every retained non-opponent from unlocking
against the protected block, including votes preceding the outage. -/
theorem voteCompat_of_not_opponent_with {i : Nat} (hinv : OutageVoteInvWith D i)
    {x : Fin sp.n} {k : Nat} (hk : k < i) {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x k e) (hs : D.j₀ ≤ e.msg.slot)
    (hxz : e.msg.slot ≤ D.j₀ + sp.k → x ∈ H D.z ∧ x ∉ D.W) :
    VoteCompat (tr.HonestBlocksAt H) e.msg D.P := by
  by_cases hlate : D.j₀ + sp.k < e.msg.slot
  · exact hinv.late x k hk e hv hlate
  have hσ := D.hσ
  by_cases hpre : tr.time k ≤ D.b₀ ∨ x ∈ D.A₀
  · exact (hinv.votes x k hk e hv (by omega) (by omega) hpre).voteCompat
  exfalso
  push Not at hpre
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨hx, ℓ, hc, he⟩ := hVoteAt_iff.mp hv
  have hr := D.acRun.upTo (D.hrun.time_nonneg k)
  have hcast : AC.CastAt (tr.projAC.upTo (tr.time k)) x k ℓ e :=
    AC.upTo_castAt.mpr ⟨le_rfl, hc, he⟩
  have hslot := (AC.castAt_specU hr.localRun.toU hx hcast).2.1
  change e.msg.slot = sp.slot (tr.time k) at hslot
  have hts : sp.ts e.msg.slot ≤ tr.time k :=
    (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg k) _).mpr (by rw [hslot])
  have hte := AC.vote_time_leU hr.localRun.toU hx ⟨ℓ, hcast⟩
  change tr.time k ≤ sp.ts (sp.slot (tr.time k)) + sp.Δ at hte
  rw [← hslot] at hte
  obtain ⟨hxz, hxW⟩ := hxz (by omega)
  have hjs : sp.ts D.j₀ ≤ sp.ts e.msg.slot := ts_le_ts hs
  have hsK : sp.ts e.msg.slot ≤ sp.ts (D.j₀ + sp.k : Nat) := ts_le_ts (by omega)
  have hz := D.hzc (tr.time k) (by linarith)
    ⟨x, k, hx, ⟨_, projAC_callAt.mp hc⟩, le_rfl⟩
  have haw := D.hrun.awake_of_call x k hx ⟨_, projAC_callAt.mp hc⟩
  rcases D.hawake x (tr.time k) (by linarith [D.ha]) hz hxz haw with h | h
  · exact hpre.2 h
  · exact hxW h

/-- The outage vote invariant supplies the unlock premise in the whole lock band. -/
theorem unlockKeeps_with {k : Nat} (hvi : OutageVoteInvWith D k) {y : Fin sp.n}
    (hy : y ∈ H (tr.time k)) (hc : tr.IsCall y k)
    (hP : D.P ∈ (tr.state y k).fg.toFrame.tree)
    (hs : (D.j₀ : Int) + 1 ≤ sp.slot (tr.time k))
    (hsK : sp.slot (tr.time k) ≤ D.j₀ + sp.k) : UnlockKeeps tr y k D.P := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hlt : tr.time k < sp.ts (D.j₀ + sp.k + 1 : Nat) := by
    by_contra h
    have := (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg k)
      ((D.j₀ + sp.k + 1 : Nat) : Int)).mp (not_lt.mp h)
    omega
  have htsucc : sp.ts (D.j₀ + sp.k + 1 : Nat) = sp.ts (D.j₀ + sp.k : Nat) + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hkz := D.hzc (tr.time k) (by linarith) ⟨y, k, hy, hc, le_rfl⟩
  have hG : H D.z \ D.W ⊆ H (tr.time k) := fun x hx => D.hrun.antitone hkz hx.1
  have hcompl : (H D.z \ D.W)ᶜ = (H D.z)ᶜ ∪ D.W := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union, not_and, not_not]
    tauto
  have hts : sp.ts (sp.slot (tr.time k) - 1 : Nat) ≤ tr.time k :=
    (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg k) _).mpr (by omega)
  refine unlockKeeps_of_voteCompat_with D hy hG
    (by
      rw [hcompl]
      exact two_mul_lt_K_with D (by omega) (by omega) ⟨y, k, hy, hc, hts⟩) hP ?_
  intro x hx k' hk' e hv hes
  exact voteCompat_of_not_opponent_with D hvi hk' hv (by omega) fun _ => ⟨hx.1, hx.2⟩

/-- A carried floor block stays above its base in a later bounded honest frame. -/
theorem floor_frame_transport_with {y : Fin sp.n} {i i' : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < i', tr.time k ≤ t) (hy : y ∈ H t)
    (hii' : i ≤ i') {B₀ B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB0 : B₀ ∈ (tr.state y i').fg.toFrame.tree) (hB : B ∈ (tr.state y i).fg.toFrame.tree)
    (h : (tr.state y i).fg.toFrame.Anc B₀ B) :
    B ∈ (tr.state y i').fg.toFrame.tree ∧ (tr.state y i').fg.toFrame.Anc B₀ B := by
  have hsub := D.geometry.tree_mono y i' t ht0 hth ht hy i hii'
  have h1 : Anc (tr.state y i').fg.tree B₀ B := (h.mono fun X hX => hX.1).mono hsub
  exact ⟨⟨hsub hB.1, hB0.2.trans h1⟩, Anc.restrict hB0.2 h1⟩

/-- One real honest call preserves a floor when the base remains in both frames,
is its own viable ancestor, and the AC unlock target keeps it. -/
theorem floor_run_view_with {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) (hc : tr.IsCall y i)
    {B₀ : AC.Blk sp.n (List (FG.Att sp.n))} {j m : Nat} (hfl : FloorAt tr y i B₀ j m)
    (hk : sp.slot (tr.time i) ≤ m) (hB0 : B₀ ∈ (tr.state y i).fg.toFrame.tree)
    (hB0' : B₀ ∈ (tr.state y (i + 1)).fg.toFrame.tree)
    (hva0 : (tr.state y i).fg.toFrame.viableAncestor B₀ = B₀)
    (hu : ∀ ℓ, tr.CallAt y i (.ac ℓ) → (sp.slot (tr.time i) : Int) - 1 ≤ j ∨
      AC.unlockTarget sp (Node.frame (tr.state y i))
        (AC.unlockView (tr.state y i).ac (Node.frame (tr.state y i)) (tr.time i)
          ℓ.call) ((sp.slot (tr.time i) : Int) - 1) B₀ = B₀) :
    FloorAt tr y (i + 1) B₀ j m := by
  have ht0 := D.hrun.time_nonneg i
  have hth := D.call_le_horizon y i hc
  have ht : ∀ k < i + 1, tr.time k ≤ tr.time i :=
    fun k hki => D.hrun.time_mono (Nat.lt_succ_iff.mp hki)
  have hold : ∃ l ∈ (tr.state y (i + 1)).ac.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ (tr.state y i).fg.toFrame.tree, B.root = l.block ∧
        (tr.state y i).fg.toFrame.Anc B₀ B := by
    obtain ⟨c, hc⟩ := hc
    have hlaw := D.hrun.cutLaw y i c hc hy
    rw [tr.state_succ_of_call hc]
    cases c with
    | ac ℓ =>
      obtain ⟨hfr, hstep, _, _⟩ := hlaw
      rw [hfr] at hstep
      have h := AC.exists_step_locks_floor y ℓ.call
        (D.geometry.frameOK y i (tr.time i) ht0 hth (fun k hki => ht k (by omega)) hy)
        ht0 hB0 hva0 hk (hu ℓ hc) hfl
      rw [hstep] at h
      exact h
    | fg ℓ =>
      cases ℓ with
      | block C acc =>
        cases acc with
        | true => rw [hlaw.2.2.1]; exact hfl
        | false => rw [hlaw.2]; exact hfl
      | attestation a => rw [hlaw.2.1]; exact hfl
      | attest C s =>
        cases s with
        | none => rw [hlaw.2]; exact hfl
        | some a => rw [hlaw.2.2]; exact hfl
  obtain ⟨l, hl, hj, he, B, hB, hBr, hB0B⟩ := hold
  obtain ⟨hB', hB0B'⟩ := floor_frame_transport_with D ht0 hth ht hy
    (Nat.le_succ i) hB0' hB hB0B
  exact ⟨l, hl, hj, he, B, hB', hBr, hB0B'⟩

/-- Protection survives a real call when its unlock keeps the base. The finalized
alternative is transported by geometry, not by stock FG reachability. -/
theorem prot_step_with {x : Fin sp.n} {k j m : Nat}
    (hx : x ∈ H (tr.time k)) (hc : tr.IsCall x k) (hk : sp.slot (tr.time k) ≤ m)
    (hva : D.P ∈ (Node.frame (tr.state x k)).tree →
      (Node.frame (tr.state x k)).AncestorCandidate D.P)
    (hF : Compatible (tr.HonestBlocksAt H) (tr.state x (k + 1)).fg.F D.P)
    (hu : ∀ ℓ, tr.CallAt x k (.ac ℓ) → (sp.slot (tr.time k) : Int) - 1 ≤ j ∨
      AC.unlockTarget sp (Node.frame (tr.state x k))
        (AC.unlockView (tr.state x k).ac (Node.frame (tr.state x k)) (tr.time k)
          ℓ.call) ((sp.slot (tr.time k) : Int) - 1) D.P = D.P)
    (hp : FloorAt tr x k D.P j m ∨ Anc (tr.HonestBlocksAt H) D.P (tr.state x k).fg.F) :
    FloorAt tr x (k + 1) D.P j m ∨
      Anc (tr.HonestBlocksAt H) D.P (tr.state x (k + 1)).fg.F := by
  have hd := D.hrun.time_nonneg k
  have hh := D.call_le_horizon x k hc
  have ht : ∀ q < k + 1, tr.time q ≤ tr.time k :=
    fun q hq => D.hrun.time_mono (Nat.lt_succ_iff.mp hq)
  have hmono := D.geometry.F_mono x (k + 1) (tr.time k) hd hh ht hx k (Nat.le_succ k)
  rcases hp with hfl | hroot
  swap
  · exact Or.inr (hroot.trans hmono)
  by_cases hroot : Anc (tr.HonestBlocksAt H) D.P (tr.state x (k + 1)).fg.F
  · exact Or.inr hroot
  have hFP := hF.resolve_right hroot
  obtain ⟨l, hl, hlj, hle, B, hB, hBr, hPB⟩ := hfl
  have hP : D.P ∈ (tr.state x k).fg.toFrame.tree := AC.mem_of_anc hPB hB
  have hPt := D.geometry.tree_mono x (k + 1) (tr.time k) hd hh ht hx k
    (Nat.le_succ k) hP.1
  have hP' : D.P ∈ (tr.state x (k + 1)).fg.toFrame.tree :=
    ⟨hPt, D.geometry.lift_anc x (k + 1) (tr.time k) hd hh ht hx _ _ hFP hPt⟩
  have hva0 := AC.viableAncestor_self
    (D.geometry.frameOK x k (tr.time k) hd hh (fun q hq => ht q (by omega)) hx)
    hP (hva hP).symm
  exact Or.inl (floor_run_view_with D hx hc ⟨l, hl, hlj, hle, B, hB, hBr, hPB⟩
    hk hP hP' hva0 hu)

/-- A protected cast extends the base once the previous-slot unlock is known
to keep it. The AC run supplies the actual read point and vote head. -/
theorem vote_extends_of_prot_with {x : Fin sp.n} {k j m : Nat}
    (hk : sp.slot (tr.time k) ≤ m)
    (hva : D.P ∈ (Node.frame (tr.state x k)).tree →
      (Node.frame (tr.state x k)).AncestorCandidate D.P)
    (hu : ∀ ℓ, tr.CallAt x k (.ac ℓ) → (sp.slot (tr.time k) : Int) - 1 ≤ j ∨
      AC.unlockTarget sp (Node.frame (tr.state x k))
        (AC.unlockView (tr.state x k).ac (Node.frame (tr.state x k)) (tr.time k)
          ℓ.call) ((sp.slot (tr.time k) : Int) - 1) D.P = D.P)
    (hp : FloorAt tr x k D.P j m ∨ Anc (tr.HonestBlocksAt H) D.P (tr.state x k).fg.F)
    {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x k e) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P := by
  obtain ⟨hx, ℓ, hc, he⟩ := hVoteAt_iff.mp hv
  have hd := D.hrun.time_nonneg k
  have hh := D.call_le_horizon x k ⟨_, projAC_callAt.mp hc⟩
  have ht : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => D.hrun.time_mono hq.le
  have hr := D.acRun.upTo hd
  have hcast : AC.CastAt (tr.projAC.upTo (tr.time k)) x k ℓ e :=
    AC.upTo_castAt.mpr ⟨le_rfl, hc, he⟩
  have hfr := (D.hrun.cutLaw x k _ (projAC_callAt.mp hc) hx).1
  have hΦ := D.geometry.frameOK x k (tr.time k) hd hh ht hx
  have hΦU : ℓ.frame.tree ⊆ tr.HonestBlocksAt H := by
    rw [hfr]
    exact fun X hX => ⟨x, k, tr.time k, hd, ht, hx, hX.1⟩
  have hproj : (tr.projAC.upTo (tr.time k)).state x k = (tr.state x k).ac := by
    have hp := projAC_stateWith (D.hrun.upTo hd).toLocalRun hx k
    rwa [RunTrace.upTo_projAC, Trace.upTo_state tr x ht] at hp
  rcases hp with hfl | hroot
  swap
  · obtain ⟨Hd, hHd, hHdr, _⟩ := AC.honest_head_frameU hr.localRun.toU hx hcast
    have hFHd : ℓ.frame.Anc ℓ.frame.F Hd := (hfr ▸ hΦ).rooted.2 Hd hHd
    have hFHU := hFHd.mono hΦU
    rw [hfr] at hFHU
    exact ⟨Hd, hΦU hHd, hHdr, hroot.trans hFHU⟩
  obtain ⟨l, hl, hlj, hle, B, hB, hBr, hPB⟩ := hfl
  have hP : D.P ∈ (Node.frame (tr.state x k)).tree := AC.mem_of_anc hPB hB
  have hva0 := AC.viableAncestor_self hΦ hP (hva hP).symm
  rw [← Node.frame, ← hfr] at hB hPB
  rw [← hfr] at hP hva0
  have hl' : l ∈ ((tr.projAC.upTo (tr.time k)).state x k).locks := by
    rw [hproj]; exact hl
  obtain ⟨C, hC, hPC⟩ := AC.exists_readPoint_liveLockBlocks_floor hr.localRun hx hcast hP hva0 hk
    (by
      rcases hu ℓ (projAC_callAt.mp hc) with hs | hkeep
      · exact Or.inl hs
      · exact Or.inr (by rw [hproj, hfr]; exact hkeep))
    ⟨l, hl', hlj, hle, B, hB, hBr, hPB⟩
  obtain ⟨Hd, hHd, hHdr, hPHd⟩ := AC.castAt_head_anc hr.localRun hx hcast (Or.inl hC)
    (AC.castAt_compatible_of_live hr.localRun hr.vstart hx hcast (Or.inl hC)) hPC
  exact ⟨Hd, hΦU hHd, hHdr, hPHd.mono hΦU⟩

/-- The vote invariant discharges the unlock premise of the protection step. -/
theorem prot_step_of_votes_with {k : Nat} (hvi : OutageVoteInvWith D k)
    {x : Fin sp.n} (hx : x ∈ H (tr.time k)) (hc : tr.IsCall x k)
    {j m : Nat} (hj : D.j₀ ≤ j + 1) (hk : sp.slot (tr.time k) ≤ m)
    (hmK : m ≤ D.j₀ + sp.k)
    (hva : D.P ∈ (Node.frame (tr.state x k)).tree →
      (Node.frame (tr.state x k)).AncestorCandidate D.P)
    (hF : Compatible (tr.HonestBlocksAt H) (tr.state x (k + 1)).fg.F D.P)
    (hp : FloorAt tr x k D.P j m ∨ Anc (tr.HonestBlocksAt H) D.P (tr.state x k).fg.F) :
    FloorAt tr x (k + 1) D.P j m ∨
      Anc (tr.HonestBlocksAt H) D.P (tr.state x (k + 1)).fg.F := by
  rcases hp with hfl | hroot
  swap
  · have ht : ∀ q < k + 1, tr.time q ≤ tr.time k :=
      fun q hq => D.hrun.time_mono (Nat.lt_succ_iff.mp hq)
    exact Or.inr (hroot.trans (D.geometry.F_mono x (k + 1) (tr.time k)
      (D.hrun.time_nonneg k) (D.call_le_horizon x k hc) ht hx k (Nat.le_succ k)))
  have hP : D.P ∈ (tr.state x k).fg.toFrame.tree := by
    obtain ⟨_, _, _, _, B, hB, _, hPB⟩ := hfl
    exact AC.mem_of_anc hPB hB
  apply prot_step_with D hx hc hk hva hF ?_ (Or.inl hfl)
  intro ℓ hcall
  by_cases hs : (sp.slot (tr.time k) : Int) - 1 ≤ j
  · exact Or.inl hs
  · exact Or.inr (unlockKeeps_with D hvi hx hc hP (by omega) (hk.trans hmK) ℓ hcall)

/-- A cast under the selected outage invariant needs no external unlock supplier. -/
theorem vote_extends_of_prot_of_votes_with {k : Nat} (hvi : OutageVoteInvWith D k)
    {x : Fin sp.n} {j m : Nat} (hj : D.j₀ ≤ j + 1) (hk : sp.slot (tr.time k) ≤ m)
    (hmK : m ≤ D.j₀ + sp.k)
    (hva : D.P ∈ (Node.frame (tr.state x k)).tree →
      (Node.frame (tr.state x k)).AncestorCandidate D.P)
    (hp : FloorAt tr x k D.P j m ∨ Anc (tr.HonestBlocksAt H) D.P (tr.state x k).fg.F)
    {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x k e) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P := by
  obtain ⟨hx, ℓ, hc, he⟩ := hVoteAt_iff.mp hv
  rcases hp with hfl | hroot
  swap
  · have hr := D.acRun.upTo (D.hrun.time_nonneg k)
    have hcast : AC.CastAt (tr.projAC.upTo (tr.time k)) x k ℓ e :=
      AC.upTo_castAt.mpr ⟨le_rfl, hc, he⟩
    obtain ⟨Hd, hHd, hHdr, _⟩ := AC.honest_head_frameU hr.localRun.toU hx hcast
    have hfr := (D.hrun.cutLaw x k _ (projAC_callAt.mp hc) hx).1
    have ht : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => D.hrun.time_mono hq.le
    have hΦ := D.geometry.frameOK x k (tr.time k) (D.hrun.time_nonneg k)
      (D.call_le_horizon x k ⟨_, projAC_callAt.mp hc⟩) ht hx
    have hFHd := (hfr ▸ hΦ).rooted.2 Hd hHd
    rw [hfr] at hHd hFHd
    have hsub : (Node.frame (tr.state x k)).tree ⊆ tr.HonestBlocksAt H :=
      fun X hX => ⟨x, k, tr.time k, D.hrun.time_nonneg k, ht, hx, hX.1⟩
    exact ⟨Hd, hsub hHd, hHdr, hroot.trans (hFHd.mono hsub)⟩
  have hP : D.P ∈ (tr.state x k).fg.toFrame.tree := by
    obtain ⟨_, _, _, _, B, hB, _, hPB⟩ := hfl
    exact AC.mem_of_anc hPB hB
  apply vote_extends_of_prot_with D hk hva ?_ (Or.inl hfl) hv
  intro ℓ' hcall
  by_cases hs : (sp.slot (tr.time k) : Int) - 1 ≤ j
  · exact Or.inl hs
  · exact Or.inr (unlockKeeps_with D hvi hx ⟨_, hcall⟩ hP (by omega)
      (hk.trans hmK) ℓ' hcall)

end Consensus.Goldilocks.Compose.Growing

end
