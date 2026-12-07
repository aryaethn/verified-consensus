module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedProtection
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedCandidate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Bounded selected-law initialization of outage protections

Arming updates install an AC lock. Bounded held-store geometry transports its
base into the subsequent frame, unless finality has already passed the base.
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

private theorem prev_update_time_with {x : Fin sp.n} {c : Nat}
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hu : AC.UpdateAt tr.projAC x c (D.j₀ - 1) ℓ) :
    tr.time c = sp.ts D.j₀ + 2 * sp.Δ := by
  have ht : tr.time c = sp.ts ((D.j₀ - 1 : Nat) : Int) + 6 * sp.Δ := hu.2.2.1
  have hj : 1 ≤ D.j₀ := by have := D.hσ; omega
  have hs : ((D.j₀ - 1 : Nat) : Int) = (D.j₀ : Int) - 1 := by omega
  simp only [hs, ACParams.ts] at ht ⊢
  linarith

private theorem prev_mem_with {x : Fin sp.n} (hx : x ∈ D.A₀) {c : Nat}
    (hxc : x ∈ H (tr.time c))
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hu : AC.UpdateAt tr.projAC x c D.j₀ ℓ)
    (hFP : Anc (tr.HonestBlocksAt H) (tr.state x c).fg.F D.P) :
    D.P ∈ (Node.frame (tr.state x c)).tree := by
  have hd := D.hrun.time_nonneg c
  have hh := D.call_le_horizon x c ⟨_, projAC_callAt.mp hu.1⟩
  have hb : ∀ k < c, tr.time k ≤ tr.time c := fun k hk => D.hrun.time_mono hk.le
  have hsub : (tr.state x c).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨x, c, tr.time c, hd, hb, hxc, hX⟩
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have ht : tr.time c = sp.ts D.j₀ + 6 * sp.Δ := hu.2.2.1
  have hPt : D.P ∈ (tr.state x c).fg.tree := by
    by_cases hg : D.P.root = sp.genesisRoot
    · have hG := (D.geometry.genesis x c (tr.time c) hd hh hb hxc).1
      have heq : D.P = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload :=
        D.coherent.1 D.hP.1 (hsub hG) hg
      exact heq ▸ hG
    obtain ⟨c₁, ℓ₁, hu₁, hbase⟩ := D.lockPrev x hx hg
      ⟨x, c, hxc, ⟨_, projAC_callAt.mp hu.1⟩, by linarith⟩
    have ht₁ := prev_update_time_with D hu₁
    have hc₁ : c₁ ≤ c := by
      by_contra h
      have := D.hrun.time_mono (show c ≤ c₁ by omega)
      linarith
    have hxc₁ := D.hrun.antitone (D.hrun.time_mono hc₁) hxc
    have hd₁ := D.hrun.time_nonneg c₁
    have hh₁ := D.call_le_horizon x c₁ ⟨_, projAC_callAt.mp hu₁.1⟩
    have hb₁ : ∀ k < c₁, tr.time k ≤ tr.time c₁ := fun k hk => D.hrun.time_mono hk.le
    have hP₁ : D.P ∈ (tr.state x c₁).fg.tree := by
      rcases prevBaseAt_iff.mp hbase with hroot | ⟨L, f, hL, hPL, _⟩
      · have hFt := (D.geometry.cache x c₁ (tr.time c₁) hd₁ hh₁ hb₁ hxc₁).1
        have h := D.geometry.lift_anc x c₁ (tr.time c₁) hd₁ hh₁ hb₁ hxc₁ _ _ hroot hFt
        by_cases heq : D.P = (tr.state x c₁).fg.F
        · exact heq ▸ hFt
        · exact (h.mem heq).1
      · have hfr := (D.hrun.cutLaw x c₁ _ (projAC_callAt.mp hu₁.1) hxc₁).1
        have hP := AC.mem_of_anc hPL hL
        rw [hfr] at hP
        exact hP.1
    exact D.geometry.tree_mono x c (tr.time c) hd hh hb hxc c₁ hc₁ hP₁
  exact ⟨hPt, D.geometry.lift_anc x c (tr.time c) hd hh hb hxc _ _ hFP hPt⟩

/-- The cover arming inputs follow from the invariant at the update's cut. -/
theorem OutageLockInvWith.cover_base_at_with {i : Nat} (hinv : OutageLockInvWith D i)
    {x : Fin sp.n} (hx : x ∈ D.A₀) {c : Nat} (hxc : x ∈ H (tr.time c)) (hci : c ≤ i)
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hu : AC.UpdateAt tr.projAC x c D.j₀ ℓ)
    (hcond : Compatible (tr.HonestBlocksAt H) (tr.state x c).fg.F D.P →
      (Anc (tr.HonestBlocksAt H) (tr.state x c).fg.F D.P → ℓ.frame.AncestorCandidate D.P) →
      (∀ y ∈ D.A₀, ∀ j e, HVoteAt tr H y j e → e.msg.slot = D.j₀ + 1 → j < c →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P) →
      CoverBaseAt tr H D.P D.j₀ x c ℓ) : CoverBaseAt tr H D.P D.j₀ x c ℓ := by
  have hc : tr.IsCall x c := ⟨_, projAC_callAt.mp hu.1⟩
  have hfr := (D.hrun.cutLaw x c _ (projAC_callAt.mp hu.1) hxc).1
  refine hcond (hinv.caches_at_call hci hxc hc).1 (fun hFP => ?_) ?_
  · rw [hfr]
    exact hinv.viable x c (tr.time c) hci (D.hrun.time_nonneg c)
      (D.call_le_horizon x c hc) (fun k hk => D.hrun.time_mono hk.le) hxc
      (prev_mem_with D hx hxc hu hFP)
  · intro y hy j e hv hs hj
    exact hinv.votes y j (hj.trans_le hci) e hv (by have := D.hσ; omega)
      (by have := sp.two_le_k; omega) (Or.inr hy)

private theorem prot_of_lock_with {x : Fin sp.n} {c q : Nat}
    (hxc : x ∈ H (tr.time c))
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hu : AC.UpdateAt tr.projAC x c q ℓ)
    (hF : Compatible (tr.HonestBlocksAt H) (tr.state x (c + 1)).fg.F D.P)
    {l : AC.Lock} (hl : l ∈ (tr.state x (c + 1)).ac.locks) {j m : Nat}
    (hlj : l.slot = j) (hle : m ≤ l.expiry)
    {L : AC.Blk sp.n (List (FG.Att sp.n))} (hL : L ∈ ℓ.frame.tree)
    (hLr : L.root = l.block) (hPL : ℓ.frame.Anc D.P L) :
    FloorAt tr x (c + 1) D.P j m ∨
      Anc (tr.HonestBlocksAt H) D.P (tr.state x (c + 1)).fg.F := by
  by_cases hroot : Anc (tr.HonestBlocksAt H) D.P (tr.state x (c + 1)).fg.F
  · exact Or.inr hroot
  have hd := D.hrun.time_nonneg c
  have hh := D.call_le_horizon x c ⟨_, projAC_callAt.mp hu.1⟩
  have ht : ∀ k < c + 1, tr.time k ≤ tr.time c :=
    fun k hk => D.hrun.time_mono (Nat.lt_succ_iff.mp hk)
  have hfr := (D.hrun.cutLaw x c _ (projAC_callAt.mp hu.1) hxc).1
  rw [hfr] at hL hPL
  have hP : D.P ∈ (tr.state x c).fg.toFrame.tree := AC.mem_of_anc hPL hL
  have hPt := D.geometry.tree_mono x (c + 1) (tr.time c) hd hh ht hxc c
    (Nat.le_succ c) hP.1
  have hP' : D.P ∈ (tr.state x (c + 1)).fg.toFrame.tree :=
    ⟨hPt, D.geometry.lift_anc x (c + 1) (tr.time c) hd hh ht hxc _ _
      (hF.resolve_right hroot) hPt⟩
  obtain ⟨hL', hPL'⟩ := floor_frame_transport_with D hd hh ht hxc
    (Nat.le_succ c) hP' hL hPL
  exact Or.inl ⟨l, hl, hlj, hle, L, hL', hLr, hPL'⟩

/-- An arming lock supplies the subsequent protection without a quorum count. -/
theorem prot_of_prevBase_with {x : Fin sp.n} {c j : Nat}
    (hxc : x ∈ H (tr.time c))
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hu : AC.UpdateAt tr.projAC x c j ℓ)
    (hF : Compatible (tr.HonestBlocksAt H) (tr.state x (c + 1)).fg.F D.P)
    (hbase : ∃ L f, L ∈ ℓ.frame.tree ∧ ℓ.frame.Anc D.P L ∧
      (⟨L.root, j, f, j + sp.k⟩ : AC.Lock) ∈ (tr.state x (c + 1)).ac.locks) :
    FloorAt tr x (c + 1) D.P j (j + sp.k) ∨
      Anc (tr.HonestBlocksAt H) D.P (tr.state x (c + 1)).fg.F := by
  obtain ⟨L, f, hL, hPL, hl⟩ := hbase
  exact prot_of_lock_with D hxc hu hF hl rfl le_rfl hL rfl hPL

/-- A cover base either already finalizes the prefix or installs its next floor. -/
theorem prot_of_coverBase_with {x : Fin sp.n} (hx : x ∈ D.A₀) {c : Nat}
    (hxc : x ∈ H (tr.time c))
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hu : AC.UpdateAt tr.projAC x c D.j₀ ℓ)
    (hFc : Compatible (tr.HonestBlocksAt H) (tr.state x c).fg.F D.P)
    (hF : Compatible (tr.HonestBlocksAt H) (tr.state x (c + 1)).fg.F D.P)
    (hbase : CoverBaseAt tr H D.P D.j₀ x c ℓ) :
    FloorAt tr x (c + 1) D.P D.j₀ (D.j₀ + sp.k) ∨
      Anc (tr.HonestBlocksAt H) D.P (tr.state x (c + 1)).fg.F := by
  have hd := D.hrun.time_nonneg c
  have hh := D.call_le_horizon x c ⟨_, projAC_callAt.mp hu.1⟩
  have ht : ∀ k < c + 1, tr.time k ≤ tr.time c :=
    fun k hk => D.hrun.time_mono (Nat.lt_succ_iff.mp hk)
  have hFm := D.geometry.F_mono x (c + 1) (tr.time c) hd hh ht hxc c (Nat.le_succ c)
  by_cases hroot : Anc (tr.HonestBlocksAt H) D.P (tr.state x (c + 1)).fg.F
  · exact Or.inr hroot
  rcases coverBaseAt_iff.mp hbase with hroot₀ | ⟨L, f, hPL, hl⟩
  · exact absurd (hroot₀.trans hFm) hroot
  · have hFcP := hFc.resolve_right fun h => hroot (h.trans hFm)
    have hP := prev_mem_with D hx hxc hu hFcP
    have hfr := (D.hrun.cutLaw x c _ (projAC_callAt.mp hu.1) hxc).1
    rw [← hfr] at hP
    have hL : L ∈ ℓ.frame.tree := by
      by_cases heq : D.P = L
      · exact heq ▸ hP
      · exact (hPL.mem heq).2
    exact prot_of_prevBase_with D hxc hu hF ⟨L, f, hL, hPL, hl⟩

/-- Retained holders extend the armed prefix at every cast in the outage band. -/
theorem OutageLockInvWith.holder_vote_extends_at_with {i : Nat}
    (hinv : OutageLockInvWith D i) {x : Fin sp.n} (hx : x ∈ D.A₀)
    {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x i e)
    (hsK : e.msg.slot ≤ D.j₀ + sp.k) (hb : D.b₀ < tr.time i) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P := by
  obtain ⟨hxi, ℓv, hc, he⟩ := hVoteAt_iff.mp hv
  have hr := D.acRun.upTo (D.hrun.time_nonneg i)
  have hcast : AC.CastAt (tr.projAC.upTo (tr.time i)) x i ℓv e :=
    AC.upTo_castAt.mpr ⟨le_rfl, hc, he⟩
  have hsl := (AC.castAt_specU hr.localRun.toU hxi hcast).2.1
  change e.msg.slot = sp.slot (tr.time i) at hsl
  have hte := AC.vote_time_leU hr.localRun.toU hxi ⟨ℓv, hcast⟩
  change tr.time i ≤ sp.ts (sp.slot (tr.time i)) + sp.Δ at hte
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hs : D.j₀ + 1 ≤ e.msg.slot := by
    by_contra hn
    have hs' : (e.msg.slot : Int) ≤ D.j₀ := by omega
    rw [← hsl] at hte
    have ht : sp.ts e.msg.slot ≤ sp.ts D.j₀ := by
      simp only [ACParams.ts]
      have hcast : (e.msg.slot : Time) ≤ (D.j₀ : Time) := by exact_mod_cast hs'
      nlinarith
    linarith [D.hj₀.1]
  have hcall : tr.IsCall x i := ⟨_, projAC_callAt.mp hc⟩
  have hh := D.call_le_horizon x i hcall
  have ht : ∀ k < i, tr.time k ≤ tr.time i := fun k hk => D.hrun.time_mono hk.le
  have hva := hinv.viable x i (tr.time i) le_rfl (D.hrun.time_nonneg i) hh ht hxi
  by_cases hg : D.P.root = sp.genesisRoot
  · obtain ⟨Hd, hHd, hHdr, _⟩ := AC.honest_head_frameU hr.localRun.toU hxi hcast
    have hfr := (D.hrun.cutLaw x i _ (projAC_callAt.mp hc) hxi).1
    rw [hfr] at hHd
    have hG := (D.geometry.genesis x i (tr.time i) (D.hrun.time_nonneg i) hh ht hxi)
    have hsub : (tr.state x i).fg.tree ⊆ tr.HonestBlocksAt H :=
      fun X hX => ⟨x, i, tr.time i, D.hrun.time_nonneg i, ht, hxi, hX⟩
    have heq : D.P = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload :=
      D.coherent.1 D.hP.1 (hsub hG.1) hg
    exact ⟨Hd, hsub hHd.1, hHdr, heq ▸ (hG.2.2.2.2 Hd hHd.1).mono hsub⟩
  by_cases hprev : e.msg.slot ≤ D.j₀ - 1 + sp.k
  · obtain ⟨c, ℓ, hu, hbase⟩ := D.lockPrev x hx hg
      ⟨x, i, hxi, hcall, by linarith [D.hj₀.1]⟩
    have htc := prev_update_time_with D hu
    have hci : c < i := by
      by_contra hn
      have := D.hrun.time_mono (show i ≤ c by omega)
      linarith [D.hj₀.1]
    have hp := hinv.protPrev x hx c ℓ hu hbase i hci le_rfl hh hxi
      (by rw [hsl] at hprev; exact (AC.slot_mono sp (D.hrun.time_nonneg _)
        (D.hrun.time_mono (Nat.sub_le i 1))).trans hprev)
    exact vote_extends_of_prot_of_votes_with D hinv.toOutageVoteInvWith
      (by have := D.hσ; omega) (by omega) (by omega) hva hp hv
  · have hti : sp.ts D.j₀ + 8 * sp.Δ ≤ sp.ts e.msg.slot := by
      have hs' : ((D.j₀ + 2 : Nat) : Int) ≤ e.msg.slot := by have := sp.two_le_k; omega
      simp only [ACParams.ts] at *
      push_cast at *
      nlinarith
    have hts : sp.ts e.msg.slot ≤ tr.time i :=
      (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg i) _).mpr (by rw [hsl])
    obtain ⟨c, ℓ, hu, _, hcond⟩ := D.lockCover x hx hg
      ⟨x, i, hxi, hcall, by linarith⟩
    have htc : tr.time c = sp.ts D.j₀ + 6 * sp.Δ := hu.2.2.1
    have hci : c < i := by
      by_contra hn
      have := D.hrun.time_mono (show i ≤ c by omega)
      linarith
    have hxc := D.hrun.antitone (D.hrun.time_mono hci.le) hxi
    have hbase := hinv.cover_base_at_with D hx hxc hci.le hu hcond
    have hp := hinv.protCover x hx c ℓ hu hbase i hci le_rfl hh hxi
      (by rw [hsl] at hsK; exact (AC.slot_mono sp (D.hrun.time_nonneg _)
        (D.hrun.time_mono (Nat.sub_le i 1))).trans hsK)
    exact vote_extends_of_prot_of_votes_with D hinv.toOutageVoteInvWith
      (by omega) (by omega) le_rfl hva hp hv

private theorem genesis_anc_prefix_with :
    Anc (tr.HonestBlocksAt H)
      (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) D.P := by
  rcases D.hP.2 with hg | ho
  · obtain ⟨y, k, t, ht0, ht, hy, hP⟩ := D.hP.1
    have hy0 := D.hrun.antitone ht0 hy
    have hg0 : sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈
        (tr.state y 0).fg.tree := by
      rw [Trace.state, D.hrun.init y hy0]
      simp [Node.initWith, Store.init, Store.tree, Params.genesisBlock]
    have hG : sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈
        tr.HonestBlocksAt H := ⟨y, 0, 0, le_rfl, by omega, hy0, hg0⟩
    have heq := D.coherent.1 D.hP.1 hG hg
    rw [heq]
    exact .refl
  · obtain ⟨y, k, CV, hy, _, ho⟩ := originWithin_iff.mp ho
    have hcall : tr.IsCall y k := by
      rcases ho with ⟨ℓ, hu, _⟩ | ⟨ℓ, A, hp, _⟩
      · exact ⟨_, projAC_callAt.mp hu.1⟩
      · exact ⟨_, projAC_callAt.mp hp.1⟩
    have hd := D.hrun.time_nonneg k
    have hh := D.call_le_horizon y k hcall
    have ht : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => D.hrun.time_mono hq.le
    have hPt : D.P ∈ (tr.state y k).fg.tree := by
      rcases ho with ⟨ℓ, hu, hC, _⟩ | ⟨ℓ, A, hp, _, hC, _⟩
      · have hP := (AC.deepest_mem hC).1.1
        rw [(D.hrun.cutLaw y k _ (projAC_callAt.mp hu.1) hy).1] at hP
        exact hP.1
      · have hP := AC.optimisticSelect_mem_tree hC
        rw [(D.hrun.cutLaw y k _ (projAC_callAt.mp hp.1) hy).1] at hP
        exact hP.1
    have hG := (D.geometry.genesis y k (tr.time k) hd hh ht hy).2.2.2.2 D.P hPt
    exact hG.mono fun X hX => ⟨y, k, tr.time k, hd, ht, hy, hX⟩

/-- At the initial cut both caches are genesis, with no selected certificate needed. -/
theorem caches_zero_with {y : Fin sp.n} {t : Time} (ht0 : 0 ≤ t)
    (hth : t ≤ horizon) (hy : y ∈ H t) :
    (Compatible (tr.HonestBlocksAt H) (tr.state y 0).fg.F D.P ∧
      Compatible (tr.HonestBlocksAt H) (tr.state y 0).fg.J D.P) ∧
    (D.P ∈ (Node.frame (tr.state y 0)).tree →
      (Node.frame (tr.state y 0)).AncestorCandidate D.P) := by
  have ht : ∀ k < 0, tr.time k ≤ t := by omega
  have hgen : ∀ X ∈ (tr.state y 0).fg.tree,
      X = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload := by
    intro X hX
    have hX' : X ∈ ((tr.upTo t).state y 0).fg.tree := by
      rwa [Trace.upTo_state tr y ht]
    rcases tree_casesWith (D.hrun.upTo ht0).toLocalRun hy hX' with heq | ⟨k, hk, _⟩
    · exact heq
    · omega
  obtain ⟨hFt, hJt, _⟩ := D.geometry.cache y 0 t ht0 hth ht hy
  have hG := genesis_anc_prefix_with D
  refine ⟨⟨Or.inl (by rw [hgen _ hFt]; exact hG),
    Or.inl (by rw [hgen _ hJt]; exact hG)⟩, fun hPt => ?_⟩
  apply Frame.ancestorCandidate_iff.mpr
  left
  rw [Node.frame_eq]
  change Frame.Anc (tr.state y 0).fg.toFrame D.P (tr.state y 0).fg.F
  rw [hgen _ hPt.1, hgen _ hFt]
  exact .refl

/-- The bounded selected outage invariant starts at the initial cut. -/
theorem outage_lock_inv_zero_with : OutageLockInvWith D 0 := by
  have hv0 : OutageVoteInvWith D 0 := ⟨by intros; omega, by intros; omega⟩
  refine ⟨hv0, by intros; omega, ?_, by intros; omega, ?_, ?_,
    ?_, ?_⟩
  · intro y k t hk ht0 hth ht hy l hl
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact hv0.locks_compatible_at_with D (by intros; omega) ht0 hth ht hy hl
  · intro y k t hk ht0 hth ht hy
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact (caches_zero_with D ht0 hth hy).1
  · intro y k t hk ht0 hth ht hy
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact (caches_zero_with D ht0 hth hy).2
  · intros
    omega
  · intros
    omega

/-- Earlier compatible sources determine the bounded caches and candidate. -/
theorem state_of_sources_with {y : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (hsrc : ∀ x k, k < i → x ∈ H (tr.time k) → ∀ ℓ S,
      AC.ToFGAt tr.projAC x k ℓ S → Compatible (tr.HonestBlocksAt H) S D.P) :
    (Compatible (tr.HonestBlocksAt H) (tr.state y i).fg.F D.P ∧
      Compatible (tr.HonestBlocksAt H) (tr.state y i).fg.J D.P) ∧
    (D.P ∈ (Node.frame (tr.state y i)).tree →
      (Node.frame (tr.state y i)).AncestorCandidate D.P) := by
  have hrows := rows_sourced_signed_with D y hth ht hsrc
  refine ⟨caches_compatible_with D ht0 hth ht hy ?_ hrows (fun _ h => h), ?_⟩
  · intro X hX hroot
    have hcache := D.geometry.cache y i t ht0 hth ht hy
    have hheld : X ∈ (tr.state y i).fg.tree := by
      rcases hX with rfl | rfl
      · exact hcache.2.1
      · exact hcache.1
    have hG := (D.geometry.genesis y i t ht0 hth ht hy).1
    have hsub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
      fun Z hZ => ⟨y, i, t, ht0, ht, hy, hZ⟩
    have heq := D.coherent.1 (hsub hheld) (hsub hG) hroot
    exact Or.inl (heq ▸ genesis_anc_prefix_with D)
  · intro hPt
    exact Frame.ancestorCandidate_iff.mpr
      (held_candidate_of_rows_with D ht0 hth ht hy hrows (fun _ h => h) hPt)

private theorem vote_extends_pre_with {x : Fin sp.n} {k : Nat}
    {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x k e)
    (hk : tr.time k ≤ D.b₀) (hs : D.σ < e.msg.slot) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P := by
  rcases D.hP.2 with hg | hP
  swap
  · exact D.hpre.vote_extends D.P D.σ hP x k e hv hk hs
  obtain ⟨hx, ℓ, hc, he⟩ := hVoteAt_iff.mp hv
  have hd := D.hrun.time_nonneg k
  have hh := D.call_le_horizon x k ⟨_, projAC_callAt.mp hc⟩
  have ht : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => D.hrun.time_mono hq.le
  have hr := D.acRun.upTo hd
  have hcast : AC.CastAt (tr.projAC.upTo (tr.time k)) x k ℓ e :=
    AC.upTo_castAt.mpr ⟨le_rfl, hc, he⟩
  obtain ⟨Hd, hHd, hHdr, _⟩ := AC.honest_head_frameU hr.localRun.toU hx hcast
  rw [(D.hrun.cutLaw x k _ (projAC_callAt.mp hc) hx).1] at hHd
  have hG := D.geometry.genesis x k (tr.time k) hd hh ht hx
  have hsub : (tr.state x k).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨x, k, tr.time k, hd, ht, hx, hX⟩
  have heq : D.P = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload :=
    D.coherent.1 D.hP.1 (hsub hG.1) hg
  exact ⟨Hd, hsub hHd.1, hHdr, heq ▸ (hG.2.2.2.2 Hd hHd.1).mono hsub⟩

/-- One cut of the lock induction, with the result and late-vote steps supplied
by their separate counting and recursive-support arguments. -/
theorem outage_lock_inv_succ_with {i : Nat} (hinv : OutageLockInvWith D i)
    (hlate : ∀ y e, HVoteAt tr H y i e → D.j₀ + sp.k < e.msg.slot →
      VoteCompat (tr.HonestBlocksAt H) e.msg D.P)
    (hresult : OutageVoteInvWith D (i + 1) → ∀ y k, k < i + 1 →
      y ∈ H (tr.time k) → ∀ m C CV, AC.ResultAt tr.projAC y k m C CV →
      (m ≤ D.j₀ ∨ D.r ≤ m) → Compatible (tr.HonestBlocksAt H) C D.P) :
    OutageLockInvWith D (i + 1) := by
  have hrun := D.hrun
  have hK := sp.two_le_k
  have hσ := D.hσ
  have hvotes : ∀ x e, HVoteAt tr H x i e → D.σ < e.msg.slot →
      e.msg.slot ≤ D.j₀ + sp.k → (tr.time i ≤ D.b₀ ∨ x ∈ D.A₀) →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P := by
    intro x e hv hs hsK hpre
    by_cases hb : tr.time i ≤ D.b₀
    · exact vote_extends_pre_with D hv hb hs
    · exact hinv.holder_vote_extends_at_with D (hpre.resolve_left hb) hv hsK (not_le.mp hb)
  have hvi : OutageVoteInvWith D (i + 1) :=
    ⟨fun x k hk e hv hs hsK hpre => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact hinv.votes x k hk e hv hs hsK hpre
        · exact hvotes x e hv hs hsK hpre,
      fun x k hk e hv hs => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact hinv.late x k hk e hv hs
        · exact hlate x e hv hs⟩
  have hres := hresult hvi
  have hsrc : ∀ y k, k < i + 1 → y ∈ H (tr.time k) → ∀ ℓ C,
      AC.ToFGAt tr.projAC y k ℓ C → Compatible (tr.HonestBlocksAt H) C D.P := by
    intro y k hk hy ℓ C hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact hinv.sources y k hk hy ℓ C hc
    · have hcall : tr.IsCall y k := ⟨_, projAC_callAt.mp hc.1⟩
      exact source_compatible_with D hy (hinv.locks_at_call le_rfl hy hcall)
        (hinv.caches_at_call le_rfl hy hcall).1 hc
  have hstate : ∀ y k t, k ≤ i + 1 → 0 ≤ t → t ≤ horizon →
      (∀ k' < k, tr.time k' ≤ t) → y ∈ H t →
      (Compatible (tr.HonestBlocksAt H) (tr.state y k).fg.F D.P ∧
        Compatible (tr.HonestBlocksAt H) (tr.state y k).fg.J D.P) ∧
      (D.P ∈ (Node.frame (tr.state y k)).tree →
        (Node.frame (tr.state y k)).AncestorCandidate D.P) := by
    intro y k t hk ht0 hth ht hy
    exact state_of_sources_with D ht0 hth ht hy
      (fun x c hc hx => hsrc x c (hc.trans_le hk) hx)
  have hcachesC : ∀ y k, k ≤ i + 1 → tr.time k ≤ horizon → y ∈ H (tr.time k) →
      Compatible (tr.HonestBlocksAt H) (tr.state y k).fg.F D.P :=
    fun y k hk hh hy => (hstate y k (tr.time k) hk (hrun.time_nonneg k) hh
      (fun _ hk' => hrun.time_mono hk'.le) hy).1.1
  have honest_prev {x} (hx : x ∈ H (tr.time (i + 1))) : x ∈ H (tr.time i) :=
    hrun.antitone (hrun.time_mono (Nat.le_succ i)) hx
  have advance {x j m} (hh : tr.time (i + 1) ≤ horizon)
      (hx : x ∈ H (tr.time (i + 1))) (hj : D.j₀ ≤ j + 1)
      (hm : sp.slot (tr.time i) ≤ m) (hmK : m ≤ D.j₀ + sp.k)
      (old : sp.slot (tr.time (i - 1)) ≤ m →
        FloorAt tr x i D.P j m ∨ Anc (tr.HonestBlocksAt H) D.P (tr.state x i).fg.F) :
      FloorAt tr x (i + 1) D.P j m ∨
        Anc (tr.HonestBlocksAt H) D.P (tr.state x (i + 1)).fg.F := by
    have hp := old ((AC.slot_mono sp (hrun.time_nonneg _)
      (hrun.time_mono (Nat.sub_le i 1))).trans hm)
    by_cases hc : tr.IsCall x i
    · exact prot_step_of_votes_with D hinv.toOutageVoteInvWith (honest_prev hx) hc hj hm hmK
        (hinv.viable x i (tr.time i) le_rfl (hrun.time_nonneg i)
          ((hrun.time_mono (Nat.le_succ i)).trans hh)
          (fun _ hk => hrun.time_mono hk.le) (honest_prev hx))
        (hcachesC x (i + 1) le_rfl hh hx) hp
    · have heq := tr.state_succ_of_not (y := x) (k := i) (fun c h => hc ⟨c, h⟩)
      rcases hp with hfl | hroot
      · left
        simpa only [FloorAt, heq] using hfl
      · exact Or.inr (heq ▸ hroot)
  refine ⟨hvi, hres, ?_, hsrc,
    fun y k t hk ht0 hth ht hy => (hstate y k t hk ht0 hth ht hy).1,
    fun y k t hk ht0 hth ht hy => (hstate y k t hk ht0 hth ht hy).2, ?_, ?_⟩
  · intro y k t hk ht0 hth ht hy l hl
    rcases Nat.le_succ_iff.mp hk with hk | rfl
    · exact hinv.locks y k t hk ht0 hth ht hy l hl
    · exact hvi.locks_compatible_at_with D hres ht0 hth ht hy hl
  · intro x hx c ℓ hu hbase k hck hk hh hxk hkK
    rcases Nat.le_succ_iff.mp hk with hk | rfl
    · exact hinv.protPrev x hx c ℓ hu hbase k hck hk hh hxk hkK
    rcases Nat.lt_succ_iff_lt_or_eq.mp hck with hci | rfl
    · exact advance hh hxk (by omega) hkK (by omega)
        (hinv.protPrev x hx c ℓ hu hbase i hci le_rfl
          ((hrun.time_mono (Nat.le_succ i)).trans hh) (honest_prev hxk))
    · rcases prevBaseAt_iff.mp hbase with hroot | hlock
      · exact Or.inr (hroot.trans (D.geometry.F_mono x (c + 1) (tr.time c)
          (hrun.time_nonneg c) ((hrun.time_mono (Nat.le_succ c)).trans hh)
          (fun q hq => hrun.time_mono (Nat.lt_succ_iff.mp hq))
          (honest_prev hxk) c (Nat.le_succ c)))
      · exact prot_of_prevBase_with D (honest_prev hxk) hu
          (hcachesC x (c + 1) le_rfl hh hxk) hlock
  · intro x hx c ℓ hu hbase k hck hk hh hxk hkK
    rcases Nat.le_succ_iff.mp hk with hk | rfl
    · exact hinv.protCover x hx c ℓ hu hbase k hck hk hh hxk hkK
    rcases Nat.lt_succ_iff_lt_or_eq.mp hck with hci | rfl
    · exact advance hh hxk (by omega) hkK le_rfl
        (hinv.protCover x hx c ℓ hu hbase i hci le_rfl
          ((hrun.time_mono (Nat.le_succ i)).trans hh) (honest_prev hxk))
    · exact prot_of_coverBase_with D hx (honest_prev hxk) hu
        (hinv.caches_at_call le_rfl (honest_prev hxk) ⟨_, projAC_callAt.mp hu.1⟩).1
        (hcachesC x (c + 1) le_rfl hh hxk) hbase

/-- The selected cut induction, conditional on the separate late-vote and result
arguments. These obligations are theorem inputs, not primitive run assumptions. -/
theorem outage_lock_inv_at_with
    (hS5 : ∀ i, OutageLockInvWith D i → ∀ y e, HVoteAt tr H y i e →
      D.j₀ + sp.k < e.msg.slot → VoteCompat (tr.HonestBlocksAt H) e.msg D.P)
    (hresult : ∀ i, OutageVoteInvWith D i → ∀ y k, k < i →
      y ∈ H (tr.time k) → ∀ m C CV, AC.ResultAt tr.projAC y k m C CV →
      (m ≤ D.j₀ ∨ D.r ≤ m) → Compatible (tr.HonestBlocksAt H) C D.P) :
    ∀ i, OutageLockInvWith D i := by
  intro i
  induction i with
  | zero => exact outage_lock_inv_zero_with D
  | succ i ih => exact outage_lock_inv_succ_with D ih (hS5 i ih) (hresult (i + 1))

end Consensus.Goldilocks.Compose.Growing

end
