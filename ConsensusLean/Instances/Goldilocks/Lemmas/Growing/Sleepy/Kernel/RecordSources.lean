module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Read
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.LiftFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordHistory
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Record
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload)

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State} {b : Time}

/-- A record above the finalized floor is covered by a live lock or is a member
of any family covering the reader's writes from `k₀` on, older than the latest
view. Only actual AC calls and bounded held-store geometry are used. -/
theorem record_label_or_lock_with
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {O : (goldilocksNode sp).Blk → Nat → Prop}
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) {k₀ : Nat} (hk₀ : k₀ ≤ i)
    (h₀ : Compose.RecordWriter (tr.projAC.upTo t) y sp.genesisRoot O O k₀)
    (hwrite : ∀ k, k₀ ≤ k → k < i → ∀ C s CV,
      AC.ResultAt tr.projAC y k s C CV ∨ AC.OptimisticLockAt tr.projAC y k s C CV → O C s)
    (hviable : ∀ k, k₀ ≤ k → k ≤ i → (k < i → ∃ ell, tr.projAC.CallAt y k ell) →
      ∀ C s, O C s → C ∈ (Node.frame (tr.state y k)).tree →
      (Node.frame (tr.state y k)).Anc C (Node.frame (tr.state y k)).F ∨
        C ∈ (Node.frame (tr.state y k)).viableTree (Node.frame (tr.state y k)).tree)
    {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : RecordAt tr y i R)
    (hRf : ¬ (Node.frame (tr.state y i)).Anc R (Node.frame (tr.state y i)).F) :
    R ∈ AC.liveLockBlocks sp (tr.state y i).ac.locks (Node.frame (tr.state y i)) t ∨
      ∃ s, O R s ∧ (s : Int) <
        (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2 := by
  have hr := acRun.upTo ht
  have state (m : Nat) (hm : m ≤ i) :
      (tr.projAC.upTo t).state y m = (tr.state y m).ac := by
    rw [← RunTrace.upTo_projAC, projAC_stateWith (run.upTo ht).toLocalRun hy m,
      Trace.upTo_state tr y (fun k hk => hi k (by omega))]
  have frame {k : Nat} (hk : k < i) {ell : ACLabel (goldilocksNode sp)}
      (hc : (tr.projAC.upTo t).CallAt y k ell) :
      ell.frame = Node.frame (tr.state y k) :=
    frame_of_projAC_at run (run.antitone (hi k hk) hy) ((Trace.upTo_callAt _).mp hc).2
  have origin {k s : Nat} (hk₀k : k₀ ≤ k) (hk : k < i) {C : (goldilocksNode sp).Blk}
      {CV : Set (AC.Vote sp.n)}
      (h : AC.ResultAt (tr.projAC.upTo t) y k s C CV ∨
        AC.OptimisticLockAt (tr.projAC.upTo t) y k s C CV) : O C s :=
    hwrite k hk₀k hk C s CV (h.imp (fun h => ((AC.upTo_resultAt run.time_mono).mp h).2)
      (fun h => ((AC.upTo_optimisticLockAt run.time_mono).mp h).2))
  have cand {k : Nat} (hk₀k : k₀ ≤ k) (hk : k < i) {ell : ACLabel (goldilocksNode sp)}
      (hc : (tr.projAC.upTo t).CallAt y k ell) {C : (goldilocksNode sp).Blk}
      (hC : C ∈ ell.frame.tree) {s : Nat} (hO : O C s) :
      C ∈ ell.frame.viableTree ell.frame.tree ∨ ell.frame.Anc C ell.frame.F := by
    rw [frame hk hc] at hC ⊢
    exact (hviable k hk₀k hk.le (fun _ => ⟨ell, ((Trace.upTo_callAt _).mp hc).2⟩) C s hO hC).symm
  have hPhi := store.frameOK y i t ht htb hi hy
  have sub : (Node.frame (tr.state y i)).tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨y, i, t, ht, hi, hy, hX.1⟩
  rcases Compose.recordWriter_iff.1 (Compose.record_writer_from hr.localRun hr.vstart hy hk₀ h₀
      (fun k h₁ hk C s CV h => origin h₁ hk (Or.inl h))
      (fun k h₁ hk C s CV h => origin h₁ hk (Or.inr h))
      (fun k h₁ hk ell hc C hC s hO => cand h₁ hk hc hC hO)) with
    hg | ⟨k, hki, ell, hc, C, hC, hCr, ⟨s, CV, hres, hOs⟩ | ⟨hopt, hOk, hlock⟩⟩
  · exfalso
    apply hRf
    rw [state i le_rfl] at hg
    have gen := genesis_anc_at store ht htb hi hy hR.1.1
    have heq : R = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload :=
      hU.1 (sub hR.1) gen.1 (hR.2.trans hg)
    exact ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi sub hR.1 (heq ▸
      (genesis_anc_at store ht htb hi hy hPhi.rooted.1.1).2) hPhi.rooted.1
  all_goals
    have hCU : C ∈ tr.HonestBlocksAt H := by
      rw [frame hki hc] at hC
      exact ⟨y, k, t, ht, fun q hq => hi q (by omega), hy, hC.1⟩
    rw [state i le_rfl] at hCr
    obtain rfl : R = C := hU.1 (sub hR.1) hCU (hR.2.trans hCr.symm)
    have hΔ := sp.toParams.hΔ
    have hts1 : ∀ s : Nat, sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := fun s => by
      simp only [ACParams.ts]; push_cast; ring
    have hσ := (AC.ts_le_iff_le_slot sp ht (sp.slot t)).2 le_rfl
  · refine Or.inr ⟨s, hOs, ?_⟩
    have htime : tr.time k = sp.ts s + 6 * sp.Δ := hres.choose_spec.1.2.2.1
    have h1 : sp.ts (s + 1 : Nat) + 2 * sp.Δ ≤ t := by rw [hts1]; linarith [hi k hki]
    have hw := (AC.latestView_snd_eq_iff sp ht).mp
      (rfl : (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2 = _)
    by_contra hn
    have hm := (AC.ts_le_iff sp).mpr (show
      (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2 ≤ s by omega)
    rw [hts1] at h1
    linarith
  · obtain ⟨CV, hop⟩ := hopt
    by_cases hsl : (sp.slot (tr.time k) : Int) <
        (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2
    · exact Or.inr ⟨_, hOk, hsl⟩
    left
    have hlσ : (sp.slot t : Int) - 1 ≤
        (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2 := by
      have hw := (AC.latestView_snd_eq_iff sp ht).mp
        (rfl : (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2 = _)
      by_contra hn
      have hm := mul_le_mul_of_nonneg_left (show
        (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2 + 2 ≤
          sp.slot t by omega) (AC.four_delta_pos sp).le
      simp only [ACParams.ts] at hσ hw
      nlinarith
    have hs : sp.slot t ≤ sp.slot (tr.time k) + 1 := by omega
    have hRk : R ∈ (tr.state y k).fg.tree := ((frame hki hc) ▸ hC).1
    have hl := hlock fun j hkj hji ell' hc' => by
      refine ⟨(AC.slot_mono sp (run.time_nonneg j) (hi j hji)).trans hs, ?_⟩
      rw [frame hji hc']
      have hjpre : ∀ q < j, tr.time q ≤ t := fun q hq => hi q (by omega)
      have hRj := store.tree_mono y j t ht htb hjpre hy k hkj.le hRk
      exact ⟨hRj, store.lift_anc y j t ht htb hjpre hy _ _
        ((store.F_mono y i t ht htb hi hy j hji.le).trans
          ((hPhi.rooted.2 R hR.1).mono sub)) hRj⟩
    rw [state i le_rfl] at hl
    obtain ⟨e, he, hl⟩ := hl
    change sp.slot (tr.time k) + 2 ≤ e at he
    refine ⟨hR.1, _, ⟨_, hl, R, hR.1, rfl, show _ ≤ e by omega, rfl⟩, ?_⟩
    rw [AC.viableAncestor_self hPhi hR.1
      (hviable i hk₀ le_rfl (absurd · (lt_irrefl i)) R _ hOk hR.1).symm]

/-- Both source arms of whole-record read equality, over any family of origins
compatible among themselves that covers the reader's writes from `k₀` on, its
record, finalized block and stored locks, and whose held members are viable. -/
theorem record_sources_with
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {O : (goldilocksNode sp).Blk → Nat → Prop}
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) {k₀ : Nat} (hk₀ : k₀ ≤ i)
    (h₀ : Compose.RecordWriter (tr.projAC.upTo t) y sp.genesisRoot O O k₀)
    (hwrite : ∀ k, k₀ ≤ k → k < i → ∀ C s CV,
      AC.ResultAt tr.projAC y k s C CV ∨ AC.OptimisticLockAt tr.projAC y k s C CV → O C s)
    (hviable : ∀ k, k₀ ≤ k → k ≤ i → (k < i → ∃ ell, tr.projAC.CallAt y k ell) →
      ∀ C s, O C s → C ∈ (Node.frame (tr.state y k)).tree →
      (Node.frame (tr.state y k)).Anc C (Node.frame (tr.state y k)).F ∨
        C ∈ (Node.frame (tr.state y k)).viableTree (Node.frame (tr.state y k)).tree)
    (hcomp : ∀ C s C' s', O C s → O C' s' → Compatible (tr.HonestBlocksAt H) C C')
    (hrecord : ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧
      (C.root = sp.genesisRoot ∨ ∃ s, O C s))
    (hF : (tr.state y i).fg.F.root = sp.genesisRoot ∨
      ∃ C s, O C s ∧ Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F C)
    (hlocks : ∀ l ∈ (tr.state y i).ac.locks, l.LiveAt sp t → ∀ L ∈ (tr.state y i).fg.tree,
      L.root = l.block → L.root = sp.genesisRoot ∨ ∃ C s, O C s ∧ Anc (tr.HonestBlocksAt H) L C)
    {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed = some R) :
    (∀ X ∈ AC.liveLockBlocks sp (tr.state y i).ac.locks (Node.frame (tr.state y i)) t ∪
        {(Node.frame (tr.state y i)).F},
      Compatible (Node.frame (tr.state y i)).tree X R) ∧
    ((Node.frame (tr.state y i)).Anc R
        (AC.getAnchor sp (tr.state y i).ac (Node.frame (tr.state y i)) t) ∨
      (R ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree ∧
        ∃ s, O R s ∧ (s : Int) <
          (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2)) := by
  have hPhi := store.frameOK y i t ht htb hi hy
  have sub : (Node.frame (tr.state y i)).tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨y, i, t, ht, hi, hy, hX.1⟩
  have hgU := (genesis_anc_at store ht htb hi hy (store.genesis y i t ht htb hi hy).1).1
  have hRm := AC.lookup_eq_some hR
  obtain ⟨C, hC, hCr, hCo⟩ := hrecord
  have heq : C = R := hU.1 ⟨y, i, t, ht, hi, hy, hC⟩ (sub hRm.1)
    (hCr.trans hRm.2.symm)
  subst R
  have hcR : C.root = sp.genesisRoot ∨ ∃ D s, O D s ∧ Anc (tr.HonestBlocksAt H) C D :=
    hCo.imp_right fun ⟨s, ho⟩ => ⟨C, s, ho, .refl⟩
  have live : ∀ X ∈ AC.liveLockBlocks sp (tr.state y i).ac.locks
      (Node.frame (tr.state y i)) t ∪ {(Node.frame (tr.state y i)).F},
      X ∈ (Node.frame (tr.state y i)).tree ∧
        (X.root = sp.genesisRoot ∨ ∃ D s, O D s ∧ Anc (tr.HonestBlocksAt H) X D) := by
    rintro X (⟨hX, l, ⟨l₀, hl₀, B, hB, hBr, hlive, rfl⟩, hXr⟩ | hX)
    · obtain ⟨hvt, hva⟩ := AC.viableAncestor_anc hPhi hB
      obtain rfl : X = (Node.frame (tr.state y i)).viableAncestor B :=
        hPhi.coherent.1 hX hvt hXr.symm
      have hDc := hlocks l₀ hl₀ hlive B hB.1 hBr
      exact ⟨hX, chain_of_anc hU hgU (sub hX) (hva.mono sub) hDc⟩
    · rw [Set.mem_singleton_iff.mp hX]
      exact ⟨hPhi.rooted.1, hF⟩
  have compare {X Y : (goldilocksNode sp).Blk}
      (hX : X ∈ (Node.frame (tr.state y i)).tree)
      (hY : Y ∈ (Node.frame (tr.state y i)).tree)
      (hcX : X.root = sp.genesisRoot ∨ ∃ D s, O D s ∧ Anc (tr.HonestBlocksAt H) X D)
      (hcY : Y.root = sp.genesisRoot ∨ ∃ D s, O D s ∧ Anc (tr.HonestBlocksAt H) Y D) :
      Compatible (Node.frame (tr.state y i)).tree X Y := by
    have h := chain_compatible hU hcomp (sub hX) (sub hY)
      (genesis_anc_at store ht htb hi hy hX.1).1
      (genesis_anc_at store ht htb hi hy hX.1).2
      (genesis_anc_at store ht htb hi hy hY.1).2 hcX hcY
    exact h.imp
      (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi sub hX h hY)
      (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi sub hY h hX)
  have hchain : ∀ X ∈ AC.liveLockBlocks sp (tr.state y i).ac.locks
      (Node.frame (tr.state y i)) t ∪ {(Node.frame (tr.state y i)).F},
      ∀ Y ∈ AC.liveLockBlocks sp (tr.state y i).ac.locks
        (Node.frame (tr.state y i)) t ∪ {(Node.frame (tr.state y i)).F},
      Compatible (Node.frame (tr.state y i)).tree X Y :=
    fun X hX Y hY => compare (live X hX).1 (live Y hY).1 (live X hX).2 (live Y hY).2
  have dom := (AC.anc_getAnchor (A := (tr.state y i).ac) (t := t) hPhi
    (fun X hX Y hY => hchain X (Or.inl hX) Y (Or.inl hY))).2
  refine ⟨fun X hX => compare (live X hX).1 hRm.1 (live X hX).2 hcR, ?_⟩
  by_cases hRf : (Node.frame (tr.state y i)).Anc C (Node.frame (tr.state y i)).F
  · exact Or.inl (hRf.trans (dom _ (Or.inr rfl)))
  rcases record_label_or_lock_with run acRun hU store ht htb hi hy hk₀ h₀ hwrite hviable
      hRm hRf with hl | ⟨s, hO, hs⟩
  · exact Or.inl (dom C (Or.inl hl))
  · exact Or.inr ⟨(hviable i hk₀ le_rfl (absurd · (lt_irrefl i)) C s hO hRm.1).resolve_left hRf,
      s, hO, hs⟩

/-- The record's older-origin source is extended by the latest slot's honest votes,
for any family whose members are extended by later honest votes. -/
theorem record_sources_at_with
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {O : (goldilocksNode sp).Blk → Nat → Prop}
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) {k₀ : Nat} (hk₀ : k₀ ≤ i)
    (h₀ : Compose.RecordWriter (tr.projAC.upTo t) y sp.genesisRoot O O k₀)
    (hwrite : ∀ k, k₀ ≤ k → k < i → ∀ C s CV,
      AC.ResultAt tr.projAC y k s C CV ∨ AC.OptimisticLockAt tr.projAC y k s C CV → O C s)
    (hviable : ∀ k, k₀ ≤ k → k ≤ i → (k < i → ∃ ell, tr.projAC.CallAt y k ell) →
      ∀ C s, O C s → C ∈ (Node.frame (tr.state y k)).tree →
      (Node.frame (tr.state y k)).Anc C (Node.frame (tr.state y k)).F ∨
        C ∈ (Node.frame (tr.state y k)).viableTree (Node.frame (tr.state y k)).tree)
    (hcomp : ∀ C s C' s', O C s → O C' s' → Compatible (tr.HonestBlocksAt H) C C')
    (hrecord : ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧
      (C.root = sp.genesisRoot ∨ ∃ s, O C s))
    (hF : (tr.state y i).fg.F.root = sp.genesisRoot ∨
      ∃ C s, O C s ∧ Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F C)
    (hlocks : ∀ l ∈ (tr.state y i).ac.locks, l.LiveAt sp t → ∀ L ∈ (tr.state y i).fg.tree,
      L.root = l.block → L.root = sp.genesisRoot ∨ ∃ C s, O C s ∧ Anc (tr.HonestBlocksAt H) L C)
    (hvotes : ∀ C s, O C s → ∀ z q e, HVoteAt tr H z q e → tr.time q ≤ t →
      s < e.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e.msg C)
    {L : Nat} (hL : (L : Int) =
      (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2)
    {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed = some R) :
    (∀ X ∈ AC.liveLockBlocks sp (tr.state y i).ac.locks (Node.frame (tr.state y i)) t ∪
        {(Node.frame (tr.state y i)).F},
      Compatible (Node.frame (tr.state y i)).tree X R) ∧
    ((Node.frame (tr.state y i)).Anc R
        (AC.getAnchor sp (tr.state y i).ac (Node.frame (tr.state y i)) t) ∨
      (R ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree ∧
        ∀ z q e, HVoteAt tr H z q e → tr.time q ≤ t → e.msg.slot = L →
          AC.VoteExtends (tr.HonestBlocksAt H) e.msg R)) := by
  obtain ⟨hc, hs⟩ := record_sources_with run acRun hU store ht htb hi hy hk₀ h₀ hwrite hviable
    hcomp hrecord hF hlocks hR
  refine ⟨hc, hs.imp_right ?_⟩
  rintro ⟨hvi, s, hO, hs⟩
  refine ⟨hvi, fun z q e hv hqt hes => ?_⟩
  apply hvotes R s hO z q e hv hqt
  rw [hes]
  omega

/-- A record above the finalized floor is covered by a live lock or is an
origin older than the latest view. Only actual AC calls and bounded held-store
geometry are used, so the classification also applies to selected execution. -/
theorem record_label_or_lock_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hinv : SleepyInvariantUpTo tr H b)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : RecordAt tr y i R)
    (hRf : ¬ (Node.frame (tr.state y i)).Anc R (Node.frame (tr.state y i)).F) :
    R ∈ AC.liveLockBlocks sp (tr.state y i).ac.locks (Node.frame (tr.state y i)) t ∨
      ∃ s, OriginWithin tr H R s b ∧ (s : Int) <
        (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2 :=
  record_label_or_lock_with run acRun hU store ht htb hi hy (Nat.zero_le i)
    (Compose.recordWriter_zero (acRun.upTo ht).localRun (acRun.upTo ht).vstart hy _ _)
    (fun k _ hk C s CV h => originWithin_iff.2 ⟨y, k, CV, run.antitone (hi k hk) hy,
      (hi k hk).trans htb, h⟩)
    (fun k _ hk _ C s hO hC => hinv.viable y k t ht
      (fun q hq => hi q (by omega)) htb hy C s hO hC) hR hRf

/-- The sleepy invariant discharges both source arms of whole-record read
equality: live candidates compare with the record, and a record not below the
anchor is an older viable origin extended by every current-slot honest vote. -/
theorem record_sources_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hinv : SleepyInvariantUpTo tr H b)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {L : Nat} (hL : (L : Int) =
      (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2)
    {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed = some R) :
    (∀ X ∈ AC.liveLockBlocks sp (tr.state y i).ac.locks (Node.frame (tr.state y i)) t ∪
        {(Node.frame (tr.state y i)).F},
      Compatible (Node.frame (tr.state y i)).tree X R) ∧
    ((Node.frame (tr.state y i)).Anc R
        (AC.getAnchor sp (tr.state y i).ac (Node.frame (tr.state y i)) t) ∨
      (R ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree ∧
        ∀ z q e, HVoteAt tr H z q e → tr.time q ≤ t → e.msg.slot = L →
          AC.VoteExtends (tr.HonestBlocksAt H) e.msg R)) :=
  record_sources_at_with run acRun hU store ht htb hi hy (Nat.zero_le i)
    (Compose.recordWriter_zero (acRun.upTo ht).localRun (acRun.upTo ht).vstart hy _ _)
    (fun k _ hk C s CV h => originWithin_iff.2 ⟨y, k, CV, run.antitone (hi k hk) hy,
      (hi k hk).trans htb, h⟩)
    (fun k _ hk _ C s hO hC => hinv.viable y k t ht
      (fun q hq => hi q (by omega)) htb hy C s hO hC)
    hinv.origins_compatible (hinv.record y i t ht hi htb hy)
    (onOriginChainWithin_iff.1 (hinv.caches y i t ht hi htb hy).1)
    (fun l hl _ L hL hLr => by
      obtain ⟨L', hL', hr, hc⟩ := hinv.locks y i t ht hi htb hy l hl
      obtain rfl := hU.1 ⟨y, i, t, ht, hi, hy, hL⟩ ⟨y, i, t, ht, hi, hy, hL'⟩ (hLr.trans hr.symm)
      exact onOriginChainWithin_iff.1 hc)
    (fun C s hO z q e hv hqt hs => hinv.vote_extends C s hO z q e hv (hqt.trans htb) hs)
    hL hR

/-- Before a nonnegative latest label exists, no older origin can obstruct
the record's ancestry of the anchor. No committee or service premise is needed. -/
theorem record_below_anchor_of_latest_neg_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hinv : SleepyInvariantUpTo tr H b)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (hneg : (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2 < 0)
    {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed = some R) :
    (∀ X ∈ AC.liveLockBlocks sp (tr.state y i).ac.locks (Node.frame (tr.state y i)) t ∪
        {(Node.frame (tr.state y i)).F},
      Compatible (Node.frame (tr.state y i)).tree X R) ∧
      (Node.frame (tr.state y i)).Anc R
        (AC.getAnchor sp (tr.state y i).ac (Node.frame (tr.state y i)) t) := by
  obtain ⟨hc, hs⟩ := record_sources_with run acRun hU store ht htb hi hy (Nat.zero_le i)
    (Compose.recordWriter_zero (acRun.upTo ht).localRun (acRun.upTo ht).vstart hy _ _)
    (fun k _ hk C s CV h => originWithin_iff.2 ⟨y, k, CV, run.antitone (hi k hk) hy,
      (hi k hk).trans htb, h⟩)
    (fun k _ hk _ C s hO hC => hinv.viable y k t ht
      (fun q hq => hi q (by omega)) htb hy C s hO hC)
    hinv.origins_compatible (hinv.record y i t ht hi htb hy)
    (onOriginChainWithin_iff.1 (hinv.caches y i t ht hi htb hy).1)
    (fun l hl _ L hL hLr => by
      obtain ⟨L', hL', hr, hc⟩ := hinv.locks y i t ht hi htb hy l hl
      obtain rfl := hU.1 ⟨y, i, t, ht, hi, hy, hL⟩ ⟨y, i, t, ht, hi, hy, hL'⟩ (hLr.trans hr.symm)
      exact onOriginChainWithin_iff.1 hc) hR
  refine ⟨hc, hs.resolve_right ?_⟩
  rintro ⟨_, s, _, hs⟩
  omega

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
