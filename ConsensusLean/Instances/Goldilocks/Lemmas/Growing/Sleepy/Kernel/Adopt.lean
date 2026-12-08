module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Prefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Later
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee

public section

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload)

/-- Resolved support from more honest voters than faulty committee members for a
block `P` above `Σ.F` makes the update's confirmation a block extending `P`. -/
theorem update_confirms_extended_at {sp : ACParams} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State} {b : Time}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {i s : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time i))
    (hu : AC.UpdateAt tr.projAC y i s ℓ) (hb : tr.time i ≤ b)
    {K : AC.CommitteeDict sp.n}
    (hFP : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F P)
    (hcount : (K.committee s ∩ (H (tr.time i))ᶜ).ncard <
      (VotersAt tr H s (tr.time i)).ncard)
    (hvot : AC.voters {v | v ∈ (tr.state y i).ac.pool s} ⊆
      VotersAt tr H s (tr.time i) ∪ (K.committee s ∩ (H (tr.time i))ᶜ))
    (hbatch : ∀ x ∈ VotersAt tr H s (tr.time i),
      ∃ v ∈ (tr.state y i).ac.pool s, v.val = x ∧ v.slot = s ∧
        AC.resolutionTime (tr.state y i).ac ℓ.frame v <
          AC.ETime.of (sp.ts s + 2 * sp.Δ) ∧
        ∃ Hd ∈ ℓ.frame.tree, Hd.root = v.head ∧ Anc (tr.HonestBlocksAt H) P Hd)
    (hone : ∀ x ∈ VotersAt tr H s (tr.time i),
      ∀ v ∈ (tr.state y i).ac.pool s, ∀ w ∈ (tr.state y i).ac.pool s,
        v.val = x → w.val = x → v = w) :
    ∃ D, AC.getConfirmation sp (tr.state y i).ac ℓ.frame s = some D ∧
      Anc (tr.HonestBlocksAt H) P D := by
  have hd := run.time_nonneg i
  have pre : ∀ k < i, tr.time k ≤ tr.time i := fun k hk => run.time_mono hk.le
  obtain ⟨c, hc, hcl⟩ := Option.bind_eq_some_iff.1 hu.1.2
  obtain rfl : c = .ac ℓ := by
    cases c with
    | ac ℓ' => cases hcl; rfl
    | fg _ => cases hcl
  obtain ⟨hfr, -, -, -⟩ := run.cutLaw y i (.ac ℓ) ⟨hu.1.1, hc⟩ hy
  have hΦ : FrameOK ℓ.frame := by
    rw [hfr]
    exact store.frameOK y i _ hd hb pre hy
  have hHB : ℓ.frame.tree ⊆ tr.HonestBlocksAt H := by
    rw [hfr]
    exact fun X hX => ⟨y, i, _, hd, pre, hy, hX.1⟩
  have hPt : P ∈ ℓ.frame.tree := by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt hcount).ne'
    obtain ⟨v, -, -, -, -, Hd, hHd, -, hPHd⟩ := hbatch x hx
    rw [hfr] at hHd ⊢
    have hPHd' := store.lift_anc y i _ hd hb pre hy P Hd hPHd hHd.1
    have hPfg : P ∈ (tr.state y i).fg.tree := by
      by_cases heq : P = Hd
      · exact heq ▸ hHd.1
      · exact (Goldilocks.Anc.mem hPHd' heq).1
    exact ⟨hPfg, store.lift_anc y i _ hd hb pre hy _ _ hFP hPfg⟩
  have hFPΦ : ℓ.frame.Anc ℓ.frame.F P := hΦ.rooted.2 P hPt
  set A := (tr.state y i).ac
  set Hv := VotersAt tr H s (tr.time i)
  set V : AC.View sp.n := ⟨{v | v ∈ A.pool s}, {v | v ∈ A.pool s ∧
    AC.resolutionTime A ℓ.frame v < AC.ETime.of (sp.ts s + 2 * sp.Δ)}⟩
  have hsupp : Hv ⊆ AC.supporters ℓ.frame V s P := by
    intro x hx
    obtain ⟨v, hv, hvx, hs, hres, Hd, hHd, hHdr, hPHd⟩ := hbatch x hx
    refine ⟨?_, v, ⟨hv, hres⟩, hvx, by exact_mod_cast hs, Hd, hHd, hHdr,
      ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hHB hPt hPHd hHd⟩
    rintro ⟨v', hv', w, hw, hne, hv'x, hwx⟩
    exact hne (hone x hx v' hv' w hw hv'x hwx)
  have hmaj : (AC.voters {v | v ∈ A.pool s}).ncard <
      2 * AC.confirmationScore sp A ℓ.frame s P := by
    have h1 := Set.ncard_le_ncard hvot (Set.toFinite _)
    have h2 := Set.ncard_union_le Hv (K.committee s ∩ (H (tr.time i))ᶜ)
    have h3 := Set.ncard_le_ncard hsupp (Set.toFinite _)
    change _ < 2 * (AC.supporters ℓ.frame V s P).ncard
    omega
  set S := {B | B ∈ ℓ.frame.tree ∧ ℓ.frame.Anc ℓ.frame.F B ∧
    (AC.voters {v | v ∈ A.pool s}).ncard < 2 * AC.confirmationScore sp A ℓ.frame s B}
  have hS : S ⊆ ℓ.frame.tree := fun X hX => hX.1
  have hcs : ∀ B, AC.confirmationScore sp A ℓ.frame s B =
      (AC.supporters ℓ.frame V s B).ncard := fun _ => rfl
  have hsub : V.support ⊆ V.votes := fun _ hv => hv.1
  have hch : ∀ B ∈ S, ∀ C ∈ S, Compatible ℓ.frame.tree B C := fun B hB C hC =>
    AC.majority_chain sp _ ℓ.frame V s B C hΦ hsub hB.1 hC.1 (hcs B ▸ hB.2.2)
      (hcs C ▸ hC.2.2)
  obtain ⟨D, hD⟩ := AC.exists_deepest hΦ hS ⟨P, hPt, hFPΦ, hmaj⟩
  exact ⟨D, hD, (AC.anc_deepest hΦ hS hch hD P ⟨hPt, hFPΦ, hmaj⟩).mono hHB⟩

/-- An unvetoed confirmation extending `P` leaves the record on a frame block
extending `P`. -/
theorem update_adopts_confirmation_at {sp : ACParams} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {P D : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {i s : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time i))
    (hu : AC.UpdateAt tr.projAC y i s ℓ)
    (hC : AC.getConfirmation sp (tr.state y i).ac ℓ.frame s = some D)
    (hv : ¬ AC.conflictsWithLock sp (tr.state y i).ac.locks ℓ.frame (tr.time i) D)
    (hPD : Anc (tr.HonestBlocksAt H) P D) :
    ∃ E ∈ ℓ.frame.tree, E.root = (tr.state y (i + 1)).ac.latestConfirmed ∧
      Anc (tr.HonestBlocksAt H) P E := by
  have pre : ∀ k < i, tr.time k ≤ tr.time i := fun k hk => run.time_mono hk.le
  obtain ⟨c, hc, hcl⟩ := Option.bind_eq_some_iff.1 hu.1.2
  obtain rfl : c = .ac ℓ := by
    cases c with
    | ac ℓ' => cases hcl; rfl
    | fg _ => cases hcl
  obtain ⟨hfr, hstep, -, -⟩ := run.cutLaw y i (.ac ℓ) ⟨hu.1.1, hc⟩ hy
  have hpost : tr.state y (i + 1) = tr.post i := by
    rw [Trace.state, ite_eq_left ⟨hu.1.1, by rw [hc]; exact Option.some_ne_none _⟩]
  have hHB : ℓ.frame.tree ⊆ tr.HonestBlocksAt H := by
    rw [hfr]
    exact fun X hX => ⟨y, i, _, run.time_nonneg i, pre, hy, hX.1⟩
  obtain ⟨-, hcall, ht, hj⟩ := hu
  rw [projAC_state_at run hy] at hj
  classical
  have hrec : (tr.state y (i + 1)).ac.latestConfirmed =
      if AC.AncR ℓ.frame D (tr.state y i).ac.latestConfirmed then
        (tr.state y i).ac.latestConfirmed else D.root := by
    rw [hpost, show (tr.post i).ac = _ from (congrArg Prod.fst hstep).symm, hcall]
    exact Compose.acOnTick_update_record y ht hj hC hv
  have hDt : D ∈ ℓ.frame.tree := (AC.deepest_mem hC).1.1
  split_ifs at hrec with hA
  · obtain ⟨R, hR, hRr, hDR⟩ := hA
    exact ⟨R, hR, hRr.trans hrec.symm, hPD.trans (Anc.mono hHB hDR)⟩
  · exact ⟨D, hDt, hrec.symm, hPD⟩

/-- Resolved support from more honest voters than faulty committee members makes
an update extend `P`. Execution adapters supply only the cut-local vote evidence;
the majority, deepest-result and record-update argument is shared. -/
theorem update_adopts_extended_at {sp : ACParams} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State} {b : Time}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {i s : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time i))
    (hu : AC.UpdateAt tr.projAC y i s ℓ) (hb : tr.time i ≤ b)
    {K : AC.CommitteeDict sp.n}
    (hFc : Compatible (tr.HonestBlocksAt H) P (tr.state y i).fg.F)
    (hcount : (K.committee s ∩ (H (tr.time i))ᶜ).ncard <
      (VotersAt tr H s (tr.time i)).ncard)
    (hvot : AC.voters {v | v ∈ (tr.state y i).ac.pool s} ⊆
      VotersAt tr H s (tr.time i) ∪ (K.committee s ∩ (H (tr.time i))ᶜ))
    (hbatch : ∀ x ∈ VotersAt tr H s (tr.time i),
      ∃ v ∈ (tr.state y i).ac.pool s, v.val = x ∧ v.slot = s ∧
        AC.resolutionTime (tr.state y i).ac ℓ.frame v <
          AC.ETime.of (sp.ts s + 2 * sp.Δ) ∧
        ∃ Hd ∈ ℓ.frame.tree, Hd.root = v.head ∧ Anc (tr.HonestBlocksAt H) P Hd)
    (hone : ∀ x ∈ VotersAt tr H s (tr.time i),
      ∀ v ∈ (tr.state y i).ac.pool s, ∀ w ∈ (tr.state y i).ac.pool s,
        v.val = x → w.val = x → v = w)
    (hnv : ∀ C, AC.getConfirmation sp (tr.state y i).ac ℓ.frame s = some C →
      ¬ AC.conflictsWithLock sp (tr.state y i).ac.locks ℓ.frame (tr.time i) C) :
    Anc (tr.HonestBlocksAt H) P (tr.state y (i + 1)).fg.F ∨
      ∃ E ∈ ℓ.frame.tree, E.root = (tr.state y (i + 1)).ac.latestConfirmed ∧
        Anc (tr.HonestBlocksAt H) P E := by
  rcases hFc with hPF | hFP
  · left
    obtain ⟨c, hc, hcl⟩ := Option.bind_eq_some_iff.1 hu.1.2
    obtain rfl : c = .ac ℓ := by
      cases c with
      | ac ℓ' => cases hcl; rfl
      | fg _ => cases hcl
    obtain ⟨-, -, hfg, -⟩ := run.cutLaw y i (.ac ℓ) ⟨hu.1.1, hc⟩ hy
    have hpost : tr.state y (i + 1) = tr.post i := by
      rw [Trace.state, ite_eq_left ⟨hu.1.1, by rw [hc]; exact Option.some_ne_none _⟩]
    rw [hpost, hfg]
    exact hPF
  obtain ⟨D, hC, hPD⟩ :=
    update_confirms_extended_at run hU store hy hu hb hFP hcount hvot hbatch hone
  exact Or.inr (update_adopts_confirmation_at run hy hu hC (hnv D hC) hPD)

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
