module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedEventLaws
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Cuts

public section

/-! # Stock supplier of selected event provenance -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- Stock handlers satisfy the primitive selected timing laws. -/
theorem stock_selectedEventLaws (hrun : Goldilocks.Growing.GoldilocksRun proposer dg H tr ini) :
    SelectedEventLaws tr H (tr.stockLabels proposer dg) where
  signing y d a hy hs := by
    obtain ⟨C, hc⟩ := hs
    obtain ⟨j, tag, hg, hjd, hdj⟩ := hrun.grouped y d _ hc hy
    have hk : (Node.exec proposer dg y (tr.state y j) (tr.time d) tag).2[d - j]? =
        some (.fg (.attest C (some a))) := by
      have hlen : d - j < (tr.stockLabels proposer dg y j (tr.time d) tag).length := by omega
      have h := (hg.2.1 (d - j) hlen).2.2.2.2
      rw [Nat.add_sub_cancel' hjd, hc.2] at h
      exact (List.getElem?_eq_some_iff).mpr ⟨hlen, Option.some.inj h.symm⟩
    have hmem : Cut.fg (.attest C (some a)) ∈
        (Node.exec proposer dg y (tr.state y j) (tr.time d) tag).2 :=
      List.mem_of_getElem? hk
    obtain ⟨x, htag⟩ := signed_only_in_ticks (A := goldilocksNode sp)
      proposer dg y (tr.state y j) (tr.time d) tag C a hmem
    subst tag
    refine ⟨j, x, true, ⟨hg, hjd, hdj⟩, ?_, ?_⟩
    · intro q hjq hqd ℓ hq m hm
      have hlen : q - j <
          (tr.stockLabels proposer dg y j (tr.time d) (.tick x true)).length := by omega
      have h := (hg.2.1 (q - j) hlen).2.2.2.2
      rw [Nat.add_sub_cancel' hjq, (projAC_callAt.mp hq).2] at h
      have hmem : Cut.ac ℓ ∈
          (Node.exec proposer dg y (tr.state y j) (tr.time d) (.tick x true)).2 := by
        exact (Option.some.inj h).symm ▸ List.getElem_mem hlen
      have he := event_of_mem_exec (A := goldilocksNode sp) proposer dg y (tr.state y j) (tr.time d)
        (.tick x true) (c := .ac ℓ) hmem
      simp only [hm, reduceCtorEq] at he
    · intro q hq ℓ hcall ht
      have hr := hrun.upTo (hrun.time_nonneg d)
      have hg' : (tr.upTo (tr.time d)).GroupAt proposer dg y j (tr.time d) (.tick x true) :=
        (RunTrace.upTo_groupAt hrun.time_mono).mpr ⟨le_rfl, hg⟩
      obtain ⟨ℓ', he, hr'⟩ := before_tick hr.toLocalRun hy ⟨x, true, hg'⟩
        ((Trace.upTo_callAt tr).mpr ⟨ht.le, projAC_callAt.mp hcall⟩) hq ht
      exact (congrArg (fun c : Cut (goldilocksNode sp) => match c with
        | .ac l => l.call = .restart
        | .fg _ => False) he).mpr hr'
  accepted y j t tag off W _ _ hcut := by
    obtain ⟨rfl, _⟩ | ⟨x, due, rfl, _, hp, _⟩ :=
      exec_block (A := goldilocksNode sp) proposer dg y (tr.state y j) t tag hcut
    · exact Or.inl rfl
    · exact Or.inr (by
        simpa only [ACParams.slotTime_eq, ACParams.ts, Int.cast_natCast] using hp.2.1)
  restart y j t tag off ℓ _ _ hcut hr := by
    have h := event_of_mem_exec (A := goldilocksNode sp) proposer dg y (tr.state y j) t tag
      (List.mem_of_getElem? hcut)
    simpa only [hr] using h

end Consensus.Goldilocks.Compose.Growing

end
