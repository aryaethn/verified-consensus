module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordWrites
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance

public section

namespace Consensus.Goldilocks.Compose

open AC (ACParams Payload)

/-- The record history from a start cut `k₀`: if the record at `k₀` is the base root `r₀` or
written by an earlier result or optimistic lock (with its conditional lock retention), so is
every later record, using the candidate geometry only at calls from `k₀` on. -/
def RecordWriter {sp : ACParams} {FGP : Type} (tr : AC.GTrace sp FGP) (y : Fin sp.n) (r₀ : Nat)
    (OR O : AC.Blk sp.n FGP → Nat → Prop) (m : Nat) : Prop :=
  (tr.state y m).latestConfirmed = r₀ ∨
    ∃ k < m, ∃ ell, tr.CallAt y k ell ∧ ∃ C ∈ ell.frame.tree,
      C.root = (tr.state y m).latestConfirmed ∧
      ((∃ s CV, AC.ResultAt tr y k s C CV ∧ OR C s) ∨
        ((∃ CV, AC.OptimisticLockAt tr y k (sp.slot (tr.time k)) C CV) ∧
          O C (sp.slot (tr.time k)) ∧
          ((∀ j, k < j → j < m → ∀ ell', tr.CallAt y j ell' →
              sp.slot (tr.time j) ≤ sp.slot (tr.time k) + 1 ∧ C ∈ ell'.frame.tree) →
            ∃ e, sp.slot (tr.time k) + 2 ≤ e ∧
              (⟨C.root, sp.slot (tr.time k), true, e⟩ : AC.Lock) ∈ (tr.state y m).locks)))

theorem recordWriter_iff {sp : ACParams} {FGP : Type} {tr : AC.GTrace sp FGP} {y : Fin sp.n}
    {r₀ : Nat} {OR O : AC.Blk sp.n FGP → Nat → Prop} {m : Nat} :
    RecordWriter tr y r₀ OR O m ↔
      ((tr.state y m).latestConfirmed = r₀ ∨
        ∃ k < m, ∃ ell, tr.CallAt y k ell ∧ ∃ C ∈ ell.frame.tree,
          C.root = (tr.state y m).latestConfirmed ∧
          ((∃ s CV, AC.ResultAt tr y k s C CV ∧ OR C s) ∨
            ((∃ CV, AC.OptimisticLockAt tr y k (sp.slot (tr.time k)) C CV) ∧
              O C (sp.slot (tr.time k)) ∧
              ((∀ j, k < j → j < m → ∀ ell', tr.CallAt y j ell' →
                  sp.slot (tr.time j) ≤ sp.slot (tr.time k) + 1 ∧ C ∈ ell'.frame.tree) →
                ∃ e, sp.slot (tr.time k) + 2 ≤ e ∧
                  (⟨C.root, sp.slot (tr.time k), true, e⟩ : AC.Lock) ∈
                    (tr.state y m).locks)))) :=
  Iff.rfl

/-- The initial record is genesis. -/
theorem recordWriter_zero {sp : ACParams} {FGP : Type}
    {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n FGP)} {tr : AC.GTrace sp FGP}
    {ini : Fin sp.n → AC.ACState sp.n}
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {y : Fin sp.n} (hy : y ∈ H) (OR O : AC.Blk sp.n FGP → Nat → Prop) :
    RecordWriter tr y sp.genesisRoot OR O 0 := by
  left
  change (tr.init y).latestConfirmed = _
  rw [hr.init y hy]
  obtain ⟨_, h⟩ := AC.voteStart_iff.1 (hini y)
  rw [h]
  rfl

/-- Every record from a start cut on is the record at the start cut, or the root of a
block held in the frame of an actual earlier call from that cut on. -/
theorem record_root_from {sp : ACParams} {FGP : Type}
    {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n FGP)} {tr : AC.GTrace sp FGP}
    {ini : Fin sp.n → AC.ACState sp.n}
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {y : Fin sp.n} (hy : y ∈ H) {k₀ m : Nat} (hkm : k₀ ≤ m) :
    (tr.state y m).latestConfirmed = (tr.state y k₀).latestConfirmed ∨
      ∃ k, k₀ ≤ k ∧ k < m ∧ ∃ ell, tr.CallAt y k ell ∧ ∃ C ∈ ell.frame.tree,
        C.root = (tr.state y m).latestConfirmed := by
  induction m, hkm using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ m hk₀m ih =>
    by_cases hcall : ∃ ell, tr.CallAt y m ell
    swap
    · rw [tr.state_succ_of_not fun ell h => hcall ⟨ell, h⟩]
      exact ih.imp_right fun ⟨k, h₁, hk, ell, hc, C, hC, hCr⟩ =>
        ⟨k, h₁, hk.trans (Nat.lt_succ_self m), ell, hc, C, hC, hCr⟩
    obtain ⟨ell, hc⟩ := hcall
    rw [tr.state_succ_of_call hc]
    rcases recLock_iff.1 (call_reclock hr hini hy hc).2 with hsame | ⟨C, hC, hCr, -⟩
    · rw [hsame]
      exact ih.imp_right fun ⟨k, h₁, hk, ell, hc, C, hC, hCr⟩ =>
        ⟨k, h₁, hk.trans (Nat.lt_succ_self m), ell, hc, C, hC, hCr⟩
    · exact Or.inr ⟨m, hk₀m, Nat.lt_succ_self m, ell, hc, C, hC, hCr.symm⟩

/-- Record provenance from a start cut. Only actual AC execution and the candidate geometry
at calls in `[k₀, m)` are used, not the FG handler. -/
theorem record_writer_from {sp : ACParams} {FGP : Type}
    {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n FGP)} {tr : AC.GTrace sp FGP}
    {ini : Fin sp.n → AC.ACState sp.n}
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {y : Fin sp.n} (hy : y ∈ H) {r₀ : Nat} {OR O : AC.Blk sp.n FGP → Nat → Prop} {k₀ m : Nat}
    (hkm : k₀ ≤ m) (h₀ : RecordWriter tr y r₀ OR O k₀)
    (hOR : ∀ k, k₀ ≤ k → k < m → ∀ C s CV, AC.ResultAt tr y k s C CV → OR C s)
    (hOO : ∀ k, k₀ ≤ k → k < m → ∀ C s CV, AC.OptimisticLockAt tr y k s C CV → O C s)
    (hvi : ∀ k, k₀ ≤ k → k < m → ∀ ell, tr.CallAt y k ell → ∀ C ∈ ell.frame.tree, ∀ s,
      O C s → C ∈ ell.frame.viableTree ell.frame.tree ∨ ell.frame.Anc C ell.frame.F) :
    RecordWriter tr y r₀ OR O m := by
  induction m, hkm using Nat.le_induction with
  | base => exact h₀
  | succ m hk₀m ih =>
    have ih := ih (fun k h₁ hk => hOR k h₁ (by omega)) (fun k h₁ hk => hOO k h₁ (by omega))
      (fun k h₁ hk => hvi k h₁ (by omega))
    by_cases hcall : ∃ ell, tr.CallAt y m ell
    swap
    · rw [recordWriter_iff, tr.state_succ_of_not fun ell h => hcall ⟨ell, h⟩]
      refine ih.imp_right fun ⟨k, hkm, ell, hc, C, hC, hCr, h⟩ =>
        ⟨k, hkm.trans (Nat.lt_succ_self m), ell, hc, C, hC, hCr,
          h.imp_right fun ⟨hO, hOC, hL⟩ => ⟨hO, hOC, fun hcond => hL fun j h₁ h₂ =>
            hcond j h₁ (h₂.trans (Nat.lt_succ_self m))⟩⟩
    obtain ⟨ell, hc⟩ := hcall
    rw [recordWriter_iff, tr.state_succ_of_call hc]
    obtain ⟨hk, hrl⟩ := call_reclock hr hini hy hc
    have hPhi := (AC.frameIn_of_callAt hr hy hc).1
    have hcand : ∀ C ∈ ell.frame.tree, ∀ s, O C s →
        C ∈ ell.frame.viableTree ell.frame.tree ∨ ell.frame.Anc C ell.frame.F :=
      hvi m hk₀m (Nat.lt_succ_self m) ell hc
    rcases recLock_iff.1 hrl with hsame | ⟨C, hC, hCr, hres | ⟨⟨CV, hOm⟩, hl⟩⟩
    · rcases ih with hg | ⟨k, hkm, ellk, hck, C, hC, hCr, hR | ⟨hO, hOC, hL⟩⟩
      · exact Or.inl (hsame.trans hg)
      · exact Or.inr ⟨k, hkm.trans (Nat.lt_succ_self m), ellk, hck, C, hC,
          hCr.trans hsame.symm, Or.inl hR⟩
      · refine Or.inr ⟨k, hkm.trans (Nat.lt_succ_self m), ellk, hck, C, hC,
          hCr.trans hsame.symm, Or.inr ⟨hO, hOC, fun hcond => ?_⟩⟩
        obtain ⟨e, he, hl⟩ := hL fun j h₁ h₂ => hcond j h₁ (h₂.trans (Nat.lt_succ_self m))
        obtain ⟨hs1, hCm⟩ := hcond m hkm (Nat.lt_succ_self m) ell hc
        exact ⟨e, he, keepAll_iff.1 hk _ hl (keepOK_iff.2 ⟨hs1,
          le_trans hs1 (show _ ≤ e by omega), C, hCm, rfl, hcand C hCm _ hOC⟩)⟩
    · obtain ⟨s, CV, hres⟩ := hres
      exact Or.inr ⟨m, Nat.lt_succ_self m, ell, hc, C, hC, hCr.symm,
        Or.inl ⟨s, CV, hres, hOR m hk₀m (Nat.lt_succ_self m) C s CV hres⟩⟩
    · have hOC := hOO m hk₀m (Nat.lt_succ_self m) C _ CV hOm
      rw [AC.viableAncestor_self hPhi hC (hcand C hC _ hOC)] at hl
      exact Or.inr ⟨m, Nat.lt_succ_self m, ell, hc, C, hC, hCr.symm,
        Or.inr ⟨⟨CV, hOm⟩, hOC, fun _ => hl⟩⟩

/-- Record provenance and conditional fast-lock retention depend only on AC
execution and candidate geometry at its actual calls, not on the FG handler. -/
theorem record_writer_of_ac {sp : ACParams} {FGP : Type}
    {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n FGP)} {tr : AC.GTrace sp FGP}
    {ini : Fin sp.n → AC.ACState sp.n}
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {y : Fin sp.n} (hy : y ∈ H) {O : AC.Blk sp.n FGP → Nat → Prop} (m : Nat)
    (hOO : ∀ k < m, ∀ C s CV, AC.OptimisticLockAt tr y k s C CV → O C s)
    (hvi : ∀ k < m, ∀ ell, tr.CallAt y k ell → ∀ C ∈ ell.frame.tree, ∀ s, O C s →
      C ∈ ell.frame.viableTree ell.frame.tree ∨ ell.frame.Anc C ell.frame.F) :
    (tr.state y m).latestConfirmed = sp.genesisRoot ∨
      ∃ k < m, ∃ ell, tr.CallAt y k ell ∧ ∃ C ∈ ell.frame.tree,
        C.root = (tr.state y m).latestConfirmed ∧
        ((∃ s CV, AC.ResultAt tr y k s C CV) ∨
          ((∃ CV, AC.OptimisticLockAt tr y k (sp.slot (tr.time k)) C CV) ∧
            ((∀ j, k < j → j < m → ∀ ell', tr.CallAt y j ell' →
                sp.slot (tr.time j) ≤ sp.slot (tr.time k) + 1 ∧ C ∈ ell'.frame.tree) →
              ∃ e, sp.slot (tr.time k) + 2 ≤ e ∧
                (⟨C.root, sp.slot (tr.time k), true, e⟩ : AC.Lock) ∈
                  (tr.state y m).locks))) := by
  exact (record_writer_from hr hini hy (Nat.zero_le m)
    (recordWriter_zero hr hini hy (fun _ _ => True) O) (fun _ _ _ _ _ _ _ => trivial)
    (fun k _ hk => hOO k hk) (fun k _ hk => hvi k hk)).imp_right
      fun ⟨k, hk, ell, hc, C, hC, hCr, h⟩ => ⟨k, hk, ell, hc, C, hC, hCr,
        h.imp (fun ⟨s, CV, hR, _⟩ => ⟨s, CV, hR⟩) fun ⟨hO, _, hL⟩ => ⟨hO, hL⟩⟩

end Consensus.Goldilocks.Compose
end
