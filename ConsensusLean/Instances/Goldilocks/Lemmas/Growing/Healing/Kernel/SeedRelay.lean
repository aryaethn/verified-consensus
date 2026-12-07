module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Arith
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Historical frame transport for reset seeds

The source and recipient use their own honest prefixes. AC synchrony and
pre-GST catch-up suffice; no stock FG execution or reset record is required.
-/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {proposer : Nat → Fin sp.n} {ini : Fin sp.n → AC.ACState sp.n} {g b : Time}

/-- An honest acceptance reaches a later call above its finalization guard. -/
theorem reset_accept_frame_at
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (ht : ∀ q, 0 ≤ tr.time q) (hm : Monotone tr.time) (hH : Antitone H)
    (sync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) g b tr.projAC)
    (restart : ∀ y k, y ∈ H (tr.time k) → tr.time k ≤ b →
      tr.projAC.RestartAt y k → tr.time k ≤ sp.ts (sp.slot (AC.gbar g) + 1 : Nat))
    (catchUp : ∀ x q D, x ∈ H (tr.time q) → tr.projAC.AcceptAt x q D →
      tr.time q < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F D →
      ∃ k ≤ i, tr.projAC.AcceptAt y k D ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    {x y : Fin sp.n} {q j : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hx : x ∈ H (tr.time q)) (ha : tr.projAC.AcceptAt x q B)
    (hy : y ∈ H (tr.time j)) {ell : ACLabel (goldilocksNode sp)}
    (hcall : tr.projAC.CallAt y j ell) (hjb : tr.time j ≤ b)
    (hg : AC.gbar g + 2 * sp.Δ ≤ tr.time j)
    (hjoin : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) + sp.Δ ≤ tr.time j)
    (hq : tr.time q + sp.Δ ≤ tr.time j)
    (hF : Anc (tr.HonestBlocksAt H) ell.frame.F B) : B ∈ ell.frame.tree := by
  have hR := (hac.upTo (ht j)).localRun
  have hcall' := (Trace.upTo_callAt tr.projAC).mpr (And.intro le_rfl hcall)
  by_cases hnew : AC.gbar g ≤ tr.time q
  · have hd := Compose.ac_deadline_le_of_restarts (T := tr.projAC) (c := j)
      (fun k hkj hk => restart y k (hH (hm hkj) hy) ((hm hkj).trans hjb) hk) (tr.time q)
    have hdl : tr.projAC.deadline y j (tr.time q) ≤ tr.time j := by
      apply hd.trans
      change max (tr.time q) (sp.ts (sp.slot (AC.gbar g) + 1 : Nat)) + sp.Δ ≤ tr.time j
      rw [← max_add_add_right]
      exact max_le hq hjoin
    have hqb : tr.time q ≤ b := (by linarith [sp.toParams.hΔ] : tr.time q ≤ tr.time j).trans hjb
    obtain ⟨k, hkj, hak, _⟩ := sync.2 x q B hx ha ((AC.le_gbar g).trans hnew)
      hqb y j ell hy hcall hdl hF
    exact AC.mem_tree_of_acceptAtU sp hR.toU hy
      ((ACTrace.upTo_acceptAt).mpr ⟨hm hkj, hak⟩) hkj hcall' hF
  · obtain ⟨k, hkj, hak, _⟩ := catchUp x q B hx ha (not_le.mp hnew) y j ell hy hcall hg hF
    exact AC.mem_tree_of_acceptAtU sp hR.toU hy
      ((ACTrace.upTo_acceptAt).mpr ⟨hm hkj, hak⟩) hkj hcall' hF

/-- A historically held frame block reaches a later honest call. -/
theorem reset_frame_relay_at
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (ht : ∀ q, 0 ≤ tr.time q) (hm : Monotone tr.time) (hH : Antitone H)
    (sync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) g b tr.projAC)
    (restart : ∀ y k, y ∈ H (tr.time k) → tr.time k ≤ b →
      tr.projAC.RestartAt y k → tr.time k ≤ sp.ts (sp.slot (AC.gbar g) + 1 : Nat))
    (catchUp : ∀ x q D, x ∈ H (tr.time q) → tr.projAC.AcceptAt x q D →
      tr.time q < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F D →
      ∃ k ≤ i, tr.projAC.AcceptAt y k D ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    {x y : Fin sp.n} {q j : Nat} {ellx elly : ACLabel (goldilocksNode sp)}
    (hx : x ∈ H (tr.time q)) (hy : y ∈ H (tr.time j))
    (hcx : tr.projAC.CallAt x q ellx) (hcy : tr.projAC.CallAt y j elly)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ ellx.frame.tree)
    (hjb : tr.time j ≤ b) (hg : AC.gbar g + 2 * sp.Δ ≤ tr.time j)
    (hjoin : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) + sp.Δ ≤ tr.time j)
    (hq : tr.time q + sp.Δ ≤ tr.time j)
    (hF : Anc (tr.HonestBlocksAt H) elly.frame.F B) : B ∈ elly.frame.tree := by
  have hrq := (hac.upTo (ht q)).localRun
  have hrj := (hac.upTo (ht j)).localRun
  have hcx' := (Trace.upTo_callAt tr.projAC).mpr (And.intro le_rfl hcx)
  have hcy' := (Trace.upTo_callAt tr.projAC).mpr (And.intro le_rfl hcy)
  rcases Compose.frame_anc_acceptedU hrq.toU hx q ellx hcx' B hB B .refl with hgen | ⟨k, hk, ha⟩
  · obtain ⟨G, hGU, hGr, hGp⟩ := AC.genesis_mem_of_callU sp hrj.toU hy j elly hcy'
    obtain rfl : B = G := hac.localRun.coherent.1 ((AC.frameIn_of_callAt hrq hx hcx').2 hB)
      hGU (hgen.trans hGr.symm)
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).mp hF with he | ⟨c, _, hpar⟩
    · exact he ▸ (AC.frameIn_of_callAt hrj hy hcy').1.rooted.1
    · exact absurd (hpar.2.2.symm.trans hGp) (Option.some_ne_none _)
  · obtain ⟨hkq, ha⟩ := (ACTrace.upTo_acceptAt).mp ha
    exact reset_accept_frame_at hac ht hm hH sync restart catchUp (hH hkq hx) ha hy hcy
      hjb hg hjoin (by change tr.time k ≤ tr.time q at hkq; linarith) hF

/-- A fixed high origin written before a reset is held at every later guarded
honest call; the same transport serves stock and selected reset seeds. -/
theorem high_origin_held_at_call
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (ht : ∀ q, 0 ≤ tr.time q) (hm : Monotone tr.time) (hH : Antitone H)
    (sync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) g b tr.projAC)
    (restart : ∀ y k, y ∈ H (tr.time k) → tr.time k ≤ b →
      tr.projAC.RestartAt y k → tr.time k ≤ sp.ts (sp.slot (AC.gbar g) + 1 : Nat))
    (catchUp : ∀ x q D, x ∈ H (tr.time q) → tr.projAC.AcceptAt x q D →
      tr.time q < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F D →
      ∃ k ≤ i, tr.projAC.AcceptAt y k D ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    {a : Time} (hcut : Healing.cutZ sp.toParams g < a)
    {x : Fin sp.n} {r m : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x r m O) (hr : tr.time r ≤ a)
    {y : Fin sp.n} {j : Nat} {ell : ACLabel (goldilocksNode sp)}
    (hy : y ∈ H (tr.time j)) (hc : tr.projAC.CallAt y j ell)
    (haj : a + sp.Δ ≤ tr.time j) (hjb : tr.time j ≤ b)
    (hF : Anc (tr.HonestBlocksAt H) ell.frame.F O) : O ∈ ell.frame.tree := by
  have hx := hH (le_max_right _ _) ho.1
  obtain ⟨CV, ellx, D, hcx, hfl, hOD⟩ := ho.2.2.1
  obtain ⟨ellx', hcx', hD⟩ := Healing.fastLock_mem hfl
  obtain rfl : ellx = ellx' := Option.some.inj (hcx.2.symm.trans hcx'.2)
  have hΦ := (AC.frameIn_of_callAt (hac.upTo (ht r)).localRun hx
    ((Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hcx⟩)).1
  have hO : O ∈ ellx.frame.tree := by
    rw [hOD]
    exact (AC.viableAncestor_anc hΦ hD).1
  have hnext : AC.gbar g < sp.ts (sp.slot (AC.gbar g) + 1 : Nat) := by
    exact not_le.mp ((AC.ts_le_iff_le_slot sp (AC.gbar_nonneg g)
      ((sp.slot (AC.gbar g) + 1 : Nat) : Int)).not.mpr (by push_cast; omega))
  rw [Healing.cutZ_eq] at hcut
  have hΔ := sp.toParams.hΔ
  apply reset_frame_relay_at hac ht hm hH sync restart catchUp hx hy hcx hc hO hjb ?_ ?_
    (by linarith) hF
  · simp only [ACParams.ts] at hcut hnext
    push_cast at hcut hnext
    linarith
  · simp only [ACParams.ts] at hcut ⊢
    push_cast at hcut ⊢
    linarith

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
