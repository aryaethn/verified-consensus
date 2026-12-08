module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.S5Walk
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.S5Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Witnessed
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameKey
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.VoteFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Transfer
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Outage under growing faults: the restored votes

Inside lock safety's cut induction, at a vote of slot `q + 1 > r` at cut `k`, by a node honest
then, from `OutageLockInv D i` (`k ≤ i`) and receiver service from `b₁`:

* `viable_at_vote_of_lo_at` (G4 from today's rows, no longer on the INV path): under Lo, `P` is
  viable at the vote: the witness head is frozen (`honest_head_accepted_after_at`), and below the
  floor the `h_max` carrier's floor entry is above `P` with a source extended by a slot-`≤ q` vote
  (`rows_supported_at`), whose head is frozen and viable;
* `outage_s5_inner_at` (INV): root cover, or the batch walk in both Hi and Lo, with `P` viable at
  the vote by the witnessed G4 (`viable_at_vote_witnessed_at`; no G3′).
  For `q > r` the batch is every slot-`q` vote (each extends `P` by induction on the cut), counted
  at the voter's cut (`vote_extends_of_batch_at`, `faults_lt_voters`). For `q = r` the batch is the
  members of the holders `A₀` in the slot-`r` committee `K_r`: the voters honest at the vote's time
  `t_k ≤ t_r + 5Δ ≤ z` are members, classified at their cast (`holder_or_opponent`), the others are
  compromised by `z`, and `hopponentsK` counts the rest in `K_r`;
* `outage_s5_step_at` (lock safety's `hS5`) and `restored_votes_extend_at`. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **C1.1 (i) at a vote** (as `FrameGeometry.viable_of_frozen_witnesses`, the vote's node honest
at its cut): a block compatible with both caches and below a frozen viable block (or `fc_root`)
is in the vote's viable tree or below `fc_root`. -/
private theorem vote_viable_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {y : Fin sp.n} {k : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time k))
    (hc : AC.CastAt tr.projAC y k ℓ e) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hcache : Compatible (tr.HonestBlocksAt H) (tr.state y k).fg.F B ∧
      Compatible (tr.HonestBlocksAt H) (tr.state y k).fg.J B)
    (hK2 : (∃ D ∈ AC.voterBlockTree sp e.readPoint ℓ.frame e.msg.slot,
        Anc (tr.HonestBlocksAt H) B D ∧ (tr.state y k).fg.IsViable D) ∨
      Anc (tr.HonestBlocksAt H) B ℓ.frame.F) :
    B ∈ ℓ.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓ.frame e.msg.slot) ∨
      Anc (tr.HonestBlocksAt H) B ℓ.frame.F := by
  have hd := hrun.time_nonneg k
  have hr := (acRun_upTo hrun hnc hd).localRun
  have hcT : AC.CastAt (tr.projAC.upTo (tr.time k)) y k ℓ e := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hU := honestBlocksAt_coherent hrun hnc
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun hnc hy hc.1
  have hfr := frame_of_projAC_at hrun hy hc.1
  have hcomp : Compatible (tr.HonestBlocksAt H) ℓ.frame.F B := by
    rw [hfr]
    change Compatible _ (tr.state y k).fg.F B
    exact hcache.1
  rcases hK2 with ⟨D, hD, hBD, hvD⟩ | h
  · rcases hcomp with hfB | hBf
    · have hDt : D ∈ ℓ.frame.tree := hD.1
      have hFB := hfB
      have hBt := AC.frame_mem_of_between sp hU hΦ hΦU hDt hBD hFB
      have hΦBD := ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hBt hBD hDt
      have hΦfB := ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hΦ.rooted.1 hfB hBt
      refine Or.inl (Frame.mem_viableTree_iff.mpr ⟨
        AC.voterBlockTree_ancU hr.toU hrun.vstart hy hcT D hD B hΦBD,
        hΦfB, D, hD, ?_, hΦBD⟩)
      rw [hfr] at hDt ⊢
      exact ⟨hDt.1, hDt.2, hvD⟩
    · exact Or.inr hBf
  · exact Or.inr h

/-- A block held below a source's entry height is below the entry, in a static run. (As
`Compose/Sleepy/Frame.lean`'s private `below_entry`.) -/
private theorem below_entry {H₀ : Set (Fin sp.n)} {tr₀ : GoldilocksTrace sp}
    (hrun : Consensus.Goldilocks.GoldilocksRun proposer dg H₀ tr₀ ini) (hnc : NoCollRun dg tr₀)
    {y : Fin sp.n} (hy : y ∈ H₀) {i : Nat} {B Ds E : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB : B ∈ (tr₀.state y i).fg.tree) (hE : E ∈ (tr₀.state y i).fg.tree)
    (hD : IsHonestSource tr₀ H₀ Ds E.root) (hDB : Compatible (tr₀.HonestBlocks H₀) Ds B)
    (hlt : ((tr₀.state y i).fg.σ B.root).h < ((tr₀.state y i).fg.σ E.root).h) :
    (tr₀.state y i).fg.Anc B E := by
  have hU := (projFG_localRun hrun hnc).coherent
  obtain ⟨x, hx, k, -, -, hED, -, -⟩ := honest_source_entry hrun hnc hD ⟨y, hy, i, hE⟩ rfl
  have hEDU : Anc (tr₀.HonestBlocks H₀) E Ds := hED.mono (fg_tree_subset_honest hx k)
  have no : ¬ Anc (tr₀.HonestBlocks H₀) E B := fun h => by
    have := (honest_held_height hrun hnc hy (honest_held_anc hrun hnc hy h hB)).1
    omega
  rcases hDB with h | h
  · exact absurd (hEDU.trans h) no
  · rcases Anc.total hU h hEDU with h' | h'
    · exact honest_held_anc hrun hnc hy h' hE
    · exact absurd h' no

variable (D : OutageLockPremises tr H proposer dg ini)

/-- **G4**: at a Lo vote of slot `q + 1 ≥ r + 1` above `Σ.F`, by a node honest at its cut `i`,
with receiver service from `b₁`, a protected block `P` that a slot-`q` vote (of a node honest at
its cast) extends is viable at the vote. The witness head is frozen; below the floor
(`h_max − 1`, viable above `P` since `Σ.J ⪯ P` under Lo), the `h_max` carrier's floor entry is above
`P` and the head of a vote extending its source (`rows_supported_at`) is frozen and viable. The
store of `y` is read on the prefix through `t_i`. -/
theorem viable_at_vote_of_lo_at {i : Nat} (hinv : OutageLockInv D i) {y : Fin sp.n}
    (hy : y ∈ H (tr.time i)) (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) {q : Nat} (hs : e.msg.slot = q + 1) (hrq : D.r ≤ q)
    (hLo : ¬ HiAt tr H D.P y i)
    (hFP : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F D.P)
    (hw : ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = q ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P) :
    AC.ViableAtVote ℓ e (q + 1) D.P := by
  have hrun := D.hrun
  have hU := D.coherent
  have hd := hrun.time_nonneg i
  have hm := hrun.time_mono
  have ht : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => hm hk.le
  have hf := D.two_faults_lt_at hy ⟨_, projAC_callAt.1 hc.1⟩
  have hfr : ℓ.frame = Node.frame (tr.state y i) := frame_of_projAC_at hrun hy hc.1
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun D.hnc hy hc.1
  have hFℓ : ℓ.frame.F = (tr.state y i).fg.F := by rw [hfr]; rfl
  have hg : D.b₁ ≤ sp.ts q + sp.Δ := by
    have := ts_le_ts (sp := sp) hrq
    linarith only [this, D.hr.1]
  -- the head of a vote of a slot `≤ q` above `Σ.F` is frozen at `y`
  have frozen : ∀ x k e', HVoteAt tr H x k e' → e'.msg.slot ≤ q →
      ∀ Z, AC.VoteExtends (tr.HonestBlocksAt H) e'.msg Z →
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F Z →
      ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (q + 1),
        Anc (tr.HonestBlocksAt H) Z W := by
    intro x k e' hv hs' Z ⟨Hd, hHd, hHdr, hZHd⟩ hFZ
    have hFHd : Anc (tr.HonestBlocksAt H) ℓ.frame.F Hd := hFℓ ▸ hFZ.trans hZHd
    exact ⟨Hd, accepted_voter_tree_at hrun D.hnc hy hc hs hHd
      (honest_head_accepted_after_at hrun D.hnc hS hg hy hc hs hv hs' hHd hHdr hFHd) hFHd, hZHd⟩
  have hvt : ∀ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (q + 1),
      W ∈ (tr.state y i).fg.tree := by
    intro W hW
    have := hW.1
    rw [hfr] at this
    exact this.1
  -- the store of `y` on the prefix through `t_i`
  have hr := hrun.upTo hd
  have hnc' := D.hnc.upTo (tr.time i)
  have hsub := upTo_subset hrun hd
  have hst := Trace.upTo_state tr y ht
  have toU : ∀ {A W : AC.Blk sp.n (List (FG.Att sp.n))}, W ∈ (tr.state y i).fg.tree →
      Anc (tr.HonestBlocksAt H) A W →
      Anc ((tr.upTo (tr.time i)).HonestBlocks (H (tr.time i))) A W := fun hW h =>
    RunTrace.anc_upTo_of_right hrun.toLocalRun D.hnc hd ⟨y, hy, i, by rw [hst]; exact hW⟩ h
  -- (K2): a frozen viable block above `P`
  have hK2 : ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame e.msg.slot,
      Anc (tr.HonestBlocksAt H) D.P W ∧ (tr.state y i).fg.IsViable W := by
    rw [hs]
    have hR := reachable_at hrun hd hy ht
    have hjm : (tr.state y i).fg.hj < (tr.state y i).fg.hmax := by
      have h := Healing.hj_lt_hmax (hrun.upTo hd) hy i
      rwa [Trace.upTo_state tr y ht] at h
    have hJP := J_anc_of_lo_at D hinv le_rfl hd ht hy hLo
    -- under Lo (`Σ.J ⪯ P`), a held block above `P` is viable once it is at height `h_max − 1`
    have viab : ∀ {W}, W ∈ (tr.state y i).fg.tree → Anc (tr.HonestBlocksAt H) D.P W →
        (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ W.root).h →
        (tr.state y i).fg.IsViable W := by
      intro W hWt hPW hh
      by_cases h1 : (tr.state y i).fg.hmax ≤ ((tr.state y i).fg.σ W.root).h
      · exact Or.inl h1
      by_cases h2 : (tr.state y i).fg.hj + 1 < (tr.state y i).fg.hmax
      · exact Or.inr ⟨by omega, Or.inl h2⟩
      · exact Or.inr ⟨by omega, Or.inr (held_anc_at hrun D.hnc hd hy ht (hJP.trans hPW) hWt)⟩
    obtain ⟨x, k, e', hv, hs', hext⟩ := hw
    obtain ⟨Hx, hHx, hPHx⟩ := frozen x k e' hv hs'.le D.P hext hFP
    have hHxt := hvt Hx hHx
    by_cases hle : (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ Hx.root).h
    · exact ⟨Hx, hHx, hPHx, viab hHxt hPHx hle⟩
    -- below `h_max − 1`: the floor entry of an `h_max` carrier is above `P`
    obtain ⟨-, -, -, -, -, ⟨X, hX, hXh⟩, -⟩ := Store.cache_invariants _ _ _ _ hR
    have hHx1 : 1 ≤ ((tr.state y i).fg.σ Hx.root).h := by
      have h := (honest_held_chain hr hy (i := i) (by rw [hst]; exact hHxt)).1
      rwa [hst] at h
    have hPHx' := held_anc_at hrun D.hnc hd hy ht hPHx hHxt
    have hPt : D.P ∈ (tr.state y i).fg.tree := by
      by_cases he : D.P = Hx
      · exact he ▸ hHxt
      · exact (Anc.mem hPHx' he).1
    have hPh : ((tr.state y i).fg.σ D.P.root).h ≤ ((tr.state y i).fg.σ Hx.root).h := by
      have h := (honest_held_height hr hnc' hy (i := i) (by rw [hst]; exact hPHx')).1
      rwa [hst] at h
    have hsrc := ((rows_supported_at D hinv hy hc hs).by_ hrun).upTo_held ht
    obtain ⟨E, hEt, -, hEh, -, Ds, ⟨⟨hDsP, x', k', e'', hv', hs'', hext'⟩, hDsU⟩, hDs⟩ :=
      frame_crossing_source_before hr hnc' hf hy (i := i) hsrc (by rw [hst]; exact hX)
        (j := (tr.state y i).fg.hmax - 1) (by omega) (by rw [hst]; omega)
    have hPU : D.P ∈ (tr.upTo (tr.time i)).HonestBlocks (H (tr.time i)) :=
      ⟨y, hy, i, by rw [hst]; exact hPt⟩
    have hEh' := hEh
    rw [hst] at hEh'
    have hPE := below_entry hr hnc' hy (by rw [hst]; exact hPt) hEt hDs
      (compatible_upTo hrun D.hnc hd hDsU hPU hDsP) (by rw [hst]; omega)
    obtain ⟨z, hz, kz, -, -, hEDs, -, -⟩ := honest_source_entry hr hnc' hDs
      (fg_tree_subset_honest hy i hEt) rfl
    have hEDsU : Anc ((tr.upTo (tr.time i)).HonestBlocks (H (tr.time i))) E Ds :=
      Anc.mono (fg_tree_subset_honest hz kz) hEDs
    have hPDs : Anc ((tr.upTo (tr.time i)).HonestBlocks (H (tr.time i))) D.P Ds :=
      (Anc.mono (fg_tree_subset_honest hy i) hPE).trans hEDsU
    obtain ⟨W, hW, hDsW⟩ := frozen x' k' e'' hv' hs'' Ds hext' (hFP.trans (Anc.mono hsub hPDs))
    have hWt := hvt W hW
    have hEW := honest_held_anc hr hnc' hy (hEDsU.trans (toU hWt hDsW))
      (by rw [hst]; exact hWt)
    have hWh := (honest_held_height hr hnc' hy hEW).1
    rw [hst] at hWh
    have hPW := (Anc.mono hsub hPDs).trans hDsW
    exact ⟨W, hW, hPW, viab hWt hPW (by omega)⟩
  rcases vote_viable_at hrun D.hnc hy hc (B := D.P) (hinv.caches_at_cut le_rfl hy)
      (Or.inl hK2) with h | h
  · rw [hs] at h
    exact Or.inl h
  · right
    have hFP' : Anc (tr.HonestBlocksAt H) ℓ.frame.F D.P := hFℓ ▸ hFP
    have hPt := AC.frame_mem_of_between sp hU hΦ hΦU hΦ.rooted.1 h hFP'
    exact ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hPt h hΦ.rooted.1

/-- The invariant at the cuts before `i` holds at the cuts before every `k ≤ i`. -/
theorem OutageLockInv.mono {i k : Nat} (h : OutageLockInv D i) (hk : k ≤ i) :
    OutageLockInv D k where
  toOutageVoteInv := h.toOutageVoteInv.mono hk
  results y k' hk' := h.results y k' (by omega)
  locks y k' t hk' := h.locks y k' t (by omega)
  sources y k' hk' := h.sources y k' (by omega)
  caches y k' t hk' := h.caches y k' t (by omega)
  viable y k' t hk' := h.viable y k' t (by omega)
  protPrev x hx c ℓ hu hb k' hck hk' := h.protPrev x hx c ℓ hu hb k' hck (by omega)
  protCover x hx c ℓ hu hb k' hck hk' := h.protCover x hx c ℓ hu hb k' hck (by omega)

/-- **INV, the inner cut induction**: from the invariant at the cuts before `i` and receiver
service from `b₁`, every vote at a cut `≤ i` of a slot after `r`, by a node honest at its cut,
extends `P`. Root cover, or the batch walk in Hi and Lo alike, with the witnessed G4
(`viable_at_vote_witnessed_at`). For `q > r` the slot-`q` votes all
extend `P` by induction and are counted at the voter's cut; for `q = r` the holders `A₀` is counted
against `(H z)ᶜ ∪ W` at `z ≥ t_k`. -/
theorem outage_s5_inner_at
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    (i : Nat) (hinv : OutageLockInv D i) :
    ∀ k ≤ i, ∀ y e, HVoteAt tr H y k e → D.r < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P := by
  have hrun := D.hrun
  have hU := D.coherent
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hki y e hv hrs
  obtain ⟨q, hs⟩ : ∃ q, e.msg.slot = q + 1 := ⟨e.msg.slot - 1, by omega⟩
  have hrq : D.r ≤ q := by omega
  have hinvk := hinv.mono D hki
  obtain ⟨hy, ℓ, hc⟩ := hVoteAt_iff.1 hv
  have hcast : AC.CastAt tr.projAC y k ℓ e := hc
  have hd := hrun.time_nonneg k
  have hcallk : tr.IsCall y k := ⟨_, projAC_callAt.1 hcast.1⟩
  have hsl := (castAt_spec_at hrun D.hnc hy hcast).2.1
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun D.hnc hy hcast.1
  have hfr : ℓ.frame = Node.frame (tr.state y k) := frame_of_projAC_at hrun hy hcast.1
  have hFℓ : ℓ.frame.F = (tr.state y k).fg.F := by rw [hfr]; rfl
  have hL := readPoint_liveLockBlocks_compatible_at D hinvk hy hcast
    (show 0 < sp.slot (tr.time k) by rw [← hsl]; omega) .refl
  obtain ⟨htk1, htk'⟩ := cast_time_at hrun D.hnc hy hcast
  rw [hs] at htk1 htk'
  have hts := AC.ts_succ (sp := sp) q
  have hg : D.b₁ ≤ sp.ts q + sp.Δ := by
    have := ts_le_ts (sp := sp) hrq
    linarith only [this, D.hr.1]
  -- root cover
  by_cases hPF : Anc (tr.HonestBlocksAt H) D.P (tr.state y k).fg.F
  · obtain ⟨⟨Hd, hHd, hHdr, -⟩, -⟩ := cast_head_fcRoot_at hrun D.hnc hy hcast
    exact ⟨Hd, hΦU hHd, hHdr, hPF.trans (hFℓ ▸ Anc.mono hΦU (hΦ.rooted.2 Hd hHd))⟩
  have hFP : Anc (tr.HonestBlocksAt H) (tr.state y k).fg.F D.P :=
    ((hinvk.caches_at_cut le_rfl hy).1).resolve_right hPF
  -- Hi or Lo: a carried batch extending `P`, viable at the vote by the witnessed G4
  have hcarry : ∀ SX : Set (Fin sp.n), (∀ x ∈ SX, ∀ j e', HVoteAt tr H x j e' →
      e'.msg.slot = q → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P) →
      AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y k e q
        {v | ∃ x ∈ SX, ∃ j e', HVoteAt tr H x j e' ∧ e'.msg = v ∧ v.slot = q} := by
    intro SX hall
    refine carryAt_after_at hrun D.hnc (hS y) hg hy hcast hs fun v hv' => ?_
    obtain ⟨x, hx, j, e', hve, rfl, hvs⟩ := hv'
    obtain ⟨Hd, hHd, hHdr, hPHd⟩ := hall x hx j e' hve hvs
    exact ⟨x, j, e', hve, rfl, hvs, Hd, hHd, hHdr, hFℓ ▸ hFP.trans hPHd⟩
  have hviab : (∃ x j e', HVoteAt tr H x j e' ∧ e'.msg.slot = q ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P) → AC.ViableAtVote ℓ e (q + 1) D.P :=
    fun ⟨x, j, e', hve, hvs, hext⟩ => viable_at_vote_witnessed_at D hinvk hy (hS y) hcast hs hrq
      hFP (Or.inr ⟨x, j, e', hve, hvs.le, hext⟩)
  rcases hrq.lt_or_eq with hrq' | rfl
  · -- `q > r`: every earlier slot-`q` vote extends `P` (induction), counted at the voter's cut
    have hall : ∀ x j e', j < k → HVoteAt tr H x j e' → e'.msg.slot = q →
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P := fun x j e' hjk hve hvs =>
      ih j hjk (by omega) x e' hve (by omega)
    have hBK := D.hBK (tr.time k) ⟨y, k, hy, hcallk, le_rfl⟩
    have hcount := faults_lt_voters hrun D.hnc D.facts hBK (s := q) (d := tr.time k)
      (Nat.zero_le _) (by linarith only [htk1, hts, hΔ]) le_rfl
      (by linarith only [htk', hts, hΔ])
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt hcount).ne'
    obtain ⟨-, j, e', hve, hvs⟩ := votersAt_iff.1 hx
    have hjk := (vote_cut_lt hrun D.hnc hve hvs htk1).2
    exact vote_extends_of_batch_at hrun D.hnc D.facts hBK (Nat.zero_le _) hy hcast hs le_rfl
      (hviab ⟨x, j, e', hve, hvs, hall x j e' hjk hve hvs⟩) hall
      (by
        have h := hcarry Set.univ fun x _ j e' hve hvs =>
          hall x j e' (vote_cut_lt hrun D.hnc hve hvs htk1).2 hve hvs
        simpa only [Set.mem_univ, true_and] using h)
      hL
  · -- `q = r`: the members of `A₀` in `K_r` cast and extend `P`; the other casters honest at
    -- `t_k` are members, look-back opponents or compromised by `z ≥ t_k`
    have hσ := D.hσ
    have hrk := D.hrk
    have hrK := ts_le_ts (sp := sp) hrk.2
    have hkz : tr.time k ≤ D.z := D.hzc _
      (by linarith only [htk', hts, hrK, hΔ]) ⟨y, k, hy, hcallk, le_rfl⟩
    have hA₀k : D.K.committee D.r ∩ D.A₀ ⊆ H (tr.time k) := fun x hx =>
      hrun.antitone hkz (D.hA₀ hx.2)
    have hall : ∀ x ∈ D.K.committee D.r ∩ D.A₀, ∀ j e', HVoteAt tr H x j e' →
        e'.msg.slot = D.r → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P :=
      fun x hx j e' hve hvs =>
        hinvk.votes x j (vote_cut_lt hrun D.hnc hve hvs htk1).2 e' hve (by omega) (by omega)
          (Or.inr hx.2)
    have hcallr : ∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧
        sp.ts D.r + sp.Δ ≤ tr.time i :=
      ⟨y, k, hy, hcallk, by linarith only [htk1, hts, hΔ]⟩
    have hco := D.hopponentsK D.r (by omega) hrk.2 (honestCall_mono hcallr (by linarith only [hΔ]))
    have hSXv : ∀ x ∈ D.K.committee D.r ∩ D.A₀, ∃ j e', HVoteAt tr H x j e' ∧
        e'.msg.slot = D.r := by
      intro x hx
      obtain ⟨haw, hjn⟩ := OutageVoteInv.holder_ready_at D hx.2 hrk.1 hrk.2 hcallr
      have hxr : x ∈ H (sp.ts D.r + sp.Δ) := hrun.antitone
        (D.hzc _ (by linarith only [hrK, hΔ]) hcallr) (D.hA₀ hx.2)
      obtain ⟨j, e', hve, hvs, -⟩ := vote_of_awake_joined_at hrun D.hnc hxr
        (mayVote_of_committee D.facts.hGate (ts_add_delta_nonneg _) hxr hx.1) haw hjn
      exact ⟨j, e', hve, hvs⟩
    have hW : ∀ x j e', HVoteAt tr H x j e' → x ∈ H (tr.time k) → e'.msg.slot = D.r →
        x ∈ D.K.committee D.r ∩ (D.A₀ ∪ ((H D.z)ᶜ ∪ D.W)) := by
      intro x j e' hve _ hvs
      -- a caster honest at its cast is a member: the gate permits its vote
      obtain ⟨hxj, ℓ', hc'⟩ := hVoteAt_iff.1 hve
      have hxK : x ∈ D.K.committee e'.msg.slot :=
        (D.facts.hGate (tr.time j) (hrun.time_nonneg j) x hxj j
          (fun _ hk => hrun.time_mono hk.le) _).1 (mayVote_of_castAt_at hrun D.hnc hxj hc')
      rw [hvs] at hxK
      refine ⟨hxK, ?_⟩
      obtain ⟨hts', -⟩ := hve.ts_le_cast hrun D.hnc
      rw [hvs] at hts'
      have hjr := ts_le_ts (sp := sp) (show D.j₀ + 1 ≤ D.r by omega)
      have hj₁ := AC.ts_succ (sp := sp) D.j₀
      have hjk := (vote_cut_lt hrun D.hnc hve hvs htk1).2
      rcases D.holder_or_opponent hve (by linarith only [D.ha, hts', hjr, hj₁, hΔ])
          ((hrun.time_mono hjk.le).trans hkz) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hWc : D.K.committee D.r ∩ (H (tr.time k))ᶜ ⊆
        D.K.committee D.r ∩ (D.A₀ ∪ ((H D.z)ᶜ ∪ D.W)) := fun x hx =>
      ⟨hx.1, Or.inr (Or.inl fun hxz => hx.2 (hrun.antitone hkz hxz))⟩
    have hcount : (D.K.committee D.r ∩ (D.A₀ ∪ ((H D.z)ᶜ ∪ D.W))).ncard <
        2 * (D.K.committee D.r ∩ D.A₀).ncard := by
      rw [Set.inter_union_distrib_left]
      have := Set.ncard_union_le (D.K.committee D.r ∩ D.A₀)
        (D.K.committee D.r ∩ ((H D.z)ᶜ ∪ D.W))
      omega
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt hco).ne'
    obtain ⟨j, e', hve, hvs⟩ := hSXv x hx
    exact vote_extends_of_counted_batch_at hrun D.hnc (D.facts.committeeTAt hrun D.hnc) hy hcast
      hs (hviab ⟨x, j, e', hve, hvs, hall x hx j e' hve hvs⟩) hA₀k hSXv hall hW hWc hcount
      (hcarry (D.K.committee D.r ∩ D.A₀) hall) hL

/-- **Lock safety's `hS5`**: compatibility past the lock lifetime, from the inner induction at
the cast cut. -/
theorem outage_s5_step_at
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC) :
    OutageS5StepAt D := by
  rw [outageS5StepAt_iff]
  intro i hinv y e hv hs
  have hrk := D.hrk
  exact (outage_s5_inner_at D hS i hinv i le_rfl y e hv (by omega)).voteCompat

/-- **INV at all cuts**: every vote of a slot after `r`, by a node honest at its cut, extends
`P`. -/
theorem restored_votes_extend_at
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    (hinv : ∀ i, OutageLockInv D i) :
    ∀ y k e, HVoteAt tr H y k e → D.r < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P :=
  fun y k e hv hs => outage_s5_inner_at D hS k (hinv k) k le_rfl y e hv hs

end Consensus.Goldilocks.Compose.Growing

end
