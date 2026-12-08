module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.S5Walk
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.S5Carry
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.G4
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Embed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.VoteFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Outage under growing faults: the witnessed frame argument in the outage run

The witnessed G4 (`Witnessed/G4`) instantiated at a restored vote of the outage run, with the
stores of the run read as witnessed stores (`KStore.ofStore`: today's rules, `K = Σ.T`,
`wReachable_ofStore`). The three bridges:

* **universe** (`witnessedRead_at`): `U = tr.HonestBlocksAt H` (built from trees), honesty and the
  fault bound at `t_i`, cuts `≤ i`. Here every `K` is a tree, so `occurrence` is the coherence of
  `U`. With Stage A's `K` in the trace, `occurrence` (no root shared by distinct blocks of `U` and
  of the honest `K`s) is the bridge Stage A must prove; the rest of this file reads only trees,
  frames and the AC.
* **source support** (`rows_sourced_witnessed_at`): `rows_supported_signed_at` (the finalized
  fallback and the optimistic-slot exclusion included), with the signer, cut, height and entry of
  the same signing; the supported heads are the honest blocks with the head of a vote of slot
  `≤ q` by a node honest at its cast (`SupportedHeads`).
* **frozen domain** (`frozenDomain_at`): `voterBlockTree` at the vote's read point (not the
  fallback vote domain); `sub` and `down` from the frame projection and `voterBlockTree_ancU`;
  `heads` from timed receiver service for each head (`honest_head_accepted_after_at`,
  `accepted_voter_tree_at`).

`viable_at_vote_witnessed_at` is G4 as `ViableAtVote.inl`: under Hi, or under Lo with a supported
head above `P`. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- The supported heads of a restored vote of slot `q + 1`: the honest blocks with the head of a
vote of slot `≤ q` by a node honest at its cast. -/
def SupportedHeads (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (q : Nat) :
    Set (AC.Blk sp.n (List (FG.Att sp.n))) :=
  {W | W ∈ tr.HonestBlocksAt H ∧
    ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot ≤ q ∧ W.root = e'.msg.head}

theorem mem_supportedHeads {q : Nat} {W : AC.Blk sp.n (List (FG.Att sp.n))} :
    W ∈ SupportedHeads tr H q ↔ W ∈ tr.HonestBlocksAt H ∧
      ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot ≤ q ∧ W.root = e'.msg.head := Iff.rfl

/-- **The universe bridge.** The stores of the run up to cut `i`, read as witnessed stores, with
honesty at `t_i` and `U = tr.HonestBlocksAt H`. -/
theorem witnessedRead_at (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (i : Nat) :
    KStore.WitnessedRead (goldilocksNode sp).genesisPayload
      (fun x k => KStore.ofStore (tr.state x k).fg) (H (tr.time i)) i (tr.HonestBlocksAt H) := by
  have hm := hrun.time_mono
  have hd := hrun.time_nonneg i
  have hU := honestBlocksAt_coherent hrun hnc
  have hsub : ∀ x ∈ H (tr.time i), ∀ k ≤ i,
      (KStore.ofStore (tr.state x k).fg).tree ⊆ tr.HonestBlocksAt H :=
    fun x hx k hk B hB => ⟨x, k, tr.time i, hd, fun k' hk' => hm (by omega), hx, hB⟩
  have hK : KStore.HonestKept (fun x k => KStore.ofStore (tr.state x k).fg) (H (tr.time i)) i ⊆
      tr.HonestBlocksAt H := by
    intro B hB
    obtain ⟨x, hx, k, hk, hBK⟩ := KStore.mem_honestKept.1 hB
    rw [KStore.ofStore_keptSet] at hBK
    exact hsub x hx k hk hBK
  refine ⟨fun x hx k hk => KStore.wReachable_ofStore
      (Healing.Growing.fg_reachable_at hrun hd (fun k' hk' => hm (by omega)) hx),
    hsub, hU, fun B hB => (honestAt_genesis_anc hrun hB).2, fun B hB C hC he => ?_⟩
  have hB' : B ∈ tr.HonestBlocksAt H := hB.elim id fun h => hK h
  have hC' : C ∈ tr.HonestBlocksAt H := hC.elim id fun h => hK h
  exact hU.1 hB' hC' he

variable (D : OutageLockPremises tr H proposer dg ini)

/-- **The source bridge.** At a restored vote of slot `q + 1` by `y` honest at its cut `i`, the
rows of `y`'s tree by validators honest at `t_i` have signing records whose sources are supported
(`rows_supported_signed_at`). -/
theorem rows_sourced_witnessed_at {i : Nat} (hinv : OutageLockInv D i) {y : Fin sp.n}
    (hy : y ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ℓ e) {q : Nat}
    (hs : e.msg.slot = q + 1) :
    KStore.HonestRowsSourcedW (fun x k => KStore.ofStore (tr.state x k).fg) (H (tr.time i)) i
      (KStore.SupportedSource (tr.HonestBlocksAt H) D.P (SupportedHeads tr H q)) y i := by
  refine KStore.honestRowsSourcedW_iff.2 fun X hX a ha hav => ?_
  obtain ⟨src, ⟨hcomp, x, k, e', hv, hs', Hd, hHd, hHdr, hsHd⟩, k₀, hk₀, hst, hT, hh⟩ :=
    rows_supported_signed_at D hinv hy hc hs X hX a ha hav
  exact ⟨src, KStore.supportedSource_iff.2 ⟨hcomp, Hd, ⟨hHd, x, k, e', hv, hs', hHdr⟩, hsHd⟩,
    KStore.rowSource_iff.2 ⟨k₀, hk₀, hst, hT, hh⟩⟩

/-- **The frozen-domain bridge.** At a vote of slot `q + 1 ≥ r + 1` by `y` honest at its cut `i`,
with receiver service from `b₁`, the voter block tree at the vote's read point is a frozen domain
for the supported heads. -/
theorem frozenDomain_at {i : Nat} {y : Fin sp.n} (hy : y ∈ H (tr.time i))
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) {q : Nat} (hs : e.msg.slot = q + 1) (hrq : D.r ≤ q) :
    KStore.FrozenDomain (fun x k => KStore.ofStore (tr.state x k).fg) (tr.HonestBlocksAt H) y i
      (SupportedHeads tr H q) (AC.voterBlockTree sp e.readPoint ℓ.frame (q + 1)) := by
  have hrun := D.hrun
  have hd := hrun.time_nonneg i
  have hr := (acRun_upTo hrun D.hnc hd).localRun
  have hcT : AC.CastAt (tr.projAC.upTo (tr.time i)) y i ℓ e := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hfr : ℓ.frame = Node.frame (tr.state y i) := frame_of_projAC_at hrun hy hc.1
  have hg : D.b₁ ≤ sp.ts q + sp.Δ := by
    have := ts_le_ts (sp := sp) hrq
    linarith only [this, D.hr.1]
  refine ⟨fun W hW => ?_, fun W hW B hB hBW => ?_, fun W hW hFW => ?_⟩
  · have := hW.1
    rw [hfr] at this
    exact this
  · have hBW' : (Node.frame (tr.state y i)).Anc B W := Anc.restrict hB.2 hBW
    rw [← hfr] at hBW'
    rw [← hs] at hW ⊢
    exact AC.voterBlockTree_ancU hr.toU hrun.vstart hy hcT W hW B hBW'
  · obtain ⟨hWU, x, k, e', hv, hs', hWr⟩ := hW
    have hFW' : Anc (tr.HonestBlocksAt H) ℓ.frame.F W := by
      rw [hfr]
      exact hFW
    exact accepted_voter_tree_at hrun D.hnc hy hc hs hWU
      (honest_head_accepted_after_at hrun D.hnc hS hg hy hc hs hv hs' hWU hWr hFW') hFW'

/-- **G4 under the witnessed frame argument, in the outage run** (`ViableAtVote.inl`): at a vote
of slot `q + 1 ≥ r + 1` above `Σ.F` by `y` honest at its cut `i`, with receiver service from `b₁`,
`P` is in the viable tree of the voter block tree under Hi, and under Lo when a vote of slot
`≤ q` of a node honest at its cast extends `P`. -/
theorem viable_at_vote_witnessed_at {i : Nat} (hinv : OutageLockInv D i) {y : Fin sp.n}
    (hy : y ∈ H (tr.time i))
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) {q : Nat} (hs : e.msg.slot = q + 1) (hrq : D.r ≤ q)
    (hFP : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F D.P)
    (hcase : HiAt tr H D.P y i ∨ ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot ≤ q ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P) :
    AC.ViableAtVote ℓ e (q + 1) D.P := by
  have hrun := D.hrun
  have hU := D.coherent
  have hw := witnessedRead_at hrun D.hnc i
  have hf := D.two_faults_lt_at hy ⟨_, projAC_callAt.1 hc.1⟩
  have hsrc := rows_sourced_witnessed_at D hinv hy hc hs
  have hFz := frozenDomain_at D hy hS hc hs hrq
  have hfr : ℓ.frame = Node.frame (tr.state y i) := frame_of_projAC_at hrun hy hc.1
  have hres : D.P ∈ (KStore.ofStore (tr.state y i).fg).toFrame.viableTree
      (AC.voterBlockTree sp e.readPoint ℓ.frame (q + 1)) := by
    by_cases hHi : HiAt tr H D.P y i
    · obtain ⟨hPJ, hJP⟩ := hiAt_iff.1 hHi
      exact KStore.viable_in_frozen_of_hi hw hy le_rfl hFz hFP hf hsrc
        ⟨hPJ, fun he => hJP (by rw [he])⟩
    · obtain ⟨x, k, e', hv, hs', Hd, hHd, hHdr, hPHd⟩ := hcase.resolve_left hHi
      refine KStore.viable_in_frozen_of_lo hw hy le_rfl hFz hFP hf hsrc (fun ⟨hPJ, hne⟩ => ?_)
        ⟨Hd, ⟨hHd, x, k, e', hv, hs', hHdr⟩, hPHd⟩
      refine hHi (hiAt_iff.2 ⟨hPJ, fun hr => hne ?_⟩)
      have hJU : (tr.state y i).fg.J ∈ tr.HonestBlocksAt H :=
        (hw.tree_sub y hy i le_rfl) (KStore.treeCaches (hw.reachable y hy i le_rfl)).J_mem
      have hPU : D.P ∈ tr.HonestBlocksAt H := by
        by_cases he : D.P = (tr.state y i).fg.J
        · exact he ▸ hJU
        · exact (Anc.mem hPJ he).1
      exact hU.1 hPU hJU hr.symm
  left
  have key : ∀ S, D.P ∈ (Node.frame (tr.state y i)).viableTree S →
      D.P ∈ ℓ.frame.viableTree S := fun S h => hfr ▸ h
  exact key _ hres

end Consensus.Goldilocks.Compose.Growing

end
