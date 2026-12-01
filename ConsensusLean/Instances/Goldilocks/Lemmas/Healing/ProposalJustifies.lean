module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ConsumeCrossing
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live

public section

/-! # Goldilocks Healing: an honest proposal justifies its parent's entry

The chain step `FGParams.justify_of_target_chain` (`FGChain/Live`) at trace level.

* `justify_step'` (one held block): a block `X` on the parent `Pr`, and a set `S` of weight `≥ q`
  of validators, each with a target attestation (no timeout) for `Pr`'s entry `(h, T_h)` in `X`'s
  payload or on `Pr`'s chain, and with the finality pair `(h_j, J)` when `Pr`'s state has its
  previous height justified (pending there): `X`'s state justifies `(h, T_h)`, and at a height whose
  previous height is justified it finalizes `h_j`. An attestation on the chain has its bits in
  `σ[Pr]` (`Store.rows_counted`); one in the payload sets them in the counting (`Store.foldl_bits`);
  then `FGParams.justify_of_target_previousHeightNotJustified` or
  `FGParams.justify_of_target_previousHeightJustified`.
-/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload gbar)

section Chain

open _root_.Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)}
  {tr : FGTrace P ACP}

/-- **Justification at one block**: a held block `X` on the held parent `Pr`, and a
set `S` of weight `≥ q` of validators, each with a target attestation for `Pr`'s entry in `X`'s
payload or on `Pr`'s chain (with the finality pair `(h_j, J)` when `Pr`'s state has its previous
height justified and the pair is pending): `X`'s state justifies `Pr`'s entry, and at a height whose
previous height is justified it has `h_F = h_j`. By `FGParams.pred_pending_or_finalized`, used in
`FGParams.justify_of_target_chain`, a height whose previous height is justified has `(h_j, J)`
pending or `h_F = h_j`; in the second case the target quorum alone passes the loose-BJ gate. -/
theorem justify_step' (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H) {i : Nat}
    {X Pr : NodeBlock P ACP} (hX : X ∈ (tr.store y i).tree) (hPr : Pr ∈ (tr.store y i).tree)
    (hpar : X.parent = some Pr.root)
    (S : Finset (Fin P.n)) (hS : P.fg.q ≤ S.card)
    (hrow : ∀ v ∈ S, ∃ a : FG.Att P.n, a.val = v ∧ a.h = ((tr.store y i).σ Pr.root).h ∧
      a.T = ((tr.store y i).σ Pr.root).Th ∧ a.timeout = false ∧
      (((tr.store y i).σ Pr.root).previousHeightJustified →
        (((tr.store y i).σ Pr.root).hj, ((tr.store y i).σ Pr.root).J) ∈
          ((tr.store y i).σ Pr.root).pending →
        a.fin = some (((tr.store y i).σ Pr.root).hj, ((tr.store y i).σ Pr.root).J)) ∧
      (a ∈ X.fgPayload ∨ (tr.store y i).OnChain Pr a)) :
    ((tr.store y i).σ X.root).hj = ((tr.store y i).σ Pr.root).h ∧
      ((tr.store y i).σ X.root).J = ((tr.store y i).σ Pr.root).Th ∧
      (((tr.store y i).σ Pr.root).previousHeightJustified →
        ((tr.store y i).σ X.root).hF = ((tr.store y i).σ Pr.root).hj) := by
  classical
  set σ := (tr.store y i).σ Pr.root
  have hstep := step_σ hr hy hX hpar
  obtain ⟨bf, bt, brow⟩ := foldl_bits { σ with s := X.slot } X.fgPayload
  have credit : ∀ v ∈ S,
      v ∈ (X.fgPayload.foldl FG.ChainState.processAtt { σ with s := X.slot }).target ∧
      (σ.previousHeightJustified → (σ.hj, σ.J) ∈ σ.pending →
        v ∈ (X.fgPayload.foldl FG.ChainState.processAtt { σ with s := X.slot }).fin σ.hj) := by
    intro v hv
    obtain ⟨a, rfl, hah, haT, hto, hfin, hin | ⟨Z, -, hZ, haZ⟩⟩ := hrow v hv
    · obtain ⟨h1, h2⟩ := brow a hin hah haT
      exact ⟨h1 hto, fun hb hp => h2 _ (hfin hb hp) hp⟩
    · obtain ⟨h1, h2⟩ := (rows_counted hr hy i hPr Z hZ a haZ).2 hah haT
      exact ⟨bt (h1 hto), fun hb hp => bf _ (h2 _ (hfin hb hp) hp)⟩
  obtain ⟨c, -, -, -, hc⟩ :=
    chain_state_of_chain P ACP acp₀ _ (store_reachable hr hy i) Pr hPr
  exact P.fg.justify_of_target_chain hc hstep
    (hS.trans (Finset.card_le_card fun v hv => (credit v hv).1))
    fun hb hp => hS.trans (Finset.card_le_card fun v hv => (credit v hv).2 hb hp)

end Chain

section AnyAC

variable {P : Params} {A : NodeAC P} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {H : Set (Fin P.n)} {sg : A.Msg → Fin P.n} {tr : RunTrace A} {proposer : Nat → Fin P.n}
  {ini : Fin P.n → A.State}

/-- **The attestations of an honest proposal**, for any AC from starts `ini` at which it meets the
requirements: for an honest proposal `X` at the cut `kX` on the held parent `Pr`, the FG
projection is a local run, the store after the cut holds `X` and `Pr` with the same states, and
every attestation that the proposer processed before `kX` and that names `Pr`'s entry is in `X`'s
payload or on `Pr`'s chain. -/
theorem proposal_rows_placed_from (h : Node.LocalRun proposer dg H sg tr ini)
    (hq : ∀ y ∈ H, ({ A with initial := ini y } : NodeAC P).Requirements)
    (hroot : (P.genesisBlock A.genesisPayload).RootOk dg)
    (hnc : Compose.NoCollRun dg tr) {p : Fin P.n} (hp : p ∈ H) {kX : Nat}
    {X Pr : A.Blk} (hX : tr.ProposesAt p kX X) (hpar : X.parent = some Pr.root)
    (hPr : Pr ∈ (tr.state p kX).fg.tree) :
    FGLocalRun A.genesisPayload H (tr.HonestBlocks H) tr.projFG ∧
      X ∈ (tr.projFG.store p (kX + 1)).tree ∧ Pr ∈ (tr.projFG.store p (kX + 1)).tree ∧
      (tr.post kX).fg.σ X.root = (tr.projFG.store p (kX + 1)).σ X.root ∧
      (tr.state p kX).fg.σ Pr.root = (tr.projFG.store p (kX + 1)).σ Pr.root ∧
      ∀ att, (∃ k' < kX, tr.ProcessAttAt p k' att) →
        att.h = ((tr.state p kX).fg.σ Pr.root).h → att.T = ((tr.state p kX).fg.σ Pr.root).Th →
        att ∈ X.fgPayload ∨ (tr.projFG.store p (kX + 1)).OnChain Pr att := by
  classical
  have hU := Compose.honest_blocks_coherent h hnc
  obtain ⟨hacc, hXt, hpost⟩ := accept_of_proposesAt_from h hroot hnc hp (hq p hp) hX
  have hst : tr.projFG.store p (kX + 1) = (tr.state p (kX + 1)).fg := by
    change (tr.projFG.state p (kX + 1)).1 = _
    rw [Compose.projFG_state h hp]
  have hmono := Compose.tree_mono h hp (Nat.le_succ kX)
  have hPrU : Pr ∈ tr.HonestBlocks H := ⟨p, hp, kX, hPr⟩
  have hXU : X ∈ tr.HonestBlocks H := ⟨p, hp, kX + 1, hXt⟩
  -- `X` is `propose_block`'s block on `d.head`, with the pool before the tick
  rcases Compose.blockCall_cases h hp hacc with hg |
    ⟨j, x, fgDue, -, -, -, d, pay, -, hB, -, -, -, hfgj⟩
  · exact absurd (by simpa using (hg.2.1 0 (List.length_pos_iff.2 hg.1)).2.2.2.1) hX.1.2
  have hpay : X.fgPayload = (tr.state p kX).fg.proposalAttestations d.head := by
    rw [hfgj, hB]; rfl
  have hdroot : d.head.root = Pr.root := by
    have : X.parent = some d.head.root := by rw [hB]; rfl
    exact Option.some.inj (this.symm.trans hpar)
  -- `σ[Pr]` before the proposal cut
  have hσPr : (tr.state p kX).fg.σ Pr.root = (tr.state p (kX + 1)).fg.σ Pr.root := by
    obtain ⟨_, _, _, _, _, _, _, hsf, _⟩ :=
      Goldilocks.Store.onBlock_fields (h.cutLaw p hp kX _ hacc).2.1
    have hne : Pr.root ≠ X.root := fun he => by
      obtain rfl : Pr = X := hU.1 hPrU hXU he
      exact lt_irrefl _ (hU.2 _ hPrU _ hPrU hpar)
    rw [tr.state_succ_of_call hacc, hsf, Function.update_of_ne hne]
  refine ⟨Compose.fg_projection_from hq hroot h hnc, by rw [hst]; exact hXt,
    by rw [hst]; exact hmono hPr, by rw [hpost, hst], by rw [hst, hσPr],
    fun att ⟨k', hk', hproc⟩ hah haT => ?_⟩
  have hpool := processed_att_retained h hp hproc hk'
  rw [hst]
  by_cases hon : (tr.state p kX).fg.OnChain d.head att
  · right
    obtain ⟨Z, hZ, hZd, haZ⟩ := hon
    have hdt := mem_of_anc_right hZd hZ
    obtain rfl : d.head = Pr := hU.1 ⟨p, hp, kX, hdt⟩ hPrU hdroot
    exact ⟨Z, hmono hZ, hZd.mono hmono, haZ⟩
  · left
    rw [hpay]
    refine List.mem_filter.2 ⟨hpool, decide_eq_true ⟨Or.inl ⟨?_, ?_⟩, hon⟩⟩
    · rw [hdroot, hah]
    · rw [hdroot, haT]

end AnyAC

section Run

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- **The attestations of an honest proposal** (`proposal_rows_placed_from` at the Goldilocks
requirements from the run's starts). -/
theorem proposal_rows_placed {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {p : Fin sp.n} (hp : p ∈ H) {kX : Nat}
    {X Pr : AC.Blk sp.n (List (FG.Att sp.n))}
    (hX : tr.ProposesAt p kX X) (hpar : X.parent = some Pr.root)
    (hPr : Pr ∈ (tr.state p kX).fg.tree) :
    FGLocalRun (goldilocksNode sp).genesisPayload H (tr.HonestBlocks H) tr.projFG ∧
      X ∈ (tr.projFG.store p (kX + 1)).tree ∧ Pr ∈ (tr.projFG.store p (kX + 1)).tree ∧
      (tr.post kX).fg.σ X.root = (tr.projFG.store p (kX + 1)).σ X.root ∧
      (tr.state p kX).fg.σ Pr.root = (tr.projFG.store p (kX + 1)).σ Pr.root ∧
      ∀ att, (∃ k' < kX, tr.ProcessAttAt p k' att) →
        att.h = ((tr.state p kX).fg.σ Pr.root).h → att.T = ((tr.state p kX).fg.σ Pr.root).Th →
        att ∈ X.fgPayload ∨ (tr.projFG.store p (kX + 1)).OnChain Pr att :=
  proposal_rows_placed_from hrun.toLocalRun
    (fun y _ => Compose.requirements_from sp (hrun.vstart y)) hrun.genesis_root_ok hnc hp hX
    hpar hPr

end Run

end Consensus.Goldilocks.Healing

end
