module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ScheduledOwnProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Entry
import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Invariants

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation

private theorem foldl_prog {n : Nat} (s : FG.ChainState n) (atts : List (FG.Att n)) :
    s.prog ⊆ (atts.foldl FG.ChainState.processAtt s).prog ∧
    ∀ a ∈ atts, a.h = s.h → a.T = s.Th →
      a.val ∈ (atts.foldl FG.ChainState.processAtt s).prog := by
  have one (s : FG.ChainState n) (a : FG.Att n) :
      s.prog ⊆ (s.processAtt a).prog ∧
      (a.h = s.h → a.T = s.Th → a.val ∈ (s.processAtt a).prog) := by
    unfold FG.ChainState.processAtt
    cases a.fin <;> dsimp only <;> split_ifs <;> simp_all
  induction atts generalizing s with
  | nil => exact ⟨subset_rfl, by simp⟩
  | cons b atts ih =>
    have hb := one s b
    obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_processAtt_eq s [b]
    have hh : (s.processAtt b).h = s.h := by simpa using congrArg FG.ChainState.h he
    have hT : (s.processAtt b).Th = s.Th := by simpa using congrArg FG.ChainState.Th he
    have hi := ih (s.processAtt b)
    refine ⟨hb.1.trans hi.1, ?_⟩
    intro a ha hah haT
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hi.1 (hb.2 hah haT)
    · exact hi.2 a ha (hah.trans hh.symm) (haT.trans hT.symm)

private theorem step_prog {gp : FGParams} {s t : ChainState gp.n gp.registry.App}
    {B : FGBlock gp.n} (ht : stateTransition gp s B = some t)
    (hh : t.h = s.h) :
    t.prog = (countingState s B).prog := by
  obtain ⟨_, he⟩ := (stateTransition_eq_some gp).mp ht
  have hp := congrArg (fun x => x.toChainState) he
  change (heightEvents gp.toFGParams s.cfg (countingState s B)) = t.toChainState at hp
  obtain ⟨F, hF, hf, _⟩ := finalizedCountingState_eq s.cfg (countingState s B)
  have hm := (countingState_fields s B).1
  rcases heightEvents_cases gp.toFGParams s.cfg (countingState s B) with
      ⟨_, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, hc⟩
  · rw [hc, hf] at hp
    have h := congrArg FG.ChainState.h hp
    simp only [FG.ChainState.advance] at h
    omega
  · rw [hc, hf] at hp
    have h := congrArg FG.ChainState.h hp
    simp only [FG.ChainState.advance] at h
    omega
  · rw [hc, hf] at hp
    exact (congrArg FG.ChainState.prog hp).symm

private theorem replay_rows_prog {gp : FGParams} {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hr : replay gp c = some s) :
    ∀ B ∈ c, ∀ a ∈ B.atts, a.h < s.h ∨
      (a.h = s.h ∧ a.T = s.Th ∧ a.val ∈ s.prog) := by
  apply replay_induction gp (P := fun c s => ∀ B ∈ c, ∀ a ∈ B.atts,
    a.h < s.h ∨ (a.h = s.h ∧ a.T = s.Th ∧ a.val ∈ s.prog)) ?_ ?_ hr
  · simp
  · intro c s X t hc ih ht B hB a ha
    have hvalid := ((stateTransition_eq_some gp).mp ht).1.2
    have hheight := stateTransition_height gp ht
    have old : ∀ B ∈ c, ∀ a ∈ B.atts, a.h ≤ s.h := by
      intro B hB a ha
      rcases ih B hB a ha with h | ⟨h, _⟩ <;> omega
    have new : ∀ a ∈ X.atts, a.h ≤ s.h := by
      intro a ha
      rcases (hvalid a ha).2 with ⟨h, _⟩ | ⟨p, _, _, _, h⟩ <;> omega
    rcases hheight with hh | hh
    · have hp := foldl_prog { s.toChainState with s := X.slot } X.atts
      have hprog := step_prog ht hh
      have hTh := (stateTransition_entry gp ht).resolve_right (by omega)
      rcases List.mem_append.mp hB with hB | hB
      · rcases ih B hB a ha with h | ⟨hah, haT, hav⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨hah.trans hh.symm, haT.trans hTh.2.1.symm,
            hprog ▸ hp.1 hav⟩
      · obtain rfl := List.mem_singleton.mp hB
        rcases (hvalid a ha).2 with ⟨hah, haT⟩ | ⟨p, _, _, _, h⟩
        · exact Or.inr ⟨hah.trans hh.symm, haT.trans hTh.2.1.symm,
            hprog ▸ hp.2 a ha hah haT⟩
        · exact Or.inl (by omega)
    · left
      rcases List.mem_append.mp hB with hB | hB
      · have := old B hB a ha; omega
      · obtain rfl := List.mem_singleton.mp hB
        have := new a ha; omega

private theorem onBlock_pool_mono {sp : AC.ACParams} {R : Registry sp.n}
    {st next : Store sp.toParams (AC.Payload sp.n) R} {B : Blk sp}
    (ha : st.onBlock AsChainShape.encodeAC B = some next) :
    (∀ a ∈ st.atts, a ∈ next.atts) ∧ (∀ a ∈ B.fgPayload, a ∈ next.atts) := by
  obtain ⟨pr, t, _, _, _, _, _, rfl⟩ := Store.onBlock_eq_some ha
  have he := (Goldilocks.Store.updateFinality_spec
    { st.toStore with
      blocks := Function.update st.blocks B.root (some B),
      σ := Function.update st.σ B.root t.toChainState } t.toChainState).2.2.1
  constructor
  · intro a ha
    apply Goldilocks.Store.mem_addAtts (Or.inl ?_)
    rwa [he]
  · intro a ha
    exact Goldilocks.Store.mem_addAtts (Or.inr ha)

private theorem onChain_prog {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Store.Reachable encode acp₀ st) {H : NodeBlock P ACP} {a : FG.Att P.n}
    (ha : st.toStore.OnChain H a) (hah : a.h = (st.σ H.root).h) :
    a.val ∈ (st.σ H.root).prog := by
  obtain ⟨X, hX, hXH, ha⟩ := ha
  have hprefix : (st.chains X.root).IsPrefix (st.chains H.root) := by
    clear hah
    induction hXH with
    | refl => exact List.prefix_refl _
    | @tail Y Z hXY edge ih =>
      obtain ⟨pr, hp, _, hc, _⟩ := (Store.block_origin hs edge.2.1).resolve_left (by
        rintro ⟨rfl, _⟩; cases edge.2.2)
      have he := Option.some.inj (hp.symm.trans edge.2.2)
      rw [he] at hc
      rw [hc]
      exact ih.trans (List.prefix_append _ _)
  have hm : X ∈ st.chains X.root := by
    rcases (Store.chain_local hs hX).2.2.1 with ⟨_, rfl⟩ | he
    · cases ha
    · exact List.mem_of_getLast? he
  have hrow := replay_rows_prog (Store.chains_replay hs H.root)
    (Store.blockView encode X) (List.mem_map.mpr ⟨X, hprefix.subset hm, rfl⟩) a ha
  rcases hrow with hrow | ⟨_, _, hrow⟩
  · change a.h < (st.σ H.root).h at hrow
    omega
  · exact hrow

private theorem cutPost_pool_mono {sp : AC.ACParams} {R : Registry sp.n}
    (self : Fin sp.n) (time : Time)
    (st : NodeState (goldilocksNode sp) R) (c : Cut (goldilocksNode sp)) :
    ∀ a ∈ st.fg.atts, a ∈ (Node.cutPost AsChainShape.encodeAC self time st c).fg.atts := by
  intro a ha
  cases c with
  | ac l => rw [Node.cutPost_ac]; exact ha
  | fg l =>
    rw [Node.cutPost_fg_store]
    cases l with
    | block B acc =>
      cases acc with
      | false => exact ha
      | true =>
        cases h : st.fg.onBlock AsChainShape.encodeAC B with
        | none => simpa only [h, Option.getD_none] using ha
        | some next =>
          simp only [h, Option.getD_some]
          exact (onBlock_pool_mono h).1 a ha
    | attestation b => exact Goldilocks.Store.mem_onAttestation (Or.inl ha)
    | attest B signed => exact ha

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem native_pool_mono (y : Fin (Fintype.card V)) {i j : Nat} (hij : i ≤ j) :
    ∀ a ∈ ((nativeTrace S epochOf rho hn).state y i).fg.atts,
      a ∈ ((nativeTrace S epochOf rho hn).state y j).fg.atts := by
  induction hij with
  | refl => exact fun _ ha => ha
  | @step j hij ih =>
    intro a ha
    have ha := ih a ha
    rw [Trace.state]
    split
    · rename_i h
      obtain ⟨hy, hl⟩ := h
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hl
      rw [nativeTrace_post_cut S epochOf rho hn hc, hy]
      exact cutPost_pool_mono _ _ _ c a ha
    · exact ha

private theorem processed_native_pool {y : Fin (Fintype.card V)} {i k : Nat}
    {a : FG.Att (Fintype.card V)} (hik : i < k)
    (ha : (projectedTrace S epochOf rho hn).ProcessAttAt y i a) :
    a ∈ ((nativeTrace S epochOf rho hn).state y k).fg.atts := by
  apply native_pool_mono S epochOf rho hn y (Nat.succ_le_of_lt hik) a
  rcases ha with ha | ⟨B, hc, ha⟩
  · have hc := (projectedTrace_callAt S epochOf rho hn _ _ _).mp ha
    rw [Trace.state, ite_eq_left ⟨hc.1, by rw [hc.2]; simp⟩,
      nativeTrace_post_cut S epochOf rho hn hc.2, hc.1, Node.cutPost_fg_store]
    exact Goldilocks.Store.mem_onAttestation (Or.inr rfl)
  · have hc := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc
    obtain ⟨ie, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
    obtain ⟨next, haccept, _, _⟩ := timedMicroState_accept_next S epochOf rho hn e.node ie j _ B hg
    have ht := nativeTrace_at S epochOf rho hn he hg
    rw [Trace.state, ite_eq_left ⟨hc.1, by rw [hc.2]; simp⟩, hk, ht.2.2.2.2.2,
      timedMicroState_succ S epochOf rho hn e.node ie j hg, Node.cutPost_fg_store]
    simp only [haccept, Option.getD_some]
    exact (onBlock_pool_mono haccept).2 a ha

/-- Every previously processed matching row is carried by the actual own
proposal or already occurs on its parent's chain, independently of timeout age. -/
theorem own_proposal_placement {y : Fin (Fintype.card V)} {q k : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) y q k B) :
    ∃ H : Blk (S.params (pubOf E) hn), B.parent = some H.root ∧
      ∀ a, (∃ i < k, (projectedTrace S epochOf rho hn).ProcessAttAt y i a) →
        a.h = (((nativeTrace S epochOf rho hn).state y k).fg.σ H.root).h →
        a.T = (((nativeTrace S epochOf rho hn).state y k).fg.σ H.root).Th →
        a ∈ B.fgPayload ∨
          ((nativeTrace S epochOf rho hn).state y k).fg.toStore.OnChain H a := by
  classical
  obtain ⟨l, _, _, _, _, _, _, hfg, d, p, _, hb⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hpayload : B.fgPayload =
      ((projectedTrace S epochOf rho hn).state y k).fg.proposalAttestations d.head := by
    rw [hfg, hb]
    rfl
  have hparent : B.parent = some d.head.root := by rw [hb]; rfl
  rw [projectedTrace_state, project_eq] at hpayload
  refine ⟨d.head, hparent, ?_⟩
  intro a hi hah haT
  obtain ⟨i, hik, hi⟩ := hi
  have hpool := processed_native_pool S epochOf rho hn hik hi
  by_cases hon : ((nativeTrace S epochOf rho hn).state y k).fg.toStore.OnChain d.head a
  · exact Or.inr hon
  · left
    rw [hpayload]
    exact List.mem_filter.mpr ⟨hpool, decide_eq_true ⟨Or.inl ⟨hah, haT⟩, hon⟩⟩

private theorem native_accept_step {y : Fin (Fintype.card V)} {k : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    (hc : (projectedTrace S epochOf rho hn).CallAt y k (.fg (.block B true))) :
    ∃ next, (((nativeTrace S epochOf rho hn).state y k).fg).onBlock
      AsChainShape.encodeAC B = some next := by
  have hc := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
  obtain ⟨next, ha, _, _⟩ := timedMicroState_accept_next S epochOf rho hn e.node i j _ B hg
  rw [← hc.1, hnode, hk, nativeTrace_state_at S epochOf rho hn he
    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hg).1)]
  exact ⟨next, ha⟩

/-- Every previously processed current-entry row is included in the actual proposal
or counted in its parent's native replay. The successful step retains the full
installed pre-step configuration, independently of timeout maturity. -/
theorem own_proposal_complete {y : Fin (Fintype.card V)} {q k : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) y q k B) :
    let st := ((nativeTrace S epochOf rho hn).state y k).fg
    ∃ pr t, B.parent = some pr ∧
      replay { (S.params (pubOf E) hn).toParams.fg with
        registry := canonicalRegistry (Fintype.card V) epochOf }
        ((st.chains pr).map (Store.blockView AsChainShape.encodeAC)) =
          some (st.chainState pr) ∧
      stateTransition
        { (S.params (pubOf E) hn).toParams.fg with
          registry := canonicalRegistry (Fintype.card V) epochOf }
        (st.chainState pr) (Store.blockView AsChainShape.encodeAC B) = some t ∧
      ∀ a, (∃ i < k, (projectedTrace S epochOf rho hn).ProcessAttAt y i a) →
        a.h = (st.chainState pr).h → a.T = (st.chainState pr).Th →
        a ∈ B.fgPayload ∨ a.val ∈ (st.chainState pr).prog := by
  obtain ⟨H, hp, hrows⟩ := own_proposal_placement S epochOf rho hn ho
  have hcall := ((Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho).choose_spec.2.2.2.2.1
  obtain ⟨next, hnxt⟩ := native_accept_step S epochOf rho hn hcall
  obtain ⟨pr, t, hpar, _, _, _, hstep, _⟩ := Store.onBlock_eq_some hnxt
  have he := Option.some.inj (hpar.symm.trans hp)
  subst pr
  refine ⟨H.root, t, hp, Store.chains_replay
    (nativeTrace_store_reachable S epochOf rho hn y k) _, hstep, ?_⟩
  intro a hi hah haT
  exact (hrows a hi hah haT).imp_right fun hon =>
    onChain_prog (nativeTrace_store_reachable S epochOf rho hn y k) hon hah

end Consensus.Goldilocks.Dynasty

end
