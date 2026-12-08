module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ScheduledOwnProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroProposer
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockOrigin
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.AcceptanceUnique
import ConsensusLean.Lemmas.Model.Protection

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

include hn

omit [DecidableEq V] in
private theorem duty_release_candidate (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    {key : Fin (Fintype.card V)} {s : Nat} {hd : Header Info}
    {cs : List (Wire (Fintype.card V) S.vote)}
    (ho : Model.Obj.mk (.signed key (.proposer s)) (.item hd) cs ∈
      (rho.dutyStep v nd d).2) :
    ∃ r hr, d = .propose r hr ∧ rho.ownKey v ∈ rho.sel (.proposer r) ∧
      Model.Obj.mk (.signed key (.proposer s)) (.item hd) cs ∈
        rho.signedCandidate v (.propose r hr)
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            (.propose r hr)).2 := by
  rw [rho.dutyStep_eq] at ho
  split at ho
  · rename_i hsel
    have hc := Model.releaseAll_subset _ _ _ _ _ ho
    obtain ⟨r, hr, he⟩ := signedCandidate_item_duty S epochOf rho hn v nd d _ hc key s hd cs rfl
    subst d
    exact ⟨r, hr, rfl, hsel, hc⟩
  · cases ho

omit [DecidableEq V] in
private theorem duties_release_candidate (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    {key : Fin (Fintype.card V)} {s : Nat} {hd : Header Info}
    {cs : List (Wire (Fintype.card V) S.vote)}
    (ho : Model.Obj.mk (.signed key (.proposer s)) (.item hd) cs ∈
      (rho.runDuties v nd ds).2) :
    ∃ pre post r hr, ds = pre ++ .propose r hr :: post ∧
      rho.ownKey v ∈ rho.sel (.proposer r) ∧
      Model.Obj.mk (.signed key (.proposer s)) (.item hd) cs ∈
        rho.signedCandidate v (.propose r hr)
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
            (rho.runDuties v nd pre).1.st (.propose r hr)).2 := by
  induction ds generalizing nd with
  | nil => rw [rho.runDuties_nil] at ho; cases ho
  | cons d ds ih =>
    rw [rho.runDuties_cons] at ho
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨r, hr, rfl, hsel, hc⟩ := duty_release_candidate S epochOf rho hn v nd d ho
      exact ⟨[], ds, r, hr, rfl, hsel, hc⟩
    · obtain ⟨pre, post, r, hr, hd, hsel, hc⟩ := ih _ ho
      refine ⟨d :: pre, post, r, hr, ?_, hsel, ?_⟩
      · rw [hd]; rfl
      · simpa only [rho.runDuties_cons] using hc

private theorem scheduled_candidate_origin
    {v : V} {i : Nat} {t : Time} {key : Fin (Fintype.card V)} {s : Nat}
    {hd : Header Info} {cs : List (Wire (Fintype.card V) S.vote)}
    (ht : 0 ≤ t)
    (ho : Model.Obj.mk (.signed key (.proposer s)) (.item hd) cs ∈
      (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties
            t)).2) :
    ∃ hs : 0 < hd.pos, t = (S.params (pubOf E) hn).ts hd.pos ∧
      rho.ownKey v ∈ rho.sel (.proposer hd.pos) ∧
      Model.Obj.mk (.signed key (.proposer s)) (.item hd) cs ∈
        rho.signedCandidate v (.propose hd.pos hs)
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
            (proposalPrefix S epochOf rho v i t).st (.propose hd.pos hs)).2 := by
  obtain ⟨pre, post, r, hr, hds, hsel, hc⟩ :=
    duties_release_candidate S epochOf rho hn v _ _ ho
  obtain ⟨hpre, htime⟩ := scheduled_proposal_prefix_unique S epochOf hn t ht pre post r hr hds
  rw [hpre, ← proposalPrefix_eq S epochOf rho v i t] at hc
  rw [proposal_candidates S epochOf rho hn _ _ r hr hsel] at hc
  obtain ⟨q, hq, heq⟩ := Option.mem_map.mp (Option.mem_toList.mp hc)
  have hpos : r = hd.pos := congrArg Header.pos
    (Model.Msg.item.inj (congrArg Model.Obj.msg heq))
  subst r
  refine ⟨hr, htime, hsel, ?_⟩
  rw [proposal_candidates S epochOf rho hn _ _ hd.pos hr hsel]
  exact Option.mem_toList.mpr (Option.mem_map.mpr ⟨q, hq, heq⟩)

private theorem scheduled_candidate_returns {v : V} {i s : Nat} (hs : 0 < s)
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    {o : Wire (Fintype.card V) S.vote}
    (ho : o ∈ rho.signedCandidate v (.propose s hs)
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
        (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st
        (.propose s hs)).2) :
    ∃ d p, ((goldilocksNode (S.params (pubOf E) hn)).proposal
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node.ac
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame
      ((S.params (pubOf E) hn).ts s)).2 = some (d, p) := by
  rw [proposal_candidates S epochOf rho hn _ _ s hs hsel] at ho
  unfold NodeAsChainShape.propose at ho
  dsimp only [AsChainShape.adapter] at ho
  rw [proposalPrefix_now S epochOf rho hn] at ho
  split at ho
  · simp only [Option.map_none, Option.toList_none] at ho
    cases ho
  · rename_i d p hp
    exact ⟨d, p, hp⟩

private theorem accepted_proposer_released (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true)))
    (hh : rho.key B.proposer ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k)) :
    ∃ i t, rho.SendsAt (rho.key B.proposer) i t ∧
      blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt i := by
  obtain ⟨v, i, hi, ht, ho⟩ := nativeTrace_block_in_view S epochOf rho hn hv hc
  have hs : rho.signerOf (blockObj (S.params (pubOf E) hn) B) =
      some (rho.key B.proposer) := by
    simp only [Model.Run.signerOf, blockObj_eq, Model.Obj.signer?, Model.Obj.auth,
      Option.map_some]
  obtain ⟨j, _, t, hj, ho⟩ := rho.signed_seen_released hv hi (rho.viewIdx_closure ho)
    (ht.symm ▸ hh) hs
  exact ⟨j, t, hj, ho⟩

/-- An accepted block whose proposer is still honest has an actual scheduled
proposal source, regardless of the accepting receiver. -/
theorem accepted_proposal_origin (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true)))
    (hh : rho.key B.proposer ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k)) :
    ∃ i, rho.events[i]? = some (.tick (rho.key B.proposer) ((S.params (pubOf E) hn).ts B.slot)) ∧
      rho.ownKey (rho.key B.proposer) ∈ rho.sel (.proposer B.slot) ∧
      ∃ d p, ((goldilocksNode (S.params (pubOf E) hn)).proposal
        ((proposalPrefix S epochOf rho (rho.key B.proposer) i
          ((S.params (pubOf E) hn).ts B.slot)).st.1 hn).node.ac
        ((proposalPrefix S epochOf rho (rho.key B.proposer) i
          ((S.params (pubOf E) hn).ts B.slot)).st.1 hn).fg.toStore.toFrame
        ((S.params (pubOf E) hn).ts B.slot)).2 = some (d, p) ∧ 0 < B.slot := by
  obtain ⟨i, t, hi, ho⟩ := accepted_proposer_released S epochOf rho hn hv hc hh
  obtain ⟨he, hpos, htime, hfold⟩ := released_proposal_tick S epochOf rho hn hv hi ho
    (by rw [blockObj_eq]; rfl) (by rw [blockObj_eq]; rfl)
  have hpos' : 0 < B.slot := hpos
  have htime' : t = (S.params (pubOf E) hn).ts B.slot := htime
  have ht : 0 ≤ t := by
    rw [htime']
    exact le_trans (Int.natCast_nonneg B.slot)
      (Goldilocks.Simulation.le_slotTime (S.params (pubOf E) hn).toParams B.slot)
  rw [blockObj_eq] at hfold
  obtain ⟨hs, _, hsel, hcan⟩ := scheduled_candidate_origin S epochOf rho hn ht hfold
  change rho.ownKey (rho.key B.proposer) ∈ rho.sel (.proposer B.slot) at hsel
  rw [htime'] at he hcan
  obtain ⟨d, p, hret⟩ := scheduled_candidate_returns S epochOf rho hn hs hsel hcan
  exact ⟨i, he, hsel, d, p, hret, hpos'⟩

private theorem accepted_own_origin (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true)))
    (hp : B.proposer = y)
    (hh : rho.key y ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k)) :
    ∃ i, rho.events[i]? = some (.tick (rho.key y) ((S.params (pubOf E) hn).ts B.slot)) ∧
      rho.ownKey (rho.key y) ∈ rho.sel (.proposer B.slot) ∧
      ∃ d p, ((goldilocksNode (S.params (pubOf E) hn)).proposal
        ((proposalPrefix S epochOf rho (rho.key y) i
          ((S.params (pubOf E) hn).ts B.slot)).st.1 hn).node.ac
        ((proposalPrefix S epochOf rho (rho.key y) i
          ((S.params (pubOf E) hn).ts B.slot)).st.1 hn).fg.toStore.toFrame
        ((S.params (pubOf E) hn).ts B.slot)).2 = some (d, p) ∧ 0 < B.slot := by
  simpa only [hp] using accepted_proposal_origin S epochOf rho hn hv hc (hp ▸ hh)

omit [DecidableEq V] in
private theorem rooted_wire_eq {B C : Blk (S.params (pubOf E) hn)}
    (hb : B.parent ≠ none) (hc : C.parent ≠ none)
    (hbr : B.root = taggedRoot S.genesisRoot (rho.hash (headerOf (S.params (pubOf E) hn) B)))
    (hcr : C.root = taggedRoot S.genesisRoot (rho.hash (headerOf (S.params (pubOf E) hn) C)))
    (he : blockObj (S.params (pubOf E) hn) (binding := S.vote) B =
      blockObj (S.params (pubOf E) hn) C) : B = C := by
  have hh : headerOf (S.params (pubOf E) hn) B =
      headerOf (S.params (pubOf E) hn) C := Model.Msg.item.inj (congrArg Model.Obj.msg he)
  have hp : B.proposer = C.proposer :=
    (Model.Auth.signed.inj (congrArg Model.Obj.auth he)).1
  have hr : B.root = C.root := hbr.trans ((congrArg (fun h =>
    taggedRoot S.genesisRoot (rho.hash h)) hh).trans hcr.symm)
  have hpar := congrArg (fun h => parentRoot (S.params (pubOf E) hn).genesisRoot h.parent) hh
  simp only [headerOf_eq] at hpar
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hb
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hc
  simp only [hb, hc, Goldilocks.Simulation.parentRoot_parentRef, Option.some.injEq] at hpar
  have hs := congrArg Header.pos hh
  have hi := congrArg Header.input hh
  simp only [headerOf_eq] at hs hi
  have hinfo := congrArg (fun h => decodeInfo (Fintype.card V) h.info) hh
  simp only [headerOf_eq, Goldilocks.Simulation.decodeInfo_encodeInfo,
    Option.some.injEq, Prod.mk.injEq] at hinfo
  cases B
  cases C
  simp_all only [headerOf_eq]

/-- An honest receiver's acceptance from a still-honest proposer identifies the
proposer's own adjacent admission, not the receiver's admission index. -/
theorem accepted_proposal_ownProposalAt (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (projectedTrace S epochOf rho hn).CallAt y k (.fg (.block B true)))
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hh : rho.key B.proposer ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    ∃ q, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) B.proposer q (q + 1) B ∧
      (projectedTrace S epochOf rho hn).time (q + 1) = (S.params (pubOf E) hn).ts B.slot := by
  have hcn := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc
  have hslot := (nativeTrace_accept_frame_step S epochOf rho hn hcn).2
  let gp := (S.params (pubOf E) hn).toParams
  have hstart : gp.slotTime (gp.slotOf ((nativeTrace S epochOf rho hn).time k)) ≤
      (nativeTrace S epochOf rho hn).time k :=
    Nat.findGreatest_spec (P := fun s => gp.slotTime s ≤ (nativeTrace S epochOf rho hn).time k)
      (Nat.zero_le _)
      (by rw [gp.slotTime_zero]; exact nativeTrace_time_nonneg S epochOf rho hn hv k)
  have hle : (S.params (pubOf E) hn).ts B.slot ≤ (projectedTrace S epochOf rho hn).time k :=
    by simpa only [gp, AC.ACParams.slotTime_eq, AC.ACParams.ts, projectedTrace_time] using
      (gp.slotTime_strictMono.monotone hslot).trans hstart
  have hhs : rho.key B.proposer ∉ rho.faultyAt ((S.params (pubOf E) hn).ts B.slot) :=
    fun hf => hh (rho.faultyAt_mono hle hf)
  rw [projectedTrace_time] at hh hy
  obtain ⟨i, he, hsel, d, p, hret, hs⟩ := accepted_proposal_origin S epochOf rho hn hv hcn hh
  obtain ⟨C, q, hown, hCs, hCp, htime, _⟩ :=
    scheduled_ownProposalAt S epochOf rho hn hv hcol hs he hsel hhs hret
  have hkey : rho.ownKey (rho.key B.proposer) = B.proposer := rho.key.symm_apply_apply _
  rw [hkey] at hown hCp
  obtain ⟨l, hq, hl, hf, hqk, hC, hqt, hfg, d', p', hr, hmk⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp hown
  have hCn := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hC
  have hCh : rho.key C.proposer ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time (q + 1)) := by
    rw [hCp, ← projectedTrace_time]
    rwa [htime]
  obtain ⟨ib, tb, hib, hob⟩ := accepted_proposer_released S epochOf rho hn hv hcn hh
  obtain ⟨ic, tc, hic, hoc⟩ := accepted_proposer_released S epochOf rho hn hv hCn hCh
  rw [hCp] at hic
  have hwire := released_proposal_item_unique S epochOf rho hn hv hib hic hob hoc
    (by rw [blockObj_eq]; rfl) (by rw [blockObj_eq]; rfl)
    (by rw [blockObj_eq]; rfl) (by rw [blockObj_eq]; rfl) hCs.symm
  obtain ⟨hbr, hbp, _⟩ := nativeTrace_block_observed S epochOf rho hn hv hcn hy
  obtain ⟨hcr, hcp, _⟩ := nativeTrace_block_observed S epochOf rho hn hv hCn (hCp ▸ hCh)
  have hBC := rooted_wire_eq S epochOf rho hn hbp hcp hbr hcr hwire
  subst C
  exact ⟨q, hown, htime⟩

/-- Every honest own acceptance at its slot time has an actual proposal witness.
Release provenance identifies its scheduled source; freshness identifies its acceptance cut. -/
theorem accepted_ownProposalAt_adjacent (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (projectedTrace S epochOf rho hn).CallAt y k (.fg (.block B true)))
    (hp : B.proposer = y)
    (ht : (S.params (pubOf E) hn).ts B.slot = (projectedTrace S epochOf rho hn).time k)
    (hh : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    ∃ q, k = q + 1 ∧
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
        (projectedTrace S epochOf rho hn) y q k B := by
  have hcn := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc
  have hhn : rho.key y ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k) := by
    simpa only [projectedTrace_time] using hh
  obtain ⟨i, he, hsel, d, p, hret, hs⟩ := accepted_own_origin S epochOf rho hn hv hcn hp hhn
  have hhs : rho.key y ∉ rho.faultyAt ((S.params (pubOf E) hn).ts B.slot) := ht ▸ hh
  obtain ⟨C, q, hown, hslot, hprop, htime, _⟩ :=
    scheduled_ownProposalAt S epochOf rho hn hv hcol hs he hsel hhs hret
  have hkey : rho.ownKey (rho.key y) = y := rho.key.symm_apply_apply y
  rw [hkey] at hown hprop
  obtain ⟨l, hq, hl, hf, hqk, hC, hqt, hfg, d', p', hr, hmk⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp hown
  have hCnative := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hC
  have hCh : rho.key y ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time (q + 1)) := by
    have ht' := htime
    rw [projectedTrace_time] at ht'
    rwa [ht']
  obtain ⟨ib, tb, hib, hob⟩ := accepted_proposer_released S epochOf rho hn hv hcn (hp ▸ hhn)
  obtain ⟨ic, tc, hic, hoc⟩ := accepted_proposer_released S epochOf rho hn hv hCnative
    (hprop ▸ hCh)
  rw [hp] at hib
  rw [hprop] at hic
  have hwire := released_proposal_item_unique S epochOf rho hn hv hib hic hob hoc
    (by rw [blockObj_eq]; rfl) (by rw [blockObj_eq]; rfl)
    (by rw [blockObj_eq]; rfl) (by rw [blockObj_eq]; rfl) hslot.symm
  obtain ⟨hbr, hbp, _⟩ := nativeTrace_block_observed S epochOf rho hn hv hcn hhn
  obtain ⟨hcr, hcp, _⟩ := nativeTrace_block_observed S epochOf rho hn hv hCnative hCh
  have hBC := rooted_wire_eq S epochOf rho hn hbp hcp hbr hcr hwire
  subst C
  have hk := native_accept_unique S epochOf rho hn hcn hCnative
  rw [hk]
  exact ⟨q, rfl, hown⟩

/-- Own admission at arbitrary actual cuts, in the generic projection's vocabulary. -/
theorem accepted_ownProposalAt (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (projectedTrace S epochOf rho hn).CallAt y k (.fg (.block B true)))
    (hp : B.proposer = y)
    (ht : (S.params (pubOf E) hn).ts B.slot = (projectedTrace S epochOf rho hn).time k)
    (hh : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    ∃ q, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) y q k B := by
  obtain ⟨q, _, hq⟩ := accepted_ownProposalAt_adjacent S epochOf rho hn hv hcol hc hp ht hh
  exact ⟨q, hq⟩

end Consensus.Goldilocks.Dynasty

end
