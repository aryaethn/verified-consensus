module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ScheduledCuts
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.FGProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedPayload
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTickPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ScheduledOwnProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProposalOrigin

public section

/-! # Own native block calls from actual publications -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem runDuties_release_split (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    {o : Wire (Fintype.card V) S.vote} (ho : o ∈ (rho.runDuties v nd ds).2) :
    ∃ pre d post, ds = pre ++ d :: post ∧
      o ∈ (rho.dutyStep v (rho.runDuties v nd pre).1 d).2 := by
  induction ds generalizing nd with
  | nil => rw [rho.runDuties_nil] at ho; cases ho
  | cons d ds ih =>
    rw [rho.runDuties_cons] at ho
    rcases List.mem_append.mp ho with ho | ho
    · exact ⟨[], d, ds, rfl, ho⟩
    · obtain ⟨pre, e, post, he, ho⟩ := ih _ ho
      exact ⟨d :: pre, e, post, by rw [he]; rfl, by simpa only [rho.runDuties_cons] using ho⟩

theorem released_proposal_at_prefix (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time} {B : Blk (S.params (pubOf E) hn)}
    (hs : rho.SendsAt v i t)
    (hr : blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt i) :
    ∃ hp : 0 < B.slot, rho.events[i]? = some (.tick v t) ∧
      t = (S.params (pubOf E) hn).ts B.slot ∧
      rho.ownKey v ∈ rho.sel (.proposer B.slot) ∧
      blockObj (S.params (pubOf E) hn) B ∈
        (rho.dutyStep v (proposalPrefix S epochOf rho v i t) (.propose B.slot hp)).2 := by
  obtain ⟨he, hpos, ht, hm⟩ := released_proposal_tick S epochOf rho hn hv hs hr
    (hd := headerOf (S.params (pubOf E) hn) B) rfl rfl
  change 0 < B.slot at hpos
  change t = (S.params (pubOf E) hn).ts B.slot at ht
  obtain ⟨pre, d, post, hd, ho⟩ := runDuties_release_split S epochOf rho v _ _ hm
  have hc : blockObj (S.params (pubOf E) hn) B ∈
      rho.signedCandidate v d
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
          (rho.runDuties v
            ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
              (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
              (rho.stateBefore i v).seen⟩ pre).1.st d).2 := by
    rw [rho.dutyStep_eq] at ho
    split at ho
    · exact Model.releaseAll_subset _ _ _ _ _ ho
    · cases ho
  obtain ⟨s, hp, hds⟩ := signedCandidate_item_duty S epochOf rho hn v _ d _ hc
    B.proposer B.slot (headerOf (S.params (pubOf E) hn) B) _ rfl
  subst d
  obtain ⟨hpre, htime⟩ := scheduled_proposal_prefix_unique S epochOf hn t
    (hv.in_horizon _ (List.mem_of_getElem? he)).1 pre post s hp hd
  have hslot : s = B.slot :=
    (S.params (pubOf E) hn).toParams.slotTime_strictMono.injective
      (htime.symm.trans (ht.trans ((S.params (pubOf E) hn).slotTime_eq B.slot).symm))
  subst s
  have hsel : rho.ownKey v ∈ rho.sel (.proposer B.slot) := by
    rw (config := { transparency := .default }) [rho.dutyStep_eq] at ho
    split at ho
    · assumption
    · cases ho
  refine ⟨hp, he, ht, hsel, ?_⟩
  rw [hpre, ← proposalPrefix_eq] at ho
  exact ho

/-- A still-honest proposer's block call, even if refused, comes from an
actual successful AC proposal at its scheduled native prefix. The source
event bound is retained for the own-call ordering proof. -/
theorem nativeTrace_block_call_proposal_return (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    {acc : Bool} (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B acc)))
    (hh : rho.key B.proposer ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k)) :
    ∃ i j, j ≤ i ∧ nativeCutMap S epochOf rho hn i ≤ k ∧
      rho.events[j]? =
        some (.tick (rho.key B.proposer) ((S.params (pubOf E) hn).ts B.slot)) ∧
      0 < B.slot ∧
      rho.ownKey (rho.key B.proposer) ∈ rho.sel (.proposer B.slot) ∧
      ∃ d p, ((goldilocksNode (S.params (pubOf E) hn)).proposal
        ((proposalPrefix S epochOf rho (rho.key B.proposer) j
          ((S.params (pubOf E) hn).ts B.slot)).st.1 hn).node.ac
        ((proposalPrefix S epochOf rho (rho.key B.proposer) j
          ((S.params (pubOf E) hn).ts B.slot)).st.1 hn).fg.toStore.toFrame
        ((S.params (pubOf E) hn).ts B.slot)).2 = some (d, p) := by
  obtain ⟨i, q, e, _, _, hk, j, hj, t, _, hs, hr⟩ :=
    nativeTrace_block_call_released_before S epochOf rho hn hv hc hh
  obtain ⟨hp, he, ht, hsel, ho⟩ := released_proposal_at_prefix S epochOf rho hn hv hs hr
  rw [ht] at he ho
  have hcan : blockObj (S.params (pubOf E) hn) B ∈
      rho.signedCandidate (rho.key B.proposer) (.propose B.slot hp)
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
          (proposalPrefix S epochOf rho (rho.key B.proposer) j
            ((S.params (pubOf E) hn).ts B.slot)).st (.propose B.slot hp)).2 := by
    rw (config := { transparency := .default }) [rho.dutyStep_eq] at ho
    split at ho
    · exact Model.releaseAll_subset _ _ _ _ _ ho
    · cases ho
  rw [proposal_candidates S epochOf rho hn _ _ B.slot hp hsel] at hcan
  unfold NodeAsChainShape.propose at hcan
  dsimp only [AsChainShape.adapter] at hcan
  rw [proposalPrefix_now S epochOf rho hn] at hcan
  refine ⟨i, j, hj, hk ▸ Nat.le_add_right _ _, he, hp, hsel, ?_⟩
  split at hcan
  · simp only [Option.map_none, Option.toList_none] at hcan
    cases hcan
  · rename_i d p hp
    exact ⟨d, p, hp⟩

private theorem scheduled_ownProposalAt_source (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision)
    {v : V} {i s : Nat} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hh : v ∉ rho.faultyAt ((S.params (pubOf E) hn).ts s))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {p : AC.Payload (Fintype.card V)}
    (hp : ((goldilocksNode (S.params (pubOf E) hn)).proposal
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node.ac
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame
      ((S.params (pubOf E) hn).ts s)).2 = some (d, p)) :
    ∃ B q, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) (rho.ownKey v) q (q + 1) B ∧ B.slot = s ∧
      B.proposer = rho.ownKey v ∧
      (projectedTrace S epochOf rho hn).time (q + 1) = (S.params (pubOf E) hn).ts s ∧
      (projectedTrace S epochOf rho hn).pos (q + 1) ≠ 0 ∧
      (nativeTrace S epochOf rho hn).event (q + 1) = Nat.pair i 0 := by
  obtain ⟨B, q, l, hq, hl, ht, hst, hf, hk, htk, hslot, hprop, hpar, hin,
      hatts, hac, hroot, hpos, hid⟩ :=
    scheduled_proposal_accepted_pair_source S epochOf rho hn hv hcol hs he hsel hh hp
  have hqp := (projectedTrace_callAt S epochOf rho hn _ _ _).mpr hq
  have hkp := (projectedTrace_callAt S epochOf rho hn _ _ _).mpr hk
  have hstate := projectedTrace_state S epochOf rho hn (rho.ownKey v) q
  rw [hst, project_eq] at hstate
  refine ⟨B, q, ?_, hslot, hprop, ?_, ?_, hid⟩
  · rw [Compose.ownProposalAt_iff]
    refine ⟨l, hqp, hl, ?_, Nat.lt_succ_self _, hkp, ?_,
      projected_ac_fg_stutter S epochOf rho hn hqp, d, p, ?_, ?_⟩
    · rw [hstate]; exact hf
    · rw [projectedTrace_time, projectedTrace_time, ht, htk]
    · rw [hstate, projectedTrace_time, ht, hf]; exact hp
    · rw [hstate, projectedTrace_time, ht]
      have hb : B = ⟨B.root, B.parent, B.slot, B.proposer, B.input,
          B.fgPayload, B.acPayload⟩ := rfl
      rw (config := { transparency := .default })
        [hb, Goldilocks.Node.mkBlock, Goldilocks.Simulation.dgOf_eq,
          Goldilocks.Simulation.slotOf_slotTime]
      rw [hroot, headerOf_eq, hpar, hslot, hprop, hatts, hac]
      rfl
  · rw [projectedTrace_time]; exact htk
  · rwa [projectedTrace_pos]

/-- Every honestly processed block attributed to a still-honest proposer
identifies that proposer's actual native own proposal, including when the
receiver refuses the block. -/
private theorem block_call_ownProposalAt_source (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (projectedTrace S epochOf rho hn).BlockCallAt y k B)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hh : rho.key B.proposer ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    ∃ q, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) B.proposer q (q + 1) B ∧
      (projectedTrace S epochOf rho hn).time (q + 1) = (S.params (pubOf E) hn).ts B.slot ∧
      (projectedTrace S epochOf rho hn).pos (q + 1) ≠ 0 ∧
      (Nat.unpair ((nativeTrace S epochOf rho hn).event (q + 1))).1 ≤
        (Nat.unpair ((nativeTrace S epochOf rho hn).event k)).1 ∧
      rho.events[(Nat.unpair ((nativeTrace S epochOf rho hn).event (q + 1))).1]? =
        some (.tick (rho.key B.proposer) ((S.params (pubOf E) hn).ts B.slot)) := by
  obtain ⟨acc, hc⟩ := hc
  have hcn := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc
  rw [projectedTrace_time] at hh hy
  obtain ⟨hs, hle, _⟩ := nativeTrace_block_call_proposal_source S epochOf rho hn hv hcn hh
  have hhs : rho.key B.proposer ∉ rho.faultyAt ((S.params (pubOf E) hn).ts B.slot) :=
    fun hf => hh (rho.faultyAt_mono hle hf)
  obtain ⟨i, j, hji, hik, he, _, hsel, d, p, hret⟩ :=
    nativeTrace_block_call_proposal_return S epochOf rho hn hv hcn hh
  obtain ⟨C, q, hown, hCs, hCp, htime, hpos, hid⟩ :=
    scheduled_ownProposalAt_source S epochOf rho hn hv hcol hs he hsel hhs hret
  have hkey : rho.ownKey (rho.key B.proposer) = B.proposer := rho.key.symm_apply_apply _
  rw [hkey] at hown hCp
  obtain ⟨l, hq, hl, hf, hqk, hC, hqt, hfg, d', p', hr, hmk⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp hown
  have hCn := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hC
  have hCh : rho.key C.proposer ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time (q + 1)) := by
    rw [hCp, ← projectedTrace_time]
    rwa [htime]
  obtain ⟨_, _, _, _, _, _, ib, _, tb, _, hib, hob⟩ :=
    nativeTrace_block_call_released_before S epochOf rho hn hv hcn hh
  obtain ⟨_, _, _, _, _, _, ic, _, tc, _, hic, hoc⟩ :=
    nativeTrace_block_call_released_before S epochOf rho hn hv hCn hCh
  rw [hCp] at hic
  have hwire := released_proposal_item_unique S epochOf rho hn hv hib hic hob hoc
    (by rw [blockObj_eq]; rfl) (by rw [blockObj_eq]; rfl)
    (by rw [blockObj_eq]; rfl) (by rw [blockObj_eq]; rfl) hCs.symm
  obtain ⟨hbr, hbp, _⟩ := nativeTrace_block_call_credentials S epochOf rho hn hv ⟨acc, hcn⟩ hy
  obtain ⟨hcr, hcp, _⟩ := nativeTrace_block_call_credentials S epochOf rho hn hv ⟨true, hCn⟩
    (hCp ▸ hCh)
  have hheader : headerOf (S.params (pubOf E) hn) B =
      headerOf (S.params (pubOf E) hn) C := Model.Msg.item.inj (congrArg Model.Obj.msg hwire)
  have hprop := (Model.Auth.signed.inj (congrArg Model.Obj.auth hwire)).1
  have hslot := congrArg Blocks.Header.pos hheader
  have hinput := congrArg Blocks.Header.input hheader
  simp only [headerOf_eq] at hslot hinput
  have hinfo := congrArg (fun h => decodeInfo (Fintype.card V) h.info) hheader
  simp only [headerOf_eq, Goldilocks.Simulation.decodeInfo_encodeInfo,
    Option.some.injEq, Prod.mk.injEq] at hinfo
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hbp
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hcp
  have hparent := congrArg (fun h =>
    parentRoot (S.params (pubOf E) hn).genesisRoot h.parent) hheader
  simp only [headerOf_eq, hb, hc, Goldilocks.Simulation.parentRoot_parentRef,
    Option.some.injEq] at hparent
  have hpar : B.parent = C.parent := by rw [hb, hc, hparent]
  have hroot : B.root = C.root := by
    change B.root = Goldilocks.Simulation.dgOf rho.hash S.genesisRoot
      B.parent B.slot B.input B.fgPayload B.acPayload at hbr
    rw (config := { transparency := .default }) [hbr, hpar, hslot, hinput, hinfo.1, hinfo.2]
    exact hcr.symm
  have hBC : B = C := by
    cases B
    cases C
    simp_all only
  subst C
  obtain ⟨a, b, e, ha, hg, hk, _⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  have hat := nativeTrace_at S epochOf rho hn ha hg
  have hia : i ≤ a := by
    by_contra! h
    have hb : b < (nativeEventAddresses S epochOf rho hn a).length := by
      rw [nativeEventAddresses_length S epochOf rho hn ha]
      exact (List.getElem?_eq_some_iff.mp hg).1
    have hlt := nativeIndex_lt S epochOf rho hn (l := 0) h hb
    omega
  refine ⟨q, hown, htime, hpos, ?_, ?_⟩
  · rw [hid, hk, hat.2.2.1, Nat.unpair_pair, Nat.unpair_pair]
    exact hji.trans hia
  · rwa [hid, Nat.unpair_pair]

/-- Every honestly processed block attributed to a still-honest proposer
identifies that proposer's actual native own proposal, even on refusal. -/
theorem projectedTrace_block_call_ownProposalAt (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (projectedTrace S epochOf rho hn).BlockCallAt y k B)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hh : rho.key B.proposer ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    ∃ q, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) B.proposer q (q + 1) B ∧
      (projectedTrace S epochOf rho hn).time (q + 1) = (S.params (pubOf E) hn).ts B.slot ∧
      (projectedTrace S epochOf rho hn).pos (q + 1) ≠ 0 := by
  obtain ⟨q, hq, ht, hp, _⟩ := block_call_ownProposalAt_source S epochOf rho hn hv hcol hc hy hh
  exact ⟨q, hq, ht, hp⟩

/-- Block unforgeability uses the actual accepted own source, including
when a later call in the same engine event refuses the block. -/
theorem projectedTrace_block_unforgeable (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (projectedTrace S epochOf rho hn).BlockCallAt y k B)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hh : rho.key B.proposer ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    ∃ j ≤ k, (projectedTrace S epochOf rho hn).OwnBlockAt B.proposer j B := by
  obtain ⟨q, hown, ht, hp, hevent, hsource⟩ :=
    block_call_ownProposalAt_source S epochOf rho hn hv hcol hc hy hh
  obtain ⟨acc, hc⟩ := hc
  have hcn := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc
  obtain ⟨i, r, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  have hat := nativeTrace_at S epochOf rho hn he hg
  obtain ⟨l, hQ, hl, _, _, hC, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp hown
  have hCn := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hC
  obtain ⟨a, b, f, ha, hf, hq, _⟩ := nativeTrace_origin S epochOf rho hn hCn.2
  have hqat := nativeTrace_at S epochOf rho hn ha hf
  have hevent' : a ≤ i := by
    simpa only [hq, hqat.2.2.1, hk, hat.2.2.1, Nat.unpair_pair] using hevent
  rcases hevent'.lt_or_eq with hai | rfl
  · refine ⟨q + 1, ?_, ⟨true, hC⟩, hp⟩
    have hb : b < (nativeEventAddresses S epochOf rho hn a).length := by
      rw [nativeEventAddresses_length S epochOf rho hn ha]
      exact (List.getElem?_eq_some_iff.mp hf).1
    have hlt := nativeIndex_lt S epochOf rho hn (l := r) hai hb
    omega
  · rw [hq, hqat.2.2.1, Nat.unpair_pair] at hsource
    have heq : e = .tick (rho.key B.proposer) ((S.params (pubOf E) hn).ts B.slot) :=
      Option.some.inj (he.symm.trans hsource)
    subst e
    have hyB : y = B.proposer := by
      rw [← hcn.1, hnode]
      exact rho.key.symm_apply_apply _
    subst y
    have hpublic : (S.params (pubOf E) hn).toParams.IsPublic
        ((S.params (pubOf E) hn).ts B.slot) := by
      exact ⟨4 * (B.slot : Int), by simp only [AC.ACParams.ts]; ring⟩
    have hbpos : 0 < b := by
      rw [projectedTrace_pos, hq, hqat.2.2.2.1] at hp
      omega
    have hQn := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hQ
    obtain ⟨c, d, f, hf0, hd, hq0, _⟩ := nativeTrace_origin S epochOf rho hn hQn.2
    have hca : c = a := by
      rcases lt_trichotomy c a with h | h | h
      · have hlen : d < (nativeEventAddresses S epochOf rho hn c).length := by
          rw [nativeEventAddresses_length S epochOf rho hn hf0]
          exact (List.getElem?_eq_some_iff.mp hd).1
        have := nativeIndex_lt S epochOf rho hn (l := 0) h hlen
        omega
      · exact h
      · have hlen : b < (nativeEventAddresses S epochOf rho hn a).length := by
          rw [nativeEventAddresses_length S epochOf rho hn ha]
          exact (List.getElem?_eq_some_iff.mp hf).1
        have := nativeIndex_lt S epochOf rho hn (l := d) h hlen
        omega
    subst c
    have hfe : f = .tick (rho.key B.proposer) ((S.params (pubOf E) hn).ts B.slot) :=
      Option.some.inj (hf0.symm.trans he)
    subst f
    have hqt := nativeTrace_at S epochOf rho hn hf0 hd
    have hsame : (nativeTrace S epochOf rho hn).event k =
        (nativeTrace S epochOf rho hn).event q := by
      rw [hk, hat.2.2.1, hq0, hqt.2.2.1]
      simp only [nativeSegmentStart_eq, he, hpublic, ite_true]
    have hlt := Dynasty.nativeTrace_proposal_before_fg_block_same_event S epochOf rho hn hv
      hcn hQn hl hsame
    exact ⟨q + 1, by omega, ⟨true, hC⟩, hp⟩

end Consensus.Goldilocks.Dynasty.Simulation
end
