module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalCross
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Carried
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ItemLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnBlock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PayloadReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldSafety

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

/-- The proposal uses the erased parent. It still includes all rows selected for
the raw parent: any row already on the erased parent's chain was already on the
raw parent's chain. The converse need not follow from the common root, because
ancestry inside the raw store has a reflexive case. -/
theorem proposalAttestations_subset_erase {P : Goldilocks.Params} {st : Store P (Header P.n)}
    {D : NodeBlock P (Header P.n)} (hD : D ∈ st.tree)
    (hinj : ∀ X ∈ st.tree, ∀ Y ∈ st.tree, X.root = Y.root → X = Y) :
    ∀ a ∈ st.proposalAttestations D, a ∈ st.proposalAttestations (eraseBlock D) := by
  classical
  intro a ha
  unfold Store.proposalAttestations at ha ⊢
  simp only [List.mem_filter, decide_eq_true_eq] at ha ⊢
  refine ⟨ha.1, ha.2.1, ?_⟩
  rintro ⟨X, hX, hXD, hrow⟩
  have hE : eraseBlock D ∈ st.tree := by
    by_cases h : X = eraseBlock D
    · exact h ▸ hX
    · exact (Goldilocks.Anc.mem hXD h).2
  obtain hED : eraseBlock D = D := hinj _ hE _ hD rfl
  exact ha.2.2 ⟨X, hX, hED ▸ hXD, hrow⟩

/-- A successful proposal that binds FULL has the exact signed envelope and sample
for its raw parent, in both the read and the proposal's returned state. -/
theorem proposal_full_raw_parent_ready {sp : Goldilocks.AC.ACParams} {A A' : State sp.n}
    {Φ : Frame sp.n} {t : Time} {d h} {D : Beacon sp.n}
    (hinj : Set.InjOn Goldilocks.Block.root Φ.tree) (hd : eraseBlock D = d.head)
    (hp : ((epbsAC sp).proposal A Φ t) = (A', some (d, h)))
    {pay : Nat} (hpay : h.parentPayload = some pay) :
    ReadyPayload D A.holds A.sampled id ∧ ReadyPayload D A'.holds A'.sampled id ∧
      pay = D.acPayload.bid.digest := by
  have hroot : ∀ X ∈ (eraseFrame Φ).tree, ∀ Y ∈ (eraseFrame Φ).tree, X.root = Y.root → X = Y := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hXY
    exact congrArg eraseBlock (hinj hX hY hXY)
  change AC.proposal sp (eraseState A) (eraseFrame Φ) t = (A', some (d, h)) at hp
  obtain ⟨he, ho, _, hr⟩ := AC.proposal_parent_ready sp (eraseState A) (eraseFrame Φ) t hroot hp
  obtain ⟨_, hr, hq⟩ := hr pay hpay
  rw [← hd] at hr hq
  change ReadyPayload D A.holds A.sampled id at hr
  change A'.envelopes = A.envelopes at he
  change A'.observations = A.observations at ho
  have hr' : ReadyPayload D A'.holds A'.sampled id := by
    unfold ReadyPayload State.holds State.sampled
    rw [he, ho]
    exact hr
  exact ⟨hr, hr', hq⟩

open Family Wire in
/-- The own acceptance and proposal read use the same parent and FG rows. If the
signed header binds FULL, the accepting call already holds the sample and envelope. -/
theorem own_accept_parent_inputs {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    {r : (epbsSystem ep V).Run} {y : V} {i p s : Nat} {B : Beacon (Fintype.card V)}
    {e : LogEntry (params (Reads.atCut r y i))} {o : Object (Fintype.card V)}
    (he : (eventLog r y i)[p]? = some e) (ho : e.origin = .own (some (.propose s)) o true)
    (hc : e.cut = .fg (.block B true)) :
    let pre := fgBeforeCall r y i p
    ∃ D ∈ pre.toFrame.tree, B.parent = some D.root ∧
      (∀ a ∈ pre.proposalAttestations D, a ∈ B.fgPayload) ∧
      ∀ pay, B.acPayload.parentPayload = some pay →
        ReadyPayload D e.acPre.holds e.acPre.sampled id ∧ pay = D.acPayload.bid.digest := by
  intro pre
  obtain ⟨hstore, _⟩ := own_propose_index he ho hc
  obtain ⟨t, ht, _, _, _, n₁, c₁, d, h, hprop, it, digest, key, hpar, _, hatts,
    hpay, hB, _, _, _, _, henv, hobs⟩ := own_propose_block_entry (List.mem_of_getElem? he) ho hc
  let L := proposalRead ep r i y t
  have ht' : evtTime r i = t := by simp [evtTime, Model.Run.cutTime, ht, Model.Event.time]
  rw [ht'] at hstore
  change pre = L.node.fg at hstore
  have hP : (epbsAC (params L)).proposal L.node.ac L.node.fg.toFrame L.time =
      (n₁.ac, some (d, h)) := by
    exact congrArg (fun x => (x.1.ac, x.2.2)) hprop
  have hF := (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y i p)).1
  change pre.F ∈ pre.tree at hF
  rw [hstore] at hF
  have hinj : Set.InjOn Goldilocks.Block.root L.node.fg.tree := by
    intro X hX Y hY hr
    change L.node.fg.blocks X.root = some X at hX
    change L.node.fg.blocks Y.root = some Y at hY
    rw [hr, hY] at hX
    exact Option.some.inj hX.symm
  have hm : d.head ∈ (eraseFrame L.node.fg.toFrame).tree := by
    have hs := congrArg Prod.snd hP
    change (AC.proposal _ _ _ _).2 = _ at hs
    unfold AC.proposal at hs
    split at hs
    · cases hs
    have hd := congrArg (fun u => u.1.head) (Option.some.inj hs)
    rw [← hd, AC.walk_head]
    rcases AC.beacon_mem (params L) (eraseFrame L.node.fg.toFrame) _ with hm | hf
    · exact hm
    · rw [hf]
      exact ⟨_, ⟨hF, .refl⟩, rfl⟩
  obtain ⟨D, hD, hd⟩ := hm
  refine ⟨D, hstore.symm ▸ hD, ?_, ?_, ?_⟩
  · rw [hB]
    change some (parentRoot ep.genesisRoot it.parent) = some D.root
    rw [hpar, FGProjection.Calls.parentRoot_parentRef, ← hd]
    rfl
  · intro a ha
    change a ∈ pre.proposalAttestations D at ha
    rw [hstore] at ha
    rw [hB]
    change a ∈ it.atts
    rw [hatts, ← hd]
    exact proposalAttestations_subset_erase hD.1 (fun _ hx _ hy hr => hinj hx hy hr) _ ha
  · intro pay hp
    have hph : h.parentPayload = some pay := by
      rw [hB] at hp
      exact hpay.symm.trans hp
    have hfi : Set.InjOn Goldilocks.Block.root L.node.fg.toFrame.tree :=
      fun _ hX _ hY hr => hinj hX.1 hY.1 hr
    obtain ⟨_, hr, hdigest⟩ := proposal_full_raw_parent_ready hfi hd hP hph
    refine ⟨?_, hdigest⟩
    unfold ReadyPayload State.holds State.sampled
    rw [henv, hobs]
    exact hr

open Family in
/-- A binding FULL child already in the proposal frame witnesses local parent
readiness. Its original admission required the exact sample, and readiness
persists to the proposal read; no pre-freeze availability is needed. -/
theorem proposal_read_ready_of_bound_child {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i : Nat} {B D C : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hs : 0 < B.slot)
    (hi : i ≤ r.2.events.length) :
    let L := proposalRead ep r i (r.2.key B.proposer) (slotStart r B.slot)
    D ∈ L.node.fg.tree → C ∈ L.node.fg.tree → ChildBinds D C .full →
    ReadyPayload D L.node.ac.holds L.node.ac.sampled id := by
  intro L hD hC hbind
  let y := r.2.key B.proposer
  have hfg : L.node.fg = (Reads.atCut r y i).node.fg := by
    have hslot : B.slot - 1 + 1 = B.slot := by omega
    change (proposalRead ep r i y (slotStart r B.slot)).node.fg = _
    rw [← hslot, proposalRead_fg_eq_atCut]
  rw [hfg] at hD hC
  rcases tree_first y hC with hinit | ⟨j, hji, hbefore, hafter⟩
  · have hnone : (none : Option Nat) = some D.root := (tree_zero_parent hinit).symm.trans hbind.1
    cases hnone
  obtain ⟨-, ρ, X, hρ, hX, hr⟩ := new_block hv y hbefore hafter
  obtain rfl : ρ = D.root := Option.some.inj (hρ.symm.trans hbind.1)
  have hroot : X.root = D.root :=
    Store.Reachable.blocks_root (AC.nodeChain_iff.mp (nodeChain_atCut r y (j + 1))).1 hX
  have hXi := fg_blocks_mono hv y (show j + 1 ≤ i by omega)
    (show (Reads.atCut r y (j + 1)).node.fg.blocks X.root = some X from hroot.symm ▸ hX)
  change (Reads.atCut r y i).node.fg.blocks X.root = some X at hXi
  change (Reads.atCut r y i).node.fg.blocks D.root = some D at hD
  rw [hroot, hD] at hXi
  obtain rfl := Option.some.inj hXi
  exact proposalRead_readyPayload hB hs (readyPayload_persist hv (by omega) hi (hr hbind.2.2))

open Family Model FGProjection.Calls FGProjection.RunCuts in
/-- The accepted carrier is already seen at this cut, so the two signed rows belong to one
FG client run even if their signer is compromised after the cut. -/
private theorem held_atts_not_slashable_at_cut {ep : EpbsParams} {V : Type} [Fintype V]
    [DecidableEq V] {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {i : Nat} {ev} (hi : r.2.events[i]? = some ev) {a b : FG.Att (Fintype.card V)}
    (ha : ∃ B ∈ (Reads.atCut r y i).node.fg.tree, a ∈ B.fgPayload)
    (hb : ∃ B ∈ (Reads.atCut r y i).node.fg.tree, b ∈ B.fgPayload)
    (hk : r.2.point.HonestAt (r.2.key a.val) (evtTime r i)) : ¬ FG.slashable a b := by
  intro hab
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  have ht : evTime r.2 i = evtTime r i := by
    rw [evTime_of hi]
    simp only [evtTime, Run.cutTime, hi]
  have hs (c : FG.Att (Fintype.card V))
      (hc : ∃ B ∈ (Reads.atCut r y i).node.fg.tree, c ∈ B.fgPayload)
      (hh : r.2.point.HonestAt (r.2.key c.val) (evtTime r i)) :
      ∃ j, (runTrace r.2 hn).projFG.SignAt c.val j c := by
    obtain ⟨B, hB, hBc⟩ := hc
    obtain ⟨o, ho, x, hx, hxa, hxm⟩ :=
      ((treeFrom_stateBefore r.2 (hn' := hn) i y).prov hB).attestation hBc
    have hsrc := allParts_iff.mp ((held_iff.mp (held_stateBefore r.2 i y)).1 o ho) x hx
    rcases (src_iff r.2).mp hsrc with ⟨k, hk, O, t, he, hxO⟩ | ⟨k, -, t, he, hr⟩
    · have hti := (evTime_of he).symm.trans_le ((evTime_mono r.2 hv hk.le).trans_eq ht)
      obtain ⟨k', -, _, -, hr⟩ := signed_part_released r.2 hv (Or.inr he) hxO hxa
        (fun hf => hh (r.2.faultyAt_mono hti hf))
      exact signAt_of_release r.2 hn hv hr hxm
    · exact signAt_of_release r.2 hn hv hr hxm
  obtain ⟨j, hj⟩ := hs a ha hk
  obtain ⟨l, hl⟩ := hs b hb (hab.1 ▸ hk)
  rw [← hab.1] at hl
  obtain ⟨inputs, hin, hrun⟩ := Store.signed_run_of_exec (H := Set.univ)
    ⟨fun v _ => fg_init r.2 hn v, fun p ℓ hp _ => fg_exec r.2 hn p ℓ hp⟩ (Set.mem_univ a.val)
    (j + l + 1)
  exact FG.client_safety _ a.val inputs hin a (hrun j (by omega) a hj) b
    (hrun l (by omega) b hl) hab

open Family FGProjection.RunCuts in
/-- The default proposer anchor is in the viable tree: a maximum-height block
is above finality by FG attestation safety, not just by store reachability. -/
private theorem proposal_read_finalized_viable_tree {ep : EpbsParams} {V : Type} [Fintype V]
    [DecidableEq V] {r : (epbsSystem ep V).Run} (hc : CleanRun r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hs : 0 < B.slot)
    (hfault : (r.2.point.faultyAt (evtTime r i)).card <
      2 * (params (Reads.atCut r (r.2.key B.proposer) i)).toParams.fg.q - Fintype.card V) :
    let L := proposalRead ep r i (r.2.key B.proposer) (slotStart r B.slot)
    let Φ := eraseFrame L.node.fg.toFrame
    Φ.F ∈ Φ.viableTree Φ.tree := by
  intro L Φ
  let y := r.2.key B.proposer
  let st := (Reads.atCut r y i).node.fg
  have hfg : L.node.fg = st := by
    have hslot : B.slot - 1 + 1 = B.slot := by omega
    change (proposalRead ep r i y (slotStart r B.slot)).node.fg = _
    rw [← hslot, proposalRead_fg_eq_atCut]
  have hr := (AC.nodeChain_iff.mp (nodeChain_atCut r y i)).1
  obtain ⟨hF, _, _, _, _, ⟨W, hW, hWh⟩, _⟩ := Store.cache_invariants _ _ _ st hr
  have hco := held_coherent r hc.1 hc.2 (S := HeldBlocks r) subset_rfl
  have hsub : st.tree ⊆ HeldBlocks r := fun _ h => mem_heldBlocks.mpr ⟨y, i, h⟩
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) (evtTime r i)}
  have he : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt (evtTime r i)) : Set V) := by
    ext k
    simp [H, EnvPoint.HonestAt]
  have hf : Hᶜ.ncard <
      2 * (params (Reads.atCut r y i)).toParams.fg.q - Fintype.card V := by
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · exact hfault
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hFW := ProtocolBlocks.F_anc_of_hmax_le_of_safe hr hr hco hsub hsub hf
    (fun _ _ ha hb hon => held_atts_not_slashable_at_cut hc.1 hB.1 ha hb hon) hW hWh.ge
  change (eraseFrame L.node.fg.toFrame).F ∈
    (eraseFrame L.node.fg.toFrame).viableTree (eraseFrame L.node.fg.toFrame).tree
  rw [hfg]
  have hv : st.IsViable W := Store.isViable_of_hmax_le hWh.ge
  exact ⟨⟨st.F, ⟨hF, .refl⟩, rfl⟩, .refl, eraseBlock W, ⟨W, ⟨hW, hFW⟩, rfl⟩,
    ⟨W, ⟨hW, hFW, hv⟩, rfl⟩, anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict .refl hFW)⟩

/-- FG viability is preserved along an accepted line: either the height reaches the
maximum or the predecessor-height witness still holds at the descendant. -/
private theorem viable_of_store_anc {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP} (hr : st.Reachable acp₀) {A B : NodeBlock P ACP}
    (hab : st.Anc A B) (ha : st.IsViable A) : st.IsViable B := by
  have hle := Healing.h_le_of_store_anc hr hab
  rw [Store.isViable_iff] at ha ⊢
  by_cases hb : st.hmax ≤ (st.σ B.root).h
  · exact Or.inl hb
  · rcases ha with ha | ⟨ha, hg | hj⟩
    · omega
    · exact Or.inr ⟨by omega, Or.inl hg⟩
    · exact Or.inr ⟨by omega, Or.inr (hj.trans hab)⟩

/-- In the actual FG frame, a nonviable beacon cannot have a viable parent. Thus
the older FULL split's parent-based waiver applies at every nonviable beacon. -/
theorem not_parentViable_of_not_viable {P : Goldilocks.Params} {acp₀ : Header P.n}
    {st : Store P (Header P.n)} (hr : st.Reachable acp₀) {B : NodeBlock P (Header P.n)}
    (hB : B ∈ (eraseFrame st.toFrame).tree) (hn : B ∉ (eraseFrame st.toFrame).viableHeads) :
    ¬ ForkChoice.parentViable (eraseFrame st.toFrame) B := by
  obtain ⟨D, hD, rfl⟩ := hB
  rintro ⟨_, ⟨A, ⟨hAt, _, hAv⟩, rfl⟩, hp⟩
  exact hn ⟨D, ⟨hD.1, hD.2, viable_of_store_anc hr (.single ⟨hAt, hD.1, hp⟩) hAv⟩, rfl⟩

/-- At an older nonviable beacon, a usable status cannot lose the split to PENDING.
The winning status can differ from the one witnessed by the caller. -/
private theorem olderStatus_available {n : Nat} {Φ : Frame n} {B : Beacon n}
    {votes : Declaration n Node} {dom : Node → Prop}
    (hparent : ¬ ForkChoice.parentViable Φ B)
    (havail : dom ⟨B.root, .full⟩ ∨ dom ⟨B.root, .empty⟩) :
    let status := ForkChoice.olderStatus Φ votes B dom
    status ≠ .pending ∧ dom ⟨B.root, status⟩ := by
  classical
  unfold ForkChoice.olderStatus
  simp only [hparent, not_false_eq_true, true_or, and_true]
  split
  · rename_i h
    exact ⟨by decide, h.1⟩
  · rename_i h
    split
    · rename_i he
      exact ⟨by decide, he⟩
    · rename_i he
      exact (h ⟨havail.resolve_right he, Or.inl he⟩).elim

/-- A PENDING arrival at a nonviable beacon cannot stop in the proposer's full
domain, provided admitted FULL edges still have their ready payloads. -/
theorem pending_has_binding_child {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {B : Beacon sp.n} {slot : Nat} {anchor : Node}
    {heads votes : Declaration sp.n Node} {ptc : PtcCount sp.n}
    (hB : B ∈ Φ.viableTree Φ.tree) (hn : B ∉ Φ.viableHeads)
    (hparent : ¬ ForkChoice.parentViable Φ B)
    (hco : Coherent Φ.tree)
    (hslots : ∀ X ∈ Φ.tree, X.slot < slot)
    (hbind : ∀ C ∈ Φ.tree, C.parent = some B.root →
      C.acPayload.parentPayload = none ∨ C.acPayload.parentPayload = some B.acPayload.bid.digest)
    (hready : ∀ C ∈ Φ.tree, ChildBinds B C .full → ReadyPayload B A.holds A.sampled id) :
    let status := chooseStatus Φ anchor slot B heads ptc (AC.domain sp A Φ Φ.tree) A.holds id votes
    ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds B C status := by
  classical
  obtain ⟨hBt, hFB, W, hWt, hWv, hBW⟩ := hB
  rcases hBW.cases_head with rfl | ⟨C, hBC, hCW⟩
  · exact (hn hWv).elim
  have hC : C ∈ Φ.viableTree Φ.tree := ⟨hBC.2.1, hFB.tail hBC, W, hWt, hWv, hCW⟩
  have hstep := hco.2 B hBt C hC.1 hBC.2.2
  have hlt : B.slot + 1 < slot := by
    have := hslots C hC.1
    omega
  have havail : AC.domain sp A Φ Φ.tree ⟨B.root,.full⟩ ∨
      AC.domain sp A Φ Φ.tree ⟨B.root,.empty⟩ := by
    have hB : B ∈ Φ.viableTree Φ.tree := ⟨hBt, hFB, W, hWt, hWv,
      (Relation.ReflTransGen.single hBC).trans hCW⟩
    rcases hbind C hC.1 hBC.2.2 with he | hf
    · exact Or.inr ⟨B, hB, rfl, Or.inr ⟨(fun h => nomatch h), Or.inr ⟨C, hC, hBC.2.2, hstep, he⟩⟩⟩
    · have hbc : ChildBinds B C .full := ⟨hBC.2.2, hstep, hf⟩
      exact Or.inl ⟨B, hB, rfl, Or.inr ⟨fun _ => hready C hC.1 hbc, Or.inr ⟨C, hC, hbc⟩⟩⟩
  simp only [chooseStatus, ite_eq_right (show ¬ slot ≤ B.slot by omega),
    ite_eq_right (show slot ≠ B.slot + 1 by omega)]
  obtain ⟨hs, D, hD, hr, hp | ⟨_, hv | hc⟩⟩ := olderStatus_available hparent (votes := votes) havail
  · exact (hs hp).elim
  · exact (hn (hco.1 hD.1 hBt hr ▸ hv)).elim
  · exact hco.1 hD.1 hBt hr ▸ hc

/-- A proposer with the full domain never stops at a nonviable beacon.
At a PENDING start or arrival the older split has a binding child; a
refined anchor already witnesses a child of its own status if nonviable. -/
private theorem proposer_headWalk_viable {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {slot : Nat} {anchor : Node} {heads : Declaration sp.n Node}
    {ptc : Beacon sp.n → PtcCount sp.n} (hTree : Φ.tree.Finite) (hco : Coherent Φ.tree)
    (hslots : ∀ X ∈ Φ.tree, X.slot < slot)
    (hnp : ∀ X ∈ Φ.tree, X ∉ Φ.viableHeads → ¬ ForkChoice.parentViable Φ X)
    (hbind : ∀ X ∈ Φ.tree, ∀ C ∈ Φ.tree, C.parent = some X.root →
      C.acPayload.parentPayload = none ∨ C.acPayload.parentPayload = some X.acPayload.bid.digest)
    (hready : ∀ X ∈ Φ.tree, ∀ C ∈ Φ.tree,
      ChildBinds X C .full → ReadyPayload X A.holds A.sampled id)
    {B : Beacon sp.n} {initial : Status} {fuel : Nat} (hB : B ∈ Φ.viableTree Φ.tree)
    (hinit : initial = .pending ∨ AC.domain sp A Φ Φ.tree ⟨B.root, initial⟩)
    (hf : {D ∈ Φ.tree | B.slot ≤ D.slot}.ncard ≤ fuel) :
    ∃ W ∈ Φ.viableHeads,
      (headWalk Φ anchor slot heads ptc heads (AC.domain sp A Φ Φ.tree) A.holds id
        fuel B initial).root = W.root := by
  classical
  have hFin (b : Beacon sp.n) : {D ∈ Φ.tree | b.slot ≤ D.slot}.Finite :=
    hTree.subset (fun _ h => h.1)
  induction fuel generalizing B initial with
  | zero =>
    have hpos := (Set.ncard_pos (hFin B)).2 ⟨B, hB.1, le_rfl⟩
    omega
  | succ k ih =>
    let dom := AC.domain sp A Φ Φ.tree
    let st := if initial = .pending then
      chooseStatus Φ anchor slot B heads (ptc B) dom A.holds id heads else initial
    let score (D : Beacon sp.n) := heads.score (Extends Φ ⟨D.root, .pending⟩) true
    let ok (D : Beacon sp.n) := D ∈ Φ.tree ∧ dom ⟨D.root, .pending⟩ ∧ ChildBinds B D st ∧
      (B ∉ Φ.viableHeads ∨ D.slot = slot ∨ heads.participants.card < 2 * score D)
    let Best := ∃ D, ok D ∧ ∀ E, ok E → score E < score D ∨
      (score E = score D ∧ D.root ≤ E.root)
    by_cases h : Best
    · have hD := h.choose_spec.1
      obtain ⟨X, hX, hXr, -⟩ := hD.2.1
      obtain rfl : X = h.choose := hco.1 hX.1 hD.1 hXr
      have hlt : {D ∈ Φ.tree | h.choose.slot ≤ D.slot}.ncard <
          {D ∈ Φ.tree | B.slot ≤ D.slot}.ncard := by
        apply Set.ncard_lt_ncard _ (hFin B)
        refine lt_of_le_not_ge (fun _ h' => ⟨h'.1, hD.2.2.1.2.1.le.trans h'.2⟩) ?_
        exact fun hsub => hD.2.2.1.2.1.not_ge (hsub ⟨hB.1, le_rfl⟩).2
      change ∃ W ∈ Φ.viableHeads, (if h' : Best then
        headWalk Φ anchor slot heads ptc heads dom A.holds id k h'.choose .pending
        else ⟨B.root, st⟩).root = W.root
      rw [dite_eq_left h]
      exact ih hX (Or.inl rfl) (by omega)
    · have hwalk : headWalk Φ anchor slot heads ptc heads dom A.holds id (k + 1) B initial =
          ⟨B.root, st⟩ := by
        change (if h' : Best then
          headWalk Φ anchor slot heads ptc heads dom A.holds id k h'.choose .pending
          else ⟨B.root, st⟩) = _
        exact dite_eq_right h
      by_cases hv : B ∈ Φ.viableHeads
      · exact ⟨B, hv, congrArg Node.root hwalk⟩
      have hc : ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds B C st := by
        by_cases hp : initial = .pending
        · simpa only [st, hp, ite_true] using pending_has_binding_child (A := A) (anchor := anchor)
            (heads := heads) (votes := heads) (ptc := ptc B) hB hv (hnp B hB.1 hv) hco hslots
            (fun C hC => hbind B hB.1 C hC) (fun C hC => hready B hB.1 C hC)
        · obtain ⟨D, hD, hDr, hd⟩ := hinit.resolve_left hp
          obtain rfl : D = B := hco.1 hD.1 hB.1 hDr
          rcases hd with hd | ⟨_, hd | hc⟩
          · exact (hp hd).elim
          · exact (hv hd).elim
          · simpa only [st, hp, ite_false] using hc
      obtain ⟨C, hC, hBC⟩ := hc
      exact (headWalk_tip_has_no_eligible_child hTree hco.1 hB.1 hf hB.1 hC.1
        (congrArg Node.root hwalk) (by rw [hwalk]; exact hBC)
        ⟨C, hC, rfl, Or.inl rfl⟩ (Or.inl hv)).elim

open Family in
/-- The successful proposal's erased head denotes a viable raw parent in the
proposer's own store. Both live and default anchors start in the viable tree. -/
theorem proposal_read_walk_parent_viable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    {r : (epbsSystem ep V).Run} (hc : CleanRun r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hs : 0 < B.slot)
    (hfault : (r.2.point.faultyAt (evtTime r i)).card <
      2 * (params (Reads.atCut r (r.2.key B.proposer) i)).toParams.fg.q - Fintype.card V) :
    let L := proposalRead ep r i (r.2.key B.proposer) (slotStart r B.slot)
    let Φ := eraseFrame L.node.fg.toFrame
    (AC.walk (params L) (eraseState L.node.ac) Φ (slotStart r B.slot) true).2.2.head ∈
      Φ.viableHeads := by
  intro L Φ
  classical
  let t := slotStart r B.slot
  let A := eraseState L.node.ac
  let sp := params L
  let Vw := AC.views sp A Φ t true
  let a := AC.anchor sp (AC.unlock sp A Φ t Vw) Φ t
  let P := AC.beacon sp Φ a
  have hslot : B.slot - 1 + 1 = B.slot := by omega
  have ht : t = 4 * r.1.ΔAC * (B.slot - 1 + 1 : Nat) := by rw [hslot]; rfl
  obtain ⟨hl, hn⟩ := lockSlot_proposalRead r hc.1 ht hB.1
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp hn
  have hst : sp.slot t = B.slot := by
    rw [ht]
    exact (slot_slotStart L (B.slot - 1)).trans hslot
  have hf := AC.erase_finite hr
  have hco : Coherent Φ.tree := by
    refine ⟨AC.erase_injOn hr, ?_⟩
    rintro X ⟨X₀, hX, rfl⟩ C ⟨C₀, hC, rfl⟩ hp
    exact (Store.accepted_tree _ _ _ _ hr).2.1.2 X₀ hX.1 C₀ hC.1 hp
  have hsl : ∀ X ∈ Φ.tree, X.slot < sp.slot t := by
    rintro _ ⟨X, hX, rfl⟩
    have h := (AC.lockSlot_iff.mp hl).1 X hX.1
    rw [hst]
    change X.slot < B.slot
    omega
  have hin : P ∈ Φ.viableTree Φ.tree ∧ (a.status = .pending ∨ AC.domain sp A Φ Φ.tree a) := by
    rcases AC.anchor_cases (sp := sp) (A := AC.unlock sp A Φ t Vw) (Φ := Φ) (t := t) with ha | h
    · have hF := proposal_read_finalized_viable_tree hc hB hs hfault
      change a = ⟨Φ.F.root, .pending⟩ at ha
      have hP : P = Φ.F := beacon_of_root sp hco.1 hF.1 (congrArg Node.root ha).symm
      exact ⟨hP.symm ▸ hF, Or.inl (congrArg Node.status ha)⟩
    · obtain ⟨l, hl, ha⟩ := h
      have hdom := (AC.mem_live hl)
      obtain ⟨_, _, _, _, _, _, _, hdom, _⟩ := hdom
      change l.target = a at ha
      have hd : AC.domain sp A Φ Φ.tree a := ha ▸ hdom
      refine ⟨?_, Or.inr hd⟩
      obtain ⟨X, hX, hXa, -⟩ := hd
      have hP : P = X := beacon_of_root sp hco.1 hX.1 hXa
      exact hP.symm ▸ hX
  have har : P.root = a.root := by
    have hname : ∃ X ∈ Φ.tree, X.root = a.root :=
      AC.anchor_root (A := AC.unlock sp A Φ t Vw) (t := t) (AC.erase_F_mem hr)
    exact (AC.beacon_spec (sp := sp) (Φ := Φ) hname).2
  have hinit : a.status = .pending ∨ AC.domain sp A Φ Φ.tree ⟨P.root, a.status⟩ := by
    rw [har]
    exact hin.2
  obtain ⟨W, hW, hWr⟩ := proposer_headWalk_viable (A := A) (heads := Vw) hf hco hsl
    (fun X hX hnv => not_parentViable_of_not_viable hr hX hnv)
    (by
      rintro X ⟨X₀, hX, rfl⟩ C ⟨C₀, hC, rfl⟩ hp
      obtain ⟨st, h⟩ := (boundTree_iff.mp hb) C₀ hC.1 X₀ hX.1 hp
      cases st
      · exact h.2.2.elim
      · exact Or.inr h.2.2
      · exact Or.inl h.2.2)
    (by
      rintro X ⟨X₀, hX, rfl⟩ C ⟨C₀, hC, rfl⟩ hp
      have hi := (List.getElem?_eq_some_iff.mp hB.1).1
      exact proposal_read_ready_of_bound_child (D := X₀) (C := C₀) hc.1 hB hs hi.le hX.1 hC.1 hp)
    (ptc := AC.splitCount sp A Φ (sp.slot t) true) (anchor := a) hin.1 hinit
    (Set.ncard_le_ncard Set.inter_subset_left hf)
  have he : (AC.walk sp A Φ t true).2.1.root = W.root := by
    unfold AC.walk
    simp only [Bool.false_eq_true, ite_false, true_or, and_true, ite_true]
    exact hWr
  change AC.beacon sp Φ (AC.walk sp A Φ t true).2.1 ∈ Φ.viableHeads
  rw [beacon_of_root sp hco.1 (show W ∈ Φ.tree from by
    obtain ⟨X, hX, rfl⟩ := hW
    exact ⟨X, ⟨hX.1, hX.2.1⟩, rfl⟩) he.symm]
  exact hW

open Family Wire in
/-- A successful item ingest writes the FG block and then makes its AC block call. -/
private theorem accepted_ingest_pair {ep : EpbsParams} {p : Model.Public}
    (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n)
    {it : Item p.n} (hm : o.msg = .item it) {e}
    (he : e ∈ (CallLog.ingestLog L o ds origin).2)
    {B : Beacon p.n} (hc : e.cut = .fg (.block B true)) :
    ∃ e', (CallLog.ingestLog L o ds origin).2 = [e, e'] := by
  classical
  obtain ⟨dg, k, s, hlook, hauth, rfl, -, -, -, -, -, hacc, -, -⟩ :=
    CallLog.ingestLog_block L o ds origin hm he hc
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (hacc rfl)
  generalize hl : (CallLog.ingestLog L o ds origin).2 = l at he ⊢
  unfold CallLog.ingestLog at hl
  by_cases fwd : Forwarding o
  · simp [fwd, ← hl] at he
  by_cases seen : o ∈ L.seen
  · simp [fwd, seen, ← hl] at he
  by_cases fut : futureSlot L o
  · simp [fwd, seen, fut, ← hl] at he
  by_cases dep : missingDependency L o
  · simp [fwd, seen, fut, dep, ← hl] at he
  simp only [fwd, seen, fut, dep, ite_false, hm, hauth, hlook] at hl
  split at hl
  swap
  · rw [← hl] at he; cases he
  split at hl <;>
    (rw [← hl] at he ⊢
     unfold CallLog.entries Goldilocks.Node.onBlock at he ⊢
     split at he
     · cases he
     rename_i hslot
     simp only [hslot, ite_false] at *
     simp only [hf, List.map_cons, List.map_nil] at he ⊢
     rcases List.mem_cons.mp he with h | h
     · subst e; exact ⟨_, rfl⟩
     · rw [List.mem_singleton] at h
       subst e
       simp [Goldilocks.Node.acCall] at hc)

open Family Wire in
/-- The own ingest is a prefix of the propose duty's release log. -/
private theorem propose_release_log_prefix {ep : EpbsParams} {V : Type} [Fintype V]
    {E : Env V} (ρ : Model.Run (epbsFamily ep) E) (y : V) (nd : CallLog.EngineNode ep E)
    (s : Nat) {o} (ho : o ∈ (ρ.dutyStep y nd (.propose s)).2) :
    ∃ rest, (CallLog.dutyStepLog ρ y nd (.propose s)).2 = (CallLog.actLog nd.st (.propose s)).2 ++
      ((CallLog.recordOwnLog (act nd.st (.propose s)).1 o (Model.digests ρ.hash o)
        (some (.propose s))).2 ++ rest) := by
  classical
  rw (config := {transparency := .default}) [ρ.dutyStep_eq] at ho
  unfold CallLog.dutyStepLog
  dsimp only at ho ⊢
  split at ho
  swap
  · cases ho
  rename_i hsel
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsel)]
  dsimp only
  erw [CallLog.actLog_state]
  change o ∈ (Model.releaseAll _ ρ.hash (ρ.ownKey y) ⟨(act nd.st (.propose s)).1, nd.seen⟩
    (ρ.signedCandidate y (.propose s) (act nd.st (.propose s)).2)).2 at ho
  have hlen : (ρ.signedCandidate y (.propose s) (act nd.st (.propose s)).2).length ≤ 1 := by
    unfold Model.Run.signedCandidate
    split <;> exact (List.length_filterMap_le _ _).trans
      (FGProjection.Calls.act_propose_length nd.st s)
  generalize hC : ρ.signedCandidate y (.propose s) (act nd.st (.propose s)).2 = C at ho hlen ⊢
  match C, hlen with
  | [], _ => cases ho
  | [c], _ =>
    unfold Model.releaseAll at ho
    unfold CallLog.releaseAllLog
    split at ho
    · rename_i hseen
      rw [ite_eq_left_of_eq_true _ _ (eq_true hseen)]
      have hoc : o = c := by simpa [Model.releaseAll] using ho
      subst o
      exact ⟨_, rfl⟩
    · cases ho

open Family Wire in
/-- The protocol records its own release independent of how long the proposer stays honest. -/
private theorem proposed_own_accept_at_cut {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    {r : (epbsSystem ep V).Run} (hclean : CleanRun r) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) (hs : 0 < B.slot) :
    let y := r.2.key B.proposer
    ∃ (p : Nat) (e : LogEntry (params (Reads.atCut r y i))) (o : Object (Fintype.card V)),
      (eventLog r y i)[p]? = some e ∧
      e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) ∧
      p + 1 < (eventLog r y i).length := by
  classical
  intro y
  obtain ⟨htick, o, ho, it, hm, ha, hBeq⟩ := hB
  let t := 4 * r.1.ΔAC * (B.slot : Int)
  obtain ⟨htime, ⟨args, hmem, hobj⟩, -, -, hQ⟩ := released_item_propose_read hs htick ho hm
  obtain ⟨haw, hrel⟩ := released_item_dutyStep hs htick ho hm
  let start : CallLog.EngineNode ep r.1 :=
    ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i y).st t
      (Model.mempool r.2.inbox y t), (r.2.stateBefore i y).seen⟩
  let mid := (r.2.dutyStep y start (.tick t)).1
  let L := mid.st
  have hown : r.2.ownKey y = B.proposer := r.2.key.symm_apply_apply _
  have hkey : L.key = B.proposer := (dutyStep_key r.2 y start (.tick t)).trans
    ((atCut_key r y i).trans hown)
  have hatt : AttsSeen L := hQ AttsSeen (fun _ d h => h.act d) (fun _ o ds h => h.recordOwn o ds)
    (fun U _ _ h => (attsSeen_iff _).mpr ((attsSeen_iff U).mp h)) (attsSeen_atCut r y i)
  have hoff : OffersOk L := hQ OffersOk (fun _ d h => h.act d) (fun _ o ds h => h.recordOwn o ds)
    (fun U _ _ h => (offersOk_iff _).mpr ((offersOk_iff U).mp h)) (offersOk_atCut r y i)
  have hs' : B.slot - 1 + 1 = B.slot := by omega
  have ht : t = 4 * r.1.ΔAC * ((B.slot - 1 + 1 : Nat) : Int) := by rw [hs']
  obtain ⟨hLS, hNC⟩ := lockSlot_proposalRead r hclean.1 ht htick
  change AC.LockSlot (sp := params L) (B.slot - 1) L.node at hLS
  change AC.NodeChain (sp := params L) L.node at hNC
  have hr := (AC.nodeChain_iff.mp hNC).1
  have hF := (Store.cache_invariants _ _ _ _ hr).1
  have hslot : (params L).slot L.time = B.slot := by
    change L.time = t at htime
    rw [htime, ht]
    exact (slot_slotStart L (B.slot - 1)).trans hs'
  have hsl : it.slot = B.slot := (congrArg Goldilocks.Block.slot hBeq).symm
  have hko : o = .mk (.signed L.key (.proposer B.slot)) (.item it) args := by
    rw [hobj, hkey]
    change Model.Obj.mk (.signed (r.2.ownKey y) (Role.proposer it.slot)) _ _ = _
    rw [hsl, hown]
    rfl
  have hds : (Model.digests r.2.hash o).lookup it = some (r.2.hash it) :=
    (CallLog.dsFor_iff _ _ _).mp (CallLog.dsFor_digests o o (CallLog.mem_parts_self o)) it hm
  have hbeacon : it.beacon ep.genesisRoot (r.2.hash it) L.key = B := by rw [hkey, ← hBeq]
  have hfg : L.node.fg = (Reads.atCut r y i).node.fg := by
    change (proposalRead ep r i y (slotStart r B.slot)).node.fg = _
    rw [← hs', proposalRead_fg_eq_atCut]
  set O : Object (Fintype.card V) := .mk (.signed L.key (.proposer B.slot)) (.item it) args with hO
  subst hko
  have hslog := CallLog.ingestLog_own_proposal L B.slot hslot hF hatt hoff hmem
    (Model.digests r.2.hash O) hds (.own (some (.propose B.slot)) O true)
  rcases hslog with hstored | ⟨e, he, acc, hc⟩
  · exfalso
    rw [hbeacon] at hstored
    obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hstored
    have hXr := Store.Reachable.blocks_root hr hX
    have hXt : X ∈ L.node.fg.tree := by
      change L.node.fg.blocks X.root = some X
      rwa [hXr]
    have hXs := (AC.lockSlot_iff.mp hLS).1 X hXt
    rw [hfg] at hXt
    have hi := (List.getElem?_eq_some_iff.mp htick).1
    have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
    have hXf := fg_blocks_mono hclean.1 y hi.le hXt
    rcases FGProjection.RunCuts.final_block_prov r hn hXf with hgen | hwX
    · have hnot : B.root ≠ ep.genesisRoot := by
        rw [hBeq]
        change Wire.taggedRoot ep.genesisRoot (r.2.hash it) ≠ ep.genesisRoot
        unfold Wire.taggedRoot
        split <;> omega
      exact hnot (hXr.symm.trans (congrArg Goldilocks.Block.root hgen))
    · have hwB : WireProposal ep r B :=
        ⟨y, t, O, Or.inl ⟨i, Or.inl htick, ho⟩, O,
          (by rw [hO]; exact List.mem_cons_self), it, hm, ha, hBeq⟩
      have heq := wire_proposal_unique r hclean.1 hclean.2 hwX hwB hXr
      rw [heq] at hXs
      omega
  · rw [hbeacon] at hc
    obtain ⟨n, U, hrec⟩ := CallLog.recordOwnLog_item (act L (.propose B.slot)).1 O
      (Model.digests r.2.hash O) (some (.propose B.slot)) hm
    have hmem' : e ∈ (CallLog.recordOwnLog (act L (.propose B.slot)).1 O
        (Model.digests r.2.hash O) (some (.propose B.slot))).2 := by
      rw [hrec]; exact List.mem_append_left _ he
    have he₁ := CallLog.dutyStepLog_propose_recordOwn r.2 y mid B.slot hrel e hmem'
    obtain ⟨g, hg⟩ := eventLog_slotStart (r := r) hs htick haw
    have he₂ : e ∈ eventLog r y i := by
      rw [hg]
      refine List.mem_append_right _ (List.mem_append_left g ?_)
      rw [CallLog.dutyStepLog_state]
      exact he₁
    have horig := CallLog.ingestLog_origin _ _ _ _ e he
    cases acc with
    | false => exact (own_call_not_refused hclean.1 he₂ horig hc).elim
    | true =>
      obtain ⟨e', hpair⟩ := accepted_ingest_pair _ _ _ _ hm he hc
      change (CallLog.ingestLog (noteProposals (act L (.propose B.slot)).1 [O]
        (Model.digests r.2.hash O)) O (Model.digests r.2.hash O)
        (.own (some (.propose B.slot)) O true)).2 = [e, e'] at hpair
      obtain ⟨tail, hP⟩ := propose_release_log_prefix r.2 y mid B.slot hrel
      change (CallLog.dutyStepLog r.2 y mid (.propose B.slot)).2 =
        (CallLog.actLog mid.st (.propose B.slot)).2 ++
          ((CallLog.recordOwnLog (act L (.propose B.slot)).1 O (Model.digests r.2.hash O)
            (some (.propose B.slot))).2 ++ tail) at hP
      rw [hrec, hpair] at hP
      rw [CallLog.dutyStepLog_state] at hg
      rw [hP] at hg
      let A := (CallLog.dutyStepLog r.2 y start (.tick t)).2
      let a := (CallLog.actLog mid.st (.propose B.slot)).2
      obtain ⟨pre, post, hlog⟩ : ∃ pre post, eventLog r y i = pre ++ e :: e' :: post := by
        rw [hg]
        refine ⟨A ++ a, (CallLog.retryLog n U).2 ++ tail ++ g, ?_⟩
        simp only [a, List.append_assoc, List.cons_append, List.nil_append]
        rfl
      refine ⟨pre.length, e, O, ?_, horig, hc, ?_⟩
      · rw [hlog, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      · rw [hlog, List.length_append, List.length_cons, List.length_cons]; omega

open Family in
/-- The accepted cut of a positive-slot proposal in a clean run has
both height bounds. The FG calculation uses the raw parent and the rows the
proposer actually signed, not a reconstruction in a later store. -/
theorem own_proposal_height {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    {r : (epbsSystem ep V).Run} (hclean : CleanRun r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hfault : (r.2.point.faultyAt (evtTime r i)).card <
      2 * (params (Reads.atCut r (r.2.key B.proposer) i)).toParams.fg.q - Fintype.card V) :
    let y := r.2.key B.proposer
    ∃ p e o, (eventLog r y i)[p]? = some e ∧
      e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) ∧
      p + 1 < (eventLog r y i).length ∧
      let pre := fgBeforeCall r y i p
      let post := fgBeforeCall r y i (p + 1)
      pre.hmax - 1 ≤ (post.σ B.root).h ∧ pre.hj < (post.σ B.root).h := by
  intro y
  have hs : 0 < B.slot := by
    obtain ⟨htick, o, ho, it, hm, ha, _⟩ := hB
    exact (released_proposer_item_tick ⟨i, Or.inl htick, ho⟩ hm ha).1
  obtain ⟨p, e, o, he, ho, hc, hnext⟩ := proposed_own_accept_at_cut hclean hB hs
  obtain ⟨D, hD, hpar, hrows, -⟩ := own_accept_parent_inputs he ho hc
  have hstore := (own_propose_index he ho hc).1
  have htime : evtTime r i = slotStart r B.slot := by
    simp only [evtTime, Model.Run.cutTime, hB.1, Model.Event.time, slotStart]
  rw [htime] at hstore
  let L := proposalRead ep r i y (slotStart r B.slot)
  let W := (AC.walk (params L) (eraseState L.node.ac) (eraseFrame L.node.fg.toFrame)
    (slotStart r B.slot) true).2.2.head
  have hV : W ∈ (eraseFrame L.node.fg.toFrame).viableHeads :=
    proposal_read_walk_parent_viable hclean hB hs hfault
  obtain ⟨X, ⟨hX, -, hXV⟩, hXW⟩ := hV
  obtain ⟨-, _, _, _, _, _, hWp, -, -, -⟩ := proposed_walk_read hB hs
  change B.parent = some W.root at hWp
  have hXD : X.root = D.root := by
    rw [← show (eraseBlock X).root = X.root from rfl, hXW]
    exact Option.some.inj (hWp.symm.trans hpar)
  have hD' := hD
  rw [hstore, Store.toFrame_tree] at hD'
  have hDb := hD'.1
  change L.node.fg.blocks X.root = some X at hX
  change L.node.fg.blocks D.root = some D at hDb
  rw [hXD, hDb] at hX
  obtain rfl : D = X := Option.some.inj hX
  exact ⟨p, e, o, he, ho, hc, hnext,
    accepted_proposal_height he hc hpar (hstore.symm ▸ hD'.1) (hstore.symm ▸ hXV) hrows⟩

/-- The frozen proposal-height field, with safety measured at the proposal cut. -/
theorem acHealing_proposal_height {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ lo hi M top J,
      FrameWindow r lo hi M top J → ∀ i B, Proposed ep r i B →
      lo ≤ evtTime r i → evtTime r i ≤ hi →
      let y := r.2.key B.proposer
      r.2.point.HonestAt y (evtTime r i) →
      (r.2.point.faultyAt (evtTime r i)).card <
        2 * (Family.params (Reads.atCut r y i)).toParams.fg.q - Fintype.card V →
      ∃ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i)))
          (o : Wire.Object (Fintype.card V)),
        (eventLog r y i)[p]? = some e ∧
        e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) ∧
        let pre := fgBeforeCall r y i p
        let post := fgBeforeCall r y i (p + 1)
        pre.hmax - 1 ≤ (post.σ B.root).h ∧ pre.hj < (post.σ B.root).h := by
  intro r hclean lo hi M top J hw i B hB hlo hhi y hy hfault
  obtain ⟨p, e, o, he, ho, hc, -, hh⟩ := own_proposal_height hclean hB hfault
  exact ⟨p, e, o, he, ho, hc, hh⟩

open Family in
/-- A healthy proposal supplies its indexed acceptance and the following AC cut. -/
theorem own_proposal_height_index_of_healthy {ep : EpbsParams} {V : Type}
    [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} {g : Time} (hh : HealthyRun r g)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) :
    let y := r.2.key B.proposer
    ∃ (q : Nat) (e : LogEntry (params (Reads.atCut r y i))),
      evtTime r i = slotStart r B.slot ∧ (eventLog r y i)[q]? = some e ∧
      e.cut = .fg (.block B true) ∧ q + 1 < (eventLog r y i).length ∧
      (fgBeforeCall r y i q).hmax - 1 ≤ ((fgBeforeCall r y i (q + 1)).σ B.root).h ∧
      (fgBeforeCall r y i q).hj < ((fgBeforeCall r y i (q + 1)).σ B.root).h := by
  intro y
  have ht : evtTime r i = slotStart r B.slot := by
    simp only [evtTime, Model.Run.cutTime, hB.1.1, Model.Event.time, slotStart]
  have hti := hh.1.1.in_horizon _ (List.mem_of_getElem? hB.1.1)
  have hle : evtTime r i ≤ r.2.horizon := by
    simpa only [evtTime, Model.Run.cutTime, hB.1.1] using hti.2
  have hf := Finset.card_le_card (r.2.faultyAt_mono hle)
  have hhf := horizon_faults_below_intersection hh.2.2.2.1.1
  have heq : ({k | r.2.point.HonestAt (r.2.key k) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ =
      r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
    ext k
    simp [EnvPoint.HonestAt]
  have hrange : (↑(r.2.point.faultyAt r.2.horizon) : Set V) ⊆ Set.range r.2.key := by
    rw [r.2.key.surjective.range_eq]
    exact Set.subset_univ _
  rw [heq, Set.ncard_preimage_of_injective_subset_range r.2.key.injective hrange,
    Set.ncard_coe_finset] at hhf
  obtain ⟨q, e, -, hq, -, hc, hn, hheight⟩ := own_proposal_height hh.1 hB.1 (hf.trans_lt hhf)
  exact ⟨q, e, ht, hq, hc, hn, hheight⟩

/-- The proposal return and the direct acceptance of its signed release, with the
same FG store at both cuts and the store write replayed at the acceptance. -/
def SignedProposalCut {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (i : Nat) (B : Beacon (Fintype.card V)) : Prop :=
  let y := r.2.key B.proposer
  let sp := Family.params (Reads.atCut r y i)
  ∃ q p, q < p ∧ ∃ e e' : LogEntry sp,
    (eventLog r y i)[q]? = some e ∧ (eventLog r y i)[p]? = some e' ∧
    ∃ ℓ, e.cut = .ac ℓ ∧ e.origin = .duty (.propose B.slot) ∧ ℓ.call = .proposal ∧
    ∃ d h, ((epbsAC sp).proposal e.acPre ℓ.frame (evtTime r i)).2 = some (d, h) ∧
    ∃ o ∈ r.2.releasesAt i, SignedProposal ep r o B ∧
      e'.origin = .own (some (.propose B.slot)) o true ∧ e'.cut = .fg (.block B true) ∧
    ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ B.parent = some D.root ∧
      let proposalStore := fgBeforeCall r y i q
      let pre := fgBeforeCall r y i p
      proposalStore = pre ∧ ℓ.frame = proposalStore.toFrame ∧ D ∈ pre.tree ∧
      B.fgView.atts = pre.proposalAttestations d.head ∧
      pre.onBlock B = some (fgBeforeCall r y i (p+1))

/-- At the signed proposal's own acceptance cut, the payload covers every row
the raw parent selects in that exact store. -/
theorem SignedProposalCut.accepted_parent_rows {ep : EpbsParams} {V : Type} [Fintype V]
    [DecidableEq V] {r : (epbsSystem ep V).Run} {i : Nat} {B : Beacon (Fintype.card V)}
    (h : SignedProposalCut r i B) :
    let y := r.2.key B.proposer
    ∃ p e o D, (eventLog r y i)[p]? = some e ∧
      e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) ∧
      B.parent = some D.root ∧ D ∈ (fgBeforeCall r y i p).tree ∧
      ∀ a ∈ (fgBeforeCall r y i p).proposalAttestations D, a ∈ B.fgPayload := by
  obtain ⟨_, p, _, _, e, _, hp, _, _, _, _, d, _, _, o, _, _, ho, hc, D, _, hd, hpar,
    _, _, hD, hatts, _⟩ := h
  refine ⟨p, e, o, D, hp, ho, hc, hpar, hD, fun a ha => ?_⟩
  change a ∈ B.fgView.atts
  rw [hatts, ← hd]
  apply proposalAttestations_subset_erase hD _ a ha
  intro X hX Y hY hroot
  change (fgBeforeCall r (r.2.key B.proposer) i p).blocks X.root = some X at hX
  change (fgBeforeCall r (r.2.key B.proposer) i p).blocks Y.root = some Y at hY
  rw [hroot, hY] at hX
  exact Option.some.inj hX.symm

open Classical Family Wire in
/-- The item candidate and the logged proposer read use the same parent and FG
attestations. The proposing duty itself does not change the FG store. -/
theorem actLog_propose_item {ep : EpbsParams} {p : Model.Public}
    (L : Local ep p) (s : Nat) {it : Item p.n} {args : List (Object p.n)}
    (hm : (Model.Msg.item it, args) ∈ (act L (.propose s)).2) :
    ∃ (e : LogEntry (params L)) (ℓ : ACLabel (epbsAC (params L))), ∃ d h,
      (CallLog.actLog L (.propose s)).2 = [e] ∧
      e.origin = .duty (.propose s) ∧ e.cut = .ac ℓ ∧ ℓ.call = .proposal ∧
      ℓ.frame = L.node.fg.toFrame ∧
      ((epbsAC (params L)).proposal e.acPre ℓ.frame L.time).2 = some (d, h) ∧
      parentRoot ep.genesisRoot it.parent = d.head.root ∧
      it.atts = L.node.fg.proposalAttestations d.head ∧
      (CallLog.actLog L (.propose s)).1.1.node.fg = L.node.fg := by
  have hr : (Goldilocks.Node.acProposal L.node L.time).2.2 =
      ((epbsAC (params L)).proposal L.node.ac L.node.fg.toFrame L.time).2 := rfl
  cases he : ((epbsAC (params L)).proposal L.node.ac L.node.fg.toFrame L.time).2 with
  | none =>
    simp only [act, hr, he, List.not_mem_nil] at hm
  | some out =>
    obtain ⟨d, h⟩ := out
    simp only [act, hr, he, List.mem_singleton, Prod.mk.injEq, Model.Msg.item.injEq] at hm
    obtain ⟨rfl, _⟩ := hm
    let post := (Goldilocks.Node.acProposal L.node L.time).1.ac
    refine ⟨⟨.duty (.propose s), .ac ⟨.proposal, L.node.fg.toFrame, []⟩, L.node.ac, post⟩,
      _, d, h, ?_, rfl, rfl, rfl, rfl, he, FGProjection.Calls.parentRoot_parentRef _ _, rfl, ?_⟩
    · simp only [CallLog.actLog, hr, he]
      rfl
    · rw [CallLog.actLog_state]
      simp only [act]
      split <;> rfl

open Classical Family Wire in
/-- Direct own admission starts with the accepted FG block and its paired AC block
call, before any retry. The AC block call reads the post-admission FG frame. -/
theorem recordOwnLog_accepted_item {ep : EpbsParams} {p : Model.Public}
    (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (it : Item p.n) (k : Fin p.n) (s digest : Nat)
    (hm : o.msg = .item it) (hk : o.auth = .signed k (.proposer s))
    (hd : ds.lookup it = some digest)
    (hseen : o ∉ L.seen) (hfuture : ¬ futureSlot L o)
    (hready : ¬ missingDependency (noteProposals L [o] ds) o)
    (hs : it.slot = s) (hbid : it.header.bid.slot = s)
    (hparent : ∃ P, L.node.fg.blocks (parentRoot ep.genesisRoot it.parent) = some P ∧
      (it.header.parentPayload = none ∨ it.header.parentPayload = some P.acPayload.bid.digest))
    (hatts : ∀ a ∈ it.atts, a.WellFormed ∧ ∃ x ∈ o.parts,
      x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a))
    (hbuilder : it.header.bid.builder = k ∨ Family.backed o.parts (.bid it.header.bid))
    (htime : it.slot ≤ (params L).toParams.slotOf L.time)
    (hnew : (L.node.fg.blocks (it.beacon ep.genesisRoot digest k).root).isNone)
    (haccept : (L.node.fg.onBlock (it.beacon ep.genesisRoot digest k)).isSome) :
    ∃ e e' ℓ, (CallLog.recordOwnLog L o ds (some (.propose s))).2[0]? = some e ∧
      (CallLog.recordOwnLog L o ds (some (.propose s))).2[1]? = some e' ∧
      e.origin = .own (some (.propose s)) o true ∧
      e.cut = .fg (.block (it.beacon ep.genesisRoot digest k) true) ∧
      e'.cut = .ac ℓ ∧ ℓ.call = .block (it.beacon ep.genesisRoot digest k) ∧
      (L.node.fg.onBlock (it.beacon ep.genesisRoot digest k)).map (·.toFrame) = some ℓ.frame := by
  classical
  obtain ⟨post, hpost⟩ := Option.isSome_iff_exists.mp haccept
  have ht : ¬ (params L).toParams.slotOf L.time < (it.beacon ep.genesisRoot digest k).slot :=
    Nat.not_lt.mpr htime
  have hfuture' : ¬ futureSlot (noteProposals L [o] ds) o := hfuture
  have hseen' : o ∉ (noteProposals L [o] ds).seen := hseen
  have hg : (L.node.fg.blocks (it.beacon ep.genesisRoot digest k).root).isNone ∧
      it.slot = s ∧ it.header.bid.slot = s ∧
      (∃ P, L.node.fg.blocks (parentRoot ep.genesisRoot it.parent) = some P ∧
        (it.header.parentPayload = none ∨ it.header.parentPayload = some P.acPayload.bid.digest)) ∧
      (∀ a ∈ it.atts, a.WellFormed ∧ ∃ x ∈ o.parts,
        x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
      (it.header.bid.builder = k ∨ Family.backed o.parts (.bid it.header.bid)) :=
    ⟨hnew, hs, hbid, hparent, hatts, hbuilder⟩
  have hfirst : ∃ e e' ℓ, (CallLog.ingestLog (noteProposals L [o] ds) o ds
      (.own (some (.propose s)) o true)).2 = [e, e'] ∧
      e.origin = .own (some (.propose s)) o true ∧
      e.cut = .fg (.block (it.beacon ep.genesisRoot digest k) true) ∧
      e'.cut = .ac ℓ ∧ ℓ.call = .block (it.beacon ep.genesisRoot digest k) ∧
      ℓ.frame = post.toFrame := by
    have hnotForward : ¬ Forwarding o := not_forwarding_of_msg
      (by intro t; rw [hm]; exact nofun) (by intro t m; rw [hm]; exact nofun)
    unfold CallLog.ingestLog
    rw [ite_eq_right hnotForward, ite_eq_right hseen', ite_eq_right hfuture', ite_eq_right hready]
    simp only [hm, hk, hd]
    erw [ite_eq_left hg]
    simp only [apply_ite Prod.snd, Goldilocks.Node.onBlock]
    erw [ite_eq_right ht, hpost]
    simp only [CallLog.entries, List.map_cons, List.map_nil, ite_self]
    exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e, e', ℓ, he, ho, hc, hc', hcall, hf⟩ := hfirst
  refine ⟨e, e', ℓ, ?_, ?_, ho, hc, hc', hcall, ?_⟩
  · simp only [CallLog.recordOwnLog, hm, he, List.cons_append, List.getElem?_cons_zero]
  · simp only [CallLog.recordOwnLog, hm, he, List.cons_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
  · rw [hpost, Option.map_some, hf]

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {y : V} {i p : Nat}
  {e : LogEntry (Family.params (Reads.atCut r y i))} {B : Beacon (Fintype.card V)}
  {acp₀ : Header (Fintype.card V)}

/-- Replay the indexed block cut, rather than the whole event, to read its post-state. -/
theorem fgBeforeCall_succ_of_accepted (he : (eventLog r y i)[p]? = some e)
    (hc : e.cut = .fg (.block B true)) :
    fgBeforeCall r y i (p+1) = ((fgBeforeCall r y i p).onBlock B).getD (fgBeforeCall r y i p) := by
  simp only [fgBeforeCall, List.take_add_one, he, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, hc]

/-- At an accepted block cut, viability bounds the child's height by the predecessor of
the pre-call maximum. If the bound does not already put it above justification, the
parent is at the justified height and descends from the cached justification. -/
theorem accepted_proposal_height_of_viable (he : (eventLog r y i)[p]? = some e)
    (hc : e.cut = .fg (.block B true)) {D : Beacon (Fintype.card V)}
    (hp : B.parent = some D.root)
    (hr : (fgBeforeCall r y i p).Reachable acp₀)
    (hv : (fgBeforeCall r y i p).IsViable D)
    (ha : ((fgBeforeCall r y i p).onBlock B).isSome) :
    let pre := fgBeforeCall r y i p
    let post := fgBeforeCall r y i (p+1)
    pre.hmax - 1 ≤ (post.σ B.root).h ∧
      (pre.hj < (post.σ B.root).h ∨ (pre.σ D.root).h = pre.hj ∧ pre.Anc pre.J D) := by
  dsimp only
  rw [fgBeforeCall_succ_of_accepted he hc]
  obtain ⟨post, ha⟩ := Option.isSome_iff_exists.mp ha
  rw [ha]
  obtain ⟨pr, σ, -, -, hpr, hs, -, hw, -⟩ := Store.onBlock_fields ha
  have hroot := Option.some.inj (hpr.symm.trans hp)
  subst pr
  simp only [Option.getD_some, hw, Function.update_self]
  have hmono : ((fgBeforeCall r y i p).σ D.root).h ≤ σ.h := by
    rcases (Store.step_fields hs).1 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hj := Consensus.ProtocolBlocks.hj_lt_hmax_of_reachable hr
  rcases (Store.isViable_iff _ _).mp hv with h | ⟨h, hgap | hJ⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · by_cases hh : (fgBeforeCall r y i p).hj < σ.h
    · exact ⟨by omega, Or.inl hh⟩
    · exact ⟨by omega, Or.inr ⟨by omega, hJ⟩⟩

end Consensus.EpbsGoldilocks

end
