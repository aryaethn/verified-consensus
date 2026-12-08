module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Locks

@[expose] public section

/-! # Healthy kit: optimistic confirmation, views and the head walk on chain frames

Kernel-evaluable copies of `optimisticSelect`, `optimistic`, `views`, `chooseStatus` and
`headWalk`, each with its equation on a chain frame rooted at its first block. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Goldilocks.AC

variable {sp : ACParams} {c : List (Beacon sp.n)} {F : Beacon sp.n} {hr : List Nat}

instance (A : State sp.n) (t : Time) : Decidable (AC.joined sp A t) := by
  unfold AC.joined; infer_instance

/-! ## Optimistic confirmation -/

/-- `Confirmation.optimisticSelect`, computable. -/
def optimisticSelectC (sp : ACParams) (c : List (Beacon sp.n)) (t : Time) (joined : Prop)
    [Decidable joined] (veto : Node → Prop) [DecidablePred veto] (V : Declaration sp.n Node) :
    Option Node :=
  let s := sp.slot t
  if joined ∧ 0 < s ∧ t < sp.ts s + 2 * sp.Δ then
    deepestN c fun x => candC c s x ∧ ¬veto x ∧
      3 * sp.committeeSize ≤ 4 * (actualC c { V with held := V.support } x).card
  else none

theorem Rooted.optimisticSelect_eq (hc : Rooted c F) (t : Time) (joined : Prop) [Decidable joined]
    {veto : Node → Prop} (vetoc : Node → Prop) [DecidablePred vetoc] (hv : ∀ x, veto x ↔ vetoc x)
    (V : Declaration sp.n Node) :
    Confirmation.optimisticSelect sp (chainFrame c F hr) t joined veto V =
      optimisticSelectC sp c t joined vetoc V := by
  unfold Confirmation.optimisticSelect optimisticSelectC
  dsimp only
  by_cases h : joined ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ
  · simp only [h, and_self, ↓reduceIte]
    refine hc.chain.deepest_eq _ (fun x => by rw [hc.candidate_iff, hv, hc.chain.actual_eq])
      (fun x hx => by obtain ⟨B, hB, h, -⟩ := hx.1; exact ⟨B, hB, h⟩)
  · simp only [h, ↓reduceIte]

/-- `AC.optimistic`, computable. -/
def optimisticC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (F : Beacon sp.n)
    (hr : List Nat) (t : Time) : State sp.n :=
  let V := headViewC A c (sp.slot t) ⊤
  let A := if AC.joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ then
    {A with tallies := ⟨.optimistic, chainFrame c F hr, t, sp.slot t, V, none, none, none⟩ ::
      A.tallies} else A
  match optimisticSelectC sp c t (AC.joined sp A t) (vetoC sp A c F hr t) V with
  | none => A
  | some x => {recordC sp A c x with
      locks := ⟨x, sp.slot t, true, fastExpiryC sp A c hr t (sp.slot t)⟩ :: liveC sp A c hr t}

theorem Rooted.optimistic_eq (hc : Rooted c F) (A : State sp.n) (t : Time) :
    AC.optimistic sp A (chainFrame c F hr) t = optimisticC sp A c F hr t := by
  unfold AC.optimistic optimisticC
  rw [headView_eq]
  dsimp only
  by_cases hw : AC.joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ
  all_goals
    simp only [hw, and_self, ↓reduceIte]
    rw [hc.optimisticSelect_eq t _ _ (hc.veto_iff _ t)]
    split
    · rename_i heq; rw [heq]
    · rename_i heq; rw [heq]; simp only [hc.chain.record_eq, hc.fastExpiry_eq, hc.live_eq]

/-! ## Views -/

instance {n : Nat} (pool : Pool n Node) (v : HeadVote n) : Decidable (pool.counts v) := by
  unfold Pool.counts; infer_instance

/-- A chain-frame candidate has no conflicting received proposal root for its slot. -/
def uniqueProposalC (A : State sp.n) (c : List (Beacon sp.n)) (s : Nat) (B : Beacon sp.n) : Prop :=
  B ∈ c ∧ B.slot = s ∧ ∀ e ∈ A.proposalReceipts, e.1 = s → e.2 = B.root

instance (A : State sp.n) (s : Nat) (B : Beacon sp.n) : Decidable (uniqueProposalC A c s B) := by
  unfold uniqueProposalC; infer_instance

theorem uniqueProposal_iff (A : State sp.n) (s : Nat) (B : Beacon sp.n) :
    AC.uniqueProposal sp A (chainFrame c F hr) s B ↔ uniqueProposalC A c s B := by
  simp only [AC.uniqueProposal, uniqueProposalC, mem_tree]
  constructor
  · rintro ⟨hb, hs, h⟩
    exact ⟨hb, hs, fun ⟨u, r⟩ he hu => h r (hu ▸ he)⟩
  · rintro ⟨hb, hs, h⟩
    exact ⟨hb, hs, fun r he => h (s,r) he rfl⟩

def fullBoundC (A : State sp.n) (c : List (Beacon sp.n)) (s : Nat) (B : Beacon sp.n) : Prop :=
  ∃ C ∈ c, uniqueProposalC A c s C ∧ ChildBinds B C .full

instance (A : State sp.n) (s : Nat) (B : Beacon sp.n) : Decidable (fullBoundC A c s B) := by
  unfold fullBoundC; infer_instance

theorem fullBound_iff (A : State sp.n) (s : Nat) (B : Beacon sp.n) :
    AC.fullBound sp A (chainFrame c F hr) s B ↔ fullBoundC A c s B := by
  simp only [AC.fullBound, fullBoundC, uniqueProposal_iff]
  exact ⟨fun ⟨C, hC, hB⟩ => ⟨C, hC.1, hC, hB⟩, fun ⟨C, _, hC, hB⟩ => ⟨C, hC, hB⟩⟩

def splitCountC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (s : Nat)
    (proposer : Bool) (B : Beacon sp.n) : PtcCount sp.n :=
  ptcCount A.ptc B.slot ⟨B.root,B.acPayload.bid.digest,true⟩ (freeze sp s)
    proposer (decide (fullBoundC A c s B))

theorem splitCount_eq (A : State sp.n) (s : Nat) (proposer : Bool) :
    AC.splitCount sp A (chainFrame c F hr) s proposer = splitCountC sp A c s proposer := by
  funext B
  unfold AC.splitCount splitCountC
  rw [propext (fullBound_iff A s B)]
  inst_congr

/-- `AC.views`, computable. -/
def viewsC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (t : Time) (proposer : Bool) :
    Declaration sp.n Node :=
  let s := sp.slot t
  if s = 0 then ⟨∅,∅⟩ else
    let cut := if proposer then ⊤ else ETime.of (freeze sp s)
    let h := headViewC A c (s-1) cut
    let ds := (A.blocks.map Prod.fst).filter fun B => uniqueProposalC A c s B
    if proposer then h else
      mergeC h (s-1) (ds.map fun B => A.declarations B.root) A.heads.counts
        (fun v => headStampC A c v < ⊤)

theorem views_eq (A : State sp.n) (t : Time) (proposer : Bool) :
    AC.views sp A (chainFrame c F hr) t proposer = viewsC sp A c t proposer := by
  unfold AC.views viewsC
  simp only [headView_eq, merge_eq, headStamp_eq, uniqueProposal_iff]
  inst_congr

/-! ## Status choice and the head walk -/

/-- `FullHeld` for the held envelopes, computable. -/
def fullHeldC (A : State sp.n) (B : Beacon sp.n) : Prop := ∃ e ∈ A.envelopes, e.1.Binds B id

instance (A : State sp.n) (B : Beacon sp.n) : Decidable (fullHeldC A B) := by
  unfold fullHeldC; infer_instance

theorem fullHeld_iff (A : State sp.n) (B : Beacon sp.n) : FullHeld A.holds id B ↔ fullHeldC A B :=
  ⟨fun ⟨P, ⟨u, h⟩, hb⟩ => ⟨(P, u), h, hb⟩, fun ⟨⟨P, u⟩, h, hb⟩ => ⟨P, ⟨u, h⟩, hb⟩⟩

/-- `directMajority`, computable. -/
def directMajorityC {n : Nat} (B : Beacon n) (ptc : PtcCount n) : Prop :=
  ptc.participants.card <
    2 * (if ptc.target = ⟨B.root, B.acPayload.bid.digest, true⟩ then ptc.yes else 0)

instance {n : Nat} (B : Beacon n) (ptc : PtcCount n) : Decidable (directMajorityC B ptc) := by
  unfold directMajorityC; infer_instance

theorem directMajority_iff {n : Nat} (B : Beacon n) (ptc : PtcCount n) :
    directMajority B ptc ↔ directMajorityC B ptc := by
  unfold directMajority directMajorityC PtcCount.score
  inst_congr

/-- `chooseStatus` on a chain, computable. -/
def chooseStatusC (A : State sp.n) (c : List (Beacon sp.n)) (_hr : List Nat) (slot : Nat)
    (B : Beacon sp.n) (ptc : PtcCount sp.n) (viable : Node → Prop) [DecidablePred viable]
    (votes : Declaration sp.n Node) : Status :=
  if slot ≤ B.slot then .pending
  else if slot = B.slot + 1 then
    let f := scoreC votes (Ext c ⟨B.root, .full⟩) true
    let e := scoreC votes (Ext c ⟨B.root, .empty⟩) true
    if viable ⟨B.root, .full⟩ ∧ fullHeldC A B then
      if ¬viable ⟨B.root, .empty⟩ ∨ e < f ∨ (e = f ∧ directMajorityC B ptc) then .full else .empty
    else if viable ⟨B.root, .empty⟩ then .empty else .pending
  else
    let f := scoreC votes (Ext c ⟨B.root, .full⟩) true
    let e := scoreC votes (Ext c ⟨B.root, .empty⟩) true
    let fullEligible := viable ⟨B.root, .full⟩ ∧
      (¬viable ⟨B.root, .empty⟩ ∨ (participantsC votes).card < 2 * f)
    if fullEligible ∧ (¬viable ⟨B.root, .empty⟩ ∨ e ≤ f) then .full
    else if viable ⟨B.root, .empty⟩ then .empty else .pending

theorem Chain.chooseStatus_eq (hc : Chain c) (A : State sp.n) (anchor : Node) (slot : Nat)
    (B : Beacon sp.n) (heads : Declaration sp.n Node) (ptc : PtcCount sp.n)
    {viable : Node → Prop} (vc : Node → Prop) [DecidablePred vc] (hv : ∀ x, viable x ↔ vc x)
    (votes : Declaration sp.n Node) :
    chooseStatus (chainFrame c F hr) anchor slot B heads ptc viable A.holds id votes =
      chooseStatusC A c hr slot B ptc vc votes := by
  have hv' : viable = vc := funext fun x => propext (hv x)
  subst hv'
  unfold chooseStatus chooseStatusC ForkChoice.olderStatus
  dsimp only
  rw [fullHeld_iff, directMajority_iff]
  repeat rw [extends_eq hc]
  repeat rw [score_eq]
  repeat rw [participants_eq]
  inst_congr

/-- The block of the chain whose parent is `B`. -/
def nextC {n : Nat} (c : List (Beacon n)) (B : Beacon n) : Option (Beacon n) :=
  c.find? fun C => C.parent == some B.root

/-- `headWalk` on a chain, computable. -/
def headWalkC (A : State sp.n) (c : List (Beacon sp.n)) (hr : List Nat) (slot : Nat)
    (ptc : Beacon sp.n → PtcCount sp.n) (beaconVotes : Declaration sp.n Node) (dom : Node → Prop)
    [DecidablePred dom] : Nat → Beacon sp.n → Status → Node
  | fuel, B, initial =>
    let status := if initial = .pending then
      chooseStatusC A c hr slot B (ptc B) dom beaconVotes else initial
    let here : Node := ⟨B.root, status⟩
    match fuel with
    | 0 => here
    | k + 1 => match nextC c B with
      | none => here
      | some C =>
        if dom ⟨C.root, .pending⟩ ∧ ChildBinds B C status ∧ (¬(B.root ∈ hr) ∨ C.slot = slot ∨
            (participantsC beaconVotes).card <
              2 * scoreC beaconVotes (Ext c ⟨C.root, .pending⟩) true) then
          headWalkC A c hr slot ptc beaconVotes dom k C .pending
        else here

theorem Chain.child_eq_next (hc : Chain c) {B C : Beacon sp.n} (hB : B ∈ c) (hC : C ∈ c)
    (h : C.parent = some B.root) : nextC c B = some C := by
  obtain ⟨i, hi, rfl, rfl⟩ := hc.parent_index hB hC h
  unfold nextC
  cases hf : c.find? (fun C => C.parent == some c[i].root) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simpa using h) (hf _ hC)
  | some D =>
    have hD := List.mem_of_find?_eq_some hf
    have hDp : D.parent = some c[i].root := by simpa using List.find?_some hf
    obtain ⟨j, hj, hjD, hjC⟩ := hc.parent_index (List.getElem_mem (by omega)) hD hDp
    have : j = i := hc.root_inj (by omega) (by omega) (by rw [hjD])
    subst this
    rw [← hjC]

theorem next_mem {B C : Beacon sp.n} (h : nextC c B = some C) :
    C ∈ c ∧ C.parent = some B.root :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem Chain.headWalk_eq (hc : Chain c) (A : State sp.n) (anchor : Node) (slot : Nat)
    (heads : Declaration sp.n Node) (ptc : Beacon sp.n → PtcCount sp.n) (bv : Declaration sp.n Node)
    {dom : Node → Prop} (dc : Node → Prop) [DecidablePred dc] (hd : ∀ x, dom x ↔ dc x) :
    ∀ fuel B initial, B ∈ c →
      headWalk (chainFrame c F hr) anchor slot heads ptc bv dom A.holds id fuel B initial =
        headWalkC A c hr slot ptc bv dc fuel B initial := by
  have hd' : dom = dc := funext fun x => propext (hd x)
  subst hd'
  intro fuel
  induction fuel with
  | zero =>
    intro B initial _
    unfold headWalk headWalkC
    rw [hc.chooseStatus_eq A anchor slot B heads (ptc B) _ (fun _ => Iff.rfl)]
  | succ k ih =>
    intro B initial hB
    rw [headWalk, headWalkC]
    rw [hc.chooseStatus_eq A anchor slot B heads (ptc B) _ (fun _ => Iff.rfl)]
    dsimp only
    generalize (if initial = .pending then chooseStatusC A c hr slot B (ptc B) dom bv
      else initial) = st
    simp only [mem_tree, mem_heads, extends_eq hc, score_eq, participants_eq]
    have elig : ∀ D, D ∈ c → ((D ∈ (chainFrame c F hr).tree ∧ dom ⟨D.root, .pending⟩ ∧
        ChildBinds B D st ∧ (B ∉ (chainFrame c F hr).viableHeads ∨ D.slot = slot ∨
          bv.participants.card < 2 * bv.score (Extends (chainFrame c F hr) ⟨D.root, .pending⟩)
            true)) ↔ (dom ⟨D.root, .pending⟩ ∧ ChildBinds B D st ∧ (¬(B.root ∈ hr) ∨
              D.slot = slot ∨ (participantsC bv).card <
                2 * scoreC bv (Ext c ⟨D.root, .pending⟩) true))) := by
      intro D hD
      simp only [mem_tree, mem_heads, extends_eq hc, score_eq, participants_eq, hD, hB, true_and]
    cases hn : nextC c B with
    | none =>
      dsimp only
      split
      · rename_i h
        exfalso
        obtain ⟨C, ⟨hC, -, hb, -⟩, -⟩ := h
        rw [hc.child_eq_next hB hC hb.1] at hn
        cases hn
      · rfl
    | some C =>
      obtain ⟨hC, -⟩ := next_mem hn
      have uniq : ∀ D, D ∈ c → ChildBinds B D st → D = C := by
        intro D hD hb
        have := hc.child_eq_next hB hD hb.1
        rw [hn] at this
        exact (Option.some.inj this).symm
      dsimp only
      split
      · rename_i h
        have hD := (Exists.choose_spec h).1
        have hch : h.choose = C := uniq _ hD.1 hD.2.2.1
        rw [hch] at hD
        clear hch
        rw [ite_eq_left_of_eq_true _ _ (eq_true ((elig C hC).1 hD)), ← ih C .pending hC]
        congr 1
        generalize_proofs p
        exact uniq _ (Exists.choose_spec p).1.1 (Exists.choose_spec p).1.2.2.1
      · rename_i h
        refine (ite_eq_right_of_eq_false _ _ (eq_false fun he => h ⟨C, (elig C hC).2 he, ?_⟩)).symm
        intro E hE
        obtain rfl := uniq E hE.1 hE.2.2.1
        exact Or.inr ⟨rfl, le_rfl⟩

/-! ## The walk -/

/-- The restricted voter domain of the walk on a chain. -/
def restrictC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (s : Nat)
    (B : Beacon sp.n) :
    Prop :=
  targetStampC A ⟨B.root, .pending⟩ < ETime.of (Goldilocks.AC.freeze sp s) ∨
    ∃ C ∈ c, C.slot = s ∧ B.slot ≤ C.slot

instance (A : State sp.n) (s : Nat) : DecidablePred (restrictC sp A c s) := by
  unfold restrictC; infer_instance

/-- Whether the walk ignores the voter domain restriction. -/
def unrC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (hr : List Nat) (t : Time)
    (proposer atPtc : Bool) : Prop :=
  proposer ∨ atPtc ∨ ¬∃ B ∈ c, vtP c hr (restrictC sp A c (sp.slot t)) B

instance (A : State sp.n) (t : Time) (proposer atPtc : Bool) :
    Decidable (unrC sp A c hr t proposer atPtc) := by
  unfold unrC; infer_instance

/-- Finite chain form of the fresh FULL freeze test. -/
def freshC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (s : Nat) (x : Node) :=
  ∀ B ∈ c, B.slot + 1 = s → x = ⟨B.root,.full⟩ →
    fullBoundC A c s B ∨
    let cut := Goldilocks.AC.freeze sp s
    (∃ e ∈ A.blocks, e.1 = B ∧ e.2 < cut) ∧ ∃ e ∈ A.envelopes,
      e.1.Binds B id ∧ e.2 < cut ∧ ∃ o ∈ A.observations, o.1 = payloadId B ∧ o.2 < cut

instance (A : State sp.n) (s : Nat) (x : Node) : Decidable (freshC sp A c s x) := by
  unfold freshC; infer_instance

theorem freshFullReady_iff (A : State sp.n) (s : Nat) (x : Node) :
    AC.freshFullReady sp A (chainFrame c F hr) s x ↔ freshC sp A c s x := by
  simp only [AC.freshFullReady, fullBound_iff, mem_tree, freshC]

def crossedC (c : List (Beacon sp.n)) (s : Nat) (a H : Node) (B : Beacon sp.n) : Prop :=
  B.slot + 1 = s ∧ Ext c a ⟨B.root,.pending⟩ ∧
    (Ext c ⟨B.root,.full⟩ H ∨ Ext c ⟨B.root,.empty⟩ H)

instance (s : Nat) (a H : Node) : DecidablePred (crossedC c s a H) := by
  intro B; unfold crossedC; infer_instance

def recordedPtcC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (s : Nat)
    (proposer : Bool) (a H : Node) : Option (PtcCount sp.n) :=
  (c.find? fun B => decide (crossedC c s a H B)).bind fun B =>
    if readyC A B ∧ freshC sp A c s ⟨B.root,.full⟩ then
      some (splitCountC sp A c s proposer B) else none

theorem Chain.recordedPtc_eq (hc : Chain c) (A : State sp.n) (s : Nat) (proposer : Bool)
    (a H : Node) : AC.recordedPtc sp A (chainFrame c F hr) s proposer a H =
      recordedPtcC sp A c s proposer a H := by
  classical
  unfold AC.recordedPtc recordedPtcC
  dsimp only
  have hcross (B : Beacon sp.n) :
      (B ∈ (chainFrame c F hr).tree ∧ B.slot + 1 = s ∧
        Extends (chainFrame c F hr) a ⟨B.root, .pending⟩ ∧
        (Extends (chainFrame c F hr) ⟨B.root, .full⟩ H ∨
          Extends (chainFrame c F hr) ⟨B.root, .empty⟩ H)) ↔
      B ∈ c ∧ crossedC c s a H B := by
    simp only [mem_tree, crossedC, hc.extends_iff]
  split
  · rename_i h
    have hC := (hcross _).1 h.choose_spec
    have hm : ∀ B ∈ c, crossedC c s a H B → B = h.choose := by
      intro B hB hb
      have hs := hb.1.trans hC.2.1.symm
      obtain ⟨i, hi, eB⟩ := mem_index hB
      obtain ⟨j, hj, eC⟩ := mem_index hC.1
      rw [← eB, ← eC] at hs ⊢
      rcases lt_trichotomy i j with hij | rfl | hji
      · have := hc.slot_lt hij hj; omega
      · rfl
      · have := hc.slot_lt hji hi; omega
    have hf : c.find? (fun B => decide (crossedC c s a H B)) = some h.choose := by
      cases he : c.find? (fun B => decide (crossedC c s a H B)) with
      | none => exact (List.find?_eq_none.mp he _ hC.1 (decide_eq_true hC.2)).elim
      | some B =>
        have hb := List.find?_some he
        exact congrArg some (hm B (List.mem_of_find?_eq_some he) (of_decide_eq_true hb))
    rw [hf]
    simp only [Option.bind_some, ready_iff, freshFullReady_iff, splitCount_eq]
  · rename_i h
    have hf : c.find? (fun B => decide (crossedC c s a H B)) = none :=
      List.find?_eq_none.mpr fun B hB => by simpa using fun hb => h ⟨B, (hcross B).2 ⟨hB, hb⟩⟩
    rw [hf]; rfl

/-- The frozen part of the walk's domain on a chain. -/
def frozenC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (hr : List Nat) (t : Time)
    (proposer atPtc : Bool) (x : Node) : Prop :=
  domainC A c hr (fun B => unrC sp A c hr t proposer atPtc ∨ restrictC sp A c (sp.slot t) B) x ∧
    (unrC sp A c hr t proposer atPtc ∨ x.status ≠ .full ∨
      targetStampC A x < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
      ∃ C ∈ c, C.slot = sp.slot t ∧ Ext c x ⟨C.root, .pending⟩)

instance (A : State sp.n) (t : Time) (proposer atPtc : Bool) :
    DecidablePred (frozenC sp A c hr t proposer atPtc) := by
  intro x; unfold frozenC; infer_instance

/-- The decidable domain of the walk on a chain from the anchor `a`: frozen or a start node,
FULL-ready or a frozen FULL node whose EMPTY node is outside the frozen domain. -/
def walkDomC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (F : Beacon sp.n)
    (hr : List Nat) (t : Time) (proposer atPtc : Bool) (a x : Node) : Prop :=
  (frozenC sp A c hr t proposer atPtc x ∨ x.root = a.root ∧ x.status ≠ .pending ∧
      ¬ vtP c hr (fun B => unrC sp A c hr t proposer atPtc ∨ restrictC sp A c (sp.slot t) B)
        (beaconC c F a) ∧ domainC A c hr (fun _ => True) x) ∧
    (proposer ∨ atPtc ∨ freshC sp A c (sp.slot t) x ∨ (frozenC sp A c hr t proposer atPtc x ∧
      x.status = .full ∧ ¬ domainC A c hr
        (fun B => unrC sp A c hr t proposer atPtc ∨ restrictC sp A c (sp.slot t) B)
        ⟨x.root, .empty⟩))

instance (A : State sp.n) (t : Time) (proposer atPtc : Bool) (a : Node) :
    DecidablePred (walkDomC sp A c F hr t proposer atPtc a) := by
  intro x; unfold walkDomC; infer_instance

open Classical in
/-- `AC.walk`, with the computed parts evaluable and the recorded domain kept as the spec's. -/
noncomputable def walkC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (F : Beacon sp.n)
    (hr : List Nat) (t : Time) (proposer : Bool) (atPtc : Bool := false) :=
  let Φ := chainFrame c F hr
  let V := viewsC sp A c t proposer
  let s := sp.slot t
  let latest := if atPtc then headViewC A c s ⊤ else V
  let U := unlockC sp A c F hr t latest (if atPtc then s else s - 1)
  let a := anchorC sp U c F hr t
  let S := {B ∈ Φ.tree | A.targetStamp ⟨B.root,.pending⟩ < ETime.of (Goldilocks.AC.freeze sp s) ∨
    ∃ C ∈ Φ.tree, C.slot = s ∧ Φ.Anc B C}
  let unrestricted := proposer ∨ atPtc ∨ (Φ.viableTree S) = ∅
  let S := if unrestricted then Φ.tree else S
  let frozen := fun x => AC.domain sp A Φ S x ∧ (unrestricted ∨ x.status ≠ .full ∨
    A.targetStamp x < ETime.of (Goldilocks.AC.freeze sp s) ∨
    ∃ C ∈ Φ.tree, C.slot = s ∧ Extends Φ x ⟨C.root, .pending⟩)
  let start := fun (x : Node) => x.root = a.root ∧ x.status ≠ .pending ∧
    beaconC c F a ∉ Φ.viableTree S ∧ AC.domain sp A Φ Φ.tree x
  let inDomain := fun x => (frozen x ∨ start x) ∧ (proposer ∨ atPtc ∨
    AC.freshFullReady sp A Φ s x ∨
      (frozen x ∧ x.status = .full ∧ ¬ AC.domain sp A Φ S ⟨x.root,.empty⟩))
  let H := headWalkC A c hr s (splitCountC sp A c s proposer) latest
    (walkDomC sp A c F hr t proposer atPtc a) c.length
    (beaconC c F a) a.status
  let q : Tally sp.n := ⟨if proposer then .proposer else .voter, Φ, t, s-1, V,
    recordedPtcC sp A c s proposer a H, none,
    some (a, inDomain)⟩
  let U := {U with tallies := q :: U.tallies}
  (U, H, (⟨beaconC c F H, beaconC c F a, S⟩ : Goldilocks.DutyHead sp.n _ _))

theorem Chain.ncard_tree (hc : Chain c) : (chainFrame c F hr).tree.ncard = c.length := by
  have := ncard_filter_mem (P := fun _ => True) hc.nodup'
  have e : (chainFrame c F hr).tree = {B | B ∈ c ∧ True} := by ext B; simp [mem_tree]
  rw [e, this]; simp

theorem Rooted.unr_iff (hc : Rooted c F) (A : State sp.n) (t : Time) (proposer atPtc : Bool) :
    (proposer ∨ atPtc ∨ (chainFrame c F hr).viableTree {B ∈ (chainFrame c F hr).tree |
      A.targetStamp ⟨B.root,.pending⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ C ∈ (chainFrame c F hr).tree, C.slot = sp.slot t ∧ (chainFrame c F hr).Anc B C} = ∅) ↔
      unrC sp A c hr t proposer atPtc := by
  have hS : {B ∈ (chainFrame c F hr).tree |
      A.targetStamp ⟨B.root,.pending⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ C ∈ (chainFrame c F hr).tree, C.slot = sp.slot t ∧ (chainFrame c F hr).Anc B C} =
      {B | B ∈ c ∧ restrictC sp A c (sp.slot t) B} := by
    ext B
    simp only [Set.mem_ofPred_eq, mem_tree, restrictC, targetStamp_eq]
    constructor
    · rintro ⟨hB, h | ⟨C, hC, hs, ha⟩⟩
      · exact ⟨hB, Or.inl h⟩
      · exact ⟨hB, Or.inr ⟨C, hC, hs, (hc.chain.anc_iff_slot hB hC).1 ha⟩⟩
    · rintro ⟨hB, h | ⟨C, hC, hs, ha⟩⟩
      · exact ⟨hB, Or.inl h⟩
      · exact ⟨hB, Or.inr ⟨C, hC, hs, (hc.chain.anc_iff_slot hB hC).2 ha⟩⟩
  rw [hS]
  unfold unrC
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [hc.mem_viableTree, not_exists, not_and]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr fun B _ hB => h B hB)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr fun B hB => h B hB.1 hB)

theorem beaconC_mem {n : Nat} {c : List (Beacon n)} {F : Beacon n} (hF : F ∈ c) (x : Node) :
    beaconC c F x ∈ c := by
  unfold beaconC
  cases h : c.find? (fun B => B.root == x.root) with
  | none => exact hF
  | some B => exact List.mem_of_find?_eq_some h

open Classical in
theorem Rooted.walkDom_iff (hc : Rooted c F) (A : State sp.n) (t : Time) (proposer atPtc : Bool)
    (a x : Node) :
    let Φ := chainFrame c F hr
    let S := {B ∈ Φ.tree | A.targetStamp ⟨B.root,.pending⟩ <
      ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C}
    let unrestricted := proposer ∨ atPtc ∨ Φ.viableTree S = ∅
    let S := if unrestricted then Φ.tree else S
    let frozen := fun x => AC.domain sp A Φ S x ∧ (unrestricted ∨ x.status ≠ .full ∨
      A.targetStamp x < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
      ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ x ⟨C.root, .pending⟩)
    let start := fun (x : Node) => x.root = a.root ∧ x.status ≠ .pending ∧
      beaconC c F a ∉ Φ.viableTree S ∧ AC.domain sp A Φ Φ.tree x
    ((frozen x ∨ start x) ∧ (proposer ∨ atPtc ∨ AC.freshFullReady sp A Φ (sp.slot t) x ∨
      (frozen x ∧ x.status = .full ∧ ¬ AC.domain sp A Φ S ⟨x.root,.empty⟩))) ↔
      walkDomC sp A c F hr t proposer atPtc a x := by
  intro Φ S₀ unrestricted S frozen start
  have hS : S₀ = {B | B ∈ c ∧ restrictC sp A c (sp.slot t) B} := by
    ext B
    simp only [S₀, Φ, Set.mem_ofPred_eq, mem_tree, restrictC, targetStamp_eq]
    constructor
    · rintro ⟨hB, h | ⟨C, hC, hs, ha⟩⟩
      · exact ⟨hB, Or.inl h⟩
      · exact ⟨hB, Or.inr ⟨C, hC, hs, (hc.chain.anc_iff_slot hB hC).1 ha⟩⟩
    · rintro ⟨hB, h | ⟨C, hC, hs, ha⟩⟩
      · exact ⟨hB, Or.inl h⟩
      · exact ⟨hB, Or.inr ⟨C, hC, hs, (hc.chain.anc_iff_slot hB hC).2 ha⟩⟩
  have hu' : unrestricted ↔ unrC sp A c hr t proposer atPtc :=
    hc.unr_iff (hr := hr) A t proposer atPtc
  have hSet : S = {B | B ∈ c ∧
      (unrC sp A c hr t proposer atPtc ∨ restrictC sp A c (sp.slot t) B)} := by
    simp only [S]
    split
    · rename_i h
      ext B
      simp only [Φ, mem_tree, Set.mem_ofPred_eq, hu'.1 h, true_or, and_true]
    · rename_i h
      rw [hS]
      ext B
      simp only [Set.mem_ofPred_eq, mt hu'.2 h, false_or]
  have hfrozen : ∀ y, frozen y ↔ frozenC sp A c hr t proposer atPtc y := by
    intro y
    simp only [frozen, frozenC, hSet, hc.domain_iff, hu', targetStamp_eq, mem_tree,
      hc.chain.extends_iff, Φ]
  have hstart : start x ↔ x.root = a.root ∧ x.status ≠ .pending ∧
      ¬ vtP c hr (fun B => unrC sp A c hr t proposer atPtc ∨ restrictC sp A c (sp.slot t) B)
        (beaconC c F a) ∧ domainC A c hr (fun _ => True) x := by
    simp only [start, hSet, hc.mem_viableTree, hc.domain_tree_iff, Φ]
  unfold walkDomC
  rw [hfrozen, hstart, freshFullReady_iff, hSet]
  exact Iff.rfl.and (or_congr_right (or_congr_right (or_congr_right (and_congr_right fun _ =>
    and_congr_right fun _ => not_congr (hc.domain_iff A _ _)))))

theorem Rooted.walk_eq (hc : Rooted c F) (A : State sp.n) (t : Time) (proposer atPtc : Bool) :
    AC.walk sp A (chainFrame c F hr) t proposer atPtc = walkC sp A c F hr t proposer atPtc := by
  unfold AC.walk walkC
  dsimp only
  rw [views_eq, hc.chain.ncard_tree]
  have hl : (if atPtc = true then A.headView (chainFrame c F hr) (sp.slot t) ⊤
      else viewsC sp A c t proposer) = if atPtc = true then headViewC A c (sp.slot t) ⊤
      else viewsC sp A c t proposer := by rw [headView_eq]
  rw [hl, hc.unlock_eq, hc.anchor_eq, beacon_eq hc.chain, beacon_eq hc.chain,
    hc.chain.headWalk_eq A _ _ _ _ _ (walkDomC sp A c F hr t proposer atPtc _)
      (hc.walkDom_iff A t proposer atPtc _) _ _ _ (beaconC_mem hc.mem _), splitCount_eq,
    hc.chain.recordedPtc_eq]

end Consensus.EpbsGoldilocks.Healthy

end
