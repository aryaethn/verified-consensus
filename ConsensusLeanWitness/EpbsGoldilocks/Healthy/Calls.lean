module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Walk
public import Mathlib.Data.Int.Range

@[expose] public section

/-! # Healthy kit: the AC calls on chain frames

Kernel-evaluable copies of `tryHead`, `regular`, `tick`, `proposal`, `proposalEvidence`, the
FG source of `toFG`, `outputHead` and `refinedTip`, each with its equation on a chain frame rooted
at its first block. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Goldilocks.AC

variable {sp : ACParams} {c : List (Beacon sp.n)} {F : Beacon sp.n} {hr : List Nat}

/-! ## The vote -/

/-- The sample of `C` observed before `deadline`, computable. -/
def sampledBy (A : State sp.n) (deadline : Time) (C : Beacon sp.n) : Prop :=
  ∃ e ∈ A.envelopes, e.1.Binds C id ∧
    ∃ o ∈ A.observations, o.2 < deadline ∧ o.1 = ⟨e.1.slot, e.1.root, e.1.payload⟩

instance (A : State sp.n) (deadline : Time) (C : Beacon sp.n) :
    Decidable (sampledBy A deadline C) := by unfold sampledBy; infer_instance

theorem sampledBy_iff (A : State sp.n) (deadline : Time) (C : Beacon sp.n) :
    ReadyPayload C A.holds (fun p => ∃ u < deadline,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id ↔ sampledBy A deadline C := by
  constructor
  · rintro ⟨P, ⟨t, ht⟩, hb, u, hu, hm⟩
    exact ⟨(P, t), ht, hb, (_, u), hm, hu, rfl⟩
  · rintro ⟨⟨P, t⟩, ht, hb, ⟨o, u⟩, hm, hu, rfl⟩
    exact ⟨P, ⟨t, ht⟩, hb, u, hu, hm⟩

/-- Every FULL ancestor of `x` is sampled before `deadline`, computable. -/
def readyAt (A : State sp.n) (c : List (Beacon sp.n)) (deadline : Time) (x : Node) : Prop :=
  ∀ C ∈ c, Ext c ⟨C.root, .full⟩ x → sampledBy A deadline C

instance (A : State sp.n) (deadline : Time) (x : Node) : Decidable (readyAt A c deadline x) := by
  unfold readyAt; infer_instance

def declReadyC (A : State sp.n) (c : List (Beacon sp.n)) (s : Nat) : Prop :=
  ∀ B ∈ A.blocks.map Prod.fst, uniqueProposalC A c s B →
    ∀ v ∈ (A.declarations B.root).held, A.heads.counts v

instance (A : State sp.n) (s : Nat) : Decidable (declReadyC A c s) := by
  unfold declReadyC; infer_instance

open Classical in
/-- `AC.tryHead`, computable. -/
noncomputable def tryHeadC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n))
    (F : Beacon sp.n) (hr : List Nat) (t : Time) (self : Fin sp.n) :
    State sp.n × List (AC.Em sp) :=
  let s := sp.slot t
  let deadline := sp.ts s + sp.Δ
  if ¬AC.joined sp A t ∨ A.voted = s ∨ deadline < t then (A,[]) else
  let (U,H,d) := walkC sp A c F hr t false
  let B := d.head
  if t < deadline ∧ (s = 0 ∨ B.slot ≠ s ∨ ¬readyAt A c deadline H ∨ ¬declReadyC A c s) then
    (A,[]) else
  let U := {U with voted := s}
  if ¬A.mayHead s then (U,[]) else
  let x := if readyAt A c deadline H then H else
    (deepestN c fun x => Ext c ⟨F.root,.pending⟩ x ∧ Ext c x H ∧ readyAt A c deadline x).getD
      ⟨F.root,.pending⟩
  let x := AC.present x ((beaconC c F x).slot == s)
  let ballot : HeadVote sp.n := ⟨self,s,x⟩
  let U := {U with tallies := U.tallies.modifyHead fun q => {q with emittedHead := some ballot}}
  let v := Message.head ballot
  (optimisticC sp (receiveC sp U t v) c F hr t,[⟨v,U,some {d with head := beaconC c F x}⟩])

theorem Rooted.tryHead_eq (hc : Rooted c F) (A : State sp.n) (t : Time) (self : Fin sp.n) :
    AC.tryHead sp A (chainFrame c F hr) t self = tryHeadC sp A c F hr t self := by
  unfold AC.tryHead tryHeadC
  rw [hc.walk_eq]
  have hready : ∀ x, (∀ C ∈ (chainFrame c F hr).tree,
      Extends (chainFrame c F hr) ⟨C.root, .full⟩ x → ReadyPayload C A.holds
        (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
          (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) ↔
      readyAt A c (sp.ts (sp.slot t) + sp.Δ) x := by
    intro x
    simp only [mem_tree, hc.chain.extends_iff, sampledBy_iff, readyAt]
  dsimp only
  have hdr : AC.declarationsReady sp A (chainFrame c F hr) (sp.slot t) ↔
      declReadyC A c (sp.slot t) := by
    simp only [AC.declarationsReady, uniqueProposal_iff, declReadyC]
  simp only [hready, hdr]
  rw [hc.chain.deepest_eq (p := fun x => Extends (chainFrame c F hr)
      ⟨(chainFrame c F hr).F.root, .pending⟩ x ∧
      Extends (chainFrame c F hr) x (walkC sp A c F hr t false).2.1 ∧
        readyAt A c (sp.ts (sp.slot t) + sp.Δ) x) (fun x => Ext c ⟨F.root,.pending⟩ x ∧
      Ext c x (walkC sp A c F hr t false).2.1 ∧ readyAt A c (sp.ts (sp.slot t) + sp.Δ) x)
      (fun x => by rw [hc.chain.extends_iff, hc.chain.extends_iff]; rfl)
      (fun x hx => ext_root hc.mem hx.1)]
  simp only [beacon_eq hc.chain, receive_eq, hc.optimistic_eq]
  rfl

/-! ## The regular confirmation and the tick -/

/-- `∃ w, saved j = some w ∧ Ext c y w`, computable. -/
def savedExt {n : Nat} (c : List (Beacon n)) (saved : Int → Option Node) (j : Int) (y : Node) :
    Prop :=
  match saved j with
  | some w => Ext c y w
  | none => False

instance {n : Nat} (c : List (Beacon n)) (saved : Int → Option Node) (j : Int) (y : Node) :
    Decidable (savedExt c saved j y) :=
  decidable_of_iff (∃ w ∈ saved j, Ext c y w) (by unfold savedExt; split <;> simp_all)

theorem savedExt_iff {n : Nat} (c : List (Beacon n)) (saved : Int → Option Node) (j : Int)
    (y : Node) : savedExt c saved j y ↔ ∃ w, saved j = some w ∧ Ext c y w := by
  unfold savedExt
  cases saved j <;> simp

/-- The slow-lock window of `regular`, as a list. -/
theorem window_iff (k s : Nat) (P : Int → Prop) :
    (∀ j : Int, (s : Int) - k < j → j < s → P j) ↔
      ∀ i ∈ List.range (k - 1), (i : Int) + 1 < k → P ((s : Int) - 1 - i) := by
  constructor
  · intro h i _ hi
    exact h _ (by omega) (by omega)
  · intro h j h1 h2
    have := h (s - 1 - j).toNat (List.mem_range.2 (by omega)) (by omega)
    rwa [show (s : Int) - 1 - ((s - 1 - j).toNat : Int) = j by omega] at this

/-- `AC.regular`, computable. -/
def regularC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (F : Beacon sp.n)
    (hr : List Nat) (t : Time) (s : Nat) : State sp.n :=
  let V := headViewC A c s ⊤
  let early := (headViewC A c s (ETime.of (sp.ts s + 2 * sp.Δ))).support
  let V := {V with support := early}
  let cf := getConfirmationC c s V
  let U := {A with
    saved := Function.update A.saved (s : Int) cf
    tallies := ⟨.regular, chainFrame c F hr, t, s, V, none, none, none⟩ :: A.tallies}
  match cf with
  | none => U
  | some x =>
    let path := fun y => candC c s y ∧ y.root ≠ sp.genesisRoot ∧ Ext c y x ∧
      ¬vetoC sp A c F hr t y
    let f := deepestN c fun y => path y ∧ sp.committeeSize ≤ 2 * scoreC V (Ext c y)
    let z := deepestN c fun y => path y ∧ ∀ j : Int, (s : Int) - sp.k < j → j < s →
      savedExt c U.saved j y
    let R := if vetoC sp A c F hr t x then U else recordC sp U c x
    {R with locks := (f.map fun y => (⟨y,s,true,fastExpiryC sp A c hr t s⟩ : Lock)).toList ++
      (z.map fun y => (⟨y,s,false,s+sp.k⟩ : Lock)).toList ++ liveC sp A c hr t}

theorem Rooted.regular_eq (hc : Rooted c F) (A : State sp.n) (t : Time) (s : Nat) :
    AC.regular sp A (chainFrame c F hr) t s = regularC sp A c F hr t s := by
  unfold AC.regular regularC
  dsimp only
  rw [headView_eq, headView_eq, hc.getConfirmation_eq]
  split
  · rename_i heq; rw [heq]
  · rename_i x heq
    rw [heq]
    dsimp only
    have hpath : ∀ y, (Confirmation.Candidate (chainFrame c F hr) s y ∧ y.root ≠ sp.genesisRoot ∧
        Extends (chainFrame c F hr) y x ∧ ¬AC.veto sp A (chainFrame c F hr) t y) ↔
        (candC c s y ∧ y.root ≠ sp.genesisRoot ∧ Ext c y x ∧ ¬vetoC sp A c F hr t y) := by
      intro y; rw [hc.candidate_iff, hc.veto_iff, hc.chain.extends_iff]
    rw [hc.chain.deepest_eq (p := fun y => (Confirmation.Candidate (chainFrame c F hr) s y ∧
        y.root ≠ sp.genesisRoot ∧ Extends (chainFrame c F hr) y x ∧
          ¬AC.veto sp A (chainFrame c F hr) t y) ∧ sp.committeeSize ≤
        2 * Declaration.score ⟨(headViewC A c s ⊤).held,
          (headViewC A c s (ETime.of (sp.ts s + 2 * sp.Δ))).support⟩ 
            (Extends (chainFrame c F hr) y))
      (fun y => (candC c s y ∧ y.root ≠ sp.genesisRoot ∧ Ext c y x ∧ ¬vetoC sp A c F hr t y) ∧
        sp.committeeSize ≤ 2 * scoreC ⟨(headViewC A c s ⊤).held,
          (headViewC A c s (ETime.of (sp.ts s + 2 * sp.Δ))).support⟩ (Ext c y))
      (fun y => by rw [hpath, extends_eq hc.chain, score_eq])
      (fun y hy => by obtain ⟨B, hB, h, -⟩ := hy.1.1; exact ⟨B, hB, h⟩)]
    rw [hc.chain.deepest_eq (p := fun y => (Confirmation.Candidate (chainFrame c F hr) s y ∧
        y.root ≠ sp.genesisRoot ∧ Extends (chainFrame c F hr) y x ∧
          ¬AC.veto sp A (chainFrame c F hr) t y) ∧ ∀ j : Int, (s : Int) - sp.k < j → j < s →
        ∃ w, Function.update A.saved (s : Int) (some x) j = some w ∧
          Extends (chainFrame c F hr) y w)
      (fun y => (candC c s y ∧ y.root ≠ sp.genesisRoot ∧ Ext c y x ∧ ¬vetoC sp A c F hr t y) ∧
        ∀ j : Int, (s : Int) - sp.k < j → j < s →
          savedExt c (Function.update A.saved (s : Int) (some x)) j y)
      (fun y => by rw [hpath]; simp only [savedExt_iff, hc.chain.extends_iff])
      (fun y hy => by obtain ⟨B, hB, h, -⟩ := hy.1.1; exact ⟨B, hB, h⟩)]
    rw [hc.fastExpiry_eq, hc.live_eq]
    by_cases hv : vetoC sp A c F hr t x
    · rw [ite_eq_left ((hc.veto_iff A t x).2 hv), ite_eq_left hv]
    · rw [ite_eq_right (mt (hc.veto_iff A t x).1 hv), ite_eq_right hv, hc.chain.record_eq]

open Classical in
/-- `AC.tick`, computable. -/
noncomputable def tickC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n))
    (F : Beacon sp.n) (hr : List Nat) (t : Time) (self : Fin sp.n) :
    State sp.n × List (AC.Em sp) :=
  let s := sp.slot t
  if ¬AC.joined sp A t then (A,[]) else
  if t = sp.ts s + sp.Δ then tryHeadC sp A c F hr t self else
  if t = sp.ts s + 2 * sp.Δ then
    let U := if s = 0 then A else regularC sp A c F hr t (s-1)
    if U.mayPtc s ∧ U.sampledSlot ≠ s then
      let (scratch,_,d) := walkC sp U c F hr t false true
      let U := {U with tallies := scratch.tallies}
      let v := Message.ptc ⟨self, s, ⟨d.head.root, d.head.acPayload.bid.digest,
        decide (readyC U d.head)⟩⟩
      ({receiveC sp U t v with sampledSlot := s}, [⟨v,U,some d⟩])
    else (U,[])
  else (A,[])

theorem Rooted.tick_eq (hc : Rooted c F) (A : State sp.n) (t : Time) (self : Fin sp.n) :
    AC.tick sp A (chainFrame c F hr) t self = tickC sp A c F hr t self := by
  unfold AC.tick tickC payloadBallot
  simp only [hc.tryHead_eq, hc.regular_eq, hc.walk_eq, receive_eq, ready_iff]
  all_goals inst_congr

/-! ## The proposal -/

open Classical in
/-- `AC.proposal`, computable. -/
noncomputable def proposalC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n))
    (F : Beacon sp.n) (hr : List Nat) (t : Time) :=
  if ¬AC.joined sp A t then (A, none) else
  let s := sp.slot t
  let (scratch, x, d) := walkC sp A c F hr t true
  let v := viewsC sp A c t true
  let self : Bid sp.n := ⟨s,A.proposerKey,A.input,0⟩
  let offer := (A.offers.filter fun b => b.slot = s ∧ b.builder ≠ A.proposerKey).head?
  let bid := offer.getD self
  let h : Header sp.n := ⟨if x.status = .full then some d.head.acPayload.bid.digest else none,
    bid,v,[]⟩
  ({A with tallies := scratch.tallies},some (d,h))

theorem Rooted.proposal_eq (hc : Rooted c F) (A : State sp.n) (t : Time) :
    AC.proposal sp A (chainFrame c F hr) t = proposalC sp A c F hr t := by
  unfold AC.proposal proposalC
  simp only [hc.walk_eq, views_eq]
  all_goals inst_congr

/-- `AC.proposalEvidence`, computable. -/
def proposalEvidenceC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (t : Time) :
    List (PaymentEvidence sp.n) :=
  let s := sp.slot t
  (A.blocks.map Prod.fst).filterMap fun B =>
    let votes := (headViewC A c B.slot ⊤).support.filter fun w => w.target.root = B.root
    if B.slot < s ∧ s ≤ B.slot + 2 ∧
        paymentCount sp.committeeSize ≤ (votes.image Ballot.signer).card
    then some ⟨B.root,votes⟩ else none

theorem proposalEvidence_eq (A : State sp.n) (t : Time) :
    AC.proposalEvidence sp A (chainFrame c F hr) t = proposalEvidenceC sp A c t := by
  unfold AC.proposalEvidence proposalEvidenceC
  simp only [headView_eq]
  all_goals inst_congr

/-! ## The FG source and the outputs -/

/-- The source `toFG` reads, computable. -/
def sourceC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (F : Beacon sp.n)
    (hr : List Nat) (t : Time) : Option (Beacon sp.n) :=
  if AC.joined sp A t then
    (deepestN c fun x => domainC A c hr (fun _ => True) x ∧ ∃ l ∈ liveC sp A c hr t,
      l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Ext c x l.target).map (beaconC c F)
  else none

theorem Rooted.source_eq (hc : Rooted c F) (A : State sp.n) (t : Time) :
    (if AC.joined sp A t then
      (Confirmation.deepest (chainFrame c F hr) fun x => AC.domain sp A (chainFrame c F hr)
        (chainFrame c F hr).tree x ∧ ∃ l ∈ AC.live sp A (chainFrame c F hr) t, l.fast ∧
          sp.slot t ≤ l.slot+2 ∧ Extends (chainFrame c F hr) x l.target).map
        (AC.beacon sp (chainFrame c F hr)) else none) = sourceC sp A c F hr t := by
  unfold sourceC
  rw [hc.live_eq, hc.chain.deepest_eq (fun x => domainC A c hr (fun _ => True) x ∧
      ∃ l ∈ liveC sp A c hr t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Ext c x l.target) (fun x => by
      rw [hc.domain_tree_iff]; simp only [hc.chain.extends_iff])
    (fun x hx => domainC_root hx.1)]
  rw [show AC.beacon sp (chainFrame c F hr) = beaconC c F from funext (beacon_eq hc.chain)]
  all_goals inst_congr

/-- `AC.outputHead`, computable. -/
def outputHeadC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (F : Beacon sp.n)
    (hr : List Nat) (t : Time) : Node :=
  let s := sp.slot t
  let latest := if sp.ts s + 2 * sp.Δ ≤ t then headViewC A c s ⊤ else viewsC sp A c t true
  let a := anchorC sp A c F hr t
  headWalkC A c hr s (splitCountC sp A c s false) latest (domainC A c hr fun _ => True)
    c.length (beaconC c F a) a.status

theorem Rooted.outputHead_eq (hc : Rooted c F) (A : State sp.n) (t : Time) :
    AC.outputHead sp A (chainFrame c F hr) t = outputHeadC sp A c F hr t := by
  unfold AC.outputHead outputHeadC
  dsimp only
  simp only [views_eq]
  rw [headView_eq, hc.anchor_eq, beacon_eq hc.chain, hc.chain.ncard_tree,
    hc.chain.headWalk_eq A _ _ _ _ _ (domainC A c hr fun _ => True) (hc.domain_tree_iff A)
      _ _ _ (beaconC_mem hc.mem _), splitCount_eq]

/-- `AC.refinedTip`, computable. -/
def refinedTipC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (F : Beacon sp.n)
    (hr : List Nat) (t : Time) : Node :=
  let H := outputHeadC sp A c F hr t
  (deepestN c fun x => Ext c ⟨F.root,.pending⟩ x ∧ Ext c x A.latestConfirmed ∧ Ext c x H).getD
    ⟨F.root,.pending⟩

theorem Rooted.refinedTip_eq (hc : Rooted c F) (A : State sp.n) (t : Time) :
    AC.refinedTip sp A (chainFrame c F hr) t = refinedTipC sp A c F hr t := by
  unfold AC.refinedTip refinedTipC
  dsimp only
  rw [hc.outputHead_eq, hc.chain.deepest_eq (fun x => Ext c ⟨F.root,.pending⟩ x ∧
      Ext c x A.latestConfirmed ∧ Ext c x (outputHeadC sp A c F hr t)) (fun x => by
      rw [hc.chain.extends_iff, hc.chain.extends_iff, hc.chain.extends_iff]; rfl)
    (fun x hx => ext_root hc.mem hx.1)]
  rfl

end Consensus.EpbsGoldilocks.Healthy

end
