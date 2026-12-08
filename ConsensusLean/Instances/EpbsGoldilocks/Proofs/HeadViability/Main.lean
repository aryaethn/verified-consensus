module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Interface
import Mathlib.Data.Finset.Max

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {n : Nat}

/-- Eligible children bind the selected status, lie in the refined domain, and pass the
beacon score gate (which is not required at a nontip or for a current-slot child). -/
def Followable (Φ : Frame n) (slot : Nat) (votes : Declaration n Node) (domain : Node → Prop)
    (B : Beacon n) (status : Status) (C : Beacon n) : Prop :=
  C ∈ Φ.tree ∧ domain ⟨C.root, .pending⟩ ∧ ChildBinds B C status ∧
    (B ∉ Φ.viableHeads ∨ C.slot = slot ∨
      votes.participants.card < 2 * votes.score (Extends Φ ⟨C.root, .pending⟩) true)

theorem followable_iff {Φ : Frame n} {slot votes domain B status C} :
    Followable Φ slot votes domain B status C ↔
      C ∈ Φ.tree ∧ domain ⟨C.root, .pending⟩ ∧ ChildBinds B C status ∧
        (B ∉ Φ.viableHeads ∨ C.slot = slot ∨
          votes.participants.card < 2 * votes.score (Extends Φ ⟨C.root, .pending⟩) true) := by
  rfl

/-- A walk ends at the selected status only when it has no followable child. Selection on
arrival at PENDING scores eligible siblings in the selected batch. Each descent
binds that status and picks the best eligible child (score, then lowest root). The relation
does not mention the implementation's return value or fuel. -/
inductive RefinedHead (Φ : Frame n) (anchor : Node) (slot : Nat)
    (heads : Declaration n Node) (ptc : Beacon n → PtcCount n) (votes : Declaration n Node)
    (domain : Node → Prop) (held : Envelope n → Prop) : Beacon n → Status → Node → Prop where
  | stop {B initial status} : B ∈ Φ.tree →
      (initial = .pending →
        status = chooseStatus Φ anchor slot B heads (ptc B) domain held id votes) →
      (initial ≠ .pending → status = initial) →
      (∀ C, ¬ Followable Φ slot votes domain B status C) →
      RefinedHead Φ anchor slot heads ptc votes domain held B initial ⟨B.root, status⟩
  | descend {B C initial status tip} : B ∈ Φ.tree →
      (initial = .pending →
        status = chooseStatus Φ anchor slot B heads (ptc B) domain held id votes) →
      (initial ≠ .pending → status = initial) →
      Followable Φ slot votes domain B status C →
      (∀ D, Followable Φ slot votes domain B status D →
        votes.score (Extends Φ ⟨D.root, .pending⟩) true <
          votes.score (Extends Φ ⟨C.root, .pending⟩) true ∨
        (votes.score (Extends Φ ⟨D.root, .pending⟩) true =
          votes.score (Extends Φ ⟨C.root, .pending⟩) true ∧ C.root ≤ D.root)) →
      RefinedHead Φ anchor slot heads ptc votes domain held C .pending tip →
      RefinedHead Φ anchor slot heads ptc votes domain held B initial tip

private theorem best_followable {Φ : Frame n} (hΦ : FrameOK Φ) {s V dom B status}
    (h : ∃ C, Followable Φ s V dom B status C) :
    ∃ C, Followable Φ s V dom B status C ∧
      ∀ D, Followable Φ s V dom B status D →
        V.score (Extends Φ ⟨D.root, .pending⟩) true <
          V.score (Extends Φ ⟨C.root, .pending⟩) true ∨
        (V.score (Extends Φ ⟨D.root, .pending⟩) true =
          V.score (Extends Φ ⟨C.root, .pending⟩) true ∧ C.root ≤ D.root) := by
  classical
  let score (C : Beacon n) := V.score (Extends Φ ⟨C.root, .pending⟩) true
  let S := hΦ.finite.toFinset.filter (Followable Φ s V dom B status)
  have mem {C : Beacon n} : C ∈ S ↔ Followable Φ s V dom B status C := by
    simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨And.right, fun hC => ⟨hC.1, hC⟩⟩
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image S score (h.imp fun _ hC => mem.mpr hC)
  let T := S.filter fun D => score D = score C
  obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image T (fun (D : Beacon n) => D.root)
    ⟨C, Finset.mem_filter.mpr ⟨hC, rfl⟩⟩
  obtain ⟨hDS, he⟩ := Finset.mem_filter.mp hD
  refine ⟨D, mem.mp hDS, fun E hE => ?_⟩
  rcases (hmax E (mem.mpr hE)).lt_or_eq with hlt | heq
  · exact Or.inl (hlt.trans_eq he.symm)
  · exact Or.inr ⟨heq.trans he.symm, hmin E (Finset.mem_filter.mpr ⟨mem.mpr hE, heq⟩)⟩

/-- The executable walk realizes the relational contract. Every descent removes at least one
beacon from the finite suffix of the tree at or above the current slot. -/
private theorem headWalk_refined {Φ : Frame n} (hΦ : FrameOK Φ) (a : Node) (s : Nat)
    (H : Declaration n Node) (P : Beacon n → PtcCount n) (V : Declaration n Node)
    (dom : Node → Prop) (held : Envelope n → Prop) (fuel : Nat) (B : Beacon n) (i : Status)
    (hB : B ∈ Φ.tree) (hf : {C ∈ Φ.tree | B.slot ≤ C.slot}.ncard ≤ fuel) :
    RefinedHead Φ a s H P V dom held B i (headWalk Φ a s H P V dom held id fuel B i) := by
  classical
  induction fuel generalizing B i with
  | zero =>
    have hfin : {C ∈ Φ.tree | B.slot ≤ C.slot}.Finite := hΦ.finite.subset fun _ h => h.1
    have hpos := (Set.ncard_pos hfin).2 ⟨B, hB, le_rfl⟩
    omega
  | succ k ih =>
    let status := if i = .pending then chooseStatus Φ a s B H (P B) dom held id V else i
    have hp (hi : i = .pending) : status = chooseStatus Φ a s B H (P B) dom held id V :=
      ite_eq_left hi
    have hn (hi : i ≠ .pending) : status = i := ite_eq_right hi
    unfold headWalk
    change (RefinedHead Φ a s H P V dom held B i
      (if h : ∃ C, Followable Φ s V dom B status C ∧ ∀ D, Followable Φ s V dom B status D →
          V.score (Extends Φ ⟨D.root, .pending⟩) true <
            V.score (Extends Φ ⟨C.root, .pending⟩) true ∨
          (V.score (Extends Φ ⟨D.root, .pending⟩) true =
            V.score (Extends Φ ⟨C.root, .pending⟩) true ∧ C.root ≤ D.root) then
        headWalk Φ a s H P V dom held id k h.choose .pending else ⟨B.root, status⟩))
    split
    · rename_i h
      have hC := h.choose_spec.1
      apply RefinedHead.descend hB hp hn hC h.choose_spec.2
      apply ih _ _ hC.1
      have hlt : {D ∈ Φ.tree | h.choose.slot ≤ D.slot}.ncard <
          {D ∈ Φ.tree | B.slot ≤ D.slot}.ncard := by
        apply Set.ncard_lt_ncard _ (hΦ.finite.subset (fun _ h => h.1))
        refine lt_of_le_not_ge (fun _ hD => ⟨hD.1, hC.2.2.1.2.1.le.trans hD.2⟩) ?_
        exact fun hsub => hC.2.2.1.2.1.not_ge (hsub ⟨hB, le_rfl⟩).2
      omega
    · rename_i h
      exact .stop hB hp hn fun C hC => h (best_followable hΦ ⟨C, hC⟩)

private theorem eraseFrame_eq {Φ : Frame n} (hΦ : FrameOK Φ)
    (h : ∀ B ∈ Φ.tree, B.acPayload.paymentEvidence = []) : eraseFrame Φ = Φ := by
  have erase (B : Beacon n) (hB : B ∈ Φ.tree) : eraseBlock B = B := by
    have hB := h B hB
    cases B with
    | mk r p s i x fg ac =>
      cases ac
      simp only [eraseBlock] at hB ⊢
      cases hB
      rfl
  have fixed (S : Set (Beacon n)) (hS : S ⊆ Φ.tree) : eraseBlock '' S = S := by
    ext B
    constructor
    · rintro ⟨C, hC, rfl⟩
      rwa [erase C (hS hC)]
    · intro hB
      exact ⟨B, hB, erase B (hS hB)⟩
  unfold eraseFrame
  rw [fixed _ Set.Subset.rfl, erase _ hΦ.rooted.1, fixed _ hΦ.viableHeads_subset]

private theorem clean_after_call {sp : Goldilocks.AC.ACParams} {s₀ : State sp.n}
    {U : Set (Beacon sp.n)} {Φ Φ' : Frame sp.n} {t : Time}
    {c : ({ epbsAC sp with initial := s₀ } : NodeAC sp.toParams).Call}
    (hc : ({ epbsAC sp with initial := s₀ } : NodeAC sp.toParams).CallOK U Φ t c Φ')
    (h : ∀ B ∈ Φ.tree, B.acPayload.paymentEvidence = []) :
    ∀ B ∈ Φ'.tree, B.acPayload.paymentEvidence = [] := by
  cases c <;> try { rw [show Φ' = Φ from hc.2]; exact h }
  case message => rw [show Φ' = Φ from hc.2.1]; exact h
  case block C =>
    intro B hB
    rw [hc.2.1.tree_eq] at hB
    rcases Set.mem_insert_iff.mp hB.1 with rfl | hB
    · exact hc.2.2.1.2
    · exact h B hB

private theorem clean_of_reachable {sp : Goldilocks.AC.ACParams} {self : Fin sp.n}
    {U : Set (Beacon sp.n)} {s₀ A : State sp.n} {Φ : Frame sp.n} {t : Time}
    (hr : ({ epbsAC sp with initial := s₀ } : NodeAC sp.toParams).ReachableAt self U A Φ t) :
    ∀ B ∈ Φ.tree, B.acPayload.paymentEvidence = [] := by
  refine ACInterface.ReachableAtFrom.rec (A := { epbsAC sp with initial := s₀ })
    (motive := fun _ Φ _ _ =>
    ∀ B ∈ Φ.tree, B.acPayload.paymentEvidence = []) ?_ ?_ hr
  · intro Φ hi _ B hB
    rw [hi.1] at hB
    rw [Set.mem_singleton_iff.mp hB, hi.2.2.2.2]
    rfl
  · intro _ _ _ _ _ _ _ _ hc ih
    exact clean_after_call (sp := sp) (s₀ := s₀) hc ih

/-- Every reachable AC frame is well formed. -/
theorem frameOK_of_reachable {sp : Goldilocks.AC.ACParams} {self : Fin sp.n}
    {U : Set (Beacon sp.n)} {s₀ A : State sp.n} {Φ : Frame sp.n} {t : Time}
    (hr : ({ epbsAC sp with initial := s₀ } : NodeAC sp.toParams).ReachableAt self U A Φ t) :
    FrameOK Φ := by
  refine ACInterface.ReachableAtFrom.rec (A := { epbsAC sp with initial := s₀ })
    (motive := fun _ Φ _ _ => FrameOK Φ) ?_ ?_ hr
  · exact fun _ _ h => h.1
  · exact fun _ _ _ h _ => h.1.1

/-- Admission keeps payment evidence out of all beacons in a reachable consensus frame. -/
theorem eraseFrame_of_reachable {sp : Goldilocks.AC.ACParams} {self : Fin sp.n}
    {U : Set (Beacon sp.n)} {s₀ A : State sp.n} {Φ : Frame sp.n} {t : Time}
    (hr : ({ epbsAC sp with initial := s₀ } : NodeAC sp.toParams).ReachableAt self U A Φ t) :
    eraseFrame Φ = Φ :=
  eraseFrame_eq (frameOK_of_reachable (sp := sp) (s₀ := s₀) hr)
    (clean_of_reachable (sp := sp) (s₀ := s₀) hr)

/-- A projected status node, including a fallback, names a held beacon. -/
theorem beacon_mem {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n} (hΦ : FrameOK Φ)
    (x : Node) : AC.beacon sp Φ x ∈ Φ.tree := by
  classical
  unfold AC.beacon
  split
  · rename_i h
    exact h.choose_spec.1
  · exact hΦ.rooted.1

open Classical in
/-- The walk relation at its protocol read point, before the timeout retreat. -/
def WalkRead (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (proposer atPtc : Bool) (start : Beacon sp.n) (S : Set (Beacon sp.n)) (tip : Node) : Prop :=
  let V := AC.views sp A Φ t proposer
  let s := sp.slot t
  let latest := if atPtc then A.headView Φ s ⊤ else V
  let U := AC.unlock sp A Φ t latest (if atPtc then s else s - 1)
  let a := AC.anchor sp U Φ t
  let early := {B ∈ Φ.tree |
    A.targetStamp ⟨B.root,.pending⟩ < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp s) ∨
      ∃ C ∈ Φ.tree, C.slot = s ∧ Φ.Anc B C}
  let unrestricted := proposer ∨ atPtc ∨ Φ.viableTree early = ∅
  let selected := if unrestricted then Φ.tree else early
  let frozen := fun x => AC.domain sp A Φ selected x ∧ (unrestricted ∨ x.status ≠ .full ∨
    A.targetStamp x < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp s) ∨
    ∃ C ∈ Φ.tree, C.slot = s ∧ Extends Φ x ⟨C.root, .pending⟩)
  let startOk := fun (x : Node) => x.root = a.root ∧ x.status ≠ .pending ∧
    AC.beacon sp Φ a ∉ Φ.viableTree selected ∧ AC.domain sp A Φ Φ.tree x
  let domain := fun x => (frozen x ∨ startOk x) ∧ (proposer ∨ atPtc ∨
    AC.freshFullReady sp A Φ s x ∨
      (frozen x ∧ x.status = .full ∧ ¬ AC.domain sp A Φ selected ⟨x.root, .empty⟩))
  start = AC.beacon sp Φ a ∧ S = selected ∧
    RefinedHead Φ a s V (AC.splitCount sp A Φ s proposer) latest domain A.holds start a.status tip

private theorem walk_read (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (proposer atPtc : Bool) (hΦ : FrameOK Φ) :
    let r := AC.walk sp A Φ t proposer atPtc
    WalkRead sp A Φ t proposer atPtc r.2.2.start r.2.2.dom r.2.1 := by
  unfold WalkRead AC.walk
  exact ⟨rfl, rfl, headWalk_refined hΦ _ _ _ _ _ _ _ _ _ _ (beacon_mem hΦ _)
    (Set.ncard_le_ncard (fun _ h => h.1) hΦ.finite)⟩

/-- A HEAD vote keeps the origin PENDING, but can retreat if an ancestor is not
sampled. A retreat must be sampled and maximal by refined rank, or the finalized fallback
when no deepest candidate exists. -/
def HeadVoteTarget (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (tip target : Node) : Prop :=
  let observed := fun (p : Envelope sp.n) => ∃ u < sp.ts (sp.slot t) + sp.Δ,
    (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations
  let sampled := fun (C : Beacon sp.n) => ReadyPayload C A.holds observed id
  let ready := fun x => ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ x → sampled C
  ((ready tip ∧ target = tip) ∨
    (¬ ready tip ∧ target = (Confirmation.deepest Φ fun x =>
      Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x tip ∧ ready x).getD ⟨Φ.F.root, .pending⟩))

/-- Viability for the ePBS proposal and vote reads. HEAD carries the possibly retreated target;
PTC reports the beacon of the unmodified refined walk. -/
noncomputable def epbsHeadViability (sp : Goldilocks.AC.ACParams) :
    HeadViability sp.n (List (FG.Att sp.n)) (Header sp.n) (State sp.n) (Message sp.n) where
  proposal A Φ t d p := ∃ tip,
    WalkRead sp (eraseState A) (eraseFrame Φ) t true false d.start d.dom tip ∧
      d.head = AC.beacon sp (eraseFrame Φ) tip ∧
      p.parentPayload = (if tip.status = .full then some d.head.acPayload.bid.digest else none)
  emission _ Φ t e d := ∃ q a domain tip,
    e.readPoint.tallies.head? = some q ∧ q.frame = eraseFrame Φ ∧ q.time = t ∧
    q.walkDomain = some (a, domain) ∧
    d.start = AC.beacon sp (eraseFrame Φ) a ∧
    let ptc := AC.splitCount sp e.readPoint (eraseFrame Φ) (sp.slot t) false
    match e.msg with
    | .head v =>
      RefinedHead (eraseFrame Φ) a (sp.slot t) q.heads ptc q.heads domain e.readPoint.holds
        d.start a.status tip ∧
      HeadVoteTarget sp e.readPoint (eraseFrame Φ) t tip v.target ∧
      d.head = AC.beacon sp (eraseFrame Φ) v.target
    | .ptc _ =>
      RefinedHead (eraseFrame Φ) a (sp.slot t) q.heads ptc
        (e.readPoint.headView (eraseFrame Φ) (sp.slot t) ⊤) domain e.readPoint.holds
        d.start a.status tip ∧ d.head = AC.beacon sp (eraseFrame Φ) tip
    | _ => False

private theorem tryHead_ok (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (self : Fin sp.n) (hΦ : FrameOK Φ) (e : AC.Em sp)
    (he : e ∈ (AC.tryHead sp A Φ t self).2) (d : DutyHead sp.n _ _) (hd : e.head = some d)
    (hf : eraseFrame Φ = Φ) :
    d.head ∈ Φ.tree ∧ (epbsHeadViability sp).emission A Φ t e d := by
  classical
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · exact (List.not_mem_nil he).elim
  · rcases hw : AC.walk sp A Φ t false with ⟨U, H, d₀⟩
    rw [hw] at he
    dsimp only at he
    split at he
    · exact (List.not_mem_nil he).elim
    · split at he <;> try exact (List.not_mem_nil he).elim
      rw [List.mem_singleton] at he
      subst e
      cases hd
      refine ⟨beacon_mem hΦ _, ?_⟩
      have hwalk := walk_read sp A Φ t false false hΦ
      unfold WalkRead at hwalk
      dsimp only at hwalk
      rw [hw] at hwalk
      dsimp only at hwalk
      obtain ⟨hstart, _, hrefined⟩ := hwalk
      have hq := congrArg (fun r : State sp.n × Node × DutyHead sp.n _ _ => r.1.tallies) hw
      have henv : U.envelopes = A.envelopes :=
        (congrArg (fun r : State sp.n × Node × DutyHead sp.n _ _ => r.1.envelopes) hw).symm
      have hholds : U.holds = A.holds :=
        congrArg (fun es => fun p : Envelope sp.n => ∃ t, (p, t) ∈ es) henv
      have hobs : U.observations = A.observations :=
        (congrArg (fun r : State sp.n × Node × DutyHead sp.n _ _ => r.1.observations) hw).symm
      have hcount :
          AC.splitCount sp U Φ (sp.slot t) false = AC.splitCount sp A Φ (sp.slot t) false :=
        (congrArg (fun r : State sp.n × Node × DutyHead sp.n _ _ =>
          AC.splitCount sp r.1 Φ (sp.slot t) false) hw).symm
      unfold AC.walk at hq
      dsimp only at hq
      unfold epbsHeadViability
      dsimp only
      rw [hf]
      conv => enter [1, q, 1]; rw [← hq]
      dsimp only [List.modifyHead, List.head?]
      refine ⟨_, _, _, H, rfl, rfl, rfl, rfl, hstart, ?_, ?_, rfl⟩
      · change RefinedHead Φ _ _ _ (AC.splitCount sp U Φ (sp.slot t) false) _ _ U.holds d₀.start _ H
        simpa only [hholds, hcount, Bool.false_eq_true, ite_false] using hrefined
      · change HeadVoteTarget sp U Φ t H _
        unfold HeadVoteTarget
        dsimp only
        rw [hholds, hobs]
        split
        · exact Or.inl ⟨‹_›, rfl⟩
        · exact Or.inr ⟨‹_›, rfl⟩

private theorem tick_ok (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (self : Fin sp.n) (hΦ : FrameOK Φ) (e : AC.Em sp)
    (he : e ∈ (AC.tick sp A Φ t self).2) (d : DutyHead sp.n _ _) (hd : e.head = some d)
    (hf : eraseFrame Φ = Φ) :
    d.head ∈ Φ.tree ∧ (epbsHeadViability sp).emission A Φ t e d := by
  classical
  unfold AC.tick at he
  dsimp only at he
  split at he
  · exact (List.not_mem_nil he).elim
  · split at he
    · exact tryHead_ok sp A Φ t self hΦ e he d hd hf
    · split at he
      · generalize hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at he
        split at he
        · rcases hw : AC.walk sp U Φ t false true with ⟨scratch, H, d₀⟩
          rw [hw] at he
          dsimp only at he
          rw [List.mem_singleton] at he
          subst e
          cases hd
          have hm : (AC.walk sp U Φ t false true).2.2.head ∈ Φ.tree := beacon_mem hΦ _
          rw [hw] at hm
          refine ⟨hm, ?_⟩
          have hwalk := walk_read sp U Φ t false true hΦ
          unfold WalkRead at hwalk
          dsimp only at hwalk
          rw [hw] at hwalk
          dsimp only at hwalk
          obtain ⟨hstart, _, hrefined⟩ := hwalk
          have hq := congrArg (fun r : State sp.n × Node × DutyHead sp.n _ _ => r.1.tallies) hw
          have hh := congrArg (fun r : State sp.n × Node × DutyHead sp.n _ _ => r.2.2.head) hw
          have hH := congrArg (fun r : State sp.n × Node × DutyHead sp.n _ _ => r.2.1) hw
          unfold AC.walk at hq hh hH
          dsimp only at hq hh hH
          unfold epbsHeadViability
          dsimp only
          rw [hf, ← hq]
          exact ⟨_, _, _, H, rfl, rfl, rfl, rfl, hstart, hrefined,
            hh.symm.trans (congrArg (AC.beacon sp Φ) hH)⟩
        · exact (List.not_mem_nil he).elim
      · exact (List.not_mem_nil he).elim

/-- The ePBS head contract uses the refined status rules, but keeps finalized beacon ancestry
in the original frame. Evidence-free block admission makes erasure the identity on that frame. -/
theorem reqHeads_from_epbs (sp : Goldilocks.AC.ACParams) (s₀ : State sp.n) :
    ({ epbsAC sp with initial := s₀ } : NodeAC sp.toParams).ReqHeads (epbsHeadViability sp) := by
  classical
  intro self U _ A Φ _ hr
  have hclean := clean_of_reachable (sp := sp) (s₀ := s₀) hr
  constructor
  · intro σ _ d p hp
    have hΦ := frameOK_of_reachable (sp := sp) (s₀ := s₀) hr
    have hf := eraseFrame_of_reachable (sp := sp) (s₀ := s₀) hr
    change (AC.proposal sp (eraseState A) (eraseFrame Φ) (sp.toParams.slotTime σ)).2 = _ at hp
    rw [hf] at hp
    unfold AC.proposal at hp
    split at hp
    · contradiction
    · cases hp
      refine ⟨hΦ.rooted.2 _ (beacon_mem hΦ _), ?_⟩
      unfold epbsHeadViability
      dsimp only
      rw [hf]
      exact ⟨_, walk_read sp _ _ _ true false hΦ, rfl, rfl⟩
  · intro t c Φ' _ hc e he d hd
    have hΦ := hc.1.1
    have hf := eraseFrame_eq hΦ (clean_after_call (sp := sp) (s₀ := s₀) hc hclean)
    suffices h : d.head ∈ Φ'.tree ∧ (epbsHeadViability sp).emission A Φ' t e d from
      ⟨hΦ.rooted.2 _ h.1, h.2⟩
    cases c with
    | tick =>
      change e ∈ (AC.tick sp (eraseState A) (eraseFrame Φ') t self).2 at he
      rw [hf] at he
      exact tick_ok sp _ _ t self hΦ e he d hd hf
    | message m =>
      change e ∈ (AC.tryHead sp
        (AC.optimistic sp (AC.receive sp (eraseState A) t m) (eraseFrame Φ') t)
        (eraseFrame Φ') t self).2 at he
      rw [hf] at he
      exact tryHead_ok sp _ _ t self hΦ e he d hd hf
    | block B =>
      change e ∈ (AC.tryHead sp (AC.optimistic sp _ (eraseFrame Φ') t)
        (eraseFrame Φ') t self).2 at he
      rw [hf] at he
      exact tryHead_ok sp _ _ t self hΦ e he d hd hf
    | proposal | toFG | restart => exact (List.not_mem_nil he).elim

/-- The ePBS head contract at the default start. -/
theorem reqHeads_epbsAC (sp : Goldilocks.AC.ACParams) :
    (epbsAC sp).ReqHeads (epbsHeadViability sp) :=
  reqHeads_from_epbs sp (epbsAC sp).initial

end Consensus.EpbsGoldilocks

end
