module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Confirmation
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Settlement
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State

@[expose] public section

namespace Consensus.EpbsGoldilocks

/-- Parameters independent of the run's public delays, population and external selections. -/
structure EpbsParams where
  k : Nat
  two_le_k : 2 ≤ k
  fgSlots : Nat
  two_le_fgSlots : 2 ≤ fgSlots
  timeout : Nat
  genesisRoot : Nat
  headSeats : Nat
  ptcSeats : Nat
  headSeats_pos : 0 < headSeats
  ptcSeats_pos : 0 < ptcSeats
  bidValue : Nat → Nat := fun _ => 1
  collateral : Nat → Nat := fun _ => 1
  eager : Nat → Bool := fun _ => false
  /-- Public ingress budget, clipped to the environment's delivery bound. -/
  builderDelay : Nat := 0

/-- A durable lock identifies a status child, never just its beacon root. -/
structure Lock where
  target : Node
  slot : Nat
  fast : Bool
  expiry : Nat

/-- Read-only observations at the point of tally, including intermediate packet receipts. -/
inductive TallyKind where
  | optimistic | regular | proposer | voter
  deriving DecidableEq

structure Tally (n : Nat) where
  kind : TallyKind
  frame : Frame n
  time : Time
  slot : Nat
  heads : Declaration n Node
  /-- Only the status (previous-slot) view is recorded
  (for a voter, counted from the local PTC pool using the unique proposal's FULL binding, if any).
  -/
  ptc : Option (PtcCount n)
  emittedHead : Option (HeadVote n) := none
  walkDomain : Option (Node × (Node → Prop)) := none

/-- Durable AC observations. First receipt times survive retries and restarts. -/
structure State (n : Nat) where
  tallies : List (Tally n) := []
  declarations : Nat → Declaration n Node := fun _ => ⟨∅,∅⟩
  heads : Pool n Node := []
  ptc : PtcPool n := []
  blocks : List (Beacon n × Time) := []
  /-- Signed slot and content root, recorded before dependency checks. -/
  proposalReceipts : List (Nat × Nat) := []
  envelopes : List (Envelope n × Time) := []
  /-- First receipt time of each payload, stamped only on envelope receipt (any signer). -/
  observations : List (SampleObs × Time) := []
  locks : List Lock := []
  latestConfirmed : Node
  saved : Int → Option Node := fun _ => none
  restartTime : WithBot Time := ⊥
  voted : Int := -1
  sampledSlot : Int := -1
  mayHead : Nat → Bool := fun _ => true
  mayPtc : Nat → Bool := fun _ => true
  offers : List (Bid n) := []
  proposerKey : Fin n
  input : Nat := 0

inductive Message (n : Nat) where
  | head (v : HeadVote n)
  | ptc (v : PtcVote n)
  | envelope (p : Envelope n)
  /-- Inert: never authentic on the wire and ignored on receipt. -/
  | observation (p : SampleObs)
  | bid (b : Bid n)

namespace State

variable {n : Nat} (A : State n)

/-- Earliest observed stamp, or positive infinity. No replay can lower a receipt time. -/
noncomputable def stamp {α : Type} (entries : List (α × Time)) (p : α → Prop) :
    Goldilocks.AC.ETime := by
  classical
  exact entries.foldl (fun u e => if p e.1 then min u (Goldilocks.AC.ETime.of e.2) else u) ⊤

def holds (p : Envelope n) := ∃ t, (p,t) ∈ A.envelopes

/-- The node has received the payload: an envelope with this slot, root and data. The data field
is the encoded transaction list; commitment verification uses its digest. -/
def sampled (p : Envelope n) := ∃ t, (⟨p.slot, p.root, p.payload⟩, t) ∈ A.observations

noncomputable def targetStamp (x : Node) : Goldilocks.AC.ETime :=
  let b := stamp A.blocks (fun B => B.root = x.root)
  if x.status = .full then max b (stamp A.envelopes fun p => ∃ B t,
    (B,t) ∈ A.blocks ∧ B.root = x.root ∧ p.Binds B id) else b

open Classical in
noncomputable def headStamp (Φ : Frame n) (v : HeadVote n) : Goldilocks.AC.ETime :=
  if ∃ B ∈ Φ.tree, B.root = v.target.root ∧ B.slot ≤ v.slot ∧
      (B.slot = v.slot → v.target.status = .pending) then A.targetStamp v.target else ⊤

noncomputable def headView (Φ : Frame n) (s : Nat) (cut : Goldilocks.AC.ETime) :=
  A.heads.read s cut (A.headStamp Φ)

end State

namespace AC

open Goldilocks.AC (ACParams ETime)
variable (sp : ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time)

def joined := A.restartTime ≤ ((sp.ts ((sp.slot t : Int) - 1) : Time) : WithBot Time)

open Classical in
noncomputable def beacon (x : Node) : Beacon sp.n :=
  if h : ∃ B ∈ Φ.tree, B.root = x.root then h.choose else Φ.F

/-- A binding path must end in a viable head. At a viable tip EMPTY is available; FULL
additionally needs the matching envelope, whose receipt also receives the payload. -/
def domain (S : Set (Beacon sp.n)) (x : Node) : Prop :=
  ∃ B ∈ Φ.viableTree S, B.root = x.root ∧
    (x.status = .pending ∨ ((x.status = .full → ReadyPayload B A.holds A.sampled id) ∧
      (B ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree S, ChildBinds B C x.status)))

noncomputable def live : List Lock := by
  classical
  exact A.locks.filterMap fun l => if sp.slot t ≤ l.expiry ∧ (∃ B ∈ Φ.tree, B.root = l.target.root)
    then (Confirmation.deepest Φ fun x => domain sp A Φ Φ.tree x ∧ Extends Φ x l.target).map
      (fun x => {l with target := x}) else none

noncomputable def anchor : Node :=
  (Confirmation.deepest Φ fun x => ∃ l ∈ live sp A Φ t, l.target = x).getD ⟨Φ.F.root,.pending⟩

def veto (x : Node) := ¬Extends Φ x (anchor sp A Φ t) ∧ ¬Extends Φ (anchor sp A Φ t) x

noncomputable def unlock (V : Declaration sp.n Node) (batch := sp.slot t - 1) : State sp.n := by
  classical
  let locks := (live sp A Φ t).map fun l => if l.slot < batch then
    let dest := Confirmation.deepest Φ fun x => Extends Φ ⟨Φ.F.root,.pending⟩ x ∧
      Extends Φ x l.target ∧ 2 * (V.participants.filter fun i =>
        1 < (V.held.filter fun v => v.signer = i).card ∨ ∃ v ∈ V.support, v.signer = i ∧
          ¬Extends Φ x v.target ∧ ¬Extends Φ v.target x).card < sp.committeeSize
    {l with target := dest.getD ⟨Φ.F.root,.pending⟩} else l
  exact {A with locks}

/-- Admission supplies the candidate; even a pending second signed content cancels it. -/
def uniqueProposal (s : Nat) (C : Beacon sp.n) : Prop :=
  C ∈ Φ.tree ∧ C.slot = s ∧ ∀ r, (s,r) ∈ A.proposalReceipts → r = C.root

def fullBound (s : Nat) (B : Beacon sp.n) : Prop :=
  ∃ C, uniqueProposal sp A Φ s C ∧ ChildBinds B C .full

/-- The voter checks HEAD names against its live pool without merging undeclared late votes. -/
noncomputable def views (proposer : Bool) : Declaration sp.n Node := by
  classical
  let s := sp.slot t
  if s = 0 then exact ⟨∅,∅⟩ else
    let cut := if proposer then ⊤ else ETime.of (Goldilocks.AC.freeze sp s)
    let h := A.headView Φ (s-1) cut
    let ds := (A.blocks.map Prod.fst).filter fun B => uniqueProposal sp A Φ s B
    if proposer then exact h else
      exact h.merge (s-1) (ds.map fun B => A.declarations B.root) A.heads.counts
        (fun v => A.headStamp Φ v < ⊤)

open Classical in
noncomputable def splitCount (s : Nat) (proposer : Bool) (B : Beacon sp.n) : PtcCount sp.n :=
  ptcCount A.ptc B.slot ⟨B.root,B.acPayload.bid.digest,true⟩ (Goldilocks.AC.freeze sp s)
    proposer (decide (fullBound sp A Φ s B))

/-- A voter crossing a fresh FULL edge needs all three matching receipts before its freeze,
unless a current proposal already binds that edge. Independent of the selected tree. -/
def freshFullReady (s : Nat) (x : Node) : Prop :=
  ∀ B ∈ Φ.tree, B.slot + 1 = s → x = ⟨B.root,.full⟩ →
    fullBound sp A Φ s B ∨
    let cut := Goldilocks.AC.freeze sp s
    (∃ e ∈ A.blocks, e.1 = B ∧ e.2 < cut) ∧ ∃ e ∈ A.envelopes,
      e.1.Binds B id ∧ e.2 < cut ∧ ∃ o ∈ A.observations, o.1 = payloadId B ∧ o.2 < cut

open Classical in
/-- Only a split crossed after the anchor and before the returned head is a recorded read.
The raw fork-choice count does not authenticate any envelope or payload receipt. -/
noncomputable def recordedPtc (s : Nat) (proposer : Bool) (a H : Node) : Option (PtcCount sp.n) :=
  let crossed := fun (B : Beacon sp.n) => B ∈ Φ.tree ∧ B.slot + 1 = s ∧
    Extends Φ a ⟨B.root,.pending⟩ ∧ (Extends Φ ⟨B.root,.full⟩ H ∨ Extends Φ ⟨B.root,.empty⟩ H)
  if h : ∃ B, crossed B then
    let B := h.choose
    if ReadyPayload B A.holds A.sampled id ∧ freshFullReady sp A Φ s ⟨B.root,.full⟩ then
      some (splitCount sp A Φ s proposer B) else none
  else none

open Classical in
noncomputable def walk (proposer : Bool) (atPtc := false) :=
  let V := views sp A Φ t proposer
  let s := sp.slot t
  let latest := if atPtc then A.headView Φ s ⊤ else V
  let U := unlock sp A Φ t latest (if atPtc then s else s - 1)
  let a := anchor sp U Φ t
  let S := {B ∈ Φ.tree | A.targetStamp ⟨B.root,.pending⟩ < ETime.of (Goldilocks.AC.freeze sp s) ∨
    ∃ C ∈ Φ.tree, C.slot = s ∧ Φ.Anc B C}
  let unrestricted := proposer ∨ atPtc ∨ (Φ.viableTree S) = ∅
  let S := if unrestricted then Φ.tree else S
  let frozen := fun x => domain sp A Φ S x ∧ (unrestricted ∨ x.status ≠ .full ∨
    A.targetStamp x < ETime.of (Goldilocks.AC.freeze sp s) ∨
    ∃ C ∈ Φ.tree, C.slot = s ∧ Extends Φ x ⟨C.root, .pending⟩)
  let start := fun (x : Node) => x.root = a.root ∧ x.status ≠ .pending ∧
    beacon sp Φ a ∉ Φ.viableTree S ∧ domain sp A Φ Φ.tree x
  let inDomain := fun x => (frozen x ∨ start x) ∧ (proposer ∨ atPtc ∨
    freshFullReady sp A Φ s x ∨ (frozen x ∧ x.status = .full ∧ ¬ domain sp A Φ S ⟨x.root,.empty⟩))
  let H := headWalk Φ a s V (splitCount sp A Φ s proposer) latest inDomain A.holds id Φ.tree.ncard
    (beacon sp Φ a) a.status
  let q : Tally sp.n := ⟨if proposer then .proposer else .voter,Φ,t,s-1,V,
    recordedPtc sp A Φ s proposer a H,none,
    some (a,inDomain)⟩
  let U := {U with tallies := q :: U.tallies}
  (U, H, (⟨beacon sp Φ H, beacon sp Φ a, S⟩ : Goldilocks.DutyHead sp.n _ _))

noncomputable def fastExpiry (s : Nat) :=
  let older := ((live sp A Φ t).filter fun l => l.fast && l.slot < s).map Lock.expiry
  min (s + sp.k) ((older.max?).elim (s + sp.c) (· + sp.c))

noncomputable def record (x : Node) : State sp.n := by
  classical
  exact if Extends Φ x A.latestConfirmed then A else {A with latestConfirmed := x}

open Classical in
noncomputable def optimistic : State sp.n :=
  let V := A.headView Φ (sp.slot t) ⊤
  let A := if joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ then
    {A with tallies := ⟨.optimistic,Φ,t,sp.slot t,V,none,none,none⟩ :: A.tallies} else A
  match Confirmation.optimisticSelect sp Φ t (joined sp A t) (veto sp A Φ t) V with
  | none => A
  | some x => {record sp A Φ x with
      locks := ⟨x, sp.slot t, true, fastExpiry sp A Φ t (sp.slot t)⟩ :: live sp A Φ t}

noncomputable def regular (s : Nat) : State sp.n := by
  classical
  let V := A.headView Φ s ⊤
  let early := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support
  let V := {V with support := early}
  let c := Confirmation.getConfirmation Φ s V
  let U := {A with
    saved := Function.update A.saved (s : Int) c
    tallies := ⟨.regular,Φ,t,s,V,none,none,none⟩ :: A.tallies}
  match c with
  | none => exact U
  | some x =>
    let path := fun y => Confirmation.Candidate Φ s y ∧ y ≠ ⟨sp.genesisRoot, .pending⟩ ∧
      Extends Φ y x ∧ ¬veto sp A Φ t y
    let f := Confirmation.deepest Φ fun y => path y ∧ sp.committeeSize ≤ 2 * V.score (Extends Φ y)
    let z := Confirmation.deepest Φ fun y => path y ∧ ∀ j : Int, (s : Int)-sp.k < j → j < s →
      ∃ w, U.saved j = some w ∧ Extends Φ y w
    let R := if veto sp A Φ t x then U else record sp U Φ x
    exact {R with locks := (f.map fun y => (⟨y,s,true,fastExpiry sp A Φ t s⟩ : Lock)).toList ++
      (z.map fun y => (⟨y,s,false,s+sp.k⟩ : Lock)).toList ++ live sp A Φ t}

abbrev Em := Goldilocks.Emission sp.n (List (Goldilocks.FG.Att sp.n))
  (Header sp.n) (State sp.n) (Message sp.n)

open Classical in
noncomputable def receive (m : Message sp.n) : State sp.n :=
  match m with
  | .head v => {A with heads := A.heads.receive sp t (fun _ => True) v}
  | .ptc v => {A with ptc := A.ptc.receive sp t (fun _ => True) v}
  | .bid b => if b ∈ A.offers then A else {A with offers := A.offers ++ [b]}
  | .envelope p => if A.holds p ∨ p.root = sp.genesisRoot then A else
      let o : SampleObs := ⟨p.slot, p.root, p.payload⟩
      {A with envelopes := (p,t) :: A.envelopes, observations :=
        if ∃ u, (o,u) ∈ A.observations then A.observations else (o,t) :: A.observations}
  | .observation _ => A

open Classical in
/-- An unresolved FULL ancestor holds up the early vote. At timeout retreat before
the first ancestor whose payload was not received before the deadline. Origin votes leave the
status pending. -/
noncomputable def tryHead (self : Fin sp.n) : State sp.n × List (Em sp) :=
  let s := sp.slot t
  let deadline := sp.ts s + sp.Δ
  if ¬joined sp A t ∨ A.voted = s ∨ deadline < t then (A,[]) else
  let (U,H,d) := walk sp A Φ t false
  let B := d.head
  let observed := fun (p : Envelope sp.n) => ∃ u < deadline,
    (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations
  let sampled := fun (C : Beacon sp.n) => ReadyPayload C A.holds observed id
  let ready := fun x => ∀ C ∈ Φ.tree, Extends Φ ⟨C.root,.full⟩ x → sampled C
  if t < deadline ∧ (s = 0 ∨ B.slot ≠ s ∨ ¬ready H) then (A,[]) else
  let U := {U with voted := s}
  if ¬A.mayHead s then (U,[]) else
  let x := if ready H then H else
    (Confirmation.deepest Φ fun x => Extends Φ ⟨Φ.F.root,.pending⟩ x ∧
      Extends Φ x H ∧ ready x).getD ⟨Φ.F.root,.pending⟩
  let ballot : HeadVote sp.n := ⟨self,s,x⟩
  let U := {U with tallies := U.tallies.modifyHead fun q =>
    {q with emittedHead := some ballot}}
  let v := Message.head ballot
  (optimistic sp (receive sp U t v) Φ t,[⟨v,U,some {d with head := beacon sp Φ x}⟩])

open Classical in
noncomputable def tick (self : Fin sp.n) : State sp.n × List (Em sp) :=
  let s := sp.slot t
  if ¬joined sp A t then (A,[]) else
  if t = sp.ts s + sp.Δ then tryHead sp A Φ t self else
  if t = sp.ts s + 2 * sp.Δ then
    let U := if s = 0 then A else regular sp A Φ t (s-1)
    if U.mayPtc s ∧ U.sampledSlot ≠ s then
      let (scratch,_,d) := walk sp U Φ t false true
      let U := {U with tallies := scratch.tallies}
      let v := Message.ptc (payloadBallot self s d.head U.holds U.sampled id)
      ({receive sp U t v with sampledSlot := s}, [⟨v,U,some d⟩])
    else (U,[])
  else (A,[])

open Classical in
/-- Wire evidence from the same projected pre-call inputs as the AC proposal. -/
noncomputable def proposalEvidence : List (PaymentEvidence sp.n) :=
  let s := sp.slot t
  (A.blocks.map Prod.fst).filterMap fun B =>
    let votes := (A.headView Φ B.slot ⊤).support.filter fun w => w.target.root = B.root
    if B.slot < s ∧ s ≤ B.slot + 2 ∧
      paymentCount sp.committeeSize ≤ (votes.image Ballot.signer).card
    then some ⟨B.root,votes⟩ else none

open Classical in
noncomputable def proposal :=
  if ¬joined sp A t then (A, none) else
  let s := sp.slot t
  let (scratch, x, d) := walk sp A Φ t true
  let v := views sp A Φ t true
  let self : Bid sp.n := ⟨s,A.proposerKey,A.input,0⟩
  let offer := (A.offers.filter fun b => b.slot = s ∧ b.builder ≠ A.proposerKey).head?
  let bid := offer.getD self
  let h : Header sp.n := ⟨if x.status = .full then some d.head.acPayload.bid.digest else none,
    bid,v,[]⟩
  ({A with tallies := scratch.tallies},some (d,h))

/-- Raw output, used by confirmation. Both beacon and status scores switch to the
current HEAD batch at the support cutoff. No eligible status leaves PENDING. -/
noncomputable def outputHead : Node :=
  let s := sp.slot t
  let V := views sp A Φ t false
  let latest := if sp.ts s + 2 * sp.Δ ≤ t then A.headView Φ s ⊤ else views sp A Φ t true
  let a := anchor sp A Φ t
  headWalk Φ a s V (splitCount sp A Φ s false) latest (domain sp A Φ Φ.tree) A.holds id Φ.tree.ncard
    (beacon sp Φ a) a.status

noncomputable def refinedTip : Node :=
  let H := outputHead sp A Φ t
  (Confirmation.deepest Φ fun x => Extends Φ ⟨Φ.F.root,.pending⟩ x ∧
    Extends Φ x A.latestConfirmed ∧ Extends Φ x H).getD ⟨Φ.F.root,.pending⟩

end AC

/-- Root-preserving projection of a wire beacon into the consensus boundary. -/
def eraseBlock {n : Nat} (B : Beacon n) : Beacon n :=
  {B with acPayload := {B.acPayload with paymentEvidence := []}}

def eraseFrame {n : Nat} (Φ : Frame n) : Frame n :=
  ⟨eraseBlock '' Φ.tree, eraseBlock Φ.F, eraseBlock '' Φ.viableHeads⟩

def eraseState {n : Nat} (A : State n) : State n :=
  {A with blocks := A.blocks.map (Prod.map eraseBlock id)}

open Classical in
/-- The node calls the refined AC through its ordinary beacon-only interface. -/
noncomputable def epbsAC (sp : Goldilocks.AC.ACParams) : Goldilocks.NodeAC sp.toParams :=
  let key : Fin sp.n := ⟨0,sp.toParams.hn⟩
  let h : Header sp.n := ⟨none,⟨0,key,0,0⟩,⟨∅,∅⟩,[]⟩
  { State := State sp.n, Msg := Message sp.n, Payload := Header sp.n
    validPayload := fun B => B.slot = B.acPayload.bid.slot ∧ B.acPayload.paymentEvidence = []
    validMsg := fun _ => True
    holdsMsg := fun A m => match m with
      | .head v => ∃ t, (v,t) ∈ A.heads
      | .ptc v => ∃ t, (v,t) ∈ A.ptc
      | .envelope p => A.holds p
      | .observation p => ∃ t, (p,t) ∈ A.observations
      | .bid b => b ∈ A.offers
    genesisPayload := h
    initial := {
      latestConfirmed := ⟨sp.genesisRoot,.pending⟩
      proposerKey := key
      blocks := [(sp.toParams.genesisBlock h,0)] }
    onMessage := fun i A Φ t m =>
      let Φ := eraseFrame Φ
      AC.tryHead sp (AC.optimistic sp (AC.receive sp (eraseState A) t m) Φ t) Φ t i
    onBlock := fun i A Φ t B =>
      let A := eraseState A
      let Φ := eraseFrame Φ
      let B := eraseBlock B
      let U := if ∃ C u, (C,u) ∈ A.blocks ∧ C.root = B.root then A else
        {A with blocks := (B,t) :: A.blocks}
      AC.tryHead sp (AC.optimistic sp U Φ t) Φ t i
    onTick := fun i A Φ t => AC.tick sp (eraseState A) (eraseFrame Φ) t i
    proposal := fun A Φ t => AC.proposal sp (eraseState A) (eraseFrame Φ) t
    toFG := fun A Φ t =>
      let A := eraseState A
      let Φ := eraseFrame Φ
      (A, if AC.joined sp A t then
      (Confirmation.deepest Φ fun x => AC.domain sp A Φ Φ.tree x ∧
        ∃ l ∈ AC.live sp A Φ t, l.fast ∧ sp.slot t ≤ l.slot+2 ∧ Extends Φ x l.target).map
        (AC.beacon sp Φ) else none)
    confirmed := fun A Φ t =>
      AC.beacon sp (eraseFrame Φ) (AC.refinedTip sp (eraseState A) (eraseFrame Φ) t)
    head := fun A Φ t => AC.beacon sp (eraseFrame Φ)
      (AC.outputHead sp (eraseState A) (eraseFrame Φ) t)
    restart := fun _ A _ t => ({eraseState A with heads := [], ptc := [], restartTime := t},[]) }

/-- Only the block call can contain a payment field. -/
def eraseCall (sp : Goldilocks.AC.ACParams) : (epbsAC sp).Call → (epbsAC sp).Call
  | .block B => .block (eraseBlock B)
  | c => c

end Consensus.EpbsGoldilocks

end
