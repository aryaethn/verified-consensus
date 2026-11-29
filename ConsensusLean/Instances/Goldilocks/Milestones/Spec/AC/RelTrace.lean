module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Events
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.WriteModes.Writes

@[expose] public section

/-! # AC traces with the unlock given per call and the writes of a mode (definitions)

The vocabulary of the lock-rule interface's traces, which the H.1 settings with the unlock given
(`Milestones/Statements/Healing/ACU`) read; its laws are in `Lemmas/AC/RelTrace`.

* the AC's handlers with the locks after the unlock given as an argument (`tryVoteWith`,
  `acProposalWith`, `acOnTickWith`, `acOnMessageWith`, `acOnBlockWith`, the call `stepWith`), and
  the same with the writes of a write mode (`tryVoteWithM` … `stepWithM`);
* the **unlock input** of a call (`callInput`, `callView`, at a mode `callInputM`, `callViewM`)
  and the parent's locks after its unlock (`parentUnlock`);
* **the unlock relation** (`UnlockRel`) and the parent's unlock oracle of a trace
  (`parentOracle`);
* **the trace law over a step family** (`ACLocalRunStep m u step`): the AC trace contract with
  each honest call `i` executing `step i` at the locks `u i`, related to the call's unlock input by
  `UnlockRel`; its parent instance (`ACLocalRunU m u`, each call executing `stepWithM m`) and the
  runs with the honest-object facts (`ACRunU`). -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

variable (sp) in
open Classical in
/-- The parent's `try_vote` at `self`, with `L₁` as the locks after its unlock (for `s > 0`). -/
noncomputable abbrev tryVoteWith (self : Fin sp.n) (L₁ : Set Lock) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) : ACState sp.n × List (Em sp FGP) :=
  let s := sp.slot t
  if ¬ joined sp A t ∨ A.votedSlot = s ∨ sp.ts s + sp.Δ < t then (A, [])
  else if t < sp.ts s + sp.Δ ∧ (s = 0 ∨ ¬ voteReady sp A Φ s) then (A, [])
  else
    let V := mergedVoteView sp A Φ s
    let A₁ := if 0 < s then { A with locks := L₁ } else A
    let dom := voteDomain sp A₁ Φ s
    let H := getHead sp A₁ Φ t (Φ.viableTree dom) V ((s : Int) - 1)
    let A₂ := { A₁ with votedSlot := s }
    let vote : Vote sp.n := { val := self, slot := s, head := H.root }
    let A₃ := if A.mayVote s then optimisticConfirmation sp (admitVote sp A₂ t vote) Φ t else A₂
    (A₃, if A.mayVote s then
      [{ msg := vote, readPoint := A₂,
         head := some { head := H, start := getAnchor sp A₁ Φ t, dom := dom } }] else [])

variable (sp) in
open Classical in
/-- The parent's `ac_proposal`, with `L₁` as the virtually unlocked working-copy locks.
The returned state remains `A`. -/
noncomputable abbrev acProposalWith (L₁ : Set Lock) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : ACState sp.n × Option (DutyHead sp.n FGP (Payload sp.n) × Payload sp.n) :=
  if ¬ joined sp A t then (A, none)
  else
    let s : Int := sp.slot t
    let p := voteViewList A Φ (s - 1) ⊤
    let V := View.ofLists p
    let A₁ := { A with locks := L₁ }
    let H := getHead sp A₁ Φ t (Φ.viableTree Φ.tree) V (s - 1)
    (A, some (⟨H, getAnchor sp A₁ Φ t, Φ.tree⟩, p))

variable (sp) in
open Classical in
/-- The parent's `ac_on_tick` at `self`, with `L₁` as the locks after the unlock of its vote. -/
noncomputable abbrev acOnTickWith (self : Fin sp.n) (L₁ : Set Lock) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) : ACState sp.n × List (Em sp FGP) :=
  let s := sp.slot t
  if ¬ joined sp A t then (A, [])
  else
    let r := if t = sp.ts s + sp.Δ then tryVoteWith sp self L₁ A Φ t else (A, [])
    let A₂ := if t = sp.ts s + 2 * sp.Δ ∧ 0 < s then updateConfirmation sp r.1 Φ t (s - 1)
      else r.1
    (A₂, r.2)

variable (sp) in
/-- The parent's `ac_on_message` at `self`, with `L₁` as the locks after the unlock. -/
noncomputable abbrev acOnMessageWith (self : Fin sp.n) (L₁ : Set Lock) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) (v : Vote sp.n) : ACState sp.n × List (Em sp FGP) :=
  tryVoteWith sp self L₁ (optimisticConfirmation sp (admitVote sp A t v) Φ t) Φ t

variable (sp) in
/-- The parent's `ac_on_block` at `self`, with `L₁` as the locks after the unlock. -/
noncomputable abbrev acOnBlockWith (self : Fin sp.n) (L₁ : Set Lock) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) (B : Blk sp.n FGP) : ACState sp.n × List (Em sp FGP) :=
  tryVoteWith sp self L₁ (optimisticConfirmation sp (blockReceipt sp A t B) Φ t) Φ t

variable (sp) in
/-- A call of the AC at `self` with `L₁` as the locks after its unlock (`ac_to_fg` and the
restart are the parent's: neither unlocks). -/
noncomputable abbrev stepWith (self : Fin sp.n) (L₁ : Set Lock)
    (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (goldilocksAC sp FGP).Call → ACState sp.n × List (Em sp FGP)
  | .tick => acOnTickWith sp self L₁ A Φ t
  | .proposal => (A, [])
  | .toFG => ((acToFG sp A Φ t).1, [])
  | .message m => acOnMessageWith sp self L₁ A Φ t m
  | .block B => acOnBlockWith sp self L₁ A Φ t B
  | .restart => acRestart sp self A Φ t

variable (sp) in
/-- The state whose locks the unlock of the call `c` reads: the state `try_vote` receives (after
the receipt and the optimistic confirmation of a message or a block), else the state itself. -/
noncomputable abbrev callInput (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (goldilocksAC sp FGP).Call → ACState sp.n
  | .message v => optimisticConfirmation sp (admitVote sp A t v) Φ t
  | .block C => optimisticConfirmation sp (blockReceipt sp A t C) Φ t
  | _ => A

variable (sp) in
/-- The view the unlock of the call `c` reads (the pool view in `ac_proposal`, else the merged
vote view of the call's input). -/
noncomputable abbrev callView (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) (c : (goldilocksAC sp FGP).Call) : View sp.n :=
  match c with
  | .proposal => View.ofLists (voteViewList A Φ ((sp.slot t : Int) - 1) ⊤)
  | _ => mergedVoteView sp (callInput sp A Φ t c) Φ (sp.slot t)

variable (sp) in
/-- The parent's locks after the unlock of the call `c`. -/
noncomputable abbrev parentUnlock (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) (c : (goldilocksAC sp FGP).Call) : Set Lock :=
  unlock sp (callInput sp A Φ t c).locks Φ t ((sp.slot t : Int) - 1) (callView sp A Φ t c)

variable (sp) in
/-- `tryVoteWith` at a mode (its optimistic confirmation is the parent's). -/
noncomputable abbrev tryVoteWithM (_m : WriteMode) (self : Fin sp.n) (L₁ : Set Lock)
    (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) : ACState sp.n × List (Em sp FGP) :=
  tryVoteWith sp self L₁ A Φ t

variable (sp) in
open Classical in
/-- `acOnTickWith` with the writes of mode `m`. -/
noncomputable abbrev acOnTickWithM (m : WriteMode) (self : Fin sp.n) (L₁ : Set Lock)
    (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) : ACState sp.n × List (Em sp FGP) :=
  let s := sp.slot t
  if ¬ joined sp A t then (A, [])
  else
    let r := if t = sp.ts s + sp.Δ then tryVoteWithM sp m self L₁ A Φ t else (A, [])
    let A₂ := if t = sp.ts s + 2 * sp.Δ ∧ 0 < s then updateConfirmationM sp m r.1 Φ t (s - 1)
      else r.1
    (A₂, r.2)

variable (sp) in
/-- `acOnMessageWith`, independent of the write mode. -/
noncomputable abbrev acOnMessageWithM (_m : WriteMode) (self : Fin sp.n) (L₁ : Set Lock)
    (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) (v : Vote sp.n) :
    ACState sp.n × List (Em sp FGP) :=
  acOnMessageWith sp self L₁ A Φ t v

variable (sp) in
/-- `acOnBlockWith`, independent of the write mode. -/
noncomputable abbrev acOnBlockWithM (_m : WriteMode) (self : Fin sp.n) (L₁ : Set Lock)
    (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) (B : Blk sp.n FGP) :
    ACState sp.n × List (Em sp FGP) :=
  acOnBlockWith sp self L₁ A Φ t B

variable (sp) in
/-- A call of the AC at `self` with `L₁` as the locks after its unlock and the writes of mode `m`
(`ac_to_fg` and the restart are the parent's). -/
noncomputable abbrev stepWithM (m : WriteMode) (self : Fin sp.n)
    (L₁ : Set Lock) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (goldilocksAC sp FGP).Call → ACState sp.n × List (Em sp FGP)
  | .tick => acOnTickWithM sp m self L₁ A Φ t
  | .proposal => (A, [])
  | .toFG => ((acToFG sp A Φ t).1, [])
  | .message v => acOnMessageWithM sp m self L₁ A Φ t v
  | .block B => acOnBlockWithM sp m self L₁ A Φ t B
  | .restart => acRestart sp self A Φ t

variable (sp) in
/-- The state whose locks the unlock of the call `c` reads at a mode (`callInput`). -/
noncomputable abbrev callInputM (_m : WriteMode) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) : (goldilocksAC sp FGP).Call → ACState sp.n :=
  callInput sp A Φ t

variable (sp) in
/-- The view the unlock of the call `c` reads, independent of the write mode (`callView`). -/
noncomputable abbrev callViewM (_m : WriteMode) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) (c : (goldilocksAC sp FGP).Call) : View sp.n :=
  callView sp A Φ t c

variable (sp) in
/-- **The unlock relation**: every lock of `L'` is a live lock of `L` on a block `B` of the tree,
with its slot, fast bit and expiry, on an ancestor (in the tree) of the unlock target of
`B`'s viable ancestor when its slot is below `s`, and on that viable ancestor otherwise. -/
abbrev UnlockRel (L : Set Lock) (Φ : Frm sp.n FGP) (t : Time) (s : Int) (V : View sp.n)
    (L' : Set Lock) : Prop :=
  ∀ l' ∈ L', ∃ l ∈ L, ∃ B ∈ Φ.tree, B.root = l.block ∧ l.LiveAt sp t ∧ l'.slot = l.slot ∧
    l'.fast = l.fast ∧ l'.expiry = l.expiry ∧
    ((l.slot : Int) < s → ∃ Y ∈ Φ.tree, Y.root = l'.block ∧
      Φ.Anc Y (unlockTarget sp Φ V s (Φ.viableAncestor B))) ∧
    (s ≤ (l.slot : Int) → l'.block = (Φ.viableAncestor B).root)

variable (sp) in
/-- The parent's unlock oracle of a trace: at each labelled cut, the parent's locks after the
unlock of the call at the pre-state. -/
noncomputable abbrev parentOracle (tr : GTrace sp FGP) (i : Nat) :
    Set Lock :=
  match tr.label i with
  | some ℓ => parentUnlock sp (tr.state (tr.node i) i) ℓ.frame (tr.time i) ℓ.call
  | none => ∅

/-- **The AC trace contract with the unlock given by `u`, the writes of mode `m` and the step
family `step`**: `ACLocalRun` of the AC, except that each honest call `i` executes `step i` at the
locks `u i`, which the unlock relation ties to the call's unlock input. Its instance here is the
parent's (`ACLocalRunU`). -/
structure ACLocalRunStep (m : WriteMode) (u : Nat → Set Lock)
    (step : Nat → Fin sp.n → Set Lock → ACState sp.n → Frm sp.n FGP → Time →
      (goldilocksAC sp FGP).Call → ACState sp.n × List (Em sp FGP))
    (H : Set (Fin sp.n)) (U : Set (Blk sp.n FGP)) (tr : GTrace sp FGP)
    (ini : Fin sp.n → ACState sp.n := fun _ => (goldilocksAC sp FGP).initial) : Prop where
  /-- `U` is coherent: roots injective, slots increasing along parent edges. -/
  coherent : Coherent U
  /-- Each honest node starts from its initial AC state `ini`. -/
  init : ∀ y ∈ H, tr.init y = ini y
  /-- Each call `i` of an honest node executes `step i` at the locks `u i`. -/
  exec : ∀ i ℓ, tr.label i = some ℓ → tr.node i ∈ H →
    step i (tr.node i) (u i) (tr.state (tr.node i) i) ℓ.frame (tr.time i) ℓ.call =
      (tr.post i, ℓ.emits)
  /-- The locks `u i` are related to the call's unlock input. -/
  lawful : ∀ i ℓ, tr.label i = some ℓ → tr.node i ∈ H → FrameOK ℓ.frame →
    UnlockRel sp (callInputM sp m (tr.state (tr.node i) i) ℓ.frame (tr.time i) ℓ.call).locks
      ℓ.frame (tr.time i) ((sp.slot (tr.time i) : Int) - 1)
      (callViewM sp m (tr.state (tr.node i) i) ℓ.frame (tr.time i) ℓ.call) (u i)
  /-- The frame law and the input contract (`ACLocalRun.frameLaw`). -/
  frameLaw : ∀ y ∈ H, ∀ i ℓ, tr.CallAt y i ℓ →
    (tr.NoCallBetween y 0 i ∧ ∃ Φ₀, (goldilocksAC sp FGP).InitialFrame Φ₀ ∧
      (goldilocksAC sp FGP).FrameIn U Φ₀ ∧
      (goldilocksAC sp FGP).CallOK U Φ₀ (tr.time i) ℓ.call ℓ.frame) ∨
    (∃ j ℓ', j < i ∧ tr.CallAt y j ℓ' ∧ tr.NoCallBetween y (j + 1) i ∧
      (goldilocksAC sp FGP).CallOK U ℓ'.frame (tr.time i) ℓ.call ℓ.frame)
  /-- Cuts are at times from `0` on. -/
  time_nonneg : ∀ i, 0 ≤ tr.time i
  /-- The cut order is by time. -/
  time_mono : Monotone tr.time
  /-- An honest node is called only while awake. -/
  awake_of_call : ∀ y ∈ H, ∀ i ℓ, tr.CallAt y i ℓ → tr.awake y (tr.time i)
  /-- The first call of an honest node after it was asleep is a restart. -/
  restart_of_sleep : ∀ y ∈ H, ∀ i ℓ (u : Time), tr.CallAt y i ℓ → 0 ≤ u → u < tr.time i →
    ¬ tr.awake y u → (∀ j < i, ∀ ℓ', tr.CallAt y j ℓ' → tr.time j < u) → ℓ.call = .restart
  /-- A wake is a restart. -/
  restart_at_wake : ∀ y ∈ H, ∀ u v : Time, 0 ≤ u → u < v → ¬ tr.awake y u → tr.awake y v →
    ∃ k, tr.RestartAt y k ∧ u < tr.time k ∧ tr.time k ≤ v
  /-- A restart is a wake. -/
  sleep_of_restart : ∀ y ∈ H, ∀ i ℓ, tr.CallAt y i ℓ → ℓ.call = .restart →
    ∃ u : Time, 0 ≤ u ∧ u < tr.time i ∧ ¬ tr.awake y u ∧
      ∀ j < i, ∀ ℓ', tr.CallAt y j ℓ' → tr.time j < u

/-- **The AC trace contract with the unlock given by `u` and the writes of mode `m`**: each honest
call executes `stepWithM m` at the locks `u i` (`ACLocalRunStep` at the parent's call), from the
AC starts `ini`. -/
abbrev ACLocalRunU (m : WriteMode) (u : Nat → Set Lock)
    (H : Set (Fin sp.n)) (U : Set (Blk sp.n FGP)) (tr : GTrace sp FGP)
    (ini : Fin sp.n → ACState sp.n := fun _ => (goldilocksAC sp FGP).initial) : Prop :=
  ACLocalRunStep m u (fun _ => stepWithM sp m) H U tr ini

/-- The states reached at validator `self` inside `U` from the start `s₀` by calls under the call
law, each executing `stepWith` at locks related to its unlock input
(`ACInterface.ReachableAtFrom`, with the unlock given). -/
inductive ReachableAtUFrom (m : WriteMode) (s₀ : ACState sp.n)
    (self : Fin sp.n) (U : Set (Blk sp.n FGP)) :
    ACState sp.n → Frm sp.n FGP → Time → Prop
  /-- The start, with the initial frame, at time `0`. -/
  | init (Φ : Frm sp.n FGP) : (goldilocksAC sp FGP).InitialFrame Φ →
      (goldilocksAC sp FGP).FrameIn U Φ →
      ReachableAtUFrom m s₀ self U s₀ Φ 0
  /-- One more call at locks `L₁` related to its unlock input. -/
  | step {A : ACState sp.n} {Φ Φ' : Frm sp.n FGP} {t t' : Time}
      (c : (goldilocksAC sp FGP).Call) (L₁ : Set Lock) :
      ReachableAtUFrom m s₀ self U A Φ t → t ≤ t' →
      (goldilocksAC sp FGP).CallOK U Φ t' c Φ' →
      UnlockRel sp (callInputM sp m A Φ' t' c).locks Φ' t' ((sp.slot t' : Int) - 1)
        (callViewM sp m A Φ' t' c) L₁ →
      ReachableAtUFrom m s₀ self U (stepWithM sp m self L₁ A Φ' t' c).1 Φ' t'

/-- An AC trace of the AC with the unlock given, its contract from the AC starts `ini` and the
honest-object facts (`ACRun` with the unlock given). -/
structure ACRunU (m : WriteMode) (u : Nat → Set Lock)
    (selectedProposer : Nat → Fin sp.n) (tr : GTrace sp FGP) (H : Set (Fin sp.n))
    (U : Set (Blk sp.n FGP))
    (ini : Fin sp.n → ACState sp.n := fun _ => (goldilocksAC sp FGP).initial) : Prop where
  /-- The AC trace contract with the unlock given. -/
  localRun : ACLocalRunU m u H U tr ini
  /-- The honest-object facts. -/
  honest : HonestObjects selectedProposer tr H
  /-- The AC starts are starts up to the vote permission. -/
  vstart : ∀ y, VoteStart sp.genesisRoot (ini y)

end Consensus.Goldilocks.AC

end
