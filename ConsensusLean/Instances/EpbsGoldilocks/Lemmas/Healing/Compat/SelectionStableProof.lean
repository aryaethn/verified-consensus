module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionOverlap
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StateTrace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticBase
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LiveStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix

/-! # Later selections of an optimistic write's event extend it

Proof of `SelectionStable`. From the write's AC entry on, every lock the node holds is
comparable with `x` in the honest tree, and the HEAD pool keeps the ballots that gave the write
its three-quarter support. A later selection meets that support in a signer good at the bound
time, whose only ballot of the slot extends `x`; so it extends `x`, and when the gate is open
one exists. -/

public section

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-! ### Pool and receipts carried inside a call -/

/-- `W` keeps `U`'s HEAD pool and every finite target stamp. -/
def Covers {n : Nat} (U W : State n) : Prop :=
  (∀ e ∈ U.heads, e ∈ W.heads) ∧ ∀ z, U.targetStamp z < ⊤ → W.targetStamp z < ⊤

theorem covers_iff {n : Nat} {U W : State n} : Covers U W ↔
    (∀ e ∈ U.heads, e ∈ W.heads) ∧ ∀ z, U.targetStamp z < ⊤ → W.targetStamp z < ⊤ := Iff.rfl

theorem Covers.refl {n : Nat} (U : State n) : Covers U U := ⟨fun _ h => h, fun _ h => h⟩

theorem Covers.trans {n : Nat} {U W X : State n} (h₁ : Covers U W) (h₂ : Covers W X) :
    Covers U X :=
  ⟨fun e he => h₂.1 e (h₁.1 e he), fun z hz => h₂.2 z (h₁.2 z hz)⟩

theorem covers_of_fields {n : Nat} {U W : State n} (hh : ∀ e ∈ U.heads, e ∈ W.heads)
    (hb : ∀ e ∈ U.blocks, e ∈ W.blocks) (he : ∀ e ∈ U.envelopes, e ∈ W.envelopes) :
    Covers U W :=
  ⟨hh, fun _ hz => targetStamp_lt_top_mono hb he hz⟩

theorem covers_eraseState {n : Nat} (U : State n) :
    Covers U (eraseState U) ∧ Covers (eraseState U) U :=
  ⟨⟨fun _ h => h, fun z hz => by rwa [targetStamp_eraseState]⟩,
    ⟨fun _ h => h, fun z hz => by rwa [targetStamp_eraseState] at hz⟩⟩

theorem covers_optimistic (U : State sp.n) :
    Covers U (optimistic sp U Φ t) ∧ Covers (optimistic sp U Φ t) U := by
  classical
  have hb : (optimistic sp U Φ t).blocks = U.blocks ∧
      (optimistic sp U Φ t).envelopes = U.envelopes := by
    unfold optimistic record
    dsimp only
    split <;> split_ifs <;> exact ⟨rfl, rfl⟩
  have hh := optimistic_pool (sp := sp) (A := U) (Φ := Φ) (t := t)
  refine ⟨covers_of_fields (fun e he => hh ▸ he) (fun e he => hb.1 ▸ he)
    (fun e he => hb.2 ▸ he), covers_of_fields (fun e he => hh ▸ he) (fun e he => hb.1 ▸ he)
    (fun e he => hb.2 ▸ he)⟩

theorem covers_receive (U : State sp.n) (m : Message sp.n) : Covers U (receive sp U t m) := by
  classical
  refine covers_of_fields ?_ (fun e he => (Family.receive_blocks sp U t m).symm ▸ he) ?_
  · intro e he
    cases m with
    | head v =>
      change e ∈ U.heads.receive sp t (fun _ => True) v
      unfold Pool.receive
      dsimp only
      split
      · exact List.mem_cons_of_mem _ he
      · exact he
    | _ => simp only [receive]; (try split_ifs) <;> exact he
  · intro e he
    cases m with
    | envelope p =>
      simp only [receive]
      split_ifs
      · exact he
      · exact List.mem_cons_of_mem _ he
    | _ => simp only [receive]; (try split_ifs) <;> exact he

open Classical in
theorem covers_addBlock (U : State sp.n) (C : Beacon sp.n) :
    Covers U (if ∃ D u, (D, u) ∈ U.blocks ∧ D.root = C.root then U else
      {U with blocks := (C, t) :: U.blocks}) := by
  split
  · exact Covers.refl U
  · exact covers_of_fields (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)

/-- **What a HEAD attempt's emission reads.** The emission is the only one; its received state
is joined, carries the attempt's pool and receipts, and holds the walk's unlocked locks. -/
theorem tryHead_emit_facts (self : Fin sp.n) {e : Em sp} (he : e ∈ (tryHead sp A Φ t self).2) :
    (tryHead sp A Φ t self).2 = [e] ∧ (∃ b, e.msg = .head b) ∧
      joined sp (receive sp e.readPoint t e.msg) t ∧
      Covers A (receive sp e.readPoint t e.msg) ∧
      (receive sp e.readPoint t e.msg).locks =
        (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)).locks := by
  have hl := tryHead_readPoint_locks (A := A) (Φ := Φ) (t := t) self e he
  revert he
  unfold tryHead
  dsimp only
  split
  · intro he; cases he
  rename_i hpre
  have hjo : joined sp A t := by
    by_contra h; exact hpre (Or.inl h)
  have hwf : (walk sp A Φ t false).1.heads = A.heads ∧ (walk sp A Φ t false).1.blocks = A.blocks ∧
      (walk sp A Φ t false).1.envelopes = A.envelopes ∧
      (walk sp A Φ t false).1.restartTime = A.restartTime := ⟨rfl, rfl, rfl, rfl⟩
  generalize walk sp A Φ t false = w at hwf
  obtain ⟨U, H, d⟩ := w
  obtain ⟨hh, hb, hev, hrt⟩ := hwf
  dsimp only
  split
  · intro he; cases he
  split
  · intro he; cases he
  intro he
  obtain rfl := List.mem_singleton.mp he
  refine ⟨rfl, ⟨_, rfl⟩, ?_, ?_, (receive_locks _).1.trans hl⟩
  · unfold joined at hjo ⊢
    rw [receive_restartTime]
    exact hrt ▸ hjo
  · refine (covers_of_fields (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)).trans
      (covers_receive _ _)
    · exact hh ▸ hx
    · exact hb ▸ hx
    · exact hev ▸ hx

theorem covers_tryHead (self : Fin sp.n) (U : State sp.n) :
    Covers U (tryHead sp U Φ t self).1 := by
  by_cases hem : ∃ e, e ∈ (tryHead sp U Φ t self).2
  · obtain ⟨e, he⟩ := hem
    rw [tryHead_emit self e he]
    exact (tryHead_emit_facts self he).2.2.2.1.trans (covers_optimistic _).1
  revert hem
  unfold tryHead
  dsimp only
  split
  · exact fun _ => Covers.refl U
  have hwf : (walk sp U Φ t false).1.heads = U.heads ∧ (walk sp U Φ t false).1.blocks = U.blocks ∧
      (walk sp U Φ t false).1.envelopes = U.envelopes := ⟨rfl, rfl, rfl⟩
  generalize walk sp U Φ t false = w at hwf
  obtain ⟨W, H, d⟩ := w
  obtain ⟨hh, hb, hev⟩ := hwf
  dsimp only
  split
  · exact fun _ => Covers.refl U
  split
  · exact fun _ => covers_of_fields (fun x hx => hh ▸ hx) (fun x hx => hb ▸ hx)
      (fun x hx => hev ▸ hx)
  · exact fun h => (h ⟨_, List.mem_singleton_self _⟩).elim

open Classical in
/-- The optimistic inputs of an inbound call: the received state. -/
def InboundInput (A : State sp.n) (t : Time) (c : (epbsAC sp).Call) (U : State sp.n) : Prop :=
  (∃ m, c = .message m ∧ U = receive sp (eraseState A) t m) ∨
    ∃ B, c = .block B ∧
      U = (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
        eraseState A else
        { eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks })

open Classical in
theorem inboundInput_iff {c : (epbsAC sp).Call} {U : State sp.n} : InboundInput A t c U ↔
    ((∃ m, c = .message m ∧ U = receive sp (eraseState A) t m) ∨
      ∃ B, c = .block B ∧
        U = (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧ D.root = (eraseBlock B).root then
          eraseState A else
          { eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks })) := Iff.rfl

theorem inboundInput_locks {c : (epbsAC sp).Call} {U : State sp.n} (h : InboundInput A t c U) :
    U.locks = A.locks := by
  rcases h with ⟨m, -, rfl⟩ | ⟨B, -, rfl⟩
  · exact (receive_locks m).1
  · split <;> rfl

open Classical in
/-- **The pool and receipts through one AC call before the regular phase**: the inbound input
and every emission's received state lie between the call's pre-state and post-state; an
emission is the call's only one, joined, and a HEAD. -/
theorem step_covers {Ψ : Frame sp.n} (self : Fin sp.n) (ht : t < sp.ts (sp.slot t) + 2 * sp.Δ)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    Covers A ((epbsAC sp).step self A Ψ t c).1 ∧
      (∀ U, InboundInput A t c U → Covers A U ∧ Covers U ((epbsAC sp).step self A Ψ t c).1) ∧
      ∀ h ∈ ((epbsAC sp).step self A Ψ t c).2,
        ((epbsAC sp).step self A Ψ t c).2 = [h] ∧ (∃ b, h.msg = .head b) ∧
        joined sp (receive sp h.readPoint t h.msg) t ∧
        Covers A (receive sp h.readPoint t h.msg) ∧
        Covers (receive sp h.readPoint t h.msg) ((epbsAC sp).step self A Ψ t c).1 := by
  have hne : t ≠ sp.ts (sp.slot t) + 2 * sp.Δ := ne_of_lt ht
  have hE := (covers_eraseState A).1
  have noInput {c' : (epbsAC sp).Call} (hc : ∀ m, c' ≠ .message m) (hb : ∀ B, c' ≠ .block B)
      {U : State sp.n} (hU : InboundInput A t c' U) : False := by
    rcases hU with ⟨m, hm, -⟩ | ⟨B, hB, -⟩
    · exact hc m hm
    · exact hb B hB
  have hemit : ∀ (A₁ : State sp.n), Covers A A₁ →
      ∀ h ∈ (tryHead sp A₁ (eraseFrame Ψ) t self).2,
        (tryHead sp A₁ (eraseFrame Ψ) t self).2 = [h] ∧ (∃ b, h.msg = .head b) ∧
        joined sp (receive sp h.readPoint t h.msg) t ∧
        Covers A (receive sp h.readPoint t h.msg) ∧
        Covers (receive sp h.readPoint t h.msg) (tryHead sp A₁ (eraseFrame Ψ) t self).1 := by
    intro A₁ h₁ h hh
    obtain ⟨hs, hb, hj, hc, -⟩ := tryHead_emit_facts self hh
    refine ⟨hs, hb, hj, h₁.trans hc, ?_⟩
    rw [tryHead_emit self h hh]
    exact (covers_optimistic _).1
  have hin : ∀ U₁ : State sp.n, Covers A U₁ →
      Covers A (tryHead sp (optimistic sp U₁ (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1 ∧
      Covers U₁ (tryHead sp (optimistic sp U₁ (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1 :=
    fun U₁ h₁ => ⟨h₁.trans ((covers_optimistic U₁).1.trans (covers_tryHead self _)),
      (covers_optimistic U₁).1.trans (covers_tryHead self _)⟩
  cases c with
  | tick =>
    have key : (epbsAC sp).step self A Ψ t .tick = tick sp (eraseState A) (eraseFrame Ψ) t self :=
      rfl
    rw [key]
    refine ⟨?_, fun U hU => (noInput (fun _ h => by cases h) (fun _ h => by cases h) hU).elim, ?_⟩
    all_goals
      by_cases hj : joined sp (eraseState A) t
      · by_cases hh : t = sp.ts (sp.slot t) + sp.Δ
        · rw [tick_eq_tryHead self hj hh]
          first
            | exact hE.trans (covers_tryHead self _)
            | exact hemit _ hE
        · rw [tick_eq_self self (Or.inr ⟨hh, hne⟩)]
          first | exact hE | exact fun h hh => by cases hh
      · rw [tick_eq_self self (Or.inl hj)]
        first | exact hE | exact fun h hh => by cases hh
  | proposal =>
    refine ⟨?_, fun U hU => (noInput (fun _ h => by cases h) (fun _ h => by cases h) hU).elim,
      fun h hh => by cases hh⟩
    change Covers A (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1
    refine hE.trans ?_
    unfold AC.proposal
    dsimp only
    split
    · exact Covers.refl _
    · exact covers_of_fields (fun _ h => h) (fun _ h => h) (fun _ h => h)
  | toFG =>
    exact ⟨hE, fun U hU => (noInput (fun _ h => by cases h) (fun _ h => by cases h) hU).elim,
      fun h hh => by cases hh⟩
  | message m =>
    have h₁ : Covers A (receive sp (eraseState A) t m) := hE.trans (covers_receive _ _)
    refine ⟨(hin _ h₁).1, ?_, hemit _ (h₁.trans (covers_optimistic _).1)⟩
    rintro U (⟨m', hm', rfl⟩ | ⟨B, hB, -⟩)
    · cases hm'
      exact ⟨h₁, (hin _ h₁).2⟩
    · cases hB
  | block B =>
    have h₁ : Covers A (if ∃ D u, (D, u) ∈ (eraseState A).blocks ∧
        D.root = (eraseBlock B).root then eraseState A else
        { eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks }) :=
      hE.trans (covers_addBlock _ _)
    refine ⟨(hin _ h₁).1, ?_, hemit _ (h₁.trans (covers_optimistic _).1)⟩
    rintro U (⟨m, hm, -⟩ | ⟨B', hB', rfl⟩)
    · cases hm
    · cases hB'
      exact ⟨h₁, (hin _ h₁).2⟩
  | restart => exact absurd rfl hc

/-! ### Locks after the write -/

section Chain

variable {Ψ : Frame sp.n} (hTree : (eraseFrame Ψ).tree.Finite)
  (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame Ψ).tree)
  (hAnch : ∀ y : Node, (∃ B ∈ (eraseFrame Ψ).tree, B.root = y.root) →
    Extends (eraseFrame Ψ) ⟨(eraseFrame Ψ).F.root, .pending⟩ y)
include hRoot

include hTree hAnch in
open Classical in
/-- **The inputs of a chained call are chained**: the inbound input and every emission's
received state. -/
theorem step_inputs_chain (hA : LockChain (eraseFrame Ψ) A) (self : Fin sp.n)
    (ht : t < sp.ts (sp.slot t) + 2 * sp.Δ) (c : (epbsAC sp).Call) :
    (∀ U, InboundInput A t c U → LockChain (eraseFrame Ψ) U) ∧
      ∀ h ∈ ((epbsAC sp).step self A Ψ t c).2,
        LockChain (eraseFrame Ψ) (receive sp h.readPoint t h.msg) := by
  have hE : LockChain (eraseFrame Ψ) (eraseState A) := lockChain_of_locks_eq (A := A) rfl hA
  have emit (A₁ : State sp.n) (h₁ : LockChain (eraseFrame Ψ) A₁) :
      ∀ h ∈ (tryHead sp A₁ (eraseFrame Ψ) t self).2,
        LockChain (eraseFrame Ψ) (receive sp h.readPoint t h.msg) := fun h hh =>
    lockChain_of_locks_eq (tryHead_emit_facts self hh).2.2.2.2
      (lockChain_unlock hRoot hAnch h₁ _ _)
  have hin : ∀ U, InboundInput A t c U → LockChain (eraseFrame Ψ) U := by
    rintro U (⟨m, -, rfl⟩ | ⟨B, -, rfl⟩)
    · exact lockChain_receive hE m
    · split
      · exact hE
      · exact lockChain_of_locks_eq (A := eraseState A) rfl hE
  refine ⟨hin, ?_⟩
  cases c with
  | tick =>
    change ∀ h ∈ (tick sp (eraseState A) (eraseFrame Ψ) t self).2, _
    by_cases hj : joined sp (eraseState A) t
    · by_cases hh : t = sp.ts (sp.slot t) + sp.Δ
      · rw [tick_eq_tryHead self hj hh]
        exact emit _ hE
      · rw [tick_eq_self self (Or.inr ⟨hh, ne_of_lt ht⟩)]
        intro h hh; cases hh
    · rw [tick_eq_self self (Or.inl hj)]
      intro h hh; cases hh
  | proposal => intro h hh; cases hh
  | toFG => intro h hh; cases hh
  | message m =>
    exact emit _ (lockChain_optimistic hTree hRoot (hin _ (Or.inl ⟨m, rfl, rfl⟩)))
  | block B =>
    exact emit _ (lockChain_optimistic hTree hRoot (hin _ (Or.inr ⟨B, rfl, rfl⟩)))
  | restart => intro h hh; cases hh

include hTree in
/-- **The write's own optimistic step puts every lock on `x`'s line**: the selection `c` is
above `x`, and every live lock of a chained state is comparable with the unvetoed `c`. -/
theorem locksOn_optimistic_select {U : State sp.n} (hU : LockChain (eraseFrame Ψ) U) {c x : Node}
    (hc : Confirmation.optimisticSelect sp (eraseFrame Ψ) t (joined sp U t)
      (veto sp U (eraseFrame Ψ) t) (U.headView (eraseFrame Ψ) (sp.slot t) ⊤) = some c)
    (hxc : Extends (eraseFrame Ψ) x c) :
    LocksOn (eraseFrame Ψ) (optimistic sp U (eraseFrame Ψ) t) x := by
  have hnv : ¬ veto sp U (eraseFrame Ψ) t c := by
    unfold Confirmation.optimisticSelect at hc
    dsimp only at hc
    split at hc
    · exact (Confirmation.deepest_spec hc).1.2.1
    · contradiction
  refine locksOn_iff.mpr fun l hl _ => ?_
  rw [optimistic_locks_eq, hc] at hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact Or.inl hxc
  · have h := comparable_live_of_anchor hTree hRoot (live_comparable_of_chain hRoot hU)
      (comparable_of_not_veto hnv) hl
    exact (comparable_of_extends hRoot h.symm hxc).symm

end Chain

end AC

/-! ### Frames of an event's stores -/

section Stores

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {st st' : Goldilocks.Store sp.toParams (Header sp.n)}
  (hr : st.Reachable (epbsAC sp).genesisPayload) (hr' : st'.Reachable (epbsAC sp).genesisPayload)
  (hsub : st.tree ⊆ st'.tree) (hF : st'.Anc st.F st'.F)
include hr hr' hsub hF

/-- **A block of the later frame named by a block of the earlier store is in the earlier
frame**: the finalized block only moves forward. -/
theorem erase_frame_back {r₀ : Nat} (hheld : ∃ Z ∈ st.tree, Z.root = r₀)
    {X : Beacon sp.n} (hX : X ∈ (eraseFrame st'.toFrame).tree) (hXr : X.root = r₀) :
    X ∈ (eraseFrame st.toFrame).tree := by
  obtain ⟨Z, hZ, hZr⟩ := hheld
  obtain ⟨X₀, ⟨hX₀, hFX₀⟩, rfl⟩ := hX
  obtain rfl : Z = X₀ :=
    (Goldilocks.Store.accepted_tree _ _ _ st' hr').2.1.1 (hsub hZ) hX₀ (hZr.trans hXr.symm)
  exact ⟨Z, ⟨hZ, Store.anc_of_sub hr hr' hsub hZ (hF.trans hFX₀)⟩, rfl⟩

/-- **The lock chain moves to a later store of the event** when every lock is held. -/
theorem lockChain_later {A : State sp.n}
    (hheld : ∀ l ∈ A.locks, ∃ Z ∈ st.tree, Z.root = l.target.root)
    (hA : AC.LockChain (eraseFrame st.toFrame) A) :
    AC.LockChain (eraseFrame st'.toFrame) A := by
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ st' hr').2.1.1
  refine AC.lockChain_transport ?_ ?_ (fun l hl X hX hXr => erase_frame_back hr hr' hsub hF
    (hheld l hl) hX hXr) hA
  · rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    rw [hinj (hsub hB.1) hC.1 he]
  · rintro _ ⟨B, ⟨hB, hFB⟩, rfl⟩ _ ⟨C, ⟨hC, -⟩, rfl⟩ hp
    exact ⟨C, ⟨hsub hC, hFB.tail ⟨hB, hsub hC, hp⟩⟩, rfl⟩

end Stores

/-! ### The lock chain before every entry of an event -/

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Before every entry of an event, the node's locks are held by its store and chained in
the store's frame.** -/
theorem entry_lockChain (hv : (epbsSystem ep V).Valid r) (v : V) (a : Nat) :
    ∀ q e, (eventLog r v a)[q]? = some e →
      (∀ l ∈ e.acPre.locks, ∃ X ∈ (fgBeforeCall r v a q).tree, X.root = l.target.root) ∧
      AC.LockChain (eraseFrame (fgBeforeCall r v a q).toFrame) e.acPre := by
  obtain ⟨-, hb, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (a + 1))
  have hbq (q : Nat) : BoundTree (fgBeforeCall r v a q).tree :=
    boundTree_iff.mpr fun C hC P hP hp => boundTree_iff.mp hb C
      ((fgBeforeCall_tree_bounds v a q).2 hC) P ((fgBeforeCall_tree_bounds v a q).2 hP) hp
  have later (q : Nat) {A : State (Family.params (Reads.atCut r v a)).n}
      (hh : ∀ l ∈ A.locks, ∃ X ∈ (fgBeforeCall r v a q).tree, X.root = l.target.root)
      (hc : AC.LockChain (eraseFrame (fgBeforeCall r v a q).toFrame) A) :
      (∀ l ∈ A.locks, ∃ X ∈ (fgBeforeCall r v a (q + 1)).tree, X.root = l.target.root) ∧
      AC.LockChain (eraseFrame (fgBeforeCall r v a (q + 1)).toFrame) A := by
    obtain ⟨hs, hF⟩ := fgBeforeCall_mono (r := r) v a (Nat.le_succ q)
    refine ⟨fun l hl => ?_, lockChain_later (reachable_fgBeforeCall v a q)
      (reachable_fgBeforeCall v a (q + 1)) hs hF hh hc⟩
    obtain ⟨X, hX, hXr⟩ := hh l hl
    exact ⟨X, hs hX, hXr⟩
  refine (eventLog_ac_forward (r := r) (y := v) (j := a)
    (P := fun q A => (∀ l ∈ A.locks, ∃ X ∈ (fgBeforeCall r v a q).tree,
      X.root = l.target.root) ∧ AC.LockChain (eraseFrame (fgBeforeCall r v a q).toFrame) A)
    (fun q A B hl _ _ _ _ _ h => ⟨fun l hlB => h.1 l (hl ▸ hlB),
      AC.lockChain_of_locks_eq hl.symm h.2⟩) ?_ ?_).2
  · obtain ⟨-, -, hheld, hc⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v a)
    exact ⟨hheld, hc⟩
  · intro q e he ⟨hh, hc⟩
    have hem := List.mem_of_getElem? he
    cases hcut : e.cut with
    | fg f =>
      have hl := eventLog_fg_locks hem hcut
      exact later q (fun l hlP => hh l (hl ▸ hlP)) (AC.lockChain_of_locks_eq hl hc)
    | ac ℓ =>
      obtain ⟨self, hst⟩ := eventLog_ac_step r hv hem hcut
      have hΦ := acCall_frame_eq_replay he hcut
      have hrq := reachable_fgBeforeCall (r := r) v a q
      have hpost : e.acPost = ((epbsAC _).step self e.acPre ℓ.frame (evtTime r a) ℓ.call).1 := by
        rw [hst]
      rw [hpost]
      rw [hΦ]
      refine later q ?_ (AC.lockChain_step (AC.erase_finite hrq) (AC.erase_injOn hrq)
        (AC.erase_anchored (hbq q)) hc self ℓ.call)
      exact AC.step_targets (R := fun r₀ => ∃ X ∈ (fgBeforeCall r v a q).tree, X.root = r₀)
        (fun _ ⟨X, hX, he⟩ => ⟨X, hX.1, he ▸ rfl⟩) (AC.erase_F_mem hrq) hh self ℓ.call

/-- **After every entry of an event, the node's locks are held by the store before it.** -/
theorem entry_post_held (hv : (epbsSystem ep V).Valid r) (v : V) (a : Nat) {q : Nat}
    {e : LogEntry (Family.params (Reads.atCut r v a))} (he : (eventLog r v a)[q]? = some e) :
    ∀ l ∈ e.acPost.locks, ∃ X ∈ (fgBeforeCall r v a q).tree, X.root = l.target.root := by
  have hh := (entry_lockChain hv v a q e he).1
  have hem := List.mem_of_getElem? he
  cases hcut : e.cut with
  | fg f =>
    have hl := eventLog_fg_locks hem hcut
    exact fun l hl' => hh l (hl ▸ hl')
  | ac ℓ =>
    obtain ⟨self, hst⟩ := eventLog_ac_step r hv hem hcut
    have hΦ := acCall_frame_eq_replay he hcut
    have hrq := reachable_fgBeforeCall (r := r) v a q
    have hpost : e.acPost = ((epbsAC _).step self e.acPre ℓ.frame (evtTime r a) ℓ.call).1 := by
      rw [hst]
    rw [hpost, hΦ]
    exact AC.step_targets (R := fun r₀ => ∃ X ∈ (fgBeforeCall r v a q).tree, X.root = r₀)
      (fun _ ⟨X, hX, he⟩ => ⟨X, hX.1, he ▸ rfl⟩) (AC.erase_F_mem hrq) hh self ℓ.call

/-- **An event with a non-restart AC call has no restart call**: only a restart event logs a
restart call, and it logs nothing else. -/
theorem eventLog_nores {v : V} {a p : Nat} {e : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))}
    (hv : (epbsSystem ep V).Valid r)
    (he : (eventLog r v a)[p]? = some e) (hc : e.cut = .ac ℓ) (hcall : ℓ.call ≠ .restart) :
    ∀ e' ∈ eventLog r v a, ∀ ℓ', e'.cut = .ac ℓ' → ℓ'.call ≠ .restart := by
  have hem := List.mem_of_getElem? he
  have other : (∀ ev, r.2.events[a]? = some ev → ev.node ≠ v) → False := fun h => by
    obtain ⟨-, h2⟩ := Family.atCut_succ_other (r := r) v (i := a) h
    rw [h2] at hem
    cases hem
  cases hev : r.2.events[a]? with
  | none => exact (other fun ev h => by simp [hev] at h).elim
  | some ev =>
    have hal : a < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have ht0 : 0 ≤ ev.time := by
      have := (hv.in_horizon _ (List.getElem_mem hal)).1
      rwa [(List.getElem?_eq_some_iff.mp hev).2] at this
    by_cases hn : ev.node = v
    · cases ev with
      | tick w t =>
        have hn' : w = v := hn
        subst hn'
        exact (Family.HeadFrame.event w ht0 (Or.inl hev)).nores
      | deliver w o t =>
        have hn' : w = v := hn
        subst hn'
        exact (Family.HeadFrame.event w ht0 (Or.inr ⟨o, hev⟩)).nores
      | restart w t =>
        have hn' : w = v := hn
        subst hn'
        have hlog : eventLog r w a =
            (CallLog.restartLog r.2 (r.2.stateBefore a w) w t).2 := by
          simp [eventLog, hev]
        rw [hlog] at hem
        simp only [CallLog.restartLog, CallLog.entries, Goldilocks.Node.restart, List.map_cons,
          List.map_nil, List.mem_singleton] at hem
        subst hem
        cases hc
        exact (hcall rfl).elim
    · exact (other fun ev' h => by rw [hev] at h; cases h; exact hn).elim

/-- **Honest refined ancestry from a rooted node keeps a store block in the frame**: a block of
the store named by a descendant of a node rooted in the store's frame is in that frame. -/
theorem frame_mem_of_runExtends
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r)) {v : V}
    {j : Nat}
    {st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload)
    (hsub : st.tree ⊆ HonestBlocks r) {B : Beacon (Fintype.card V)} (hB : B ∈ st.tree)
    {x y : Node} (hx : ∃ X ∈ (eraseFrame st.toFrame).tree, X.root = x.root)
    (hy : y.root = B.root) (h : RunExtends r x y) :
    eraseBlock B ∈ (eraseFrame st.toFrame).tree := by
  obtain ⟨_, ⟨X, ⟨hX, hFX⟩, rfl⟩, hXr⟩ := hx
  obtain ⟨F0, -, hE⟩ := runExtends_iff.mp h
  obtain ⟨xr, xs⟩ := x
  change X.root = xr at hXr
  subst hXr
  obtain ⟨C, hC, hCr, hXC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F0, ∅⟩) hinj (hsub hX) hE
  obtain rfl : C = B := hinj hC (hsub hB) (hCr.trans hy)
  exact ⟨C, ⟨hB, hFX.trans (reachable_anc_of_honest_anc hinj hr hsub hXC hB)⟩, rfl⟩

/-- **Two pooled ballots of one signer and slot are one** when the signer is honest at the end
of the event. -/
theorem pooled_ballot_eq (hv : (epbsSystem ep V).Valid r) {v : V} {a : Nat}
    (ha : a < r.2.events.length) {b b' : HeadVote (Fintype.card V)} {u u' : Time}
    (hb : (b, u) ∈ (Reads.atCut r v (a + 1)).node.ac.heads)
    (hb' : (b', u') ∈ (Reads.atCut r v (a + 1)).node.ac.heads)
    (hs : b.signer = b'.signer) (hsl : b.slot = b'.slot)
    (hk : r.2.point.HonestAt (r.2.key b.signer) (evtTime r a)) : b = b' := by
  obtain ⟨j, -, hj⟩ := pool_ballot_emitted hv ha hb hk
  obtain ⟨j', -, hj'⟩ := pool_ballot_emitted hv ha hb' (hs ▸ hk)
  exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b b' j j' hj hj' hs hsl

/-- Refined ancestry in an erased frame of honest blocks is honest refined ancestry. -/
theorem runExtends_of_erase {Φ : Frame (Fintype.card V)} (hsub : Φ.tree ⊆ HonestBlocks r)
    (hne : (HonestBlocks r).Nonempty) {a b : Node} (h : Extends (eraseFrame Φ) a b) :
    RunExtends r a b := by
  obtain ⟨F, hF⟩ := hne
  refine ⟨F, hF, Relation.ReflTransGen.mono ?_ a b h⟩
  rintro u w ⟨_, ⟨B, hB, rfl⟩, hBu, he | ⟨hp, _, ⟨C, hC, rfl⟩, hCw, hb⟩⟩
  · exact ⟨B, hsub hB, hBu, Or.inl he⟩
  · exact ⟨B, hsub hB, hBu, Or.inr ⟨hp, C, hsub hC, hCw, hb.1, hb.2.1, hb.2.2⟩⟩

/-- A block of an erased store frame is above the frame's finalized block. -/
theorem erase_frame_anc {sp : Goldilocks.AC.ACParams}
    {st : Goldilocks.Store sp.toParams (Header sp.n)} {X : Beacon sp.n}
    (hX : X ∈ (eraseFrame st.toFrame).tree) :
    (eraseFrame st.toFrame).Anc (eraseFrame st.toFrame).F X := by
  obtain ⟨X₀, ⟨-, hFX⟩, rfl⟩ := hX
  exact anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict .refl hFX)

/-- **Locks on `x`'s line stay on it in a later store of the event**, when `x` is rooted in the
later frame and every lock is held. -/
theorem locksOn_later
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r)) {v : V}
    {j : Nat}
    {st st' : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
      (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload)
    (hr' : st'.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload)
    (hsub : st.tree ⊆ st'.tree) (hF : st'.Anc st.F st'.F) (hsub' : st'.tree ⊆ HonestBlocks r)
    {A : State (Family.params (Reads.atCut r v j)).n} {x : Node}
    (hheld : ∀ l ∈ A.locks, ∃ Z ∈ st.tree, Z.root = l.target.root)
    (hx : ∃ X ∈ (eraseFrame st'.toFrame).tree, X.root = x.root)
    (hL : AC.LocksOn (eraseFrame st.toFrame) A x) : AC.LocksOn (eraseFrame st'.toFrame) A x := by
  refine AC.locksOn_iff.mpr fun l hl ⟨X', hX', hX'r⟩ => ?_
  have hX := erase_frame_back hr hr' hsub hF (hheld l hl) hX' hX'r
  have hsubT : st.toFrame.tree ⊆ HonestBlocks r := fun _ h => hsub' (hsub h.1)
  have hne : (HonestBlocks r).Nonempty := by
    obtain ⟨X₀, ⟨hX₀, -⟩, -⟩ := hX'
    exact ⟨X₀, hsub' hX₀⟩
  rcases AC.locksOn_iff.mp hL l hl ⟨X', hX, hX'r⟩ with h | h
  · exact Or.inl (frame_extends_of_runExtends hinj hr' hsub' hx ⟨X', hX', hX'r⟩
      (runExtends_of_erase hsubT hne h))
  · exact Or.inr (frame_extends_of_runExtends hinj hr' hsub' ⟨X', hX', hX'r⟩ hx
      (runExtends_of_erase hsubT hne h))

theorem targetStamp_congr {n : Nat} {A B : State n} (hb : A.blocks = B.blocks)
    (he : A.envelopes = B.envelopes) (z : Node) : A.targetStamp z = B.targetStamp z := by
  unfold State.targetStamp
  rw [hb, he]

open Classical in
/-- **The selection core, for any two honest stores.** Let `U₀`'s slot-`s` view give `x` a
three-quarter actual set in the frame of a store `st₀`, with `U₀`'s pool among the ballots at the
end of `v`'s event `a`, and let fewer than half of the slot's seats be faulty at a time `d` after
the event. In the frame of a larger honest store `st` holding `x`'s beacon above its finalized
block, a state `W` of event `a` that keeps `U₀`'s pool and receipts, pools only ballots of the end
of the event, and holds every lock on `x`'s line selects only above `x`, and selects when the gate
is open. -/
theorem select_core_store (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {v : V} {a : Nat} (hal : a < r.2.events.length)
    {st₀ st : Goldilocks.Store (Family.params (Reads.atCut r v a)).toParams
      (Header (Fintype.card V))}
    (hrp : st₀.Reachable (epbsAC (Family.params (Reads.atCut r v a))).genesisPayload)
    (hrq : st.Reachable (epbsAC (Family.params (Reads.atCut r v a))).genesisPayload)
    (hsubp : st₀.tree ⊆ HonestBlocks r) (hsubq : st.tree ⊆ HonestBlocks r)
    (hpqt : st₀.tree ⊆ st.tree) (hbq : BoundTree st.tree)
    {x : Node} {U₀ W : State (Family.params (Reads.atCut r v a)).n}
    (hq₀ : 3 * (Family.params (Reads.atCut r v a)).committeeSize ≤
      4 * (Confirmation.actual (eraseFrame st₀.toFrame)
        { U₀.headView (eraseFrame st₀.toFrame)
            ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ⊤ with
          held := (U₀.headView (eraseFrame st₀.toFrame)
            ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ⊤).support } x).card)
    (hxp : ∃ X ∈ (eraseFrame st₀.toFrame).tree, X.root = x.root)
    (hU₀ : ∀ e ∈ U₀.heads, e ∈ (Reads.atCut r v (a + 1)).node.ac.heads)
    {d : Time} (hd : evtTime r a ≤ d)
    (hHalf : 2 * ((r.2.sel (.c1 ((Family.params (Reads.atCut r v a)).slot (evtTime r a)))).filter
      fun k => ¬ r.2.point.HonestAt (r.2.key k) d).card < min (Fintype.card V) ep.headSeats)
    (hcov : AC.Covers U₀ W) (hW : ∀ e ∈ W.heads, e ∈ (Reads.atCut r v (a + 1)).node.ac.heads)
    (hL : AC.LocksOn (eraseFrame st.toFrame) W x)
    (hG : ∃ X ∈ (eraseFrame st.toFrame).tree,
      (eraseFrame st.toFrame).Anc
        (eraseFrame st.toFrame).F X ∧ X.root = x.root) :
    let sp := Family.params (Reads.atCut r v a)
    let t := evtTime r a
    let Φ := eraseFrame st.toFrame
    (∀ y, Confirmation.optimisticSelect sp Φ t (AC.joined sp W t) (AC.veto sp W Φ t)
      (W.headView Φ (sp.slot t) ⊤) = some y → Extends Φ x y) ∧
    (AC.joined sp W t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ →
      ∃ y, Confirmation.optimisticSelect sp Φ t (AC.joined sp W t) (AC.veto sp W Φ t)
        (W.headView Φ (sp.slot t) ⊤) = some y ∧ Extends Φ x y) := by
  intro sp t Φ
  set s := sp.slot t with hs
  set Φp := eraseFrame st₀.toFrame with hΦp
  set V₀ := U₀.headView Φp s ⊤ with hV₀
  set A₀ := Confirmation.actual Φp { V₀ with held := V₀.support } x with hA₀def
  set seats := r.2.sel (.c1 s) with hseatsdef
  let Bad : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) d
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hsubp' : st₀.toFrame.tree ⊆ HonestBlocks r := fun _ h => hsubp h.1
  have hne : (HonestBlocks r).Nonempty :=
    ⟨_, hsubq (Goldilocks.Store.cache_invariants _ _ _ _ hrq).1⟩
  have hTree : Φ.tree.Finite := AC.erase_finite hrq
  have hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree := AC.erase_injOn hrq
  have hRootp : Set.InjOn (fun B : Beacon sp.n => B.root) Φp.tree := AC.erase_injOn hrp
  obtain ⟨X, hX, hFX, hXr⟩ := hG
  have hxq : ∃ X ∈ Φ.tree, X.root = x.root := ⟨X, hX, hXr⟩
  have hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x := AC.erase_anchored hbq x hxq
  have hseats' : seats.card = min ep.headSeats (Fintype.card V) :=
    (show r.2.ExecutionValid from hv).selValid (.c1 s)
  have hseats : seats.card = sp.committeeSize := by
    rw [hseats', min_comm]
    rfl
  have hBad : 2 * (seats ∩ Bad).card < seats.card := by
    have : seats ∩ Bad = seats.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) d := by
      ext k; simp [Bad]
    rw [this, hseats', min_comm]
    exact hHalf
  -- the slot's pooled ballots are seated
  have seated {e : HeadVote (Fintype.card V) × Time}
      (he : e ∈ (Reads.atCut r v (a + 1)).node.ac.heads) : e.1.signer ∈ r.2.sel (.c1 e.1.slot) :=
    (Compat.seated_iff.mp (Compat.seated_atCut hv v (a + 1))).2 e he
  -- what a reference signer contributes
  have ref : ∀ k ∈ A₀, ∃ b : HeadVote (Fintype.card V), ∃ u, (b, u) ∈ U₀.heads ∧ b.slot = s ∧
      b.signer = k ∧ U₀.targetStamp b.target < ⊤ ∧ RunExtends r x b.target ∧
      Extends Φp x b.target ∧ ∃ B ∈ Φp.tree, B.root = b.target.root ∧ B.slot ≤ s ∧
        (B.slot = s → b.target.status = .pending) := by
    intro k hk
    obtain ⟨b, hbs, rfl, hxb, -⟩ := Compat.mem_actual hk
    obtain ⟨⟨u, hu, hbsl⟩, hst⟩ := mem_headView_top_support.mp hbs
    unfold State.headStamp at hst
    split at hst
    · rename_i hc
      obtain ⟨B, hB, hBr, hBs, hBp⟩ := hc
      exact ⟨b, u, hu, hbsl, rfl, hst, runExtends_of_erase hsubp' hne hxb, hxb, B, hB, hBr,
        hbsl ▸ hBs, fun h => hBp (h.trans hbsl.symm)⟩
    · exact absurd hst (lt_irrefl _)
  have hA₀ : A₀ ⊆ seats := by
    intro k hk
    obtain ⟨b, u, hu, hbs, rfl, -⟩ := ref k hk
    have := seated (hU₀ _ hu)
    rwa [hbs] at this
  -- reference support carried to `W`
  have hsupp : A₀ ⊆ Confirmation.actual Φ { W.headView Φ s ⊤ with
      held := (W.headView Φ s ⊤).support } x := by
    intro k hk
    obtain ⟨b, u, hu, hbs, rfl, hts, hrun, -, B, hB, hBr, hBs, hBp⟩ := ref k hk
    obtain ⟨B₀, ⟨hB₀, -⟩, rfl⟩ := hB
    have hBq : eraseBlock B₀ ∈ Φ.tree :=
      frame_mem_of_runExtends hinj hrq hsubq (hpqt hB₀) hxq hBr.symm hrun
    have hmem : b ∈ (W.headView Φ s ⊤).support := by
      refine mem_headView_top_support.mpr ⟨⟨u, hcov.1 _ hu, hbs⟩, ?_⟩
      unfold State.headStamp
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨_, hBq, hBr, by rw [hbs]; exact hBs,
        fun h => hBp (h.trans hbs)⟩)]
      exact hcov.2 _ hts
    have hxb : Extends Φ x b.target :=
      frame_extends_of_runExtends hinj hrq hsubq hxq ⟨_, hBq, hBr⟩ hrun
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hmem, hxb, _, hBq, hBr⟩, rfl⟩
  have hquorum : 3 * sp.committeeSize ≤ 4 * (Confirmation.actual Φ { W.headView Φ s ⊤ with
      held := (W.headView Φ s ⊤).support } x).card :=
    hq₀.trans (Nat.mul_le_mul_left 4 (Finset.card_le_card hsupp))
  -- `x` is a candidate of the slot
  have hcand : Confirmation.Candidate Φ s x := by
    refine ⟨X, hX, hFX, hXr, ?_⟩
    by_cases hpend : x.status = .pending
    · exact Or.inl hpend
    right
    have hcs : 0 < sp.committeeSize := hseats ▸ lt_of_le_of_lt (Nat.zero_le _) hBad
    have h4 : 0 < 4 * A₀.card := lt_of_lt_of_le (Nat.mul_pos (by norm_num) hcs) hq₀
    obtain ⟨k, hk⟩ : A₀.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, -, -, -, -, -, -, hxb, B, hB, hBr, hBs, hBp⟩ := ref k hk
    obtain ⟨X', hX', hX'r⟩ := hxp
    obtain ⟨B', hB', hB'r, hlt⟩ := AC.slot_lt_of_extends_refined hRootp hxb hpend hX' hX'r
    obtain rfl : B' = B := hRootp hB' hB (hB'r.trans hBr.symm)
    obtain ⟨X₀, ⟨hX₀, -⟩, rfl⟩ := hX
    obtain ⟨X₀', ⟨hX₀', -⟩, rfl⟩ := hX'
    obtain rfl : X₀ = X₀' := hinj (hsubq hX₀) (hsubp hX₀') (hXr.trans hX'r.symm)
    change X₀.slot < s
    change X₀.slot < B'.slot ∨ (X₀.slot ≤ B'.slot ∧ _) at hlt
    rcases hlt with h | ⟨h, hn⟩
    · omega
    · have : B'.slot ≠ s := fun h' => hn (hBp h')
      omega
  have hnv : ¬ AC.veto sp W Φ t x := AC.not_veto_of_locksOn hRoot hFx hL
  have hAssigned : ∀ a ∈ (W.headView Φ s ⊤).support, a.signer ∈ seats := by
    intro b hb
    obtain ⟨⟨u, hu, hbs⟩, -⟩ := mem_headView_top_support.mp hb
    have := seated (hW _ hu)
    rwa [hbs] at this
  have hGood : ∀ b ∈ (W.headView Φ s ⊤).support, b.signer ∈ A₀ → b.signer ∉ Bad →
      Extends Φ x b.target := by
    intro b hb hk hgood
    obtain ⟨⟨u, hu, hbs⟩, hst⟩ := mem_headView_top_support.mp hb
    obtain ⟨b₀, u₀, hu₀, hb₀s, hb₀k, -, hrun, -⟩ := ref _ hk
    have hk' : r.2.point.HonestAt (r.2.key b.signer) (evtTime r a) := by
      refine honestAt_of_le hd ?_
      by_contra hn
      exact hgood (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    obtain rfl : b = b₀ := pooled_ballot_eq hv hal (hW _ hu) (hU₀ _ hu₀) hb₀k.symm
      (hbs.trans hb₀s.symm) hk'
    unfold State.headStamp at hst
    split at hst
    · rename_i hc
      obtain ⟨B, hB, hBr, -⟩ := hc
      exact frame_extends_of_runExtends hinj hrq hsubq hxq ⟨B, hB, hBr⟩ hrun
    · exact absurd hst (lt_irrefl _)
  refine ⟨fun y hy => AC.select_above hTree hRoot hy ⟨hcand, hnv, hquorum⟩ seats Bad A₀ hseats
    hBad hA₀ hq₀ hAssigned hGood, fun hgate => AC.select_exists_above hTree hRoot hgate
    ⟨hcand, hnv, hquorum⟩ seats Bad A₀ hseats hBad hA₀ hq₀ hAssigned hGood⟩

open Classical in
/-- **The selection core.** Let `U₀` be the received state of the write's entry `p`, whose
slot-`s` view gives `x` a three-quarter actual set in the frame of `p`, and let fewer than half of
the slot's seats be faulty at a time `d` after the event. At an AC entry `q ≥ p` whose frame holds
`x`'s beacon above its finalized block, a state `W` that keeps `U₀`'s pool and receipts, pools
only ballots of the end of the event, and holds every lock on `x`'s line selects only above `x`,
and selects when the gate is open. -/
theorem select_core (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {v : V} {a p q : Nat} (hal : a < r.2.events.length)
    (hva : r.2.point.HonestAt v (evtTime r a)) (hpq : p ≤ q)
    {x : Node} {U₀ W : State (Family.params (Reads.atCut r v a)).n}
    (hq₀ : 3 * (Family.params (Reads.atCut r v a)).committeeSize ≤
      4 * (Confirmation.actual (eraseFrame (fgBeforeCall r v a p).toFrame)
        { U₀.headView (eraseFrame (fgBeforeCall r v a p).toFrame)
            ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ⊤ with
          held := (U₀.headView (eraseFrame (fgBeforeCall r v a p).toFrame)
            ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ⊤).support } x).card)
    (hxp : ∃ X ∈ (eraseFrame (fgBeforeCall r v a p).toFrame).tree, X.root = x.root)
    (hU₀ : ∀ e ∈ U₀.heads, e ∈ (Reads.atCut r v (a + 1)).node.ac.heads)
    {d : Time} (hd : evtTime r a ≤ d)
    (hHalf : 2 * ((r.2.sel (.c1 ((Family.params (Reads.atCut r v a)).slot (evtTime r a)))).filter
      fun k => ¬ r.2.point.HonestAt (r.2.key k) d).card < min (Fintype.card V) ep.headSeats)
    (hcov : AC.Covers U₀ W) (hW : ∀ e ∈ W.heads, e ∈ (Reads.atCut r v (a + 1)).node.ac.heads)
    (hL : AC.LocksOn (eraseFrame (fgBeforeCall r v a q).toFrame) W x)
    (hG : ∃ X ∈ (eraseFrame (fgBeforeCall r v a q).toFrame).tree,
      (eraseFrame (fgBeforeCall r v a q).toFrame).Anc
        (eraseFrame (fgBeforeCall r v a q).toFrame).F X ∧ X.root = x.root) :
    let sp := Family.params (Reads.atCut r v a)
    let t := evtTime r a
    let Φ := eraseFrame (fgBeforeCall r v a q).toFrame
    (∀ y, Confirmation.optimisticSelect sp Φ t (AC.joined sp W t) (AC.veto sp W Φ t)
      (W.headView Φ (sp.slot t) ⊤) = some y → Extends Φ x y) ∧
    (AC.joined sp W t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ →
      ∃ y, Confirmation.optimisticSelect sp Φ t (AC.joined sp W t) (AC.veto sp W Φ t)
        (W.headView Φ (sp.slot t) ⊤) = some y ∧ Extends Φ x y) := by
  obtain ⟨-, hb, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (a + 1))
  exact select_core_store hv hnc hal (reachable_fgBeforeCall v a p)
    (reachable_fgBeforeCall v a q) (fgBeforeCall_honestBlocks hv hal hva)
    (fgBeforeCall_honestBlocks hv hal hva) (fgBeforeCall_mono (r := r) v a hpq).1
    (boundTree_iff.mpr fun C hC P hP hp => boundTree_iff.mp hb C
      ((fgBeforeCall_tree_bounds v a q).2 hC) P ((fgBeforeCall_tree_bounds v a q).2 hP) hp)
    hq₀ hxp hU₀ hd hHalf hcov hW hL hG

open Classical in
/-- **`SelectionStable`, from the write's selection.** In `v`'s event `a`, honest at the event,
let entry `p` select `c` optimistically from its input `U`, with `x` below `c` in the frame. If
fewer than half of the slot's HEAD seats are faulty at a time `d` after the event, every later
selection of the event extends `x`, and every emitted HEAD's selection exists and extends `x`,
while the call's frame holds `x`'s beacon. -/
theorem selectionStable_of_select (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {c x : Node}
    {U : State (Family.params (Reads.atCut r v a)).n}
    (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hva : r.2.point.HonestAt v (evtTime r a)) (hU : OptimisticInput en ℓ (evtTime r a) U)
    (hsel : Confirmation.optimisticSelect (Family.params (Reads.atCut r v a))
      (eraseFrame ℓ.frame) (evtTime r a)
      (AC.joined (Family.params (Reads.atCut r v a)) U (evtTime r a))
      (AC.veto (Family.params (Reads.atCut r v a)) U (eraseFrame ℓ.frame) (evtTime r a))
      (U.headView (eraseFrame ℓ.frame)
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ⊤) = some c)
    (hxc : Extends (eraseFrame ℓ.frame) x c) {d : Time} (hd : evtTime r a ≤ d)
    (hHalf : 2 * ((r.2.sel (.c1 ((Family.params (Reads.atCut r v a)).slot (evtTime r a)))).filter
      fun k => ¬ r.2.point.HonestAt (r.2.key k) d).card < min (Fintype.card V) ep.headSeats) :
    SelectionStable r v a p x := by
  let sp := Family.params (Reads.atCut r v a)
  let t := evtTime r a
  have hem := List.mem_of_getElem? he
  have hal : a < r.2.events.length := lt_length_of_mem_eventLog hem
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hsubS (q : Nat) : (fgBeforeCall r v a q).tree ⊆ HonestBlocks r :=
    fgBeforeCall_honestBlocks hv hal hva
  have hrS (q : Nat) := reachable_fgBeforeCall (r := r) v a q
  obtain ⟨-, hb, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (a + 1))
  have hbS (q : Nat) : BoundTree (fgBeforeCall r v a q).tree :=
    boundTree_iff.mpr fun C hC P hP hp => boundTree_iff.mp hb C
      ((fgBeforeCall_tree_bounds v a q).2 hC) P ((fgBeforeCall_tree_bounds v a q).2 hP) hp
  have hcut (q : Nat) {e : LogEntry sp} (he : (eventLog r v a)[q]? = some e) :
      ∀ z ∈ e.acPost.heads, z ∈ (Reads.atCut r v (a + 1)).node.ac.heads :=
    entry_heads_cut hv v (List.mem_of_getElem? he)
  -- the gate of the write's selection
  have hgate : AC.joined sp U t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ := by
    unfold Confirmation.optimisticSelect at hsel
    dsimp only at hsel
    split at hsel
    · assumption
    · cases hsel
  have ht := hgate.2.2
  obtain ⟨self, hst⟩ := eventLog_ac_step r hv hem hc
  have hcall : ℓ.call ≠ .restart := by
    intro h
    rcases hU with ⟨h₁, hh₁, -⟩ | ⟨m, hm, -⟩ | ⟨B, hB, -⟩
    · rw [h] at hst
      have : ℓ.emits = [] := (congrArg Prod.snd hst).symm
      rw [this] at hh₁
      cases hh₁
    · rw [h] at hm; cases hm
    · rw [h] at hB; cases hB
  have hnores := eventLog_nores hv he hc hcall
  have hΦp := acCall_frame_eq_replay he hc
  -- the call facts of an AC entry
  have callAt : ∀ {q : Nat} {e : LogEntry sp} {ℓ' : Goldilocks.ACLabel (epbsAC sp)},
      (eventLog r v a)[q]? = some e → e.cut = .ac ℓ' →
      ∃ self', (epbsAC sp).step self' e.acPre (fgBeforeCall r v a q).toFrame t ℓ'.call =
        (e.acPost, ℓ'.emits) ∧ ℓ'.call ≠ .restart ∧
        ℓ'.frame = (fgBeforeCall r v a q).toFrame := by
    intro q e ℓ' he' hc'
    obtain ⟨self', hst'⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he') hc'
    have hΦ' := acCall_frame_eq_replay he' hc'
    rw [hΦ'] at hst'
    exact ⟨self', hst', hnores e (List.mem_of_getElem? he') ℓ' hc', hΦ'⟩
  -- the write's reference data, in the frame of entry `p`
  rw [hΦp] at hsel hxc
  have hq₀ := Confirmation.actual_quorum_of_optimisticSelect hsel hxc
  have hxp := AC.rooted_of_extends hxc (AC.select_rooted hsel)
  obtain ⟨self, hst⟩ : ∃ self', (epbsAC sp).step self' en.acPre (fgBeforeCall r v a p).toFrame t
      ℓ.call = (en.acPost, ℓ.emits) := by
    obtain ⟨self', h, -⟩ := callAt he hc
    exact ⟨self', h⟩
  have sc := AC.step_covers (A := en.acPre) (Ψ := (fgBeforeCall r v a p).toFrame) self ht ℓ.call
    hcall
  rw [hst] at sc
  dsimp only at sc
  have hUcov : AC.Covers en.acPre U ∧ AC.Covers U en.acPost := by
    rcases hU with ⟨h₁, hh₁, -, -, rfl⟩ | hin
    · exact ⟨(sc.2.2 h₁ hh₁).2.2.2.1, (sc.2.2 h₁ hh₁).2.2.2.2⟩
    · exact sc.2.1 U hin
  have hU₀ : ∀ z ∈ U.heads, z ∈ (Reads.atCut r v (a + 1)).node.ac.heads :=
    fun z hz => hcut p he z (hUcov.2.1 z hz)
  have core : ∀ {q : Nat}, p ≤ q → ∀ {W : State sp.n}, AC.Covers U W →
      (∀ z ∈ W.heads, z ∈ (Reads.atCut r v (a + 1)).node.ac.heads) →
      AC.LocksOn (eraseFrame (fgBeforeCall r v a q).toFrame) W x →
      (∃ X ∈ (eraseFrame (fgBeforeCall r v a q).toFrame).tree, X.root = x.root) →
      (∀ y, Confirmation.optimisticSelect sp (eraseFrame (fgBeforeCall r v a q).toFrame) t
        (AC.joined sp W t) (AC.veto sp W (eraseFrame (fgBeforeCall r v a q).toFrame) t)
        (W.headView (eraseFrame (fgBeforeCall r v a q).toFrame) (sp.slot t) ⊤) = some y →
        Extends (eraseFrame (fgBeforeCall r v a q).toFrame) x y) ∧
      (AC.joined sp W t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ →
        ∃ y, Confirmation.optimisticSelect sp (eraseFrame (fgBeforeCall r v a q).toFrame) t
          (AC.joined sp W t) (AC.veto sp W (eraseFrame (fgBeforeCall r v a q).toFrame) t)
          (W.headView (eraseFrame (fgBeforeCall r v a q).toFrame) (sp.slot t) ⊤) = some y ∧
          Extends (eraseFrame (fgBeforeCall r v a q).toFrame) x y) :=
    by
      intro q hpq W hcov hW hL hG
      obtain ⟨X, hX, hXr⟩ := hG
      exact select_core hv hnc hal hva hpq hq₀ hxp hU₀ hd hHalf hcov hW hL
        ⟨X, hX, erase_frame_anc hX, hXr⟩
  -- one AC entry at or after `p` keeps the locks on the line, from a pre-state on it
  have stepLocks : ∀ {q : Nat} {e : LogEntry sp} {ℓ' : Goldilocks.ACLabel (epbsAC sp)}, p ≤ q →
      (eventLog r v a)[q]? = some e → e.cut = .ac ℓ' → AC.Covers U e.acPre →
      (∃ X ∈ (eraseFrame (fgBeforeCall r v a q).toFrame).tree, X.root = x.root) →
      AC.LocksOn (eraseFrame (fgBeforeCall r v a q).toFrame) e.acPre x →
      AC.LocksOn (eraseFrame (fgBeforeCall r v a q).toFrame) e.acPost x ∧
        ∀ h ∈ ℓ'.emits, AC.LocksOn (eraseFrame (fgBeforeCall r v a q).toFrame)
          (AC.receive sp h.readPoint t h.msg) x := by
    intro q e ℓ' hpq he' hc' hcov hG hL
    obtain ⟨self', hst', hnr, -⟩ := callAt he' hc'
    have sc' := AC.step_covers (A := e.acPre) (Ψ := (fgBeforeCall r v a q).toFrame) self' ht
      ℓ'.call hnr
    rw [hst'] at sc'
    have hRoot := AC.erase_injOn (hrS q)
    have hFx := AC.erase_anchored (hbS q) x hG
    have key := AC.locksOn_step (Ψ := (fgBeforeCall r v a q).toFrame) hRoot self' ht ℓ'.call hFx
      hL (fun U' hU' hL' y hy => by
        have hc2 := sc'.2.1 U' hU'
        exact (core hpq (hcov.trans hc2.1) (fun z hz => hcut q he' z (hc2.2.1 z hz)) hL'
          hG).1 y hy)
      (fun h hh b hb hL' y hy => by
        rw [hst'] at hh
        have hc2 := sc'.2.2 h hh
        exact (core hpq (hcov.trans hc2.2.2.2.1) (fun z hz => hcut q he' z (hc2.2.2.2.2.1 z hz))
          hL' hG).1 y hy)
    rw [hst'] at key
    exact key
  -- the write's own entry puts every lock on the line, and its emissions select above `x`
  have hTreeP := AC.erase_finite (hrS p)
  have hRootP := AC.erase_injOn (hrS p)
  have hFxP := AC.erase_anchored (hbS p) x hxp
  have inputs := AC.step_inputs_chain (A := en.acPre) (Ψ := (fgBeforeCall r v a p).toFrame)
    hTreeP hRootP (AC.erase_anchored (hbS p)) (entry_lockChain hv v a p en he).2 self ht ℓ.call
  rw [hst] at inputs
  have hUchain : AC.LockChain (eraseFrame (fgBeforeCall r v a p).toFrame) U := by
    rcases hU with ⟨h₁, hh₁, -, -, rfl⟩ | hin
    · exact inputs.2 h₁ hh₁
    · exact inputs.1 U hin
  have hLopt := AC.locksOn_optimistic_select hTreeP hRootP hUchain hsel hxc
  have hbase : AC.LocksOn (eraseFrame (fgBeforeCall r v a p).toFrame) en.acPost x ∧
      ∀ h ∈ ℓ.emits, ∃ y, Confirmation.optimisticSelect sp
        (eraseFrame (fgBeforeCall r v a p).toFrame) t
        (AC.joined sp (AC.receive sp h.readPoint t h.msg) t)
        (AC.veto sp (AC.receive sp h.readPoint t h.msg)
          (eraseFrame (fgBeforeCall r v a p).toFrame) t)
        ((AC.receive sp h.readPoint t h.msg).headView
          (eraseFrame (fgBeforeCall r v a p).toFrame) (sp.slot t) ⊤) = some y ∧
        Extends (eraseFrame (fgBeforeCall r v a p).toFrame) x y := by
    have inb : AC.tryHead sp (AC.optimistic sp U (eraseFrame (fgBeforeCall r v a p).toFrame) t)
        (eraseFrame (fgBeforeCall r v a p).toFrame) t self = (en.acPost, ℓ.emits) →
        AC.LocksOn (eraseFrame (fgBeforeCall r v a p).toFrame) en.acPost x ∧
        ∀ h ∈ ℓ.emits, ∃ y, Confirmation.optimisticSelect sp
          (eraseFrame (fgBeforeCall r v a p).toFrame) t
          (AC.joined sp (AC.receive sp h.readPoint t h.msg) t)
          (AC.veto sp (AC.receive sp h.readPoint t h.msg)
            (eraseFrame (fgBeforeCall r v a p).toFrame) t)
          ((AC.receive sp h.readPoint t h.msg).headView
            (eraseFrame (fgBeforeCall r v a p).toFrame) (sp.slot t) ⊤) = some y ∧
          Extends (eraseFrame (fgBeforeCall r v a p).toFrame) x y := by
      intro hT
      have hemits : ∀ h ∈ (AC.tryHead sp (AC.optimistic sp U
          (eraseFrame (fgBeforeCall r v a p).toFrame) t)
          (eraseFrame (fgBeforeCall r v a p).toFrame) t self).2, h ∈ ℓ.emits := by
        rw [hT]; exact fun h hh => hh
      have cov (h : AC.Em sp) (hh : h ∈ (AC.tryHead sp (AC.optimistic sp U
          (eraseFrame (fgBeforeCall r v a p).toFrame) t)
          (eraseFrame (fgBeforeCall r v a p).toFrame) t self).2) :
          AC.Covers U (AC.receive sp h.readPoint t h.msg) ∧
          ∀ z ∈ (AC.receive sp h.readPoint t h.msg).heads,
            z ∈ (Reads.atCut r v (a + 1)).node.ac.heads :=
        ⟨(AC.covers_optimistic U).1.trans (AC.tryHead_emit_facts self hh).2.2.2.1,
          fun z hz => hcut p he z ((sc.2.2 h (hemits h hh)).2.2.2.2.1 z hz)⟩
      have lt := AC.locksOn_tryHead hRootP self hFxP hLopt fun h hh b hb hL' y hy =>
        (core le_rfl (cov h hh).1 (cov h hh).2 hL' hxp).1 y hy
      have h1 := congrArg Prod.fst hT
      have h2 := congrArg Prod.snd hT
      refine ⟨cast (congrArg (fun z => AC.LocksOn (eraseFrame (fgBeforeCall r v a p).toFrame) z x)
        h1) lt.1, fun h hh => ?_⟩
      have hh' : h ∈ (AC.tryHead sp (AC.optimistic sp U
          (eraseFrame (fgBeforeCall r v a p).toFrame) t)
          (eraseFrame (fgBeforeCall r v a p).toFrame) t self).2 := by
        rw [h2]; exact hh
      exact (core le_rfl (cov h hh').1 (cov h hh').2 (lt.2 h hh') hxp).2
        ⟨(sc.2.2 h hh).2.2.1, hgate.2.1, ht⟩
    rcases hU with ⟨h₀, hh₀, -, -, rfl⟩ | ⟨m, hm, hUe⟩ | ⟨B, hB, hUe⟩
    · have he1 := AC.step_head_emit (A := en.acPre) (Ψ := (fgBeforeCall r v a p).toFrame) self ht
        ℓ.call
      rw [hst] at he1
      dsimp only at he1
      refine ⟨(he1 h₀ hh₀) ▸ hLopt, fun h hh => ?_⟩
      rw [(sc.2.2 h₀ hh₀).1] at hh
      obtain rfl := List.mem_singleton.mp hh
      exact ⟨c, hsel, hxc⟩
    · apply inb
      rw [hm] at hst
      rw [hUe]
      exact hst
    · apply inb
      rw [hB] at hst
      rw [hUe]
      exact hst
  -- the locks stay on the line and the pool keeps `U`'s, through the rest of the event
  have hGback : ∀ {q : Nat}, p ≤ q →
      (∃ X ∈ (eraseFrame (fgBeforeCall r v a (q + 1)).toFrame).tree, X.root = x.root) →
      ∃ X ∈ (eraseFrame (fgBeforeCall r v a q).toFrame).tree, X.root = x.root := by
    intro q hpq ⟨X', hX', hX'r⟩
    obtain ⟨_, ⟨X₀, ⟨hX₀, -⟩, rfl⟩, hX₀r⟩ := hxp
    obtain ⟨hs, hF⟩ := fgBeforeCall_mono (r := r) v a (Nat.le_succ q)
    exact ⟨X', erase_frame_back (hrS q) (hrS (q + 1)) hs hF
      ⟨X₀, (fgBeforeCall_mono (r := r) v a hpq).1 hX₀, hX₀r⟩ hX' hX'r, hX'r⟩
  have transport : ∀ {q : Nat} {e : LogEntry sp}, (eventLog r v a)[q]? = some e →
      AC.LocksOn (eraseFrame (fgBeforeCall r v a q).toFrame) e.acPost x →
      (∃ X ∈ (eraseFrame (fgBeforeCall r v a (q + 1)).toFrame).tree, X.root = x.root) →
      AC.LocksOn (eraseFrame (fgBeforeCall r v a (q + 1)).toFrame) e.acPost x := by
    intro q e he' hL hG'
    obtain ⟨hs, hF⟩ := fgBeforeCall_mono (r := r) v a (Nat.le_succ q)
    exact locksOn_later hinj (hrS q) (hrS (q + 1)) hs hF (hsubS (q + 1))
      (entry_post_held hv v a he') hG' hL
  have hfold := (eventLog_ac_forward (r := r) (y := v) (j := a)
    (P := fun q A => p < q → AC.Covers U A ∧
      ((∃ X ∈ (eraseFrame (fgBeforeCall r v a q).toFrame).tree, X.root = x.root) →
        AC.LocksOn (eraseFrame (fgBeforeCall r v a q).toFrame) A x)) ?_ ?_ ?_).2
  rotate_left
  · intro q A B hl _ hb hh hen _ h hlt
    obtain ⟨hc1, hc2⟩ := h hlt
    refine ⟨⟨fun z hz => hh ▸ hc1.1 z hz, fun z hz => ?_⟩, fun hG => (hc2 hG).of_locks hl.symm⟩
    rw [← targetStamp_congr hb hen z]
    exact hc1.2 z hz
  · exact fun h => absurd h (Nat.not_lt_zero p)
  · intro q e he' hpre hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · obtain ⟨hcov, hL⟩ := hpre hlt'
      cases hc' : e.cut with
      | fg f =>
        obtain ⟨hl, hh, hb', hen, -⟩ := eventLog_fg_fields (List.mem_of_getElem? he') hc'
        refine ⟨⟨fun z hz => hh ▸ hcov.1 z hz, fun z hz => ?_⟩, fun hG' => transport he'
          ((hL (hGback hlt'.le hG')).of_locks hl) hG'⟩
        rw [targetStamp_congr hb' hen z]
        exact hcov.2 z hz
      | ac ℓ' =>
        obtain ⟨self', hst', hnr, -⟩ := callAt he' hc'
        have sc' := AC.step_covers (A := e.acPre) (Ψ := (fgBeforeCall r v a q).toFrame) self' ht
          ℓ'.call hnr
        rw [hst'] at sc'
        refine ⟨hcov.trans sc'.1, fun hG' => transport he' ?_ hG'⟩
        exact (stepLocks hlt'.le he' hc' hcov (hGback hlt'.le hG')
          (hL (hGback hlt'.le hG'))).1
    · obtain rfl : e = en := Option.some.inj (he'.symm.trans he)
      exact ⟨hUcov.2, fun hG' => transport he hbase.1 hG'⟩
  -- read off the named input
  rw [selectionStable_iff]
  intro p' e' ℓ' hpp' he' hc'
  dsimp only
  obtain ⟨self', hst', hnr, hΦ'⟩ := callAt he' hc'
  rw [hΦ']
  have sc' := AC.step_covers (A := e'.acPre) (Ψ := (fgBeforeCall r v a p').toFrame) self' ht
    ℓ'.call hnr
  rw [hst'] at sc'
  dsimp only at sc'
  rcases hpp'.lt_or_eq with hlt | rfl
  · obtain ⟨hcov, hL⟩ := hfold p' e' he' hlt
    refine ⟨fun _ U' hU' y hy => ?_, fun h hh b hb => ?_⟩
    · by_cases hG : ∃ X ∈ (eraseFrame (fgBeforeCall r v a p').toFrame).tree,
          (eraseFrame (fgBeforeCall r v a p').toFrame).Anc
            (eraseFrame (fgBeforeCall r v a p').toFrame).F X ∧ X.root = x.root
      · left
        obtain ⟨X, hX, -, hXr⟩ := hG
        have hG0 : ∃ X ∈ (eraseFrame (fgBeforeCall r v a p').toFrame).tree, X.root = x.root :=
          ⟨X, hX, hXr⟩
        have hLp := hL hG0
        have sl := stepLocks hlt.le he' hc' hcov hG0 hLp
        rcases hU' with ⟨h₁, hh₁, -, -, rfl⟩ | hin
        · exact (core hlt.le (hcov.trans (sc'.2.2 h₁ hh₁).2.2.2.1)
            (fun z hz => hcut p' he' z ((sc'.2.2 h₁ hh₁).2.2.2.2.1 z hz)) (sl.2 h₁ hh₁) hG0).1 y hy
        · exact (core hlt.le (hcov.trans (sc'.2.1 U' hin).1)
            (fun z hz => hcut p' he' z ((sc'.2.1 U' hin).2.1 z hz))
            (hLp.of_locks (AC.inboundInput_locks hin)) hG0).1 y hy
      · exact Or.inr hG
    · by_cases hG : ∃ X ∈ (eraseFrame (fgBeforeCall r v a p').toFrame).tree,
          (eraseFrame (fgBeforeCall r v a p').toFrame).Anc
            (eraseFrame (fgBeforeCall r v a p').toFrame).F X ∧ X.root = x.root
      · left
        obtain ⟨X, hX, -, hXr⟩ := hG
        have hG0 : ∃ X ∈ (eraseFrame (fgBeforeCall r v a p').toFrame).tree, X.root = x.root :=
          ⟨X, hX, hXr⟩
        have sl := stepLocks hlt.le he' hc' hcov hG0 (hL hG0)
        exact (core hlt.le (hcov.trans (sc'.2.2 h hh).2.2.2.1)
          (fun z hz => hcut p' he' z ((sc'.2.2 h hh).2.2.2.2.1 z hz)) (sl.2 h hh) hG0).2
          ⟨(sc'.2.2 h hh).2.2.1, hgate.2.1, ht⟩
      · exact Or.inr hG
  · obtain rfl : e' = en := Option.some.inj (he'.symm.trans he)
    obtain rfl : ℓ' = ℓ := Goldilocks.Cut.ac.inj (hc'.symm.trans hc)
    exact ⟨fun h => absurd h (lt_irrefl _), fun h hh _ _ => Or.inl (hbase.2 h hh)⟩

/-- **`SelectionStable` from `CommitteeHonestHalf`**: the bound time is the horizon, for a write
of a slot `s ≥ σ` starting before the horizon, in an event before the horizon. -/
theorem selectionStable_of_committeeHonestHalf (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {c x : Node}
    {U : State (Family.params (Reads.atCut r v a)).n}
    (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hva : r.2.point.HonestAt v (evtTime r a)) (hU : OptimisticInput en ℓ (evtTime r a) U)
    (hsel : Confirmation.optimisticSelect (Family.params (Reads.atCut r v a))
      (eraseFrame ℓ.frame) (evtTime r a)
      (AC.joined (Family.params (Reads.atCut r v a)) U (evtTime r a))
      (AC.veto (Family.params (Reads.atCut r v a)) U (eraseFrame ℓ.frame) (evtTime r a))
      (U.headView (eraseFrame ℓ.frame)
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) ⊤) = some c)
    (hxc : Extends (eraseFrame ℓ.frame) x c) {σ : Nat} (hH : CommitteeHonestHalf r σ)
    (hσ : σ ≤ (Family.params (Reads.atCut r v a)).slot (evtTime r a))
    (hz : 4 * r.1.ΔAC * (Family.params (Reads.atCut r v a)).slot (evtTime r a) ≤ r.2.horizon)
    (hth : evtTime r a ≤ r.2.horizon) : SelectionStable r v a p x :=
  selectionStable_of_select hv hnc he hc hva hU hsel hxc hth
    (committeeHonestHalf_iff.mp hH _ hσ hz)

end Consensus.EpbsGoldilocks

end
