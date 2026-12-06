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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot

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
  intro sp t Φ
  set s := sp.slot t with hs
  set Φp := eraseFrame (fgBeforeCall r v a p).toFrame with hΦp
  set V₀ := U₀.headView Φp s ⊤ with hV₀
  set A₀ := Confirmation.actual Φp { V₀ with held := V₀.support } x with hA₀def
  set seats := r.2.sel (.c1 s) with hseatsdef
  let Bad : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) d
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hrp := reachable_fgBeforeCall (r := r) v a p
  have hrq := reachable_fgBeforeCall (r := r) v a q
  have hsubp : (fgBeforeCall r v a p).tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hal hva
  have hsubq : (fgBeforeCall r v a q).tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hal hva
  have hpqt : (fgBeforeCall r v a p).tree ⊆ (fgBeforeCall r v a q).tree :=
    (fgBeforeCall_mono (r := r) v a hpq).1
  have hsubp' : (fgBeforeCall r v a p).toFrame.tree ⊆ HonestBlocks r := fun _ h => hsubp h.1
  have hne : (HonestBlocks r).Nonempty :=
    ⟨_, hsubq (Goldilocks.Store.cache_invariants _ _ _ _ hrq).1⟩
  obtain ⟨-, hb, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (a + 1))
  have hbq : BoundTree (fgBeforeCall r v a q).tree :=
    boundTree_iff.mpr fun C hC P hP hp => boundTree_iff.mp hb C
      ((fgBeforeCall_tree_bounds v a q).2 hC) P ((fgBeforeCall_tree_bounds v a q).2 hP) hp
  have hTree : Φ.tree.Finite := AC.erase_finite hrq
  have hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree := AC.erase_injOn hrq
  have hRootp : Set.InjOn (fun B : Beacon sp.n => B.root) Φp.tree := AC.erase_injOn hrp
  obtain ⟨X, hX, hFX, hXr⟩ := hG
  have hxq : ∃ X ∈ Φ.tree, X.root = x.root := ⟨X, hX, hXr⟩
  have hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x := AC.erase_anchored hbq x hxq
  have hseats : seats.card = sp.committeeSize := sel_c1_card hv s (Reads.atCut r v a)
  have hseats' : seats.card = min ep.headSeats (Fintype.card V) :=
    (show r.2.ExecutionValid from hv).selValid (.c1 s)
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

end Consensus.EpbsGoldilocks

end
