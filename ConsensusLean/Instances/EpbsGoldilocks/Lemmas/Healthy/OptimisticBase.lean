module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks

/-! # The base of the optimistic window

The window invariant of G4(b) holds from the call that first sees a full batch: every honest seat
has a vote of the slot at or above `x` in the full view of the slot, and a fact `R` about the
payload (for a FULL candidate, the payload held) holds. A full batch only appears at a receive that
the same call follows with an optimistic step, so one AC call carries
`full batch ∧ R → confirmation and fast lock at or above x` (`step_base`). -/

public section

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams)

private theorem stamp_map {α β : Type} (l : List (α × Time)) (f : α → β) (p : β → Prop) :
    State.stamp (l.map (Prod.map f id)) p = State.stamp l (p ∘ f) := by
  unfold State.stamp
  rw [List.foldl_map]
  rfl

/-- Target stamps ignore the erasure of payment evidence. -/
theorem targetStamp_eraseState {n : Nat} (A : State n) (x : Node) :
    (eraseState A).targetStamp x = A.targetStamp x := by
  have hb : (eraseState A).blocks = A.blocks.map (Prod.map eraseBlock id) := rfl
  have hp : (fun p : Envelope n => ∃ B t, (B, t) ∈ (eraseState A).blocks ∧ B.root = x.root ∧
      p.Binds B id) = fun p => ∃ B t, (B, t) ∈ A.blocks ∧ B.root = x.root ∧ p.Binds B id := by
    funext p
    apply propext
    rw [hb]
    constructor
    · rintro ⟨B, t, hBt, hr, hbd⟩
      obtain ⟨⟨B₀, t₀⟩, h₀, he⟩ := List.mem_map.mp hBt
      simp only [Prod.map, id, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨B₀, t₀, h₀, hr, hbd⟩
    · rintro ⟨B, t, hBt, hr, hbd⟩
      exact ⟨eraseBlock B, t, List.mem_map.mpr ⟨(B, t), hBt, rfl⟩, hr, hbd⟩
  unfold State.targetStamp
  dsimp only
  rw [hp, hb, stamp_map]
  rfl

/-- Full views ignore the erasure of payment evidence. -/
theorem headView_eraseState {n : Nat} (A : State n) (Φ : Frame n) (s : Nat)
    (cut : Goldilocks.AC.ETime) : (eraseState A).headView Φ s cut = A.headView Φ s cut := by
  have h : (eraseState A).headStamp Φ = A.headStamp Φ := by
    funext v
    unfold State.headStamp
    rw [targetStamp_eraseState]
  unfold State.headView
  rw [h]
  rfl

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

private theorem tryHead_restartTime' (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (k : Fin sp.n) : (tryHead sp A Φ t k).1.restartTime = A.restartTime := by
  classical
  unfold tryHead
  dsimp only
  have hr : (walk sp A Φ t false).1.restartTime = A.restartTime := rfl
  generalize walk sp A Φ t false = w at hr
  obtain ⟨U, H, d⟩ := w
  split
  · rfl
  split
  · rfl
  split
  · exact hr
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> exact hr

/-- **A non-restart AC call keeps the restart time.** -/
theorem step_restartTime (self : Fin sp.n) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    ((epbsAC sp).step self A Ψ t c).1.restartTime = A.restartTime := by
  classical
  have hopt : ∀ B : State sp.n, (optimistic sp B (eraseFrame Ψ) t).restartTime = B.restartTime :=
    fun B => by
      unfold optimistic record
      dsimp only
      split <;> split_ifs <;> rfl
  cases c with
  | tick =>
    change (tick sp (eraseState A) (eraseFrame Ψ) t self).1.restartTime = _
    unfold tick
    dsimp only
    split
    · rfl
    split
    · exact tryHead_restartTime' ..
    split
    · generalize hU : (if sp.slot t = 0 then eraseState A else
          regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)) = U
      have he : U.restartTime = A.restartTime := by
        rw [← hU]
        split
        · rfl
        · unfold regular record
          dsimp only
          split <;> (try split) <;> (try split_ifs) <;> rfl
      split
      · exact he
      · exact he
    · rfl
  | proposal =>
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.restartTime = _
    unfold AC.proposal
    dsimp only
    split <;> rfl
  | toFG => rfl
  | message m =>
    change (tryHead sp (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Ψ) t)
      (eraseFrame Ψ) t self).1.restartTime = _
    rw [tryHead_restartTime', hopt]
    cases m <;> dsimp only [receive] <;> (try split_ifs) <;> rfl
  | block B =>
    change (tryHead sp (optimistic sp (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
      (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1.restartTime = _
    rw [tryHead_restartTime', hopt]
    split <;> rfl
  | restart => exact absurd rfl hc

/-- **A full batch**: every seat of `Hn` has a vote of slot `σ` in the full view. -/
def FullBatch (Φ : Frame sp.n) (σ : Nat) (Hn : Finset (Fin sp.n)) (A : State sp.n) : Prop :=
  ∀ k ∈ Hn, ∃ a ∈ (A.headView Φ σ ⊤).support, a.signer = k

theorem fullBatch_iff {σ : Nat} {Hn : Finset (Fin sp.n)} : FullBatch Φ σ Hn A ↔
    ∀ k ∈ Hn, ∃ a ∈ (A.headView Φ σ ⊤).support, a.signer = k := Iff.rfl

/-- A full batch reads only the pool, the blocks and the envelopes. -/
theorem FullBatch.congr {σ : Nat} {Hn : Finset (Fin sp.n)} {B : State sp.n}
    (h : FullBatch Φ σ Hn A) (hh : B.heads = A.heads) (hb : B.blocks = A.blocks)
    (he : B.envelopes = A.envelopes) : FullBatch Φ σ Hn B := by
  have hv : B.headView Φ σ ⊤ = A.headView Φ σ ⊤ := by
    unfold State.headView State.headStamp State.targetStamp
    rw [hh, hb, he]
  unfold FullBatch
  rw [hv]
  exact h

theorem FullBatch.erase {σ : Nat} {Hn : Finset (Fin sp.n)} :
    FullBatch Φ σ Hn (eraseState A) ↔ FullBatch Φ σ Hn A := by
  unfold FullBatch
  rw [headView_eraseState]

private theorem cast_of_support {σ : Nat} {a : HeadVote sp.n}
    (ha : a ∈ (A.headView Φ σ ⊤).support) : ∃ B ∈ Φ.tree, B.root = a.target.root := by
  classical
  have h := (mem_headView_top_support.mp ha).2
  unfold State.headStamp at h
  split at h
  · obtain ⟨B, hB, hr, -⟩ := ‹∃ B ∈ Φ.tree, _›
    exact ⟨B, hB, hr⟩
  · exact absurd h (lt_irrefl _)

private theorem optimistic_fields : (optimistic sp A Φ t).blocks = A.blocks ∧
    (optimistic sp A Φ t).envelopes = A.envelopes ∧
    (optimistic sp A Φ t).observations = A.observations ∧
    (optimistic sp A Φ t).restartTime = A.restartTime := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The pool facts a call needs: its ballots of the slot are assigned, the honest ones at or
above `x` and the ones outside `F` on `x`'s line. -/
def PoolAbove (Φ : Frame sp.n) (x : Node) (σ : Nat) (seats Hn F : Finset (Fin sp.n))
    (pool : Pool sp.n Node) : Prop :=
  PoolOnLine Φ x σ seats F pool ∧
    ∀ e ∈ pool, e.1.slot = σ → e.1.signer ∈ Hn → Extends Φ x e.1.target

theorem poolAbove_iff {x : Node} {σ : Nat} {seats Hn F : Finset (Fin sp.n)}
    {pool : Pool sp.n Node} : PoolAbove Φ x σ seats Hn F pool ↔
    PoolOnLine Φ x σ seats F pool ∧
      ∀ e ∈ pool, e.1.slot = σ → e.1.signer ∈ Hn → Extends Φ x e.1.target := Iff.rfl

theorem PoolAbove.mono {x : Node} {σ : Nat} {seats Hn F : Finset (Fin sp.n)}
    {pool pool' : Pool sp.n Node}
    (h : PoolAbove Φ x σ seats Hn F pool') (hsub : ∀ e ∈ pool, e ∈ pool') :
    PoolAbove Φ x σ seats Hn F pool :=
  ⟨poolOnLine_iff.mpr fun e he => poolOnLine_iff.mp h.1 e (hsub e he),
    fun e he => h.2 e (hsub e he)⟩

section Base

variable (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
  {x : Node} (hxT : ∃ B ∈ Φ.tree, B.root = x.root) (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ x)
  (hx : Confirmation.Candidate Φ (sp.slot t) x) (h0 : 0 < sp.slot t)
  (hlt : t < sp.ts (sp.slot t) + 2 * sp.Δ)
  (seats Hn F : Finset (Fin sp.n)) (hHs : Hn ⊆ seats) (hseats : seats.card = sp.committeeSize)
  (hFault : 4 * (seats \ Hn).card < seats.card) (hFault' : 4 * (seats ∩ F).card < 3 * seats.card)
  (R : State sp.n → Prop)
  (hR : ∀ A B : State sp.n, B.envelopes = A.envelopes → B.observations = A.observations →
    R A → R B)

include hTree hRoot hFb hx h0 hlt hHs hseats hFault in
/-- **An optimistic step on a full batch confirms and fast-locks at or above `x`**, with every
lock on `x`'s line. -/
theorem optimistic_base (hj : joined sp A t) (hlocks : LocksOnLine Φ x 0 A)
    (hP : PoolAbove Φ x (sp.slot t) seats Hn F A.heads) (hB : FullBatch Φ (sp.slot t) Hn A) :
    Extends Φ x (optimistic sp A Φ t).latestConfirmed ∧
      LockAbove Φ x (sp.slot t) (optimistic sp A Φ t) := by
  have hveto : ¬ veto sp A Φ t x := fun hv =>
    (anchor_comparable hFb fun l hl => live_comparable hRoot
      (fun l hl _ hr => locksOnLine_iff.mp hlocks l hl (Nat.zero_le _) hr) hl).elim hv.1 hv.2
  refine optimistic_establish hTree hRoot ⟨hj, h0, hlt⟩ hx hveto seats Hn hHs hseats hFault
    (fun a ha => ?_) (fun a ha hk => ?_) (fun k hk => ?_)
  · obtain ⟨⟨u, hu, hs⟩, -⟩ := mem_headView_top_support.mp ha
    exact (poolOnLine_iff.mp hP.1 (a, u) hu hs).1
  · obtain ⟨⟨u, hu, hs⟩, -⟩ := mem_headView_top_support.mp ha
    exact hP.2 (a, u) hu hs hk
  · obtain ⟨a, ha, rfl⟩ := hB k hk
    exact ⟨a, ha, rfl, cast_of_support ha⟩

include hTree hRoot hFb hx h0 hlt hHs hseats hFault hR in
/-- **A HEAD attempt that completes a full batch confirms and fast-locks at or above `x`.** The
attempt's own vote is the last one received, and the attempt's optimistic step reads it. -/
theorem tryHead_base (self : Fin sp.n) (hj : joined sp A t) (hlocks : LocksOnLine Φ x 0 A)
    (hP : PoolAbove Φ x (sp.slot t) seats Hn F (tryHead sp A Φ t self).1.heads)
    (hno : ¬ (FullBatch Φ (sp.slot t) Hn A ∧ R A)) :
    FullBatch Φ (sp.slot t) Hn (tryHead sp A Φ t self).1 ∧ R (tryHead sp A Φ t self).1 →
      Extends Φ x (tryHead sp A Φ t self).1.latestConfirmed ∧
        LockAbove Φ x (sp.slot t) (tryHead sp A Φ t self).1 := by
  revert hP
  unfold tryHead
  dsimp only
  split
  · exact fun _ h => absurd h hno
  have hw := walk_locks (sp := sp) (A := A) (Φ := Φ) (t := t) false false
  have hwf : (walk sp A Φ t false).1.heads = A.heads ∧ (walk sp A Φ t false).1.blocks = A.blocks ∧
      (walk sp A Φ t false).1.envelopes = A.envelopes ∧
      (walk sp A Φ t false).1.observations = A.observations ∧
      (walk sp A Φ t false).1.restartTime = A.restartTime := ⟨rfl, rfl, rfl, rfl, rfl⟩
  generalize walk sp A Φ t false = w at hw hwf
  obtain ⟨U, H, d⟩ := w
  simp only [Bool.false_eq_true, ↓reduceIte] at hw
  obtain ⟨hh, hb, he, ho, hrt⟩ := hwf
  dsimp only
  split
  · exact fun _ h => absurd h hno
  split
  · exact fun _ h => absurd ⟨h.1.congr hh.symm hb.symm he.symm,
      hR _ _ (by exact he.symm) (by exact ho.symm) h.2⟩ hno
  intro hP ⟨hB, hRo⟩
  obtain ⟨hob, hoe, -, -⟩ := optimistic_fields (sp := sp) (Φ := Φ) (t := t)
    (A := receive sp {U with voted := (sp.slot t : Int), tallies := U.tallies.modifyHead _} t
      (.head _))
  refine optimistic_base hTree hRoot hFb hx h0 hlt seats Hn F hHs hseats hFault ?_ ?_ ?_
    (hB.congr optimistic_pool.symm hob.symm hoe.symm)
  · unfold joined at hj ⊢
    exact hrt ▸ hj
  · exact locksOnLine_of_locks_eq ((receive_locks _).1.trans hw)
      (onLine_unlock hRoot hFb hlocks _ _)
  · rw [← optimistic_pool (Φ := Φ) (t := t)]
    exact hP

include hTree hRoot hxT hFb hx h0 hlt hHs hseats hFault hFault' hR in
/-- **A receive followed by an optimistic step and a HEAD attempt carries the base**: when the
call ends with a full batch, its confirmation and a fast lock of the slot are at or above `x`. -/
theorem receive_base (self : Fin sp.n) (hj : joined sp A t) (hlocks : LocksOnLine Φ x 0 A)
    (hDom : ∀ A' : State sp.n, GrowsPayload A A' → domain sp A' Φ Φ.tree x)
    (hP : PoolAbove Φ x (sp.slot t) seats Hn F
      (tryHead sp (optimistic sp A Φ t) Φ t self).1.heads) :
    FullBatch Φ (sp.slot t) Hn (tryHead sp (optimistic sp A Φ t) Φ t self).1 ∧
        R (tryHead sp (optimistic sp A Φ t) Φ t self).1 →
      Extends Φ x (tryHead sp (optimistic sp A Φ t) Φ t self).1.latestConfirmed ∧
        LockAbove Φ x (sp.slot t) (tryHead sp (optimistic sp A Φ t) Φ t self).1 := by
  have hsub : ∀ e ∈ A.heads, e ∈ (tryHead sp (optimistic sp A Φ t) Φ t self).1.heads :=
    fun e he => tryHead_heads_sub self e (by rw [optimistic_pool]; exact he)
  obtain ⟨hob, hoe, hoo, hort⟩ := optimistic_fields (sp := sp) (A := A) (Φ := Φ) (t := t)
  by_cases hA : FullBatch Φ (sp.slot t) Hn A ∧ R A
  · intro _
    obtain ⟨hlat, hlock⟩ := optimistic_base hTree hRoot hFb hx h0 hlt seats Hn F hHs hseats
      hFault hj hlocks (hP.mono hsub) hA.1
    exact ⟨tryHead_latest_onLine hRoot hlat seats F hseats hFault' self hP.1,
      tryHead_lockAbove hTree hRoot hxT
        (fun A' h' => hDom A' (optimistic_growsPayload.trans h')) hlock self⟩
  · refine tryHead_base hTree hRoot hFb hx h0 hlt seats Hn F hHs hseats hFault R hR self ?_ ?_
      hP fun h => hA ⟨h.1.congr optimistic_pool.symm hob.symm hoe.symm,
        hR _ _ hoe.symm hoo.symm h.2⟩
    · unfold joined at hj ⊢
      rw [hort]
      exact hj
    · exact onLine_optimistic hRoot hlocks seats F hseats hFault'
        fun _ => (hP.mono hsub).1

private theorem receive_restartTime (m : Message sp.n) :
    (receive sp A t m).restartTime = A.restartTime := by
  cases m <;> dsimp only [receive] <;> (try split_ifs) <;> rfl

include hTree hRoot hxT hFb hx h0 hlt hHs hseats hFault hFault' hR in
/-- **One AC call carries the base of the optimistic window** at a time of the slot before the
regular confirmation: when the call ends with a full batch and `R`, its confirmation and a fast
lock of the slot are at or above `x`. Either the call starts with them, and keeps them, or its
receive or its own HEAD completes the batch, and the optimistic step that follows confirms. -/
theorem step_base {Ψ : Frame sp.n} (hΦ : Φ = eraseFrame Ψ) (self : Fin sp.n)
    (hj : joined sp A t) (hlocks : LocksOnLine Φ x 0 A)
    (hDom : ∀ A' : State sp.n, GrowsPayload A A' → domain sp A' Φ Φ.tree x)
    (hW : FullBatch Φ (sp.slot t) Hn A ∧ R A →
      Extends Φ x A.latestConfirmed ∧ LockAbove Φ x (sp.slot t) A)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart)
    (hP : PoolAbove Φ x (sp.slot t) seats Hn F ((epbsAC sp).step self A Ψ t c).1.heads) :
    FullBatch Φ (sp.slot t) Hn ((epbsAC sp).step self A Ψ t c).1 ∧
        R ((epbsAC sp).step self A Ψ t c).1 →
      Extends Φ x ((epbsAC sp).step self A Ψ t c).1.latestConfirmed ∧
        LockAbove Φ x (sp.slot t) ((epbsAC sp).step self A Ψ t c).1 := by
  classical
  subst hΦ
  have ht : t ≠ sp.ts (sp.slot t) + 2 * sp.Δ := ne_of_lt hlt
  by_cases hA : FullBatch (eraseFrame Ψ) (sp.slot t) Hn A ∧ R A
  · intro _
    obtain ⟨hlat, hlock⟩ := hW hA
    exact ⟨step_latest_onLine hRoot hlat seats F hseats hFault' self ht c hP.1,
      step_lockAbove hTree hRoot hxT hDom hlock self ht c⟩
  have hE : ¬ (FullBatch (eraseFrame Ψ) (sp.slot t) Hn (eraseState A) ∧ R (eraseState A)) :=
    fun h => hA ⟨FullBatch.erase.mp h.1, hR (eraseState A) A rfl rfl h.2⟩
  have hDomE : ∀ A' : State sp.n, GrowsPayload (eraseState A) A' →
      domain sp A' (eraseFrame Ψ) (eraseFrame Ψ).tree x :=
    fun A' h => hDom A' (growsPayload_iff.mpr ((growsPayload_iff (A := eraseState A)).mp h))
  have hlocksE : LocksOnLine (eraseFrame Ψ) x 0 (eraseState A) :=
    locksOnLine_of_locks_eq (B := eraseState A) (A := A) rfl hlocks
  cases c with
  | tick =>
    revert hP
    change PoolAbove _ x _ seats Hn F (tick sp (eraseState A) (eraseFrame Ψ) t self).1.heads →
      FullBatch _ _ Hn (tick sp (eraseState A) (eraseFrame Ψ) t self).1 ∧
        R (tick sp (eraseState A) (eraseFrame Ψ) t self).1 →
      Extends _ x (tick sp (eraseState A) (eraseFrame Ψ) t self).1.latestConfirmed ∧
        LockAbove _ x (sp.slot t) (tick sp (eraseState A) (eraseFrame Ψ) t self).1
    unfold tick
    dsimp only
    simp only [ht, ↓reduceIte]
    split_ifs
    all_goals first
      | exact fun _ h => absurd h hE
      | exact fun hP => tryHead_base (A := eraseState A) hTree hRoot hFb hx h0 hlt seats Hn F hHs
          hseats hFault R hR self hj hlocksE hP hE
  | proposal =>
    revert hP
    change PoolAbove _ x _ seats Hn F (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.heads →
      FullBatch _ _ Hn (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1 ∧
        R (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1 →
      Extends _ x (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.latestConfirmed ∧
        LockAbove _ x (sp.slot t) (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1
    unfold AC.proposal
    dsimp only
    split
    · exact fun _ h => absurd h hE
    · exact fun _ h => absurd ⟨h.1.congr rfl rfl rfl,
        hR _ (eraseState A) (by exact rfl) (by exact rfl) h.2⟩ hE
  | toFG => exact fun h => absurd h hE
  | message m =>
    exact receive_base hTree hRoot hxT hFb hx h0 hlt seats Hn F hHs hseats hFault hFault' R hR
      self (A := receive sp (eraseState A) t m)
      (by unfold joined at hj ⊢; exact (receive_restartTime m).trans_le hj)
      (locksOnLine_of_locks_eq (receive_locks (A := eraseState A) m).1 hlocksE)
      (fun A' h' => hDomE A' ((receive_growsPayload (A := eraseState A) m).trans h')) hP
  | block B =>
    have hg : GrowsPayload (eraseState A) (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}) := by
      split <;> exact growsPayload_iff.mpr ⟨fun _ h => h, fun _ h => h⟩
    have hj' : joined sp (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}) t := by
      split <;> exact hj
    have hl' : LocksOnLine (eraseFrame Ψ) x 0 (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
        C.root = (eraseBlock B).root then eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}) := by
      split
      · exact hlocksE
      · exact locksOnLine_of_locks_eq (A := eraseState A) rfl hlocksE
    exact receive_base hTree hRoot hxT hFb hx h0 hlt seats Hn F hHs hseats hFault hFault' R hR
      self hj' hl' (fun A' h' => hDomE A' (hg.trans h')) hP
  | restart => exact absurd rfl hc

end Base

end AC

end Consensus.EpbsGoldilocks

end
