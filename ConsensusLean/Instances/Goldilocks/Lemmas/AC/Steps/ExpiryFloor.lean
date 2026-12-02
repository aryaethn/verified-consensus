module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.FastExpiry
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockKeepStep
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation

public section

/-! # Goldilocks AC: every lock lives at least two and at most `k` slots

`LocksWF`: every lock `l` of a set has `l.slot + 2 ≤ l.expiry ≤ l.slot + k`. It holds at every
state an honest node reaches (`locksWF_state`), at a cast's read point
(`castAt_readPoint_locksWF`) and after each call (`locksWF_post`). The lock functions keep
each lock's slot and expiry (`live_locks`, `unlock` and the move-back; a restart keeps the set),
and `add_locks` writes only expiries in `[s + 2, s + k]`: `fastExpiry` (`le_fastExpiry`,
`fastExpiry_le`), or `s + k` for a slow lock and a slow-qualified update's fast lock (B′). So
`LocksWF` is per lock, independent of the frame and the time, and needs no regime. The cap half
gives "live ⇒ recent" (`LocksWF.slot_le_of_live`), the floor half a fresh fast lock's two slots. -/

namespace Consensus.Goldilocks.AC

variable {wm : AC.WriteMode}

variable {FGP : Type} {sp : ACParams}

/-- Every lock of `L` lives at least two slots and at most `k` slots past its slot. -/
def LocksWF (sp : ACParams) (L : Set Lock) : Prop :=
  ∀ l ∈ L, l.slot + 2 ≤ l.expiry ∧ l.expiry ≤ l.slot + sp.k

/-- A vote-permission start has no locks. -/
theorem VoteStart.locksWF {A : ACState sp.n} (h : VoteStart sp.genesisRoot A) :
    LocksWF sp A.locks := by
  obtain ⟨_, rfl⟩ := voteStart_iff.1 h
  intro l hl
  exact (Set.notMem_empty l hl).elim

/-- The floor half: a lock of a well-formed set lives through `slot + 2`. -/
theorem LocksWF.floor {L : Set Lock} (h : LocksWF sp L) {l : Lock} (hl : l ∈ L) :
    l.slot + 2 ≤ l.expiry :=
  (h l hl).1

/-- A recent fast origin is unexpired. This is local lock arithmetic, including at a vote's
read point; it does not depend on the frame or a network regime. -/
theorem LocksWF.liveAt_of_recent {L : Set Lock} (h : LocksWF sp L) {l : Lock}
    (hl : l ∈ L) {t : Time} (hrecent : sp.slot t ≤ l.slot + 2) : l.LiveAt sp t :=
  hrecent.trans (h.floor hl)

/-- Recent fast candidates can be read directly from stored locks without an expiry comparison.
The in-frame lookup, viable projection and recent-origin bound remain necessary. -/
theorem LocksWF.mem_toFGCandidates_iff {A : ACState sp.n} (h : LocksWF sp A.locks)
    {Φ : Frm sp.n FGP} {t : Time} {B : Blk sp.n FGP} :
    B ∈ toFGCandidates sp A Φ t ↔ B ∈ Φ.viableTree Φ.tree ∧
      ∃ l ∈ A.locks, ∃ X ∈ Φ.tree, X.root = l.block ∧
        (Φ.viableAncestor X).root = B.root ∧ l.fast = true ∧ sp.slot t ≤ l.slot + 2 := by
  constructor
  · rintro ⟨hv, _, ⟨l, hl, X, hX, hr, _, rfl⟩, hp, hf, hs⟩
    exact ⟨hv, l, hl, X, hX, hr, hp, hf, hs⟩
  · rintro ⟨hv, l, hl, X, hX, hr, hp, hf, hs⟩
    exact ⟨hv, {l with block := (Φ.viableAncestor X).root},
      ⟨l, hl, X, hX, hr, h.liveAt_of_recent hl hs, rfl⟩, hp, hf, hs⟩

/-- The cap half: a lock of a well-formed set expires by `slot + k`. -/
theorem LocksWF.cap {L : Set Lock} (h : LocksWF sp L) {l : Lock} (hl : l ∈ L) :
    l.expiry ≤ l.slot + sp.k :=
  (h l hl).2

/-- `live_locks` keeps `LocksWF`: a live lock keeps its source's slot and expiry. -/
theorem LocksWF.liveLocks {L : Set Lock} (h : LocksWF sp L) (Φ : Frm sp.n FGP) (t : Time) :
    LocksWF sp (AC.liveLocks sp L Φ t) := by
  rintro _ ⟨l, hl, -, -, -, -, rfl⟩
  exact h l hl

/-- **Live ⇒ recent.** A live lock of a well-formed set has `slot(t) ≤ l.slot + k`. -/
theorem LocksWF.slot_le_of_live {L : Set Lock} (h : LocksWF sp L) {Φ : Frm sp.n FGP}
    {t : Time} {l : Lock} (hl : l ∈ AC.liveLocks sp L Φ t) : sp.slot t ≤ l.slot + sp.k := by
  obtain ⟨l₀, hl₀, -, -, -, hlive, rfl⟩ := hl
  exact hlive.trans (h.cap hl₀)

/-- `mem_liveLockBlocks` with the slow-window bound: in a well-formed set, the stored lock of a
live lock block has `slot(t) ≤ l.slot + k` (the cap). -/
theorem mem_liveLockBlocks_of_wf {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {L : Set Lock}
    (h : LocksWF sp L) {t : Time} {B : Blk sp.n FGP} (hB : B ∈ liveLockBlocks sp L Φ t) :
    ∃ l ∈ L, ∃ B₀ ∈ Φ.tree, B₀.root = l.block ∧ sp.slot t ≤ l.slot + sp.k ∧
      B = Φ.viableAncestor B₀ := by
  obtain ⟨l, hl, B₀, hB₀, hBr, hlive, rfl⟩ := mem_liveLockBlocks hΦ hB
  exact ⟨l, hl, B₀, hB₀, hBr, hlive.trans (h.cap hl), rfl⟩

/-- `unlock` keeps `LocksWF`: a moved lock keeps its slot and expiry. -/
theorem LocksWF.unlock {L : Set Lock} (h : LocksWF sp L) (Φ : Frm sp.n FGP) (t : Time) (s : Int)
    (V : View sp.n) : LocksWF sp (AC.unlock sp L Φ t s V) := by
  rintro _ ⟨l, hl, -, -, -, rfl⟩
  have := h.liveLocks Φ t l hl
  split_ifs <;> exact this

/-- Locks related by the unlock relation keep `LocksWF`: a moved lock keeps its slot and expiry. -/
theorem LocksWF.unlockRel {L L' : Set Lock} (h : LocksWF sp L) {Φ : Frm sp.n FGP} {t : Time}
    {s : Int} {V : View sp.n} (hL : UnlockRel sp L Φ t s V L') : LocksWF sp L' := by
  intro l' hl'
  obtain ⟨l, hl, -, -, -, -, hs, -, he, -, -⟩ := hL l' hl'
  rw [hs, he]
  exact h l hl

/-- `add_locks` keeps `LocksWF` when every new lock of slot `s` has an expiry in
`[s + 2, s + k]`. -/
theorem LocksWF.addLocks {L : Set Lock} (h : LocksWF sp L) (Φ : Frm sp.n FGP) (t : Time)
    (s : Nat) {N : Set (Nat × Bool × Nat)} (hN : ∀ p ∈ N, s + 2 ≤ p.2.2 ∧ p.2.2 ≤ s + sp.k) :
    LocksWF sp (AC.addLocks sp L Φ t s N) := by
  refine LocksWF.liveLocks (fun l hl => ?_) Φ t
  rcases hl with hl | ⟨p, hp, rfl⟩
  · exact h l hl
  · exact hN p hp

/-- The optimistic confirmation keeps `LocksWF` (its lock has expiry `fastExpiry`). -/
theorem LocksWF.optimisticConfirmation {A : ACState sp.n} (h : LocksWF sp A.locks)
    (Φ : Frm sp.n FGP) (t : Time) : LocksWF sp (AC.optimisticConfirmation sp A Φ t).locks := by
  cases hsel : optimisticSelect sp A Φ t with
  | none => rwa [optimisticConfirmation_locks_of_none hsel]
  | some B =>
    rw [optimisticConfirmation_locks_of_some hsel]
    refine h.addLocks Φ t _ fun p hp => ?_
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨le_fastExpiry sp _ Φ t _ (fun l hl => h.cap hl) le_rfl,
      fastExpiry_le sp _ Φ t _⟩

/-- The confirmation update at the write mode `wm` keeps `LocksWF`: its fast lock on `D` has
expiry `s + k` when the path has a slow-test block (B′) and `fastExpiry` otherwise, its slow
lock `s + k`. -/
theorem LocksWF.updateConfirmationM {A : ACState sp.n} (h : LocksWF sp A.locks)
    (Φ : Frm sp.n FGP) (t : Time) (s : Nat) (hs : s ≤ sp.slot t) :
    LocksWF sp (AC.updateConfirmationM sp wm A Φ t s).locks := by
  have hk := sp.two_le_k
  rcases hC : getConfirmation sp A Φ s with _ | C
  · rw [updateConfirmationM_locks_of_none hC]
    exact h
  · rw [updateConfirmationM_locks_of_some hC]
    refine h.addLocks Φ t s fun p hp => ?_
    rcases mem_newLocksM.1 hp with ⟨-, B, -, rfl⟩ | ⟨B, -, rfl⟩
    · exact ⟨le_fastExpiry sp _ Φ t s (fun l hl => h.cap hl) hs, fastExpiry_le sp _ Φ t s⟩
    · dsimp only; omega

/-- `try_vote` with the unlock given keeps `LocksWF`, in its post-state and in its emissions' read
points. -/
theorem LocksWF.tryVoteWith
    {L : Set Lock} {A : ACState sp.n} (h : LocksWF sp A.locks) (x : Fin sp.n)
    (Φ : Frm sp.n FGP) (t : Time)
    (hL : UnlockRel sp A.locks Φ t ((sp.slot t : Int) - 1) (mergedVoteView sp A Φ (sp.slot t)) L) :
    LocksWF sp (AC.tryVoteWithM sp wm x L A Φ t).1.locks ∧
      ∀ e ∈ (AC.tryVoteWithM sp wm x L A Φ t).2, LocksWF sp e.readPoint.locks := by
  have hu : LocksWF sp (if 0 < sp.slot t then L else A.locks) := by
    split_ifs
    · exact h.unlockRel hL
    · exact h
  refine ⟨?_, fun e he => by rw [tryVote_readPoint_locks_eqWith he]; exact hu⟩
  unfold AC.tryVoteWithM AC.tryVoteWith
  dsimp only
  split_ifs <;> first
    | exact h
    | exact h.unlockRel hL
    | (apply LocksWF.optimisticConfirmation; rw [admitVote_locks_eq]; exact h.unlockRel hL)
    | (apply LocksWF.optimisticConfirmation; rw [admitVote_locks_eq]; exact h)

/-- **One AC call with the unlock given keeps `LocksWF`**, in its post-state and in every
emission's read point (a well-formed frame and `t ≥ 0` for the restart). -/
theorem LocksWF.stepWith
    {L : Set Lock} {A : ACState sp.n} (h : LocksWF sp A.locks)
    (x : Fin sp.n) {Φ : Frm sp.n FGP} {t : Time} (hΦ : FrameOK Φ) (ht : 0 ≤ t)
    (c : (goldilocksAC sp FGP).Call)
    (hL : UnlockRel sp (callInputM sp wm A Φ t c).locks Φ t ((sp.slot t : Int) - 1)
      (callViewM sp wm A Φ t c) L) :
    LocksWF sp (stepWithM sp wm x L A Φ t c).1.locks ∧
      ∀ e ∈ (stepWithM sp wm x L A Φ t c).2, LocksWF sp e.readPoint.locks := by
  have hopt : ∀ {A' : ACState sp.n}, A'.locks = A.locks →
      LocksWF sp (AC.optimisticConfirmation sp A' Φ t).locks := fun hA =>
    LocksWF.optimisticConfirmation (hA ▸ h) Φ t
  cases c with
  | tick =>
    change LocksWF sp (acOnTickWithM sp wm x L A Φ t).1.locks ∧
      ∀ e ∈ (acOnTickWithM sp wm x L A Φ t).2, LocksWF sp e.readPoint.locks
    have hv := h.tryVoteWith (wm := wm) x Φ t hL
    unfold acOnTickWithM
    dsimp only
    split_ifs <;> simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, and_true] <;>
      first
      | exact ⟨hv.1.updateConfirmationM Φ t _ (Nat.sub_le _ _), hv.2⟩
      | exact hv
      | exact h.updateConfirmationM Φ t _ (Nat.sub_le _ _)
      | exact h
  | proposal =>
    exact ⟨h, fun e he => by simp at he⟩
  | toFG =>
    refine ⟨?_, fun e he => by simp at he⟩
    change LocksWF sp (acToFG sp A Φ t).1.locks
    rw [acToFG_locks_eq]
    exact h
  | message v =>
    exact (hopt (admitVote_locks_eq A t v)).tryVoteWith (wm := wm) x Φ t hL
  | block B =>
    exact (hopt (blockReceipt_locks A t B)).tryVoteWith (wm := wm) x Φ t hL
  | restart =>
    obtain ⟨he, hl, -⟩ := (restart_state sp) FGP x A Φ t hΦ ht
    change LocksWF sp (acRestart sp x A Φ t).1.locks ∧
      ∀ e ∈ (acRestart sp x A Φ t).2, LocksWF sp e.readPoint.locks
    refine ⟨?_, fun e he' => ?_⟩
    · rw [hl]; exact h
    · rw [he] at he'; simp at he'

/-! ## Over an AC trace -/

variable {H : Set (Fin sp.n)} {U : Set (Blk sp.n FGP)}
  {tr : GTrace sp FGP}

/-- `locksWF_state` with the unlock given. -/
theorem locksWF_stateU
    {ini} {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) (i : Nat) : LocksWF sp (tr.state y i).locks := by
  induction i with
  | zero =>
    rw [Trace.state, hr.init y hy]
    exact VoteStart.locksWF (hini y)
  | succ i ih =>
    rw [Trace.state]
    split
    · next hc =>
      obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.mp hc.2
      have hcall : tr.CallAt y i ℓ := ⟨hc.1, hℓ⟩
      have hx := hr.exec i ℓ hℓ (hc.1 ▸ hy)
      rw [hc.1] at hx
      have hΦ := (frameIn_of_callAtU hr hy hcall).1
      have := (ih.stepWith y hΦ (hr.time_nonneg i) ℓ.call (hr.lawfulAt hy hcall hΦ)).1
      rw [hx] at this
      exact this
    · exact ih

/-- **`LocksWF` at every honest state** of an AC trace. -/
theorem locksWF_state {ini} (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) (i : Nat) : LocksWF sp (tr.state y i).locks :=
  locksWF_stateU (hr := hr.toU) hini (y := y) (hy := hy) (i := i)

/-- `castAt_readPoint_locksWF` with the unlock given. -/
theorem castAt_readPoint_locksWFU
    {ini} {u : Nat → Set Lock} (hr : ACLocalRunU wm u H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
      {ℓ : ACLabel (goldilocksAC sp FGP)}
    {e : Em sp FGP} (hc : CastAt tr y i ℓ e) : LocksWF sp e.readPoint.locks := by
  obtain ⟨hc, he⟩ := hc
  have hx := hr.exec i ℓ hc.2 (hc.1 ▸ hy)
  rw [hc.1] at hx
  have hΦ := (frameIn_of_callAtU hr hy hc).1
  have := ((locksWF_stateU hr hini hy i).stepWith y hΦ (hr.time_nonneg i) ℓ.call
    (hr.lawfulAt hy hc hΦ)).2
  rw [hx] at this
  exact this e he

/-- **`LocksWF` at the read point of an honest cast.** -/
theorem castAt_readPoint_locksWF {ini} (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y))
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {e : Em sp FGP} (hc : CastAt tr y i ℓ e) : LocksWF sp e.readPoint.locks :=
  castAt_readPoint_locksWFU (hr := hr.toU) hini (y := y) (hy := hy)
    (i := i) (ℓ := ℓ) (e := e) (hc := hc)

end Consensus.Goldilocks.AC

end
