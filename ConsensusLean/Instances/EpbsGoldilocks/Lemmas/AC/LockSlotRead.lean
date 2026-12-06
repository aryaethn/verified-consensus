module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OutboxShape
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposalInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects

/-! # Lock slots at the proposer's read

The A1.1 proposer reads its AC state at the proposal duty (`proposalRead`): after the clock,
the slot-start tick, and the recording of the outbox it carried into the tick. Before slot `s + 1`
starts, pooled HEADs and the voting guard stay at slots at most `s`; the carried outbox holds only
AC data whose HEADs are at most the guard. Recording it at `ts(s+1)` finds no slot-`s + 1` HEAD
to select and no slot-`s + 1` beacon to vote on, so it changes neither the held blocks nor the
locks, and the lock-slot bound of the cut holds at the read. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- Every pooled HEAD has slot at most `c`. -/
def HeadsLe {n : Nat} (c : Nat) (A : State n) : Prop := ∀ e ∈ A.heads, e.1.slot ≤ c

theorem headsLe_iff {n : Nat} {c : Nat} {A : State n} :
    HeadsLe c A ↔ ∀ e ∈ A.heads, e.1.slot ≤ c := Iff.rfl

private theorem optimistic_heads' (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (optimistic sp A Φ t).heads = A.heads ∧ (optimistic sp A Φ t).voted = A.voted := by
  classical
  unfold optimistic record
  dsimp only
  constructor <;> (split <;> split_ifs <;> rfl)

private theorem receive_voted' (A : State sp.n) (t : Time) (m : Message sp.n) :
    (receive sp A t m).voted = A.voted := by
  cases m <;> dsimp only [receive] <;> (try split_ifs) <;> rfl

private theorem mem_pool_receive {α : Type} {pool : Pool sp.n α} {t : Time}
    {f : Ballot sp.n α → Prop} {v : Ballot sp.n α} {e : Ballot sp.n α × Time}
    (he : e ∈ pool.receive sp t f v) : e = (v, t) ∨ e ∈ pool := by
  unfold Pool.receive at he
  dsimp only at he
  split_ifs at he
  · exact List.mem_cons.mp he
  · exact Or.inr he

/-- Receipt keeps the bound when a received HEAD is at most `c` or the clock's slot is. -/
theorem headsLe_receive {c : Nat} {A : State sp.n} (h : HeadsLe c A) (t : Time) (m : Message sp.n)
    (hm : ∀ v, m = .head v → v.slot ≤ c ∨ sp.slot t ≤ c) : HeadsLe c (receive sp A t m) := by
  cases m with
  | head a =>
    intro e he
    simp only [receive, Pool.receive] at he
    split at he
    · rename_i htest
      rcases List.mem_cons.mp he with rfl | he
      · rcases hm a rfl with h' | h'
        · exact h'
        · exact htest.2.1.trans h'
      · exact h e he
    · exact h e he
  | ptc _ => exact h
  | envelope _ => dsimp only [receive]; split <;> exact h
  | observation _ => dsimp only [receive]; split <;> exact h
  | bid _ => dsimp only [receive]; split <;> exact h

/-- A HEAD attempt adds at most its own ballot of the clock's slot and moves the guard only to
that slot. -/
theorem tryHead_heads_voted (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (∀ e ∈ (tryHead sp A Φ t i).1.heads, e ∈ A.heads ∨ e.1.slot = sp.slot t) ∧
      ((tryHead sp A Φ t i).1.voted = A.voted ∨
        (tryHead sp A Φ t i).1.voted = (sp.slot t : Int)) := by
  classical
  unfold tryHead
  dsimp -zeta only
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.heads = A.heads ∧ U.voted = A.voted := by
    constructor
    · rw [← show (walk sp A Φ t false).1.heads = A.heads from rfl, hw]
    · rw [← show (walk sp A Φ t false).1.voted = A.voted from rfl, hw]
  extract_lets s deadline B observed sampled ready U₁ x₀ emptyOk x₁ x b U₂ v
  split
  · exact ⟨fun _ he => Or.inl he, Or.inl rfl⟩
  split
  · exact ⟨fun _ he => Or.inl he, Or.inl rfl⟩
  split
  · exact ⟨fun _ he => Or.inl (hU.1 ▸ he), Or.inr rfl⟩
  refine ⟨fun e he => ?_, ?_⟩
  · rw [(optimistic_heads' _ _ _).1] at he
    simp only [receive, v] at he
    rcases mem_pool_receive he with rfl | he
    · exact Or.inr rfl
    · exact Or.inl (hU.1 ▸ he)
  · rw [(optimistic_heads' _ _ _).2, receive_voted']
    exact Or.inr rfl

/-- An AC tick at a time of slot at most `c` keeps pooled HEADs and the guard at most `c`. -/
theorem tick_heads_voted {c : Nat} (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (hct : sp.slot t ≤ c) (h : HeadsLe c A) (hv : A.voted ≤ c) :
    HeadsLe c (tick sp A Φ t i).1 ∧ (tick sp A Φ t i).1.voted ≤ c := by
  have try_ok : HeadsLe c (tryHead sp A Φ t i).1 ∧ (tryHead sp A Φ t i).1.voted ≤ c := by
    obtain ⟨hh, hvv⟩ := tryHead_heads_voted A Φ t i
    refine ⟨fun e he => ?_, ?_⟩
    · rcases hh e he with he | he
      · exact h e he
      · exact he ▸ hct
    · rcases hvv with hvv | hvv <;> rw [hvv]
      · exact hv
      · exact_mod_cast hct
  unfold tick
  dsimp only
  split
  · exact ⟨h, hv⟩
  split
  · exact try_ok
  split
  · have hU : HeadsLe c (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) ∧
        (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)).voted ≤ c := by
      split
      · exact ⟨h, hv⟩
      · unfold regular record
        dsimp only
        split <;> (try split_ifs) <;> exact ⟨h, hv⟩
    generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hU
    split
    · exact ⟨fun e he => hU.1 e he, hU.2⟩
    · exact hU
  · exact ⟨h, hv⟩

/-- **Every AC call at a time of slot at most `c` keeps pooled HEADs and the guard at most
`c`.** -/
theorem step_heads_voted {c : Nat} (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (hct : sp.slot t ≤ c) (h : HeadsLe c A) (hv : A.voted ≤ c) (call : (epbsAC sp).Call) :
    HeadsLe c ((epbsAC sp).step i A Φ t call).1 ∧ ((epbsAC sp).step i A Φ t call).1.voted ≤ c := by
  have hE : HeadsLe c (eraseState A) := h
  have hvE : (eraseState A).voted ≤ c := hv
  have msg (U : State sp.n) (hU : HeadsLe c U) (hvU : U.voted ≤ c) :
      HeadsLe c (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i).1 ∧
        (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i).1.voted ≤ c := by
    obtain ⟨hh, hvv⟩ := tryHead_heads_voted (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i
    rw [(optimistic_heads' _ _ _).1] at hh
    rw [(optimistic_heads' _ _ _).2] at hvv
    refine ⟨fun e he => ?_, ?_⟩
    · rcases hh e he with he | he
      · exact hU e he
      · exact he ▸ hct
    · rcases hvv with hvv | hvv <;> rw [hvv]
      · exact hvU
      · exact_mod_cast hct
  cases call with
  | tick => exact tick_heads_voted _ _ t i hct hE hvE
  | proposal =>
    change HeadsLe c (proposal sp (eraseState A) (eraseFrame Φ) t).1 ∧
      (proposal sp (eraseState A) (eraseFrame Φ) t).1.voted ≤ c
    unfold proposal
    dsimp only
    split
    · exact ⟨hE, hvE⟩
    · exact ⟨hE, hvE⟩
  | toFG => exact ⟨hE, hvE⟩
  | message m =>
    exact msg _ (headsLe_receive hE t m fun _ _ => Or.inr hct) ((receive_voted' _ _ _).trans_le hvE)
  | block B =>
    refine msg _ ?_ ?_
    · split
      · exact hE
      · exact hE
    · split
      · exact hvE
      · exact hvE
  | restart => exact ⟨fun _ he => (by cases he), hvE⟩

/-- A restart empties the pool and keeps the guard. -/
theorem restart_heads_voted {c : Nat} (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (hv : A.voted ≤ c) :
    HeadsLe c ((epbsAC sp).step i A Φ t .restart).1 ∧
      ((epbsAC sp).step i A Φ t .restart).1.voted ≤ c :=
  ⟨fun _ he => (by cases he), hv⟩

/-- A node AC call at a time of slot at most `c` keeps pooled HEADs and the guard at most `c`. -/
theorem acCall_heads_voted {c : Nat} (nd : Goldilocks.NodeState (epbsAC sp)) (self : Fin sp.n)
    {t : Time} (hct : sp.slot t ≤ c) (h : HeadsLe c nd.ac) (hv : nd.ac.voted ≤ c)
    (call : (epbsAC sp).Call) :
    HeadsLe c (Goldilocks.Node.acCall self nd t call).1.ac ∧
      (Goldilocks.Node.acCall self nd t call).1.ac.voted ≤ c :=
  step_heads_voted _ _ _ _ hct h hv call

/-- A node block call at a time of slot at most `c` keeps pooled HEADs and the guard. -/
theorem onBlock_heads_voted {c : Nat} (nd : Goldilocks.NodeState (epbsAC sp)) (self : Fin sp.n)
    {t : Time} (hct : sp.slot t ≤ c) (h : HeadsLe c nd.ac) (hv : nd.ac.voted ≤ c)
    (B : Beacon sp.n) :
    HeadsLe c (Goldilocks.Node.onBlock self nd t B).1.ac ∧
      (Goldilocks.Node.onBlock self nd t B).1.ac.voted ≤ c := by
  unfold Goldilocks.Node.onBlock
  split
  · exact ⟨h, hv⟩
  split
  · exact ⟨h, hv⟩
  · rename_i fg' _
    exact acCall_heads_voted {nd with fg := fg'} self hct h hv _

/-- Without pooled HEADs of the clock's slot, optimism selects nothing. -/
theorem select_none_of_headsLe {c : Nat} {A : State sp.n} (h : HeadsLe c A) {t : Time}
    (hct : c < sp.slot t) (hcs : 0 < sp.committeeSize) (Φ : Frame sp.n) {joined : Prop}
    {veto : Node → Prop} :
    Confirmation.optimisticSelect sp Φ t joined veto (A.headView Φ (sp.slot t) ⊤) = none := by
  classical
  unfold Confirmation.optimisticSelect Confirmation.deepest
  dsimp only
  split
  · split
    · rename_i hx
      exfalso
      obtain ⟨x, ⟨-, -, hx⟩, -⟩ := hx
      let D := A.headView Φ (sp.slot t) ⊤
      have hz : (Confirmation.actual Φ { D with held := D.support } x).card = 0 := by
        rw [Finset.card_eq_zero]
        apply Finset.image_eq_empty.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro v hv
        exfalso
        have hv := (Finset.mem_filter.mp hv).1
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at hv
        obtain ⟨⟨w, u⟩, ⟨hwu, hs, -⟩, rfl⟩ := hv
        have := h _ hwu
        dsimp only at hs this
        omega
      rw [hz] at hx
      omega
    · rfl
  · rfl

/-- **An AC message at a slot start changes neither the held blocks nor the locks** when no
pooled or received HEAD is of the new slot: optimism selects nothing and no beacon of the new
slot invites an early HEAD. Pooled HEADs stay at most `s`. -/
theorem onMessage_slotStart {s : Nat} {nd : Goldilocks.NodeState (epbsAC sp)} (hn : NodeChain nd)
    (h : LockSlot s nd) (hH : HeadsLe s nd.ac) (self : Fin sp.n) {t : Time}
    (hts : t = sp.ts (sp.slot t)) (hslot : sp.slot t = s + 1) (hcs : 0 < sp.committeeSize)
    (m : Message sp.n) (hm : ∀ v, m = .head v → v.slot ≤ s) :
    LockSlot s (Goldilocks.Node.onMessage self nd t m).1 ∧
      HeadsLe s (Goldilocks.Node.onMessage self nd t m).1.ac := by
  obtain ⟨hr, -, -, -⟩ := nodeChain_iff.mp hn
  let Φ := eraseFrame (Goldilocks.Node.frame nd)
  let R := receive sp (eraseState nd.ac) t m
  have hR : HeadsLe s R :=
    headsLe_receive (A := eraseState nd.ac) hH t m fun v hv => Or.inl (hm v hv)
  have hsel : Confirmation.optimisticSelect sp Φ t (joined sp R t) (veto sp R Φ t)
      (R.headView Φ (sp.slot t) ⊤) = none :=
    select_none_of_headsLe hR (by omega) hcs Φ
  obtain ⟨T, hT⟩ := optimistic_of_select_none sp R Φ t hsel
  have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
  have hlt : t < sp.ts (sp.slot t) + sp.Δ := by
    rw [← hts]; exact lt_add_of_pos_right _ hΔ
  have hno : ∀ B ∈ Φ.tree, B.slot ≠ sp.slot t := by
    rintro _ ⟨X, hX, rfl⟩ he
    have := (lockSlot_iff.mp h).1 X hX.1
    change X.slot = sp.slot t at he
    omega
  have hstep : (Goldilocks.Node.onMessage self nd t m).1.ac = {R with tallies := T} := by
    change (tryHead sp (optimistic sp R Φ t) Φ t self).1 = _
    rw [hT, tryHead_idle sp _ Φ t self (erase_F_mem hr) hlt hno]
  have hlocks : (Goldilocks.Node.onMessage self nd t m).1.ac.locks = nd.ac.locks := by
    rw [hstep]; exact (receive_locks (A := eraseState nd.ac) (t := t) m).1
  refine ⟨lockSlot_keep h rfl hlocks, ?_⟩
  rw [hstep]
  exact hR

/-- The AC tick at the first instant of a slot does nothing. -/
theorem tick_slotStart (A : State sp.n) (Φ : Frame sp.n) {t : Time} (self : Fin sp.n)
    (ht : t = sp.ts (sp.slot t)) : tick sp A Φ t self = (A, []) := by
  have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
  have h1 : ¬ t = sp.ts (sp.slot t) + sp.Δ := fun h =>
    absurd (ht.symm.trans h) (ne_of_lt (lt_add_of_pos_right _ hΔ))
  have h2 : ¬ t = sp.ts (sp.slot t) + 2 * sp.Δ := fun h =>
    absurd (ht.symm.trans h) (ne_of_lt (lt_add_of_pos_right _ (Int.mul_pos (by decide) hΔ)))
  unfold tick
  simp only [h1, h2, ↓reduceIte]
  split <;> rfl

end AC

namespace Family

open Model Wire

variable {ep : EpbsParams} {p : Public}

/-- The lock-slot bound with pooled HEADs and the voting guard at most `c`. -/
def LockSlotHV (c : Nat) (L : Local ep p) : Prop :=
  AC.LockSlot (sp := params L) c L.node ∧ AC.HeadsLe c L.node.ac ∧ L.node.ac.voted ≤ c

theorem lockSlotHV_iff {c : Nat} {L : Local ep p} : LockSlotHV c L ↔
    AC.LockSlot (sp := params L) c L.node ∧ AC.HeadsLe c L.node.ac ∧ L.node.ac.voted ≤ c :=
  Iff.rfl

/-- **The extended bound lifts while the clock stays before the start of slot `c + 1`.** -/
theorem lockSlotHV_lift (ok : Object p.n → Prop) (c : Nat) :
    NodeLiftOn (ep := ep) (p := p) ok (fun t => t < 4 * p.ΔAC * (c + 1 : Nat)) (LockSlotHV c) := by
  have H := lockSlot_lift (ep := ep) (p := p) ok c
  refine ⟨fun k own => ⟨H.init k own, fun _ he => (by cases he), by
      change (-1 : Int) ≤ c; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L U hn hs hq hk hn'
    exact ⟨H.frame L U hn hs hq.1 hk hn', by rw [hn']; exact hq.2⟩
  · rintro L U hn hs hq hk hf ⟨tal, dec, rcp, inp, blk, ha⟩
    refine ⟨H.keep L U hn hs hq.1 hk hf ⟨tal, dec, rcp, inp, blk, ha⟩, ?_, ?_⟩
    · intro e he; rw [ha] at he; exact hq.2.1 e he
    · rw [ha]; exact hq.2.2
  · intro L m hn hs hq hG hc
    exact ⟨H.message L m hn hs hq.1 hG hc, AC.acCall_heads_voted L.node L.key (slot_le_of_lt L hG)
      hq.2.1 hq.2.2 _⟩
  · intro L B hn hs hq hG hbind
    exact ⟨H.block L B hn hs hq.1 hG hbind, AC.onBlock_heads_voted L.node L.key
      (slot_le_of_lt L hG) hq.2.1 hq.2.2 B⟩
  · intro L a hn hs hq hG
    exact ⟨H.attestation L a hn hs hq.1 hG, hq.2⟩
  · intro L t hn hs hq hG
    exact ⟨H.tick L t hn hs hq.1 hG, AC.acCall_heads_voted L.node L.key (slot_le_of_lt L hG)
      hq.2.1 hq.2.2 _⟩
  · intro L k t hn hs hq
    exact ⟨H.restart L k t hn hs hq.1, AC.restart_heads_voted (sp := params L) L.node.ac
      (Goldilocks.Node.frame L.node) t k hq.2.2⟩

/-- The state facts that recording at a slot start keeps. -/
private def ReadInv (s : Nat) (t : Time) (L : Local ep p) : Prop :=
  AC.LockSlot (sp := params L) s L.node ∧ AC.NodeChain (sp := params L) L.node ∧
    AC.HeadsLe s L.node.ac ∧ L.time = t ∧ L.atTick = true

/-- The first instant of slot `s + 1` is in slot `s + 1`. -/
theorem slot_slotStart (L : Local ep p) (s : Nat) :
    (params L).slot (4 * p.ΔAC * (s + 1 : Nat)) = s + 1 := by
  refine le_antisymm (slot_le_of_lt L ?_) ?_
  · have h4 : (0 : Int) < 4 * p.ΔAC := Int.mul_pos (by decide) p.ΔAC_pos
    exact Int.mul_lt_mul_of_pos_left (by push_cast; omega) h4
  · refine Nat.le_findGreatest ?_ (le_refl _)
    have h4 : (1 : Int) ≤ 4 * p.ΔAC :=
      (Int.add_one_le_iff.mpr p.ΔAC_pos).trans (le_mul_of_one_le_left p.ΔAC_pos.le (by decide))
    have hs : ((s + 1 : Nat) : Int) ≤ 4 * p.ΔAC * (s + 1 : Nat) :=
      le_mul_of_one_le_left (by positivity) h4
    exact_mod_cast (Int.toNat_le_toNat hs).trans_eq' (by simp)

private theorem ReadInv.frame {s : Nat} {t : Time} {L U : Local ep p} (h : ReadInv s t L)
    (_hk : U.key = L.key) (hn : U.node = L.node) (ht : U.time = L.time)
    (ha : U.atTick = L.atTick) : ReadInv s t U := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ht.trans h4, ha.trans h5⟩
  · rw [hn]; exact h1
  · rw [hn]; exact h2
  · rw [hn]; exact h3

private theorem committee_pos (L : Local ep p) : 0 < (params L).committeeSize := by
  change 0 < min p.n ep.headSeats
  exact lt_min (Nat.zero_lt_of_lt L.key.isLt) ep.headSeats_pos

private theorem ReadInv.message {s : Nat} {t : Time} {L : Local ep p} (h : ReadInv s t L)
    (hts : t = (params L).ts ((params L).slot t)) (hslot : (params L).slot t = s + 1)
    (m : Message p.n) (hm : ∀ v, m = .head v → v.slot ≤ s) :
    ReadInv s t (transition L (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  subst h4
  obtain ⟨hl, hh⟩ := AC.onMessage_slotStart h2 h1 h3 L.key hts hslot (committee_pos L) m hm
  exact ⟨hl, AC.nodeChain_acCall h2 _ _ _, hh, rfl, h5⟩

private theorem ReadInv.publish {s : Nat} {t : Time} {L : Local ep p} (h : ReadInv s t L)
    (hts : t = (params L).ts ((params L).slot t)) (hslot : (params L).slot t = s + 1)
    (m : Message p.n) (hm : ∀ v, m = .head v → v.slot ≤ s) (origin : Option (Object p.n)) :
    ReadInv s t (Family.publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) :=
  (h.message hts hslot m hm).frame rfl rfl rfl rfl

private theorem release_fields (L : Local ep p) :
    (Family.release L).key = L.key ∧ (Family.release L).node = L.node ∧
      (Family.release L).time = L.time ∧ (Family.release L).atTick = L.atTick := by
  unfold Family.release
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem ReadInv.ingest {s : Nat} {t : Time} {L : Local ep p} (h : ReadInv s t L)
    (hts : t = (params L).ts ((params L).slot t)) (hslot : (params L).slot t = s + 1)
    {o : Object p.n} {m : Message p.n} (ho : o.msg = .data (.ac m))
    (hm : ∀ v, m = .head v → v.slot ≤ s) (ds : List (Item p.n × Nat)) :
    ReadInv s t (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h.frame rfl rfl rfl rfl
  dsimp only
  simp only [ho]
  split
  · exact (h.frame (U := { L with
      seen := o :: L.seen
      relay := if (∀ x, m ≠ Message.observation x) then o :: L.relay else L.relay })
      rfl rfl rfl rfl).publish hts hslot m hm (some o)
  · exact h.frame rfl rfl rfl rfl

private theorem ReadInv.recordOwn {s : Nat} {t : Time} {L : Local ep p} (h : ReadInv s t L)
    (hts : t = (params L).ts ((params L).slot t)) (hslot : (params L).slot t = s + 1)
    {o : Object p.n} {m : Message p.n} (ho : o.msg = .data (.ac m))
    (hm : ∀ v, m = .head v → v.slot ≤ s) (ds : List (Item p.n × Nat)) :
    ReadInv s t (Family.recordOwn L o ds) := by
  have hN : ReadInv s t (Family.noteProposals L [o] ds) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨AC.lockSlot_keep h1 rfl rfl, AC.nodeChain_keep h2 rfl rfl, h3, h4, h5⟩
  have hI := hN.ingest hts hslot ho hm ds
  have hR : ReadInv s t (Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)) := by
    obtain ⟨k, n, tm, a⟩ := release_fields (Family.ingest (Family.noteProposals L [o] ds) o ds)
    exact hI.frame k n tm a
  have h0 : L.atTick = true := h.2.2.2.2
  let S := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hU : Family.retry (if L.atTick then 0 else S.pending.length) S = S := by
    simp only [h0, ↓reduceIte]
    rfl
  unfold Family.recordOwn
  dsimp only
  rw [hU]
  split
  · split
    · exact (hR.publish hts hslot _ (fun _ hv => by cases hv) none)
    · exact hR
  · exact hR

/-- Recording an own forwarding wrapper keeps the read facts: admission skips the wrapper. -/
private theorem ReadInv.recordOwn_fwd {s : Nat} {t : Time} {L : Local ep p} (h : ReadInv s t L)
    {o : Object p.n} (hw : Forwarding o) (ds : List (Item p.n × Nat)) :
    ReadInv s t (Family.recordOwn L o ds) := by
  have hN : ReadInv s t (Family.noteProposals L [o] ds) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨AC.lockSlot_keep h1 rfl rfl, AC.nodeChain_keep h2 rfl rfl, h3, h4, h5⟩
  have hI : Family.ingest (Family.noteProposals L [o] ds) o ds = Family.noteProposals L [o] ds := by
    unfold Family.ingest; exact ite_eq_left hw
  have hR : ReadInv s t (Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)) := by
    obtain ⟨k, n, tm, a⟩ := release_fields (Family.ingest (Family.noteProposals L [o] ds) o ds)
    rw [hI] at k n tm a ⊢
    exact hN.frame k n tm a
  have h0 : L.atTick = true := h.2.2.2.2
  let S := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hU : Family.retry (if L.atTick then 0 else S.pending.length) S = S := by
    simp only [h0, ↓reduceIte]
    rfl
  unfold Family.recordOwn
  dsimp only
  rw [hU]
  split
  · rename_i e he
    obtain ⟨_, hf | ⟨_, hf⟩⟩ := hw <;> rw [hf] at he <;> cases he
  · exact hR

/-- Released objects are among the candidates. -/
private theorem mem_releaseAll {pub : Model.Public} {Out : Type} {P : Model.Protocol pub Out}
    {hash : P.Item → Nat} {k : Model.Key pub} {nd : Model.Node P} {cs : List P.Object}
    {o : P.Object}
    (ho : o ∈ (Model.releaseAll P hash k nd cs).2) : o ∈ cs := by
  induction cs generalizing nd with
  | nil => cases ho
  | cons c cs ih =>
    simp only [Model.releaseAll] at ho
    split at ho
    · rcases List.mem_cons.mp ho with rfl | ho
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih ho)
    · exact List.mem_cons_of_mem _ (ih ho)

section Run

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem mem_signedCandidate {r : (epbsSystem ep V).Run} {v : V}
    {d : (protoOf (epbsFamily ep) r.1).Duty}
    {cs : List (Msg (protoOf (epbsFamily ep) r.1).Item (protoOf (epbsFamily ep) r.1).Body ×
      List (protoOf (epbsFamily ep) r.1).Object)} {o : (protoOf (epbsFamily ep) r.1).Object}
    (ho : o ∈ r.2.signedCandidate v d cs) : ∃ c ∈ cs, o.msg = c.1 := by
  unfold Run.signedCandidate at ho
  split at ho
  · obtain ⟨⟨m, ps⟩, hc, he⟩ := List.mem_filterMap.mp ho
    dsimp only at he
    split at he
    · cases he
      exact ⟨_, hc, rfl⟩
    · cases he
  · cases ho

/-- **The lock-slot bound at the A1.1 proposer read.** At node `v`'s tick at the start of slot
`s + 1`, the state the proposal duty reads (after the clock, the slot-start tick and the recording
of the carried outbox) holds blocks of slot at most `s` and locks of slot at most `s` whose refined
targets are named by held blocks of slot below `s`, together with the node chain. -/
theorem lockSlot_proposalRead (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r)
    {v : V} {i s : Nat} {t : Time} (ht : t = 4 * r.1.ΔAC * (s + 1 : Nat))
    (he : r.2.events[i]? = some (Event.tick v t)) :
    AC.LockSlot (sp := params (proposalRead ep r i v t)) s (proposalRead ep r i v t).node ∧
      AC.NodeChain (sp := params (proposalRead ep r i v t)) (proposalRead ep r i v t).node := by
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hHV, hch⟩ := nodeLiftOn_atCut r (lockSlotHV_lift _ s) v i
    (slotGuard_atCut r hv v hil.le s (events_before_slotStart r hv ht he))
  have hout := outboxAC_atCut r v i
  have hq := (key_time_queuedHeads r hv v hil.le).2.2.2.2
  let nd := r.2.stateBefore i v
  change LockSlotHV s nd.st at hHV
  change AC.NodeChain nd.st.node at hch
  change OutboxAC nd.st at hout
  change QueuedHeads nd.st at hq
  let P : Local ep (pubOf r.1) :=
    (protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t)
  have hslot : (params P).slot t = s + 1 := ht ▸ slot_slotStart P s
  have hts : t = (params P).ts ((params P).slot t) := by
    rw [hslot]; exact ht
  have hP : ReadInv s t P := ⟨AC.lockSlot_keep hHV.1 rfl rfl, AC.nodeChain_keep hch rfl rfl,
    hHV.2.1, rfl, rfl⟩
  have hem : ((epbsAC (params P)).step P.key P.node.ac (Goldilocks.Node.frame P.node) t
      .tick) = (eraseState P.node.ac, []) := AC.tick_slotStart _ _ _ hts
  have hact : ReadInv s t (Family.act P (.tick t)).1 := by
    refine ⟨?_, AC.nodeChain_acCall hP.2.1 _ _ _, ?_, rfl, rfl⟩
    · exact AC.lockSlot_tick_start hP.1 P.key hts
    · change AC.HeadsLe s ((epbsAC (params P)).step P.key P.node.ac
        (Goldilocks.Node.frame P.node) t .tick).1
      rw [hem]
      exact hP.2.2.1
  have houts : ∀ c ∈ (Family.act P (.tick t)).2,
      c ∈ P.outbox ∨ ∃ f : Forward (pubOf r.1).n, c = forwardCandidate f := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    swap
    · obtain ⟨f, -, rfl⟩ := List.mem_map.mp hc
      exact Or.inr ⟨f, rfl⟩
    left
    change c ∈ P.outbox ++ _ at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hc
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
      change c ∈ List.map _ ((epbsAC (params P)).step P.key P.node.ac
        (Goldilocks.Node.frame P.node) t .tick).2 at hc
      rw [hem] at hc
      cases hc
  suffices h : ReadInv s t (r.2.dutyStep v ⟨P, nd.seen⟩ (.tick t)).1.st from ⟨h.1, h.2.1⟩
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  split
  swap
  · exact hP
  · refine releaseAll_invariant (ReadInv s t) _ _ ⟨(Family.act P (.tick t)).1, nd.seen⟩ _ ?_ hact
    intro L o ds ho hL
    have ho' := mem_releaseAll ho
    obtain ⟨c, hc, hoc⟩ := mem_signedCandidate ho'
    rcases houts c hc with hcP | ⟨f, rfl⟩
    swap
    · obtain ⟨t', hf⟩ := forwardCandidate_msg f
      exact hL.recordOwn_fwd ⟨t', hf.imp hoc.trans fun ⟨m, hm⟩ => ⟨m, hoc.trans hm⟩⟩ ds
    obtain ⟨m, hm⟩ := (outboxAC_iff _).mp hout c hcP
    refine hL.recordOwn hts hslot (hoc.trans hm) (m := m) (fun a ha => ?_) ds
    subst ha
    have := ((queuedHeads_iff _).mp hq c hcP a hm).2
    have hvs := hHV.2.2
    exact_mod_cast this.trans hvs

end Run

end Family

end Consensus.EpbsGoldilocks

end
