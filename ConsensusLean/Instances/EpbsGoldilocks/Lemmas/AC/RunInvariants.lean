module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.SysLog

/-! # ePBS state invariants through local actions and run cuts -/

set_option linter.style.longFile 4200

public section

namespace Consensus.EpbsGoldilocks

variable (sp : Goldilocks.AC.ACParams)

private theorem optimistic_tallies (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    ∃ qs, (AC.optimistic sp A Φ t).tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.emittedHead = none := by
  classical
  have record (U : State sp.n) (x : Node) : (AC.record sp U Φ x).tallies = U.tallies := by
    unfold AC.record
    split <;> rfl
  unfold AC.optimistic
  dsimp only
  split <;> split_ifs <;> first
    | exact ⟨[], rfl, by simp⟩
    | exact ⟨[_], rfl, by simp⟩
    | (simp only [record]; first | exact ⟨[], rfl, by simp⟩ | exact ⟨[_], rfl, by simp⟩)

/-- Recover the exact pre-cast input from the new voter tally. The optimistic tally
that `tryHead` can append after the cast carries no emitted ballot. -/
theorem tryHead_cast (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    ∃ qs, (AC.tryHead sp A Φ t self).1.tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, ∀ h, q.emittedHead = some h → q.kind = .voter ∧ q.frame = Φ ∧ q.time = t ∧
        h.slot = sp.slot t ∧ t ≤ sp.ts (sp.slot t) + sp.Δ ∧ AC.joined sp A t ∧
        WalkInput sp q false A ∧ ∃ e ∈ (AC.tryHead sp A Φ t self).2, e.msg = .head h := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · exact ⟨[],rfl,by simp⟩
  rename_i hgate
  have hjoined : AC.joined sp A t := Classical.not_not.mp (not_or.mp hgate).1
  have htime := le_of_not_gt (not_or.mp (not_or.mp hgate).2).2
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  dsimp only
  have hT := congrArg (fun w : State sp.n × Node × _ => w.1.tallies) hw
  split
  · exact ⟨[],rfl,by simp⟩
  have hshape : ∃ q, U.tallies = q :: A.tallies ∧ q.kind = .voter ∧ q.frame = Φ ∧
      q.time = t ∧ q.emittedHead = none := by
    rw [← hT]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨q₀,hU,hkind,hframe,ht,hno⟩ := hshape
  split
  · refine ⟨[q₀], hU, ?_⟩
    intro q hq h hh
    obtain rfl := List.mem_singleton.mp hq
    rw [hno] at hh
    cases hh
  let ready := fun x => ∀ C ∈ Φ.tree, Extends Φ ⟨C.root,.full⟩ x →
    ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨p.slot,p.root,p.payload⟩,u) ∈ A.observations) id
  let x := if ready H then H else (Confirmation.deepest Φ fun x =>
    Extends Φ ⟨Φ.F.root,.pending⟩ x ∧ Extends Φ x H ∧ ready x).getD ⟨Φ.F.root,.pending⟩
  let b : HeadVote sp.n := ⟨self,sp.slot t,AC.present x ((AC.beacon sp Φ x).slot == sp.slot t)⟩
  let R := AC.receive sp {U with
    voted := sp.slot t
    tallies := U.tallies.modifyHead fun q => {q with emittedHead := some b}} t (.head b)
  obtain ⟨qs,hqs,hall⟩ := optimistic_tallies sp R Φ t
  refine ⟨qs ++ [{q₀ with emittedHead := some b}], ?_, ?_⟩
  · rw [hqs, List.append_assoc]
    change qs ++ List.modifyHead (fun q => {q with emittedHead := some b}) U.tallies = _
    rw [hU]
    rfl
  · intro q hq h hh
    rcases List.mem_append.mp hq with hq | hq
    · rw [hall _ hq] at hh
      cases hh
    · obtain rfl := List.mem_singleton.mp hq
      obtain rfl := Option.some.inj hh
      refine ⟨hkind,hframe,ht,rfl,htime,hjoined,?_,_,List.mem_singleton_self _,rfl⟩
      have hq₀ : {q₀ with emittedHead := none} = q₀ := by cases q₀; simp_all
      unfold WalkInput
      change (AC.walk sp A q₀.frame q₀.time false).1.tallies = {q₀ with emittedHead := none} :: _
      rw [hq₀, hframe, ht]
      exact hT.trans hU

private theorem receive_tallies (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).tallies = A.tallies := by
  cases m <;> simp only [AC.receive] <;> try (split <;> rfl)

private theorem regular_tallies (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    ∃ qs, (AC.regular sp A Φ t s).tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.emittedHead = none := by
  unfold AC.regular
  dsimp only
  split
  · exact ⟨[_],rfl,by simp⟩
  · simp only [AC.record]
    split_ifs <;> exact ⟨[_],rfl,by simp⟩

/-- Every block of `pre` is in `post`, possibly with its payment evidence erased. -/
private def BlocksKept (pre post : State sp.n) : Prop :=
  ∀ e ∈ pre.blocks, e ∈ post.blocks ∨ (eraseBlock e.1, e.2) ∈ post.blocks

private theorem BlocksKept.trans {A U W : State sp.n} (h₁ : BlocksKept sp A U)
    (h₂ : BlocksKept sp U W) : BlocksKept sp A W := by
  intro e he
  rcases h₁ e he with h | h
  · exact h₂ e h
  · rcases h₂ _ h with h' | h'
    · exact Or.inr h'
    · refine Or.inr ?_
      have hi : eraseBlock (eraseBlock e.1) = eraseBlock e.1 := by
        cases e with | mk B u => cases B; rfl
      rw [hi] at h'
      exact h'

private theorem BlocksKept.of_sub {A U : State sp.n} (h : A.blocks ⊆ U.blocks) :
    BlocksKept sp A U := fun _ he => Or.inl (h he)

private theorem BlocksKept.erase {A U : State sp.n}
    (h : (eraseState A).blocks ⊆ U.blocks) : BlocksKept sp A U := fun _ he =>
  Or.inr (h (List.mem_map_of_mem (f := Prod.map eraseBlock id) he))

private def PayloadKept {n : Nat} (pre post : State n) : Prop :=
  pre.envelopes ⊆ post.envelopes ∧ pre.observations ⊆ post.observations

private theorem PayloadKept.refl {n : Nat} (A : State n) : PayloadKept A A :=
  ⟨List.Subset.refl _, List.Subset.refl _⟩

private theorem PayloadKept.trans {n : Nat} {A U W : State n}
    (h : PayloadKept A U) (h' : PayloadKept U W) : PayloadKept A W :=
  ⟨List.Subset.trans h.1 h'.1, List.Subset.trans h.2 h'.2⟩

/-- The pre-cast state of a HEAD emitted between `pre` and `post`: everything below holds of the
state `A` that the emitting `tryHead` reads, which keeps `pre`'s pools and blocks, and whose
payload evidence is kept from `pre` and into `post`. -/
private def CastInput (pre post : State sp.n) (q : Tally sp.n) : Prop :=
  ∀ h, q.emittedHead = some h → ∃ A, (pre.heads ⊆ A.heads ∧ BlocksKept sp pre A) ∧
    q.kind = .voter ∧ h.slot = sp.slot q.time ∧
    q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
    Set.InjOn Goldilocks.Block.root q.frame.tree ∧ q.frame.F ∈ q.frame.tree ∧
    WalkInput sp q false A ∧ A.heads ⊆ post.heads ∧ A.ptc ⊆ post.ptc ∧
    (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
    (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
    (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
    BlocksKept sp A post ∧ A.proposalReceipts ⊆ post.proposalReceipts ∧ PayloadKept pre A ∧
    PayloadKept A post

private theorem castInput_none {A U : State sp.n} {q : Tally sp.n} (h : q.emittedHead = none) :
    CastInput sp A U q := by
  intro b hb
  rw [h] at hb
  cases hb

private def CastAppend (pre post : State sp.n) (t : Time) : Prop :=
  BlocksKept sp pre post ∧ pre.heads ⊆ post.heads ∧ pre.ptc ⊆ post.ptc ∧
    pre.proposalReceipts ⊆ post.proposalReceipts ∧ PayloadKept pre post ∧
    ∃ qs, post.tallies = qs ++ pre.tallies ∧
      ∀ q ∈ qs, CastInput sp pre post q ∧ (q.emittedHead ≠ none → q.time = t)

private theorem CastAppend.of_eq {A U : State sp.n} {t : Time} (h : U.tallies = A.tallies)
    (hh : U.heads = A.heads := by rfl) (hp : U.ptc = A.ptc := by rfl)
    (hb : BlocksKept sp A U := by
      first
      | exact BlocksKept.of_sub _ (List.Subset.refl _)
      | exact BlocksKept.erase _ (List.Subset.refl _))
    (hr : A.proposalReceipts ⊆ U.proposalReceipts := by exact List.Subset.refl _)
    (hPayload : PayloadKept A U := by exact PayloadKept.refl _) :
    CastAppend sp A U t :=
  ⟨hb, hh ▸ List.Subset.refl _, hp ▸ List.Subset.refl _, hr, hPayload, [], h, by simp⟩

private theorem receive_pools (A : State sp.n) (t : Time) (m : Message sp.n) :
    A.heads ⊆ (AC.receive sp A t m).heads ∧ A.ptc ⊆ (AC.receive sp A t m).ptc := by
  classical
  cases m <;> simp only [AC.receive]
  case head =>
    unfold Pool.receive
    dsimp only
    split <;> exact ⟨fun _ h => by first | exact h | exact List.mem_cons_of_mem _ h,
      List.Subset.refl _⟩
  case ptc =>
    unfold Pool.receive
    dsimp only
    split <;> exact ⟨List.Subset.refl _,
      fun _ h => by first | exact h | exact List.mem_cons_of_mem _ h⟩
  all_goals split <;> exact ⟨List.Subset.refl _, List.Subset.refl _⟩

private theorem receive_payload (A : State sp.n) (t : Time) (m : Message sp.n) :
    PayloadKept A (AC.receive sp A t m) := by
  classical
  cases m with
  | head _ | ptc _ => exact PayloadKept.refl A
  | bid _ => simp only [AC.receive]; split <;> exact PayloadKept.refl A
  | envelope _ =>
    simp only [AC.receive]
    split
    · exact PayloadKept.refl A
    · exact ⟨fun _ h => List.mem_cons_of_mem _ h, List.Subset.refl _⟩
  | observation _ =>
    simp only [AC.receive]
    split
    · exact PayloadKept.refl A
    · exact ⟨List.Subset.refl _, fun _ h => List.mem_cons_of_mem _ h⟩

private theorem optimistic_pools (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).heads = A.heads ∧ (AC.optimistic sp A Φ t).ptc = A.ptc := by
  classical
  unfold AC.optimistic
  dsimp only
  split <;> split_ifs <;> first | exact ⟨rfl,rfl⟩ | (unfold AC.record; split <;> exact ⟨rfl,rfl⟩)

private theorem regular_pools (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (AC.regular sp A Φ t s).heads = A.heads ∧ (AC.regular sp A Φ t s).ptc = A.ptc := by
  classical
  unfold AC.regular
  dsimp only
  split
  · exact ⟨rfl,rfl⟩
  · simp only [AC.record]
    split_ifs <;> exact ⟨rfl,rfl⟩

/-- Pool provenance: every HEAD and PTC pool entry satisfies `backed` as a message. -/
def PoolBacked {n : Nat} (A : State n) (backed : Message n → Prop) : Prop :=
  (∀ a ∈ A.heads, backed (.head a.1)) ∧ (∀ a ∈ A.ptc, backed (.ptc a.1))

/-- A HEAD or PTC ballot signed by `k`; other messages carry no pool ballot. -/
def OwnSigned {n : Nat} (k : Fin n) : Message n → Prop
  | .head v => v.signer = k
  | .ptc v => v.signer = k
  | _ => True

theorem poolBacked_iff {n : Nat} {A : State n} {backed : Message n → Prop} :
    PoolBacked A backed ↔ (∀ a ∈ A.heads, backed (.head a.1)) ∧ (∀ a ∈ A.ptc, backed (.ptc a.1)) :=
  Iff.rfl

@[simp] theorem ownSigned_head {n : Nat} {k : Fin n} {v : HeadVote n} :
    OwnSigned k (.head v) ↔ v.signer = k := Iff.rfl

@[simp] theorem ownSigned_ptc {n : Nat} {k : Fin n} {v : PtcVote n} :
    OwnSigned k (.ptc v) ↔ v.signer = k := Iff.rfl

theorem PoolBacked.receive {A : State sp.n} {t : Time} {m : Message sp.n}
    {Q : Message sp.n → Prop} (h : PoolBacked A Q) (hm : Q m) :
    PoolBacked (AC.receive sp A t m) Q := by
  classical
  cases m with
  | head b =>
    refine ⟨fun a ha => ?_,h.2⟩
    simp only [AC.receive, Pool.receive] at ha
    split at ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hm
      · exact h.1 _ ha
    · exact h.1 _ ha
  | ptc b =>
    refine ⟨h.1,fun a ha => ?_⟩
    simp only [AC.receive, Pool.receive] at ha
    split at ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hm
      · exact h.2 _ ha
    · exact h.2 _ ha
  | envelope _ | observation _ | bid _ =>
    simp only [AC.receive]
    split <;> exact h

theorem PoolBacked.tryHead {A : State sp.n} {Φ : Frame sp.n} {t : Time} {k : Fin sp.n}
    {Q : Message sp.n → Prop} (h : PoolBacked A Q)
    (he : ∀ e ∈ (AC.tryHead sp A Φ t k).2, Q e.msg) :
    PoolBacked (AC.tryHead sp A Φ t k).1 Q := by
  classical
  unfold AC.tryHead at he ⊢
  dsimp only at he ⊢
  split
  · exact h
  · rename_i hgate
    rw [ite_eq_right hgate] at he
    split
    · exact h
    · rename_i hearly
      rw [ite_eq_right hearly] at he
      split
      · exact h
      · rename_i hmay
        rw [ite_eq_right hmay] at he
        unfold PoolBacked
        rw [(optimistic_pools sp _ Φ t).1, (optimistic_pools sp _ Φ t).2]
        exact PoolBacked.receive sp h (he _ List.mem_cons_self)

theorem PoolBacked.tick {A : State sp.n} {Φ : Frame sp.n} {t : Time} {k : Fin sp.n}
    {Q : Message sp.n → Prop} (h : PoolBacked A Q)
    (he : ∀ e ∈ (AC.tick sp A Φ t k).2, Q e.msg) : PoolBacked (AC.tick sp A Φ t k).1 Q := by
  classical
  unfold AC.tick at he ⊢
  dsimp only at he ⊢
  split
  · exact h
  · rename_i hj
    rw [ite_eq_right hj] at he
    split
    · rename_i ht
      rw [ite_eq_left ht] at he
      exact PoolBacked.tryHead sp h he
    · rename_i ht
      rw [ite_eq_right ht] at he
      split
      · rename_i hreg
        rw [ite_eq_left hreg] at he
        set D := if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)
        generalize hU : D = U at he ⊢
        have hr : PoolBacked U Q := by
          rw [← hU]
          dsimp only [D]
          split
          · exact h
          · unfold PoolBacked
            rw [(regular_pools sp A Φ t _).1, (regular_pools sp A Φ t _).2]
            exact h
        split
        · rename_i hptc
          rw [ite_eq_left hptc] at he
          exact PoolBacked.receive sp hr (he _ List.mem_cons_self)
        · exact hr
      · exact h

/-- `tryHead` emits only the node's own HEAD ballot. -/
theorem tryHead_emits_own (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    ∀ e ∈ (AC.tryHead sp A Φ t k).2, OwnSigned k e.msg := by
  classical
  intro e he
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  rw [List.mem_singleton] at he
  subst he
  rfl

/-- `tick` emits only the node's own HEAD and PTC ballots. -/
theorem tick_emits_own (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    ∀ e ∈ (AC.tick sp A Φ t k).2, OwnSigned k e.msg := by
  classical
  intro e he
  unfold AC.tick at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · exact tryHead_emits_own sp _ Φ t k e he
  split at he
  · generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at he
    split at he
    · simp only [List.mem_singleton] at he
      subst he
      rfl
    · cases he
  · cases he

private theorem tryHead_pools (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    A.heads ⊆ (AC.tryHead sp A Φ t k).1.heads ∧ A.ptc ⊆ (AC.tryHead sp A Φ t k).1.ptc := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · exact ⟨List.Subset.refl _, List.Subset.refl _⟩
  · split
    · exact ⟨List.Subset.refl _, List.Subset.refl _⟩
    · split
      · exact ⟨List.Subset.refl _, List.Subset.refl _⟩
      · simp only [(optimistic_pools sp _ Φ t).1, (optimistic_pools sp _ Φ t).2]
        refine ⟨?_, ?_⟩
        · have mono (v : HeadVote sp.n) : A.heads ⊆ A.heads.receive sp t (fun _ => True) v := by
            unfold Pool.receive
            dsimp only
            split
            · exact fun _ h => List.mem_cons_of_mem _ h
            · exact List.Subset.refl _
          exact mono _
        · exact List.Subset.refl _

private theorem optimistic_blocks (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).blocks = A.blocks := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem receive_blocks (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).blocks = A.blocks := by
  cases m <;> simp only [AC.receive] <;> (try split) <;> rfl

private theorem tryHead_blocks (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.blocks = A.blocks := by
  unfold AC.tryHead
  dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.blocks = A.blocks := by
    rw [← show (AC.walk sp A Φ t false).1.blocks = A.blocks from rfl, hw]
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  rw [optimistic_blocks, receive_blocks, hU]

private theorem regular_blocks (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (AC.regular sp A Φ t s).blocks = A.blocks := by
  unfold AC.regular AC.record
  dsimp only
  split <;> (try split_ifs) <;> rfl

private theorem optimistic_receipts (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).proposalReceipts = A.proposalReceipts := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem receive_receipts (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).proposalReceipts = A.proposalReceipts := by
  cases m <;> simp only [AC.receive] <;> (try split) <;> rfl

private theorem tryHead_receipts (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.proposalReceipts = A.proposalReceipts := by
  unfold AC.tryHead
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split
  · rfl
  · rw [optimistic_receipts, receive_receipts]
    rfl

private theorem regular_receipts (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (AC.regular sp A Φ t s).proposalReceipts = A.proposalReceipts := by
  unfold AC.regular AC.record
  dsimp only
  split <;> (try split_ifs) <;> rfl

private theorem tick_receipts (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tick sp A Φ t k).1.proposalReceipts = A.proposalReceipts := by
  unfold AC.tick
  dsimp only
  split; · rfl
  split; · exact tryHead_receipts ..
  split
  · generalize he : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U
    have hU : U.proposalReceipts = A.proposalReceipts := by
      rw [← he]
      split
      · rfl
      · exact regular_receipts ..
    split
    · rw [receive_receipts]
      exact hU
    · exact hU
  · rfl

private theorem CastAppend.trans {A U W : State sp.n} {t : Time}
    (h₁ : CastAppend sp A U t) (h₂ : CastAppend sp U W t) : CastAppend sp A W t := by
  obtain ⟨hAK,hAH,hAP,hAR,hAS,xs,hx,hxs⟩ := h₁
  obtain ⟨hUK,hUH,hUP,hUR,hUS,ys,hy,hys⟩ := h₂
  refine ⟨hAK.trans sp hUK, List.Subset.trans hAH hUH, List.Subset.trans hAP hUP,
    List.Subset.trans hAR hUR, hAS.trans hUS, ys ++ xs, by rw [hy,hx,List.append_assoc], ?_⟩
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · refine ⟨?_,(hys q hq).2⟩
    intro h hh
    obtain ⟨S,⟨hlH,hlK⟩,hk,hs,ht,hj,hr,hF,hw,hH,hP,hB,hT,he,hK,hR,hS,hE⟩ := (hys q hq).1 h hh
    exact ⟨S,⟨List.Subset.trans hAH hlH,hAK.trans sp hlK⟩,hk,hs,ht,hj,hr,hF,hw,hH,hP,hB,hT,he,
      hK,hR,hAS.trans hS,hE⟩
  · refine ⟨?_,(hxs q hq).2⟩
    intro h hh
    obtain ⟨S,hl,hk,hs,ht,hj,hr,hF,hw,hH,hP,hB,hT,he,hK,hR,hS,hE⟩ := (hxs q hq).1 h hh
    exact ⟨S,hl,hk,hs,ht,hj,hr,hF,hw,List.Subset.trans hH hUH,List.Subset.trans hP hUP,hB,hT,he,
      hK.trans sp hUK,List.Subset.trans hR hUR,hS,hE.trans hUS⟩

private theorem optimistic_payload (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    PayloadKept A (AC.optimistic sp A Φ t) := by
  classical
  unfold AC.optimistic
  dsimp only
  split <;> split_ifs <;> first | exact PayloadKept.refl A |
    (unfold AC.record; split <;> exact PayloadKept.refl A)

private theorem tryHead_payload (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    PayloadKept A (AC.tryHead sp A Φ t k).1 := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · exact PayloadKept.refl A
  split
  · exact PayloadKept.refl A
  split
  · exact PayloadKept.refl A
  apply PayloadKept.trans _ (optimistic_payload sp _ _ _)
  exact PayloadKept.refl A

private theorem CastAppend.tryHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n)
    (hr : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree)
    (hB : ∀ B ∈ Φ.tree, ∃ u, (B, u) ∈ A.blocks)
    (hT : ∀ B u, (B, u) ∈ A.blocks → ∀ D ∈ Φ.tree, D.root = B.root → D = B) :
    CastAppend sp A (AC.tryHead sp A Φ t k).1 t := by
  obtain ⟨qs, hqs, hcast⟩ := tryHead_cast sp A Φ t k
  obtain ⟨hH,hP⟩ := tryHead_pools sp A Φ t k
  have hK : BlocksKept sp A (AC.tryHead sp A Φ t k).1 :=
    BlocksKept.of_sub sp (tryHead_blocks sp A Φ t k ▸ List.Subset.refl _)
  have hR : A.proposalReceipts ⊆ (AC.tryHead sp A Φ t k).1.proposalReceipts :=
    tryHead_receipts sp A Φ t k ▸ List.Subset.refl _
  refine ⟨hK,hH,hP,hR,tryHead_payload sp A Φ t k,qs,hqs,?_⟩
  intro q hq
  refine ⟨?_,?_⟩
  · intro h hh
    have hE := tryHead_payload sp A Φ t k
    obtain ⟨hk,rfl,rfl,hs,ht,hj,hw,e,he,hm⟩ := hcast q hq h hh
    exact ⟨A,⟨List.Subset.refl _,BlocksKept.of_sub sp (List.Subset.refl _)⟩,
      hk,hs,ht,hj,hr,hF,hw,hH,hP,hB,hT,⟨k,e,he,hm⟩,hK,hR,PayloadKept.refl A,hE⟩
  · intro hem
    cases hh : q.emittedHead with
    | none => exact (hem hh).elim
    | some h => exact (hcast q hq h hh).2.2.1

private theorem CastAppend.optimistic (A : State sp.n) (Φ : Frame sp.n) (t u : Time) :
    CastAppend sp A (AC.optimistic sp A Φ t) u := by
  obtain ⟨qs,hqs,hnone⟩ := optimistic_tallies sp A Φ t
  obtain ⟨hh,hp⟩ := optimistic_pools sp A Φ t
  exact ⟨BlocksKept.of_sub sp (optimistic_blocks sp A Φ t ▸ List.Subset.refl _),
    hh ▸ List.Subset.refl _,hp ▸ List.Subset.refl _,
    optimistic_receipts sp A Φ t ▸ List.Subset.refl _,optimistic_payload sp A Φ t,qs,hqs,
    fun q hq => ⟨castInput_none sp (hnone q hq), fun h => (h (hnone q hq)).elim⟩⟩

private theorem CastAppend.regular (A : State sp.n) (Φ : Frame sp.n) (t u : Time) (s : Nat) :
    CastAppend sp A (AC.regular sp A Φ t s) u := by
  obtain ⟨qs,hqs,hnone⟩ := regular_tallies sp A Φ t s
  obtain ⟨hh,hp⟩ := regular_pools sp A Φ t s
  have hPayload : PayloadKept A (AC.regular sp A Φ t s) := by
    classical
    unfold AC.regular
    dsimp only
    split
    · exact PayloadKept.refl A
    · simp only [AC.record]
      split_ifs <;> exact PayloadKept.refl A
  exact ⟨BlocksKept.of_sub sp (regular_blocks sp A Φ t s ▸ List.Subset.refl _),
    hh ▸ List.Subset.refl _,hp ▸ List.Subset.refl _,
    regular_receipts sp A Φ t s ▸ List.Subset.refl _,hPayload,qs,hqs,
    fun q hq => ⟨castInput_none sp (hnone q hq), fun h => (h (hnone q hq)).elim⟩⟩

private theorem CastAppend.tick (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n)
    (hr : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree)
    (hB : ∀ B ∈ Φ.tree, ∃ u, (B, u) ∈ A.blocks)
    (hT : ∀ B u, (B, u) ∈ A.blocks → ∀ D ∈ Φ.tree, D.root = B.root → D = B) :
    CastAppend sp A (AC.tick sp A Φ t k).1 t := by
  classical
  unfold AC.tick
  dsimp only
  split
  · exact .of_eq _ rfl
  split
  · exact .tryHead _ _ _ _ _ hr hF hB hT
  split
  · generalize hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U
    have h₀ : CastAppend sp A U t := by
      rw [← hU]
      split
      · exact .of_eq _ rfl
      · exact .regular _ _ _ _ _ _
    apply h₀.trans sp
    split
    · rw [show (AC.receive sp _ t (.ptc _)).tallies = _ from receive_tallies sp _ t _]
      have h := receive_pools sp U t (.ptc (payloadBallot k (sp.slot t)
        (AC.walk sp U Φ t false true).2.2.head U.holds U.sampled id))
      refine ⟨fun e he => Or.inl (by simpa [receive_blocks] using he),
        h.1,h.2,by rw [receive_receipts],by exact PayloadKept.refl _,[_],rfl,?_⟩
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨castInput_none sp rfl, fun hn => (hn rfl).elim⟩
    · exact .of_eq _ rfl
  · exact .of_eq _ rfl

section Family

open Family
variable {ep : EpbsParams} {p : Model.Public}

/-- AC has the erased image of each FG entry, and the same root cannot be backed
by a different beacon. The converse rules out a shadow entry suppressing insertion
when FG first accepts a block. The FG store keys each block by its root and holds its
finalized block, so every AC call's frame contains its root `F`. -/
def BlockCorrespondence (L : Local ep p) : Prop :=
  (∀ B ∈ L.node.fg.tree, ∃ t, (eraseBlock B,t) ∈ L.node.ac.blocks) ∧
  (∀ B t, (B,t) ∈ L.node.ac.blocks → ∃ D ∈ L.node.fg.tree, eraseBlock D = B) ∧
  (∀ ρ X, L.node.fg.blocks ρ = some X → X.root = ρ) ∧ L.node.fg.F ∈ L.node.fg.tree

theorem blockCorrespondence_iff {L : Local ep p} : BlockCorrespondence L ↔
    (∀ B ∈ L.node.fg.tree, ∃ t, (eraseBlock B,t) ∈ L.node.ac.blocks) ∧
    (∀ B t, (B,t) ∈ L.node.ac.blocks → ∃ D ∈ L.node.fg.tree, eraseBlock D = B) ∧
    (∀ ρ X, L.node.fg.blocks ρ = some X → X.root = ρ) ∧ L.node.fg.F ∈ L.node.fg.tree := Iff.rfl

/-- The erased frame of a node with a block correspondence contains its root. -/
theorem BlockCorrespondence.F_mem {L : Local ep p} (h : BlockCorrespondence L) :
    (eraseFrame (Goldilocks.Node.frame L.node)).F ∈
      (eraseFrame (Goldilocks.Node.frame L.node)).tree :=
  ⟨L.node.fg.F, ⟨h.2.2.2, .refl⟩, rfl⟩

theorem BlockCorrespondence.erase {L : Local ep p} (h : BlockCorrespondence L) :
    (eraseState L.node.ac).blocks = L.node.ac.blocks := by
  change L.node.ac.blocks.map _ = L.node.ac.blocks
  conv_rhs => rw [← List.map_id L.node.ac.blocks]
  apply List.map_congr_left
  rintro ⟨B,t⟩ hB
  obtain ⟨D,_,rfl⟩ := h.2.1 B t hB
  rfl

theorem BlockCorrespondence.frame {L : Local ep p} (h : BlockCorrespondence L)
    {B : Beacon p.n} (hB : B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree) :
    ∃ t, (B,t) ∈ L.node.ac.blocks := by
  obtain ⟨D,hD,rfl⟩ := hB
  exact h.1 D hD.1

theorem BlockCorrespondence.frame_eq {L : Local ep p} (h : BlockCorrespondence L)
    {B C : Beacon p.n} {u : Time} (hB : (B, u) ∈ L.node.ac.blocks)
    (hC : C ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree) (hr : C.root = B.root) : C = B := by
  obtain ⟨D,hD,rfl⟩ := h.2.1 B u hB
  obtain ⟨E,hE,rfl⟩ := hC
  have his : L.node.fg.blocks E.root = some E := hE.1
  have hid : L.node.fg.blocks D.root = some D := hD
  change E.root = D.root at hr
  rw [hr,hid] at his
  rw [Option.some.inj his]

private theorem BlockCorrespondence.onBlock {L : Local ep p} (h : BlockCorrespondence L)
    (B : Beacon p.n) : BlockCorrespondence
    {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1} := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · exact h
  split
  · exact h
  rename_i fg hfg
  obtain ⟨hn, hu⟩ := store_onBlock_blocks hfg
  let Φ := eraseFrame (Goldilocks.Node.frame {L.node with fg := fg})
  let C := eraseBlock B
  let A := eraseState L.node.ac
  have hnew : ¬ ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root := by
    rintro ⟨D,u,hd,hr⟩
    obtain ⟨K,hK,rfl⟩ := h.2.1 D u (h.erase ▸ hd)
    change K.root = B.root at hr
    change L.node.fg.blocks K.root = some K at hK
    rw [hr, hn] at hK
    cases hK
  let U := {A with blocks := (C,L.time) :: A.blocks}
  have he : (Goldilocks.Node.acCall L.key {L.node with fg := fg} L.time (.block B)).1.ac.blocks =
      (C,L.time) :: L.node.ac.blocks := by
    change (AC.tryHead (params L) (AC.optimistic (params L)
      (if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else U) Φ L.time)
      Φ L.time L.key).1.blocks = _
    rw (config := {transparency := .default}) [tryHead_blocks, optimistic_blocks, ite_eq_right hnew]
    exact congrArg ((C,L.time) :: ·) h.erase
  have old {D : Beacon p.n} (hD : D ∈ L.node.fg.tree) : D ∈ fg.tree := by
    change L.node.fg.blocks D.root = some D at hD
    have hn' : D.root ≠ B.root := by intro e; rw [e,hn] at hD; cases hD
    change fg.blocks D.root = some D
    rwa [hu, Function.update_of_ne hn']
  refine ⟨?_, ?_, onBlock_keyed_F hfg h.2.2.1 h.2.2.2⟩
  · intro D hD
    change fg.blocks D.root = some D at hD
    rw [he]
    by_cases hr : D.root = B.root
    · rw [hu, hr, Function.update_self] at hD
      obtain rfl := Option.some.inj hD
      exact ⟨L.time,List.mem_cons_self⟩
    · rw [hu, Function.update_of_ne hr] at hD
      obtain ⟨u,hu⟩ := h.1 D hD
      exact ⟨u,List.mem_cons_of_mem _ hu⟩
  · intro D u hD
    rw [he] at hD
    rcases List.mem_cons.mp hD with heq | hm
    · cases heq
      refine ⟨B, ?_, rfl⟩
      change fg.blocks B.root = some B
      rw [hu, Function.update_self]
      rfl
    · obtain ⟨K,hK,heq⟩ := h.2.1 D u hm
      exact ⟨K,old hK,heq⟩

private theorem BlockCorrespondence.keep {L U : Local ep p} (h : BlockCorrespondence L)
    (hf : U.node.fg.blocks = L.node.fg.blocks) (ha : U.node.ac.blocks = L.node.ac.blocks)
    (hF : U.node.fg.F = L.node.fg.F := by rfl) :
    BlockCorrespondence U := by
  unfold BlockCorrespondence Goldilocks.Store.tree at h ⊢
  rwa [hf,ha,hF]

private theorem BlockCorrespondence.onMessage {L : Local ep p} {origin : Option (Wire.Object p.n)}
    (h : BlockCorrespondence L) (m : Message p.n) : BlockCorrespondence
    (Family.publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  refine h.keep (U := Family.publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m))
    rfl ?_
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  change (AC.tryHead (params L) (AC.optimistic (params L)
    (AC.receive (params L) (eraseState L.node.ac) L.time m) Φ L.time) Φ L.time L.key).1.blocks = _
  rw (config := {transparency := .default})
    [tryHead_blocks, optimistic_blocks, receive_blocks, h.erase]

set_option backward.isDefEq.respectTransparency false in
private theorem BlockCorrespondence.ingest {L : Local ep p} (h : BlockCorrespondence L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    BlockCorrespondence (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h
  let S : Local ep p := {L with seen := o :: L.seen}
  split
  · rename_i m hm
    split
    · exact BlockCorrespondence.onMessage (L := {S with relay := _}) (origin := some o) h m
    · exact h
  · split
    · rename_i a ha _
      have hb : (L.node.fg.onAttestation a).blocks = L.node.fg.blocks := by
        unfold Goldilocks.Store.onAttestation
        split <;> rfl
      have hF : (L.node.fg.onAttestation a).F = L.node.fg.F := by
        unfold Goldilocks.Store.onAttestation
        split <;> rfl
      exact h.keep (U := Family.transition {S with relay := o :: L.relay}
        (Goldilocks.Node.onAttestation S.node a)) hb rfl hF
    · exact h
  · exact h
  · rename_i i hi
    split
    · rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations B.root
          (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)
        let U : Local ep p := {L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := Family.publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hw : BlockCorrespondence W := (show BlockCorrespondence U from h).onBlock B
        have go (b : Prop) (db : Decidable b) (rl : List (Wire.Object p.n))
            (certs : List (Nat × PaymentEvidence p.n))
            (rs : List (Bid p.n × Nat)) :
            BlockCorrespondence
              (@ite _ b db {W with relay := rl, certificates := certs, reservations := rs} W) := by
          split <;> exact hw
        exact go _ _ _ _ _
      · exact h
    · exact h

private theorem BlockCorrespondence.release {L : Local ep p} (h : BlockCorrespondence L) :
    BlockCorrespondence (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem BlockCorrespondence.retry {L : Local ep p} (h : BlockCorrespondence L) (k : Nat) :
    BlockCorrespondence (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    unfold Family.retry
    split
    · exact h
    · rename_i e he
      have h' : BlockCorrespondence {L with pending := L.pending.erase e} := h
      exact ih (h'.ingest e.1 e.2).release

private theorem BlockCorrespondence.process {L : Local ep p} (h : BlockCorrespondence L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    BlockCorrespondence (Family.process L o ds) := by
  unfold Family.process
  exact List.foldlRecOn (motive := BlockCorrespondence) _ _
    (show BlockCorrespondence (Family.noteProposals L o.parts ds) from h)
    fun _ hu x _ => ((hu.ingest x ds).release).retry _

theorem BlockCorrespondence.recordOwn {L : Local ep p} (h : BlockCorrespondence L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    BlockCorrespondence (Family.recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  have hR : BlockCorrespondence R := h
  have hr := ((hR.ingest o ds).release).retry
    (if L.atTick then 0 else (Family.release (Family.ingest R o ds)).pending.length)
  unfold Family.recordOwn
  dsimp only
  generalize Family.retry
    (if L.atTick then 0 else (Family.release (Family.ingest R o ds)).pending.length)
    (Family.release (Family.ingest R o ds)) = U at hr ⊢
  split
  · split
    · exact (hr.onMessage _).retry _
    · exact hr
  · exact hr

theorem BlockCorrespondence.act {L : Local ep p} (h : BlockCorrespondence L)
    (d : Duty) : BlockCorrespondence (Family.act L d).1 := by
  classical
  cases d with
  | tick t =>
    refine h.keep (U := (Family.act L (.tick t)).1) rfl ?_
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    change (AC.tick (params L) A Φ t L.key).1.blocks = _
    suffices he : (AC.tick (params L) A Φ t L.key).1.blocks = A.blocks from he.trans h.erase
    unfold AC.tick
    dsimp only
    split
    · rfl
    split
    · exact tryHead_blocks ..
    split
    · generalize hU : (if (params L).slot t = 0 then A else
        AC.regular (params L) A Φ t ((params L).slot t - 1)) = U
      have he : U.blocks = A.blocks := by
        rw [← hU]
        split
        · rfl
        · unfold AC.regular AC.record
          dsimp only
          split <;> (try split_ifs) <;> rfl
      split
      · exact (receive_blocks ..).trans he
      · exact he
    · rfl
  | receive t =>
    exact List.foldlRecOn (motive := BlockCorrespondence) L.inbox _
      (show BlockCorrespondence {L with time := t, inbox := []} from h)
      fun _ hu (o, ds) _ => hu.process o ds
  | retry => exact h.retry _
  | release => exact h.release
  | propose s =>
    have he : (Goldilocks.Node.acProposal L.node L.time).1.ac.blocks = L.node.ac.blocks := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.blocks = _
      unfold AC.proposal
      dsimp only
      split <;> exact h.erase
    simp only [Family.act]
    split <;>
      exact h.keep (U := {L with node := (Goldilocks.Node.acProposal L.node L.time).1}) rfl he
  | offer s => simp only [Family.act]; split <;> exact h
  | attest =>
    have he : (Goldilocks.Node.acToFG L.node L.time).1.ac.blocks = L.node.ac.blocks := h.erase
    simp only [Family.act]
    split
    · exact h
    · split
      · exact h.keep (U := {L with node := (Goldilocks.Node.acToFG L.node L.time).1}) rfl he
      · split <;>
          exact h.keep (U := {L with node := (Goldilocks.Node.acToFG L.node L.time).1}) rfl he

private theorem BlockCorrespondence.init (k : Fin p.n) (own : Role → Bool) :
    BlockCorrespondence (Family.init ep p k own) := by
  let a := epbsAC (clock ep p (Nat.zero_lt_of_lt k.isLt))
  let G := (clock ep p (Nat.zero_lt_of_lt k.isLt)).toParams.genesisBlock a.genesisPayload
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    change (if B.root = ep.genesisRoot then some G else none) = some B at hB
    split at hB
    · obtain rfl := Option.some.inj hB
      exact ⟨0,List.mem_singleton_self _⟩
    · cases hB
  · intro B t hB
    change (B,t) ∈ [(G,0)] at hB
    obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp hB)
    exact ⟨G, by change (if ep.genesisRoot = ep.genesisRoot then some G else none) = _; simp, rfl⟩
  · intro ρ X hX
    change (if ρ = ep.genesisRoot then some G else none) = some X at hX
    split at hX
    · rename_i hρ
      obtain rfl := Option.some.inj hX
      exact hρ.symm
    · cases hX
  · change (if ep.genesisRoot = ep.genesisRoot then some G else none) = some G
    simp

private theorem optimistic_restartTime (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).restartTime = A.restartTime := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem receive_restartTime (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).restartTime = A.restartTime := by
  cases m <;> simp only [AC.receive] <;> (try split) <;> rfl

private theorem tryHead_restartTime (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (k : Fin sp.n) : (AC.tryHead sp A Φ t k).1.restartTime = A.restartTime := by
  unfold AC.tryHead
  dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hr : U.restartTime = A.restartTime := by
    rw [← show (AC.walk sp A Φ t false).1.restartTime = A.restartTime from rfl, hw]
  split
  · rfl
  split
  · rfl
  split
  · exact hr
  rw [optimistic_restartTime, receive_restartTime, hr]

private theorem tick_restartTime (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tick sp A Φ t k).1.restartTime = A.restartTime := by
  classical
  simp only [AC.tick]
  split
  · rfl
  split
  · exact tryHead_restartTime ..
  split
  · generalize hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U
    have he : U.restartTime = A.restartTime := by
      rw [← hU]
      simp only [AC.regular, AC.record]
      split <;> (try split) <;> (try split_ifs) <;> rfl
    split
    · exact (receive_restartTime ..).trans he
    · exact he
  · rfl

private theorem onMessage_restartTime (L : Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.restartTime = L.node.ac.restartTime := by
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  change (AC.tryHead (params L) (AC.optimistic (params L)
    (AC.receive (params L) (eraseState L.node.ac) L.time m) Φ L.time)
    Φ L.time L.key).1.restartTime = _
  rw (config := {transparency := .default})
    [tryHead_restartTime, optimistic_restartTime, receive_restartTime]
  rfl

private theorem onBlock_restartTime (L : Local ep p) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.restartTime = L.node.ac.restartTime := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · rfl
  split
  · rfl
  rename_i fg _
  let A := eraseState L.node.ac
  let Φ := eraseFrame (Goldilocks.Node.frame {L.node with fg})
  let C := eraseBlock B
  let U := if ∃ D u, (D, u) ∈ A.blocks ∧ D.root = C.root then A else
    {A with blocks := (C, L.time) :: A.blocks}
  change (AC.tryHead (params L) (AC.optimistic (params L) U Φ L.time)
    Φ L.time L.key).1.restartTime = _
  rw (config := {transparency := .default}) [tryHead_restartTime, optimistic_restartTime]
  dsimp only [U]
  split <;> rfl

private def restartStamp (L : Local ep p) : WithBot Time := L.node.ac.restartTime

set_option backward.isDefEq.respectTransparency false in
private theorem ingest_restartTime (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : restartStamp (Family.ingest L o ds) = restartStamp L := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · split <;> rfl
  split
  · split
    · exact onMessage_restartTime _ _
    · rfl
  · split <;> rfl
  · rfl
  · rename_i i _
    split
    · rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations B.root
          (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)
        let U : Local ep p := {L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := Family.publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hW : restartStamp W = restartStamp L := onBlock_restartTime U B
        have go (b : Prop) (db : Decidable b) (rl : List (Wire.Object p.n)) certs rs :
            restartStamp
                (@ite _ b db {W with relay := rl, certificates := certs, reservations := rs} W) =
              restartStamp L := by
          split <;> exact hW
        exact go _ _ _ _ _
      · rfl
    · rfl

set_option backward.isDefEq.respectTransparency false in
private theorem release_restartTime (L : Local ep p) :
    restartStamp (Family.release L) = restartStamp L := by
  unfold Family.release
  dsimp only
  split <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem retry_restartTime (L : Local ep p) (k : Nat) :
    restartStamp (Family.retry k L) = restartStamp L := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    unfold Family.retry
    split
    · rfl
    · rw [ih, release_restartTime, ingest_restartTime]
      rfl

set_option backward.isDefEq.respectTransparency false in
private theorem process_restartTime (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : restartStamp (Family.process L o ds) = restartStamp L := by
  unfold Family.process
  apply List.foldlRecOn (motive := fun U => restartStamp U = restartStamp L) _ _
    (show restartStamp (Family.noteProposals L o.parts ds) = restartStamp L from rfl)
  intro U hu x _
  rwa [retry_restartTime, release_restartTime, ingest_restartTime]

set_option backward.isDefEq.respectTransparency false in
theorem recordOwn_restartTime (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    (Family.recordOwn L o ds).node.ac.restartTime = L.node.ac.restartTime := by
  change restartStamp (Family.recordOwn L o ds) = restartStamp L
  let R := Family.noteProposals L [o] ds
  let W := Family.release (Family.ingest R o ds)
  have hw : restartStamp (Family.retry (if L.atTick then 0 else W.pending.length) W) =
      restartStamp L := by
    rw [retry_restartTime, show restartStamp W = _ from
      (release_restartTime _).trans (ingest_restartTime R o ds)]
    rfl
  unfold Family.recordOwn
  dsimp only
  generalize Family.retry (if L.atTick then 0 else W.pending.length) W = U at hw ⊢
  split
  · split
    · rw [retry_restartTime]
      exact (onMessage_restartTime _ _).trans hw
    · exact hw
  · exact hw

set_option backward.isDefEq.respectTransparency false in
theorem act_restartTime (L : Local ep p) (d : Duty) :
    (Family.act L d).1.node.ac.restartTime = L.node.ac.restartTime := by
  change restartStamp (Family.act L d).1 = restartStamp L
  cases d with
  | tick t => exact tick_restartTime ..
  | receive t =>
    exact List.foldlRecOn (motive := fun U : Local ep p => restartStamp U = restartStamp L) L.inbox
      (fun U (o, ds) => Family.process U o ds) (Eq.refl (restartStamp L))
      (fun U h (o, ds) _ => (process_restartTime U o ds).trans h)
  | retry => exact retry_restartTime L _
  | release => exact release_restartTime L
  | propose s =>
    have he : (Goldilocks.Node.acProposal L.node L.time).1.ac.restartTime =
        L.node.ac.restartTime := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.restartTime = _
      unfold AC.proposal
      split <;> rfl
    simp only [Family.act]
    split <;> exact he
  | offer s => simp only [Family.act]; split <;> rfl
  | attest => simp only [Family.act]; split <;> (try split) <;> (try split) <;> rfl

private theorem tryHead_envelopes (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.envelopes = A.envelopes := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  simp only [AC.optimistic, AC.record]
  split <;> split_ifs <;> rfl

private theorem onMessage_envelopes (L : Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.envelopes =
      (AC.receive (params L) (eraseState L.node.ac) L.time m).envelopes := by
  classical
  let A := AC.receive (params L) (eraseState L.node.ac) L.time m
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  change (AC.tryHead (params L) (AC.optimistic (params L) A Φ L.time) Φ L.time
    L.key).1.envelopes = _
  rw (config := {transparency := .default}) [tryHead_envelopes]
  simp only [AC.optimistic, AC.record]
  split <;> split_ifs <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Unlike proposals and ballots, an exact authenticated envelope is neither buffered nor
slot-filtered. A fresh copy enters AC immediately; existing copies need the seen/store invariant. -/
private theorem ingest_envelope_of_fresh (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) {P : Envelope p.n}
    (hm : o.msg = .data (.ac (.envelope P))) (ha : Wire.authentic o (.envelope P))
    (hn : o ∉ L.seen) : (Family.ingest L o ds).node.ac.holds P := by
  classical
  have hf : ¬ Family.futureSlot L o := by simp [Family.futureSlot,hm]
  have hd : ¬ Family.missingDependency L o := by simp [Family.missingDependency,hm]
  have hr : ∃ t, (P,t) ∈ (AC.receive (params L) (eraseState L.node.ac) L.time
      (.envelope P)).envelopes := by
    simp only [AC.receive]
    split
    · rename_i h
      exact h
    · exact ⟨L.time,List.mem_cons_self⟩
  have hmsg : ∃ t, (P,t) ∈ (Goldilocks.Node.onMessage L.key L.node L.time
      (.envelope P)).1.ac.envelopes := (onMessage_envelopes L (.envelope P)).symm ▸ hr
  have hw : ¬ Wire.Forwarding o := (by rintro ⟨_, h | ⟨_, h⟩⟩ <;> rw [hm] at h <;> cases h)
  unfold Family.ingest
  dsimp only
  rw [ite_eq_right hw, ite_eq_right hn, ite_eq_right hf, ite_eq_right hd, hm]
  dsimp only
  rw [ite_eq_left ha]
  exact hmsg

private theorem onBlock_envelopes (L : Local ep p) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.envelopes = L.node.ac.envelopes := by
  classical
  simp only [Goldilocks.Node.onBlock]
  split
  · rfl
  split
  · rfl
  · rename_i fg hfg
    let Φ := eraseFrame (Goldilocks.Node.frame {L.node with fg})
    let A := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C,L.time) :: A.blocks}
    change (AC.tryHead (params L) (AC.optimistic (params L) U Φ L.time) Φ L.time
      L.key).1.envelopes = _
    refine (tryHead_envelopes ..).trans ?_
    simp only [AC.optimistic, AC.record]
    split <;> split_ifs <;> (dsimp only [U]; split <;> rfl)

private theorem receive_envelopes_subset (A : State sp.n) (t : Time) (m : Message sp.n) :
    A.envelopes ⊆ (AC.receive sp A t m).envelopes := by
  classical
  cases m with
  | head _ | ptc _ => exact List.Subset.refl _
  | observation _ | bid _ =>
    simp only [AC.receive]
    split <;> exact List.Subset.refl _
  | envelope _ =>
    simp only [AC.receive]
    split
    · exact List.Subset.refl _
    · exact fun _ h => List.mem_cons_of_mem _ h

set_option backward.isDefEq.respectTransparency false in
private theorem ingest_envelopes_subset (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    L.node.ac.envelopes ⊆ (Family.ingest L o ds).node.ac.envelopes := by
  classical
  unfold Family.ingest
  dsimp only
  by_cases hFwd : Wire.Forwarding o
  · rw [ite_eq_left hFwd]
  rw [ite_eq_right hFwd]
  by_cases hSeen : o ∈ L.seen
  · rw [ite_eq_left hSeen]
  rw [ite_eq_right hSeen]
  by_cases hFuture : Family.futureSlot L o
  · rw [ite_eq_left hFuture]
  rw [ite_eq_right hFuture]
  by_cases hDep : Family.missingDependency L o
  · rw [ite_eq_left hDep]
  rw [ite_eq_right hDep]
  cases ho : o.msg with
  | data b =>
    cases b with
    | ac m =>
      dsimp only
      by_cases ha : Wire.authentic o m
      · rw [ite_eq_left ha]
        exact (onMessage_envelopes L m).symm ▸
          receive_envelopes_subset (params L) (eraseState L.node.ac) L.time m
      · rw [ite_eq_right ha]
    | fg a =>
      dsimp only
      by_cases ha : o.auth = .signed a.val .fg ∧ a.WellFormed
      · rw [ite_eq_left ha]
        exact List.Subset.refl _
      · rw [ite_eq_right ha]
    | forwarded | forward _ | messageForward _ _ => exact List.Subset.refl _
  | item i =>
    dsimp only
    cases o.auth with
    | none => exact List.Subset.refl _
    | signed k role =>
      cases role <;> try exact List.Subset.refl _
      case proposer slot =>
        cases ds.lookup i with
        | none => exact List.Subset.refl _
        | some digest =>
          dsimp only
          let B := i.beacon ep.genesisRoot digest k
          by_cases h : (L.node.fg.blocks B.root).isNone ∧ i.slot = slot ∧
              i.header.bid.slot = slot ∧
              (∃ P, L.node.fg.blocks (Wire.parentRoot ep.genesisRoot i.parent) = some P ∧
                (i.header.parentPayload = none ∨
                  i.header.parentPayload = some P.acPayload.bid.digest)) ∧
              (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts,
                x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
              (i.header.bid.builder = k ∨ Wire.backed o.parts (.bid i.header.bid))
          · rw [ite_eq_left h]
            have go (W : Local ep p) (hW : L.node.ac.envelopes ⊆ W.node.ac.envelopes)
                (b : Prop) (db : Decidable b) (rl : List (Wire.Object p.n))
                (certs : List (Nat × PaymentEvidence p.n))
                (reservations : List (Bid p.n × Nat)) : L.node.ac.envelopes ⊆
                  (@ite _ b db {W with relay := rl, certificates := certs, reservations}
                    W).node.ac.envelopes :=
                by
              cases db with
              | isTrue hb => rw [ite_eq_left hb]; exact hW
              | isFalse hb => rw [ite_eq_right hb]; exact hW
            apply go
            let held := i.header.heads.held.filter fun v => v.slot + 1 = slot
            let U : Local ep p := {L with node := {L.node with ac := {L.node.ac with
              declarations := Function.update L.node.ac.declarations B.root
                (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)}}}
            exact (onBlock_envelopes U B).symm ▸ List.Subset.refl _
          · rw [ite_eq_right h]

set_option maxHeartbeats 600000 in
-- Dependent projection of the authenticated item branch includes the screening computation.
set_option backward.isDefEq.respectTransparency false in
private theorem ingest_envelope_source (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) {E : Envelope p.n} {u : Time}
    (he : (E, u) ∈ (Family.ingest L o ds).node.ac.envelopes)
    (hn : (E, u) ∉ L.node.ac.envelopes) :
    u = L.time ∧ o.msg = .data (.ac (.envelope E)) ∧
      Wire.authentic o (.envelope E) ∧ o ∉ L.seen := by
  classical
  unfold Family.ingest at he
  dsimp only at he
  by_cases hfwd : Wire.Forwarding o
  · rw [ite_eq_left hfwd] at he
    exact (hn he).elim
  rw [ite_eq_right hfwd] at he
  by_cases hseen : o ∈ L.seen
  · rw [ite_eq_left hseen] at he
    exact (hn he).elim
  rw [ite_eq_right hseen] at he
  by_cases hfuture : Family.futureSlot L o
  · rw [ite_eq_left hfuture] at he
    exact (hn he).elim
  rw [ite_eq_right hfuture] at he
  by_cases hdep : Family.missingDependency L o
  · rw [ite_eq_left hdep] at he
    exact (hn he).elim
  rw [ite_eq_right hdep] at he
  cases hm : o.msg with
  | data b =>
    rw [hm] at he
    cases b with
    | forwarded | forward _ | messageForward _ _ => exact (hn he).elim
    | fg a =>
      dsimp only at he
      by_cases ha : o.auth = .signed a.val .fg ∧ a.WellFormed
      · rw [ite_eq_left ha] at he
        exact (hn he).elim
      · rw [ite_eq_right ha] at he
        exact (hn he).elim
    | ac m =>
      dsimp only at he
      by_cases ha : Wire.authentic o m
      swap
      · rw [ite_eq_right ha] at he
        exact (hn he).elim
      rw [ite_eq_left ha] at he
      have he' : (E,u) ∈ (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.envelopes := he
      rw (config := {transparency := .default}) [onMessage_envelopes] at he'
      cases m with
      | envelope P =>
        simp only [AC.receive] at he'
        split at he'
        · exact (hn he').elim
        · rcases List.mem_cons.mp he' with h | h
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
            exact ⟨rfl,rfl,ha,hseen⟩
          · exact (hn h).elim
      | head _ | ptc _ => exact (hn he').elim
      | bid _ | observation _ =>
        simp only [AC.receive] at he'
        split at he' <;> exact (hn he').elim
  | item i =>
    rw [hm] at he
    dsimp only at he
    cases hAuth : o.auth with
    | none => rw [hAuth] at he; exact (hn he).elim
    | signed k role =>
      rw [hAuth] at he
      cases role <;> try exact (hn he).elim
      case proposer s =>
        cases hD : ds.lookup i with
        | none => rw [hD] at he; exact (hn he).elim
        | some dg =>
          rw [hD] at he
          dsimp only at he
          let B := i.beacon ep.genesisRoot dg k
          by_cases h : (L.node.fg.blocks B.root).isNone ∧ i.slot = s ∧ i.header.bid.slot = s ∧
              (∃ P, L.node.fg.blocks (Wire.parentRoot ep.genesisRoot i.parent) = some P ∧
                (i.header.parentPayload = none ∨
                  i.header.parentPayload = some P.acPayload.bid.digest)) ∧
              (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts,
                x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
              (i.header.bid.builder = k ∨ Wire.backed o.parts (.bid i.header.bid))
          · rw [ite_eq_left h] at he
            let held := i.header.heads.held.filter fun v => v.slot + 1 = s
            let decl := Function.update L.node.ac.declarations B.root
              (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)
            let U : Local ep p := {L with
              seen := o :: L.seen
              node := {L.node with ac := {L.node.ac with declarations := decl}}}
            let W := Family.publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
            have hw : W.node.ac.envelopes = L.node.ac.envelopes := onBlock_envelopes U B
            have go (b : Prop) (db : Decidable b) (rl : List (Wire.Object p.n))
                (cs : List (Nat × PaymentEvidence p.n))
                (rs : List (Bid p.n × Nat)) :
                let T := @ite _ b db {W with relay := rl, certificates := cs, reservations := rs} W
                (E,u) ∈ T.node.ac.envelopes → (E,u) ∈ W.node.ac.envelopes := by
              dsimp only
              cases db with
              | isTrue hb => rw [ite_eq_left hb]; exact id
              | isFalse hb => rw [ite_eq_right hb]; exact id
            have he := go _ _ _ _ _ he
            exact (hn (hw ▸ he)).elim
          · rw [ite_eq_right h] at he
            exact (hn he).elim

-- No ingress branch removes a relay entry; at most the delivered object itself is added.
set_option backward.isDefEq.respectTransparency false in
open Classical in
private theorem ingest_relay (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    (Family.ingest L o ds).relay = L.relay ∨ (Family.ingest L o ds).relay = o :: L.relay := by
  classical
  have hite : ∀ (T : Local ep p) (b : Prop) (db : Decidable b) (rl : List (Wire.Object p.n))
      (cs : List (Nat × PaymentEvidence p.n)) (rs : List (Bid p.n × Nat)),
      (@ite _ b db {T with relay := rl, certificates := cs, reservations := rs} T).relay = rl ∨
        (@ite _ b db {T with relay := rl, certificates := cs, reservations := rs} T).relay =
          T.relay := by
    intro T b db rl cs rs
    cases db with
    | isTrue hb => rw [ite_eq_left hb]; exact Or.inl rfl
    | isFalse hb => rw [ite_eq_right hb]; exact Or.inr rfl
  unfold Family.ingest
  dsimp only
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  cases hm : o.msg with
  | data b =>
    cases b with
    | forwarded | forward _ | messageForward _ _ => exact Or.inl rfl
    | fg a =>
      dsimp only
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    | ac m =>
      dsimp only
      split
      · change (if _ then o :: L.relay else L.relay) = _ ∨ (if _ then o :: L.relay else L.relay) = _
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
      · exact Or.inl rfl
  | item i =>
    dsimp only
    cases ha : o.auth with
    | none => exact Or.inl rfl
    | signed k role =>
      cases role <;> try exact Or.inl rfl
      cases hd : ds.lookup i with
      | none => exact Or.inl rfl
      | some _ =>
        dsimp only
        split
        · rcases hite .. with h | h
          · exact Or.inr h
          · exact Or.inl h
        · exact Or.inl rfl

private theorem release_envelopes (L : Local ep p) :
    (Family.release L).node.ac.envelopes = L.node.ac.envelopes := by
  classical
  simp only [Family.release]
  split <;> rfl

private theorem ingest_relay_subset (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : L.relay ⊆ (Family.ingest L o ds).relay := by
  rcases ingest_relay L o ds with h | h <;> rw [h]
  · exact fun _ => List.mem_cons_of_mem _

private theorem ingest_relay_closed (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) {S : Wire.Object p.n → Prop}
    (h : ∀ x ∈ L.relay, S x) (ho : S o) : ∀ x ∈ (Family.ingest L o ds).relay, S x := by
  rcases ingest_relay L o ds with hr | hr <;> rw [hr]
  · exact h
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ho
    · exact h x hx

private theorem release_relay (L : Local ep p) : (Family.release L).relay = L.relay := by
  classical
  simp only [Family.release]
  split <;> rfl

private theorem retry_relay_subset (L : Local ep p) (k : Nat) :
    L.relay ⊆ (Family.retry k L).relay := by
  classical
  induction k generalizing L with
  | zero => exact List.Subset.refl _
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact List.Subset.refl _
    · rename_i e _
      refine List.Subset.trans ?_ (ih _)
      rw [release_relay]
      exact ingest_relay_subset {L with pending := L.pending.erase e} e.1 e.2

private theorem ingest_pending_closed (U : Local ep p) (x : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) {S : Wire.Object p.n → Prop}
    (hU : ∀ e ∈ U.pending, S e.1) (hx : S x) :
    ∀ e ∈ (Family.ingest U x ds).pending, S e.1 := by
  classical
  unfold Family.ingest
  dsimp only
  split; · exact hU
  split; · exact hU
  split; · exact hU
  split
  · intro e he
    split at he
    · exact hU e he
    · rcases List.mem_append.mp he with he | he
      · exact hU e he
      · obtain rfl := List.mem_singleton.mp he
        exact hx
  split
  · split <;> exact hU
  · split <;> exact hU
  · exact hU
  · split
    · split
      · suffices ∀ (T : Local ep p) (b : Prop) (db : Decidable b) (rl : List (Wire.Object p.n))
            (cs : List (Nat × PaymentEvidence p.n)) (rs : List (Bid p.n × Nat)),
            (@ite _ b db {T with relay := rl, certificates := cs, reservations := rs} T).pending
                = T.pending by
          rw [this]
          exact hU
        intro T b db rl cs rs
        cases db with
        | isTrue hb => rw [ite_eq_left hb]
        | isFalse hb => rw [ite_eq_right hb]
      · exact hU
    · exact hU

private theorem release_pending (L : Local ep p) : (Family.release L).pending = L.pending := by
  classical
  simp only [Family.release]
  split <;> rfl

private theorem retry_relay_closed (L : Local ep p) (k : Nat) {S : Wire.Object p.n → Prop}
    (h : ∀ x ∈ L.relay, S x) (hp : ∀ x ∈ L.pending, S x.1) :
    (∀ x ∈ (Family.retry k L).relay, S x) ∧ (∀ x ∈ (Family.retry k L).pending, S x.1) := by
  classical
  induction k generalizing L with
  | zero => exact ⟨h,hp⟩
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact ⟨h,hp⟩
    · rename_i e he
      have hS := hp e (List.mem_of_find?_eq_some he)
      let U := {L with pending := L.pending.erase e}
      let W := Family.ingest U e.1 e.2
      apply ih
      · rw [release_relay]
        exact ingest_relay_closed U e.1 e.2 h hS
      · rw [release_pending]
        exact ingest_pending_closed U e.1 e.2 (fun x hx => hp x (List.mem_of_mem_erase hx)) hS

private theorem ingest_envelope_relay (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) {E : Envelope p.n} {u : Time}
    (he : (E, u) ∈ (Family.ingest L o ds).node.ac.envelopes)
    (hn : (E, u) ∉ L.node.ac.envelopes) : o ∈ (Family.ingest L o ds).relay := by
  classical
  obtain ⟨_,hm,ha,hs⟩ := ingest_envelope_source L o ds he hn
  have hf : ¬Family.futureSlot L o := by simp [Family.futureSlot,hm]
  have hd : ¬Family.missingDependency L o := by simp [Family.missingDependency,hm]
  have hw : ¬ Wire.Forwarding o := (by rintro ⟨_, h | ⟨_, h⟩⟩ <;> rw [hm] at h <;> cases h)
  unfold Family.ingest
  rw [ite_eq_right hw, ite_eq_right hs, ite_eq_right hf, ite_eq_right hd]
  dsimp only
  rw [hm]
  dsimp only
  rw [ite_eq_left ha]
  change o ∈ (if _ then o :: L.relay else L.relay)
  rw [ite_eq_left (fun x h => by cases h)]
  exact List.mem_cons_self

private def PendingItems (L : Local ep p) : Prop :=
  ∀ x ∈ L.pending, ∃ i, x.1.msg = .item i

private theorem PendingItems.ingest {L : Local ep p} (h : PendingItems L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    PendingItems (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · rename_i hd
    intro x hx
    split at hx
    · exact h x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact h x hx
      · obtain rfl := List.mem_singleton.mp hx
        obtain ⟨i,hi,_⟩ := hd
        exact ⟨i,hi⟩
  split
  · split <;> exact h
  · split <;> exact h
  · exact h
  · split
    · split
      · suffices ∀ (T : Local ep p) (b : Prop) (db : Decidable b) (rl : List (Wire.Object p.n))
            (cs : List (Nat × PaymentEvidence p.n)) (rs : List (Bid p.n × Nat)),
            (@ite _ b db {T with relay := rl, certificates := cs, reservations := rs} T).pending
                = T.pending by
          unfold PendingItems
          rw [this]
          exact h
        intro T b db rl cs rs
        cases db with
        | isTrue hb => rw [ite_eq_left hb]
        | isFalse hb => rw [ite_eq_right hb]
      · exact h
    · exact h

private theorem retry_envelopes_no_new (L : Local ep p) (h : PendingItems L) (k : Nat) :
    (Family.retry k L).node.ac.envelopes ⊆ L.node.ac.envelopes ∧
      PendingItems (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact ⟨List.Subset.refl _,h⟩
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact ⟨List.Subset.refl _,h⟩
    · rename_i e he
      let U := {L with pending := L.pending.erase e}
      let W := Family.ingest U e.1 e.2
      have hu : PendingItems U := fun x hx => h x (List.erase_subset hx)
      have hW : PendingItems (Family.release W) := by
        unfold Family.release
        dsimp only
        split <;> exact hu.ingest e.1 e.2
      have heq : (Family.release W).node.ac.envelopes ⊆ L.node.ac.envelopes := by
        rw [release_envelopes]
        intro x hx
        by_contra hn
        obtain ⟨_,hm,_,_⟩ := ingest_envelope_source U e.1 e.2 hx hn
        obtain ⟨i,hi⟩ := h e (List.mem_of_find?_eq_some he)
        rw [hi] at hm
        cases hm
      obtain ⟨hR,hp⟩ := ih (Family.release W) hW
      exact ⟨List.Subset.trans hR heq,hp⟩

private theorem retry_envelopes_subset (L : Local ep p) (k : Nat) :
    L.node.ac.envelopes ⊆ (Family.retry k L).node.ac.envelopes := by
  induction k generalizing L with
  | zero => exact List.Subset.refl _
  | succ k ih =>
    classical
    simp only [Family.retry]
    split
    · exact List.Subset.refl _
    · rename_i e he
      let U := {L with pending := L.pending.erase e}
      let W := Family.ingest U e.1 e.2
      exact List.Subset.trans (ingest_envelopes_subset U e.1 e.2)
        ((release_envelopes W) ▸ ih (Family.release W))

private theorem process_envelopes_subset (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    L.node.ac.envelopes ⊆ (Family.process L o ds).node.ac.envelopes := by
  unfold Family.process
  exact List.foldlRecOn (motive := fun U : Local ep p =>
    L.node.ac.envelopes ⊆ U.node.ac.envelopes)
    _ _ (List.Subset.refl _) fun U hu x _ => by
      let W := Family.ingest U x ds
      exact List.Subset.trans hu (List.Subset.trans (ingest_envelopes_subset U x ds)
        ((release_envelopes W) ▸ retry_envelopes_subset (Family.release W) _))

theorem recordOwn_envelopes_subset (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    L.node.ac.envelopes ⊆ (Family.recordOwn L o ds).node.ac.envelopes := by
  let R := Family.noteProposals L [o] ds
  let W := Family.ingest R o ds
  let Z := Family.release W
  let U := Family.retry (if L.atTick then 0 else Z.pending.length) Z
  have hU : L.node.ac.envelopes ⊆ U.node.ac.envelopes :=
    List.Subset.trans (ingest_envelopes_subset R o ds)
      ((release_envelopes W) ▸ retry_envelopes_subset Z _)
  have hobs (e : Envelope p.n) : L.node.ac.envelopes ⊆
      (let T := Family.publish U none (Goldilocks.Node.onMessage U.key U.node
        U.time (.observation ⟨e.slot,e.root,e.payload⟩))
       Family.retry (if L.atTick then 0 else T.pending.length) T).node.ac.envelopes := by
    let m : Message p.n := .observation ⟨e.slot,e.root,e.payload⟩
    let T := Family.publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)
    have hT : U.node.ac.envelopes ⊆ T.node.ac.envelopes :=
      (onMessage_envelopes U m).symm ▸
        receive_envelopes_subset (params U) (eraseState U.node.ac) U.time m
    exact List.Subset.trans hU (List.Subset.trans hT
      (retry_envelopes_subset T (if L.atTick then 0 else T.pending.length)))
  classical
  simp only [Family.recordOwn]
  cases hm : o.msg with
  | item _ => exact hU
  | data b =>
    cases b with
    | ac m =>
      cases m <;> try exact hU
      case envelope e =>
        dsimp only
        by_cases he : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
            ∃ B u, (B,u) ∈ U.node.ac.blocks ∧ e.Binds B id
        · rw [ite_eq_left he]; exact hobs e
        · rw [ite_eq_right he]; exact hU
    | _ => exact hU

private theorem PendingItems.release {L : Local ep p} (h : PendingItems L) :
    PendingItems (Family.release L) := by
  classical
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem process_envelope_source {L : Local ep p} (hL : PendingItems L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) {E : Envelope p.n} {u : Time} :
    PendingItems (Family.process L o ds) ∧ (Family.process L o ds).time = L.time ∧
    L.relay ⊆ (Family.process L o ds).relay ∧
    ((E,u) ∈ (Family.process L o ds).node.ac.envelopes →
      (E,u) ∈ L.node.ac.envelopes ∨ u = L.time ∧
        Wire.backed (Family.process L o ds).relay (.envelope E)) := by
  let R := Family.noteProposals L o.parts ds
  let step := fun (U : Local ep p) x =>
    let W := Family.release (Family.ingest U x ds)
    Family.retry W.pending.length W
  change PendingItems (o.parts.reverse.foldl step R) ∧ _
  have h := List.foldlRecOn (motive := fun U =>
    PendingItems U ∧ U.time = L.time ∧ L.relay ⊆ U.relay ∧ ((E,u) ∈ U.node.ac.envelopes →
      (E,u) ∈ L.node.ac.envelopes ∨ u = L.time ∧ Wire.backed U.relay (.envelope E)))
    o.parts.reverse step (b := R)
    (show PendingItems R ∧ R.time = L.time ∧ L.relay ⊆ R.relay ∧ _ from
      ⟨hL,rfl,List.Subset.refl _,Or.inl⟩)
    (fun U hU x _ => by
      let W := Family.release (Family.ingest U x ds)
      obtain ⟨hsub,hp⟩ := retry_envelopes_no_new W (hU.1.ingest x ds).release W.pending.length
      have hrelay : (Family.ingest U x ds).relay ⊆ (Family.retry W.pending.length W).relay := by
        rw [← release_relay (Family.ingest U x ds)]
        exact retry_relay_subset W W.pending.length
      have hs := List.Subset.trans (ingest_relay_subset U x ds) hrelay
      have htime := (congrArg Prod.snd (Family.ingest_key_time U x ds)).trans hU.2.1
      refine ⟨hp,?_,List.Subset.trans hU.2.2.1 hs,?_⟩
      · have htRelease (T : Local ep p) : (Family.release T).time = T.time := by
          classical
          unfold Family.release
          dsimp only
          split <;> rfl
        have htRetry (k : Nat) (T : Local ep p) : (Family.retry k T).time = T.time := by
          classical
          induction k generalizing T with
          | zero => rfl
          | succ k ih =>
            simp only [Family.retry]
            split
            · rfl
            · rw [ih,htRelease]
              exact congrArg Prod.snd (Family.ingest_key_time _ _ _)
        change (Family.retry W.pending.length W).time = L.time
        rw [htRetry, show W.time = _ from htRelease (Family.ingest U x ds)]
        exact htime
      · intro he
        have hxen : (E,u) ∈ (Family.ingest U x ds).node.ac.envelopes :=
          (release_envelopes _) ▸ hsub he
        by_cases h : (E,u) ∈ U.node.ac.envelopes
        · rcases hU.2.2.2 h with h | ⟨ht,y,hy,hm,ha⟩
          · exact Or.inl h
          · exact Or.inr ⟨ht,y,hs hy,hm,ha⟩
        · obtain ⟨ht,hm,ha,_⟩ := ingest_envelope_source U x ds hxen h
          exact Or.inr ⟨ht.trans hU.2.1,x,hrelay (ingest_envelope_relay U x ds hxen h),hm,ha⟩)
  exact h

set_option maxHeartbeats 600000 in
-- The two scratch states of recordOwn reduce through the dependent node adapter.
private theorem recordOwn_envelope_source {L : Local ep p} (hL : PendingItems L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) {E : Envelope p.n} {u : Time} :
    PendingItems (Family.recordOwn L o ds) ∧
    ((E,u) ∈ (Family.recordOwn L o ds).node.ac.envelopes →
      (E,u) ∈ L.node.ac.envelopes ∨ u = L.time ∧
        o.msg = .data (.ac (.envelope E)) ∧ Wire.authentic o (.envelope E)) := by
  let R := Family.noteProposals L [o] ds
  have hR : PendingItems R := hL
  let W := Family.ingest R o ds
  let Z := Family.release W
  let U := Family.retry (if L.atTick then 0 else Z.pending.length) Z
  have hU := retry_envelopes_no_new Z (hR.ingest o ds).release
    (if L.atTick then 0 else Z.pending.length)
  have source {T : Local ep p} (hT : PendingItems T)
      (hs : T.node.ac.envelopes ⊆ U.node.ac.envelopes) :
      PendingItems T ∧ ((E,u) ∈ T.node.ac.envelopes →
        (E,u) ∈ L.node.ac.envelopes ∨ u = L.time ∧
          o.msg = .data (.ac (.envelope E)) ∧ Wire.authentic o (.envelope E)) := by
    refine ⟨hT,fun he => ?_⟩
    by_cases h : (E,u) ∈ L.node.ac.envelopes
    · exact Or.inl h
    · have hW : (E,u) ∈ W.node.ac.envelopes := (release_envelopes W) ▸ hU.1 (hs he)
      obtain ⟨ht,hm,ha,_⟩ := ingest_envelope_source R o ds hW h
      exact Or.inr ⟨ht,hm,ha⟩
  apply source
  classical
  all_goals
    simp only [Family.recordOwn]
    cases hm : o.msg with
    | item _ => first | exact hU.2 | exact List.Subset.refl _
    | data b =>
      cases b with
      | ac m =>
        cases m <;> try first | exact hU.2 | exact List.Subset.refl _
        case envelope e =>
          dsimp only
          by_cases he : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
              ∃ B u, (B,u) ∈ U.node.ac.blocks ∧ e.Binds B id
          · rw [ite_eq_left he]
            let m : Message p.n := .observation ⟨e.slot,e.root,e.payload⟩
            let T := Family.publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)
            have hT : PendingItems T := hU.2
            obtain ⟨hs,hp⟩ := retry_envelopes_no_new T hT (if L.atTick then 0 else T.pending.length)
            first
            | exact hp
            | have heq : T.node.ac.envelopes = U.node.ac.envelopes := by
                calc
                  _ = (AC.receive (params U) (eraseState U.node.ac) U.time m).envelopes :=
                    onMessage_envelopes U m
                  _ = _ := by
                    simp only [m,AC.receive]
                    split <;> rfl
              exact List.Subset.trans hs (heq ▸ List.Subset.refl _)
          · rw [ite_eq_right he]
            all_goals exact hU.2
      | fg _ => first | exact hU.2 | exact List.Subset.refl _
      | forwarded | forward _ | messageForward _ _ => first | exact hU.2 | exact List.Subset.refl _

private theorem tick_envelopes (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tick sp A Φ t k).1.envelopes = A.envelopes := by
  classical
  unfold AC.tick
  dsimp only
  split
  · rfl
  split
  · exact tryHead_envelopes sp A Φ t k
  split
  · generalize hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U
    have hU : U.envelopes = A.envelopes := by
      rw [← hU]
      simp only [AC.regular, AC.record]
      split <;> (try split) <;> (try split_ifs) <;> rfl
    split <;> exact hU
  · rfl

private theorem act_envelope_source {L : Local ep p} (h : PendingItems L) (d : Duty)
    {E : Envelope p.n} {u : Time} : PendingItems (Family.act L d).1 ∧
    ((E,u) ∈ (Family.act L d).1.node.ac.envelopes → (E,u) ∈ L.node.ac.envelopes ∨
      ∃ t, d = .receive t ∧ u = t ∧ Wire.backed (Family.act L d).1.relay (.envelope E)) := by
  classical
  cases d with
  | tick t =>
    refine ⟨h,fun he => Or.inl ?_⟩
    change (E,u) ∈ (AC.tick (params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).1.envelopes at he
    rw (config := {transparency := .default}) [tick_envelopes] at he
    exact he
  | receive t =>
    let M (U : Local ep p) := PendingItems U ∧ U.time = t ∧
      ((E,u) ∈ U.node.ac.envelopes → (E,u) ∈ L.node.ac.envelopes ∨
        u = t ∧ Wire.backed U.relay (.envelope E))
    have h₀ : M {L with time := t, inbox := []} := ⟨h,rfl,Or.inl⟩
    have hr := List.foldlRecOn (motive := M) L.inbox (fun U (o, ds) => Family.process U o ds)
      h₀ (fun U hU x _ => by
        obtain ⟨hp,hs,hsr,hh⟩ := process_envelope_source (E := E) (u := u) hU.1 x.1 x.2
        refine ⟨hp, hs.trans hU.2.1, fun he => ?_⟩
        rcases hh he with hold | ⟨ht,hb⟩
        · rcases hU.2.2 hold with old | ⟨ht,y,hy,hm,ha⟩
          · exact Or.inl old
          · exact Or.inr ⟨ht,y,hsr hy,hm,ha⟩
        · exact Or.inr ⟨ht.trans hU.2.1,hb⟩)
    refine ⟨hr.1,fun he => ?_⟩
    rcases hr.2.2 he with he | ⟨hu, hb⟩
    · exact Or.inl he
    · exact Or.inr ⟨t,rfl,hu,hb⟩
  | retry =>
    obtain ⟨hs, hp⟩ := retry_envelopes_no_new L h L.pending.length
    exact ⟨hp, fun he => Or.inl (hs he)⟩
  | release => exact ⟨h.release,fun he => Or.inl ((release_envelopes L) ▸ he)⟩
  | propose s =>
    have he : (Goldilocks.Node.acProposal L.node L.time).1.ac.envelopes = L.node.ac.envelopes := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.envelopes = _
      simp only [AC.proposal]
      split <;> rfl
    simp only [Family.act]
    split <;> exact ⟨h,fun h => Or.inl (he ▸ h)⟩
  | offer s =>
    simp only [Family.act]
    by_cases hc : ep.bidValue L.key.val ≤ ep.collateral L.key.val
    · rw [ite_eq_left hc]; exact ⟨h,Or.inl⟩
    · rw [ite_eq_right hc]; exact ⟨h,Or.inl⟩
  | attest =>
    simp only [Family.act]
    by_cases ht : (params L).toParams.IsPublic L.time
    · rw [ite_eq_right (not_not_intro ht)]
      cases hb : (Goldilocks.Node.acToFG L.node L.time).2.2 with
      | none => exact ⟨h,Or.inl⟩
      | some B =>
        dsimp only
        cases (Goldilocks.Node.acToFG L.node L.time).1.fg.attest
            (Goldilocks.Node.acToFG L.node L.time).1.record L.key B <;> exact ⟨h,Or.inl⟩
    · rw [ite_eq_left ht]; exact ⟨h,Or.inl⟩

theorem act_envelopes_subset (L : Local ep p) (d : Duty) :
    L.node.ac.envelopes ⊆ (Family.act L d).1.node.ac.envelopes := by
  cases d with
  | tick t =>
    change L.node.ac.envelopes ⊆ (AC.tick (params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).1.envelopes
    exact (tick_envelopes ..).symm ▸ List.Subset.refl _
  | receive t =>
    exact List.foldlRecOn (motive := fun U : Local ep p =>
      L.node.ac.envelopes ⊆ U.node.ac.envelopes) L.inbox
      (fun U (o, ds) => Family.process U o ds)
      (show L.node.ac.envelopes ⊆ ({L with inbox := [], time := t}).node.ac.envelopes from
        List.Subset.refl _) (fun U h (o, ds) _ =>
        List.Subset.trans h (process_envelopes_subset U o ds))
  | retry => exact retry_envelopes_subset L _
  | release => exact (release_envelopes L).symm ▸ List.Subset.refl _
  | propose s =>
    have h : (Goldilocks.Node.acProposal L.node L.time).1.ac.envelopes = L.node.ac.envelopes := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.envelopes = _
      simp only [AC.proposal]
      split <;> rfl
    simp only [Family.act]
    split <;> exact h.symm ▸ List.Subset.refl _
  | offer s =>
    simp only [Family.act]
    by_cases h : ep.bidValue L.key.val ≤ ep.collateral L.key.val
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
  | attest =>
    simp only [Family.act]
    by_cases h : (params L).toParams.IsPublic L.time
    · rw [ite_eq_right (not_not_intro h)]
      cases hb : (Goldilocks.Node.acToFG L.node L.time).2.2 with
      | none => exact List.Subset.refl _
      | some B =>
        dsimp only
        cases (Goldilocks.Node.acToFG L.node L.time).1.fg.attest
            (Goldilocks.Node.acToFG L.node L.time).1.record L.key B <;> exact List.Subset.refl _
    · rw [ite_eq_left h]

private theorem recordOwn_relay_subset (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : L.relay ⊆ (Family.recordOwn L o ds).relay := by
  classical
  let R := Family.noteProposals L [o] ds
  let W := Family.release (Family.ingest R o ds)
  have hs (k : Nat) : L.relay ⊆ (Family.retry k W).relay := by
    refine List.Subset.trans (ingest_relay_subset R o ds) ?_
    rw [← release_relay (Family.ingest R o ds)]
    exact retry_relay_subset W k
  have hT (k k' : Nat) (m : Message p.n) : L.relay ⊆ (Family.retry k' (Family.publish
      (Family.retry k W) none (Goldilocks.Node.onMessage (Family.retry k W).key
        (Family.retry k W).node (Family.retry k W).time m))).relay :=
    List.Subset.trans (hs k) (retry_relay_subset (Family.publish (Family.retry k W) none
      (Goldilocks.Node.onMessage (Family.retry k W).key (Family.retry k W).node
        (Family.retry k W).time m)) k')
  unfold Family.recordOwn
  dsimp only
  generalize hgU : Family.retry (if L.atTick then 0 else W.pending.length) W = U
  repeat' split
  all_goals (subst hgU; first | exact hs _ | exact hT _ _ _)

private theorem act_relay_subset (L : Local ep p) (d : Duty) :
    L.relay ⊆ (Family.act L d).1.relay := by
  classical
  cases d with
  | tick _ => exact List.Subset.refl _
  | receive t =>
    exact List.foldlRecOn (motive := fun U : Local ep p => L.relay ⊆ U.relay) L.inbox
      (fun U (o, ds) => Family.process U o ds)
      (show L.relay ⊆ ({L with inbox := [], time := t}).relay from List.Subset.refl _)
      (fun U h (o, ds) _ => by
        change L.relay ⊆ (Family.process U o ds).relay
        unfold Family.process
        apply List.foldlRecOn (motive := fun W : Local ep p => L.relay ⊆ W.relay) _ _
          (show L.relay ⊆ (Family.noteProposals U o.parts ds).relay from h)
        intro W hW x _
        let Z := Family.release (Family.ingest W x ds)
        exact List.Subset.trans (List.Subset.trans hW (ingest_relay_subset W x ds))
          (show (Family.ingest W x ds).relay ⊆ (Family.retry Z.pending.length Z).relay by
            rw [← release_relay (Family.ingest W x ds)]
            exact retry_relay_subset Z Z.pending.length))
  | retry => exact retry_relay_subset L _
  | release => exact (release_relay L).symm ▸ List.Subset.refl _
  | propose _ | offer _ => simp only [Family.act]; split <;> exact List.Subset.refl _
  | attest => simp only [Family.act]; split; · exact List.Subset.refl _
              split; · exact List.Subset.refl _
              split <;> exact List.Subset.refl _

private def RelayFrom (S : Wire.Object p.n → Prop) (L : Local ep p) : Prop :=
  (∀ x ∈ L.relay, S x) ∧ (∀ x ∈ L.pending, S x.1)

private theorem RelayFrom.ingest {S : Wire.Object p.n → Prop} {L : Local ep p}
    (h : RelayFrom S L) (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) (ho : S o) :
    RelayFrom S (Family.ingest L o ds) :=
  ⟨ingest_relay_closed L o ds h.1 ho,ingest_pending_closed L o ds h.2 ho⟩

private theorem RelayFrom.release {S : Wire.Object p.n → Prop} {L : Local ep p}
    (h : RelayFrom S L) : RelayFrom S (Family.release L) := by
  unfold RelayFrom at *
  rwa [release_relay, release_pending]

private theorem RelayFrom.retry {S : Wire.Object p.n → Prop} {L : Local ep p}
    (h : RelayFrom S L) (k : Nat) : RelayFrom S (Family.retry k L) :=
  retry_relay_closed L k h.1 h.2

private theorem RelayFrom.process {S : Wire.Object p.n → Prop} {L : Local ep p}
    (h : RelayFrom S L) (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, S x) : RelayFrom S (Family.process L o ds) :=
  List.foldlRecOn (motive := RelayFrom S) _ _
    (show RelayFrom S (Family.noteProposals L o.parts ds) from h) fun _ hU x hx =>
    ((hU.ingest x ds (ho x (List.mem_reverse.mp hx))).release).retry _

private theorem RelayFrom.recordOwn {S : Wire.Object p.n → Prop} {L : Local ep p}
    (h : RelayFrom S L) (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) (ho : S o) :
    RelayFrom S (Family.recordOwn L o ds) := by
  classical
  let R := Family.noteProposals L [o] ds
  have hR : RelayFrom S R := h
  let W := Family.release (Family.ingest R o ds)
  have hU (k : Nat) : RelayFrom S (Family.retry k W) := (hR.ingest o ds ho).release.retry _
  unfold Family.recordOwn
  dsimp only
  generalize hgU : Family.retry (if L.atTick then 0 else W.pending.length) W = U
  repeat' split
  all_goals (subst hgU; first | exact hU _ |
    exact (show RelayFrom S (Family.publish _ none _) from hU _).retry _)

private theorem RelayFrom.act {S : Wire.Object p.n → Prop} {L : Local ep p}
    (h : RelayFrom S L) (d : Duty)
    (hi : ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, S x) : RelayFrom S (Family.act L d).1 := by
  classical
  cases d with
  | receive t =>
    exact List.foldlRecOn (motive := RelayFrom S) L.inbox (fun U (o, ds) => Family.process U o ds)
      (show RelayFrom S {L with inbox := [], time := t} from h)
      (fun U hU (o, ds) he => hU.process o ds (hi (o, ds) he))
  | tick _ => exact h
  | retry => exact h.retry _
  | release => exact h.release
  | offer _ | propose _ => simp only [Family.act]; split <;> exact h
  | attest => simp only [Family.act]; split; · exact h
              split; · exact h
              split <;> exact h

private theorem ingest_inbox (U : Local ep p) (x : Wire.Object p.n)
    (xs : List (Wire.Item p.n × Nat)) : (Family.ingest U x xs).inbox = U.inbox := by
  classical
  unfold Family.ingest
  dsimp only
  split; · rfl
  split; · rfl
  split; · rfl
  split; · split <;> rfl
  split
  · split <;> rfl
  · split <;> rfl
  · rfl
  · split
    · split
      · suffices ∀ (T : Local ep p) (b : Prop) (db : Decidable b) (rl : List (Wire.Object p.n))
            (cs : List (Nat × PaymentEvidence p.n)) (rs : List (Bid p.n × Nat)),
            (@ite _ b db {T with relay := rl, certificates := cs, reservations := rs} T).inbox
                = T.inbox by
          exact this ..
        intro T b db rl cs rs
        cases db with
        | isTrue hb => rw [ite_eq_left hb]
        | isFalse hb => rw [ite_eq_right hb]
      · rfl
    · rfl

private theorem release_inbox (U : Local ep p) : (Family.release U).inbox = U.inbox := by
  classical
  simp only [Family.release]
  split <;> rfl

private theorem retry_inbox (U : Local ep p) (k : Nat) : (Family.retry k U).inbox = U.inbox := by
  classical
  induction k generalizing U with
  | zero => rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · rfl
    · rw [ih,release_inbox,ingest_inbox]

private theorem process_inbox (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : (Family.process L o ds).inbox = L.inbox := by
  unfold Family.process
  apply List.foldlRecOn (motive := fun U : Local ep p => U.inbox = L.inbox) _ _
    (show (Family.noteProposals L o.parts ds).inbox = L.inbox from rfl)
  intro U h x _
  rw [retry_inbox,release_inbox,ingest_inbox,h]

private theorem recordOwn_inbox (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : (Family.recordOwn L o ds).inbox = L.inbox := by
  classical
  let W := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hU (k : Nat) : (Family.retry k W).inbox = L.inbox := by
    rw [retry_inbox,release_inbox,ingest_inbox]
    rfl
  unfold Family.recordOwn
  dsimp only
  generalize hgU : Family.retry (if L.atTick then 0 else W.pending.length) W = U
  repeat' split
  all_goals (subst hgU; first | exact hU _ | (rw [retry_inbox]; exact hU _))

set_option backward.isDefEq.respectTransparency false in
private theorem ingest_receipts (U : Local ep p) (x : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    (Family.ingest U x ds).node.ac.proposalReceipts = U.node.ac.proposalReceipts := by
  classical
  have onMsg (L : Local ep p) (m : Message p.n) :
      (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.proposalReceipts =
        L.node.ac.proposalReceipts :=
    (tryHead_receipts ..).trans ((optimistic_receipts ..).trans (receive_receipts ..))
  have onBlock (L : Local ep p) (B : Beacon p.n) :
      (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.proposalReceipts =
        L.node.ac.proposalReceipts := by
    unfold Goldilocks.Node.onBlock
    split; · rfl
    split; · rfl
    exact (tryHead_receipts ..).trans ((optimistic_receipts ..).trans (by split <;> rfl))
  unfold Family.ingest
  dsimp only
  by_cases hw : Wire.Forwarding x
  · rw [ite_eq_left hw]
  rw [ite_eq_right hw]
  by_cases hs : x ∈ U.seen
  · rw [ite_eq_left hs]
  rw [ite_eq_right hs]
  by_cases hf : futureSlot U x
  · rw [ite_eq_left hf]
  rw [ite_eq_right hf]
  by_cases hd : missingDependency U x
  · rw [ite_eq_left hd]
  rw [ite_eq_right hd]
  cases hm : x.msg with
  | data b =>
    cases b with
    | ac m =>
      dsimp only
      by_cases h : Wire.authentic x m
      · rw [ite_eq_left h]; exact onMsg ..
      · rw [ite_eq_right h]
    | fg a =>
      dsimp only
      by_cases h : x.auth = .signed a.val .fg ∧ a.WellFormed
      · rw [ite_eq_left h]; rfl
      · rw [ite_eq_right h]
    | _ => rfl
  | item i =>
    dsimp only
    cases ha : x.auth with
    | signed k role =>
      cases role <;> try rfl
      case proposer slot =>
        cases ds.lookup i with
        | none => rfl
        | some digest =>
          dsimp only
          let B := i.beacon ep.genesisRoot digest k
          by_cases h : (U.node.fg.blocks B.root).isNone ∧ i.slot = slot ∧
              i.header.bid.slot = slot ∧
              (∃ P, U.node.fg.blocks (Wire.parentRoot ep.genesisRoot i.parent) = some P ∧
                (i.header.parentPayload = none ∨
                  i.header.parentPayload = some P.acPayload.bid.digest)) ∧
              (∀ a ∈ i.atts, a.WellFormed ∧ ∃ o ∈ x.parts,
                o.auth = .signed a.val .fg ∧ o.msg = .data (.fg a)) ∧
              (i.header.bid.builder = k ∨ Wire.backed x.parts (.bid i.header.bid))
          · have go (L : Local ep p) (b : Prop) (db : Decidable b)
                (cs : List (Nat × PaymentEvidence p.n)) (rs : List (Bid p.n × Nat)) :
                (let W := @ite _ b db
                   {L with relay := x :: L.relay, certificates := cs, reservations := rs} L
                 W.node.ac.proposalReceipts) = L.node.ac.proposalReceipts := by
              dsimp only
              cases db with
              | isTrue hb => rw [ite_eq_left hb]
              | isFalse hb => rw [ite_eq_right hb]
            rw [ite_eq_left h]
            apply Eq.trans (go ..)
            let held := i.header.heads.held.filter fun v => v.slot + 1 = slot
            let L : Local ep p := {U with node := {U.node with ac := {U.node.ac with
              declarations := Function.update U.node.ac.declarations B.root
                (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)}}}
            exact onBlock L B
          · rw [ite_eq_right h]
    | _ => rfl

private theorem release_receipts (U : Local ep p) :
    (Family.release U).node.ac.proposalReceipts = U.node.ac.proposalReceipts := by
  unfold Family.release
  dsimp only
  split <;> rfl

private theorem retry_receipts (U : Local ep p) (k : Nat) :
    (Family.retry k U).node.ac.proposalReceipts = U.node.ac.proposalReceipts := by
  induction k generalizing U with
  | zero => rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · rfl
    · rw [ih, release_receipts, ingest_receipts]

private def SeenEnvelopes (L : Local ep p) : Prop :=
  ∀ E, Wire.backed L.seen (.envelope E) → L.node.ac.holds E

set_option backward.isDefEq.respectTransparency false in
private theorem SeenEnvelopes.ingest {L : Local ep p} (h : SeenEnvelopes L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    SeenEnvelopes (Family.ingest L o ds) := by
  classical
  let U := Family.ingest L o ds
  have old (E : Envelope p.n) (hw : L.node.ac.holds E) : U.node.ac.holds E :=
    ⟨hw.choose, ingest_envelopes_subset L o ds hw.choose_spec⟩
  have seen : U.seen ⊆ o :: L.seen := by
    unfold U Family.ingest
    dsimp only
    split
    · exact fun _ hx => List.mem_cons_of_mem _ hx
    split
    · exact fun _ hx => List.mem_cons_of_mem _ hx
    split
    · exact fun _ hx => List.mem_cons_of_mem _ hx
    split
    · exact fun _ hx => List.mem_cons_of_mem _ hx
    split
    · split <;> exact List.Subset.refl _
    · split <;> exact List.Subset.refl _
    · exact List.Subset.refl _
    · split
      · split
        · simp only [apply_ite (f := Local.seen), publish_seen, ite_self]
          exact List.Subset.refl _
        · exact List.Subset.refl _
      · exact List.Subset.refl _
  rintro E ⟨x,hx,hm,ha⟩
  rcases List.mem_cons.mp (seen hx) with rfl | hx
  · by_cases ho : x ∈ L.seen
    · exact old E (h E ⟨x,ho,hm,ha⟩)
    · exact ingest_envelope_of_fresh L x ds hm ha ho
  · exact old E (h E ⟨x,hx,hm,ha⟩)

private theorem SeenEnvelopes.release {L : Local ep p} (h : SeenEnvelopes L) :
    SeenEnvelopes (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem SeenEnvelopes.retry {L : Local ep p} (h : SeenEnvelopes L) (k : Nat) :
    SeenEnvelopes (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have h' : SeenEnvelopes {L with pending := L.pending.erase e} := h
      exact ih (h'.ingest e.1 e.2).release

private theorem process_holds_part {L : Local ep p} (h : SeenEnvelopes L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) {E : Envelope p.n}
    (he : Wire.backed o.parts (.envelope E)) : (Family.process L o ds).node.ac.holds E := by
  classical
  obtain ⟨x,hx,hm,ha⟩ := he
  unfold Family.process
  let R := Family.noteProposals L o.parts ds
  have hR : SeenEnvelopes R := h
  let step := fun (U : Local ep p) y =>
    let W := Family.release (Family.ingest U y ds)
    Family.retry W.pending.length W
  have stepSeen (U : Local ep p) (hU : SeenEnvelopes U) (y : Wire.Object p.n) :
      SeenEnvelopes (step U y) := (hU.ingest y ds).release.retry _
  have keep (U : Local ep p) (y : Wire.Object p.n) :
      U.node.ac.envelopes ⊆ (step U y).node.ac.envelopes :=
    List.Subset.trans (ingest_envelopes_subset U y ds)
      ((release_envelopes _) ▸ retry_envelopes_subset _ _)
  have contains (U : Local ep p) (hU : SeenEnvelopes U) : (step U x).node.ac.holds E := by
    by_cases hn : x ∈ U.seen
    · obtain ⟨t,ht⟩ := hU E ⟨x,hn,hm,ha⟩
      exact ⟨t,keep U x ht⟩
    · obtain ⟨t,ht⟩ := ingest_envelope_of_fresh U x ds hm ha hn
      exact ⟨t,retry_envelopes_subset _ _ ((release_envelopes _).symm ▸ ht)⟩
  change (o.parts.reverse.foldl step R).node.ac.holds E
  have hx' : x ∈ o.parts.reverse := List.mem_reverse.mpr hx
  obtain ⟨front,back,hs⟩ := List.mem_iff_append.mp hx'
  rw [hs,List.foldl_append,List.foldl_cons]
  have hf : SeenEnvelopes (front.foldl step R) :=
    List.foldlRecOn front step hR (fun U hu y _ => stepSeen U hu y)
  exact List.foldlRecOn (motive := fun U => U.node.ac.holds E) back step
    (contains _ hf) fun U ⟨t,ht⟩ y _ => ⟨t,keep U y ht⟩

private theorem SeenEnvelopes.process {L : Local ep p} (h : SeenEnvelopes L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    SeenEnvelopes (Family.process L o ds) := by
  unfold Family.process
  exact List.foldlRecOn (motive := SeenEnvelopes) _ _
    (show SeenEnvelopes (Family.noteProposals L o.parts ds) from h) fun U hu y _ =>
    (hu.ingest y ds).release.retry _

private theorem SeenEnvelopes.recordOwn {L : Local ep p} (h : SeenEnvelopes L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    SeenEnvelopes (Family.recordOwn L o ds) := by
  classical
  let R := Family.noteProposals L [o] ds
  have hR : SeenEnvelopes R := h
  let W := Family.release (Family.ingest R o ds)
  have hU : SeenEnvelopes (Family.retry (if L.atTick then 0 else W.pending.length) W) :=
    (hR.ingest o ds).release.retry _
  unfold Family.recordOwn
  dsimp only
  generalize Family.retry (if L.atTick then 0 else W.pending.length) W = U at hU ⊢
  have obs (e : Envelope p.n) : SeenEnvelopes (Family.publish U none (Goldilocks.Node.onMessage
      U.key U.node U.time (.observation ⟨e.slot,e.root,e.payload⟩))) := by
    intro P hP
    obtain ⟨t,ht⟩ := hU P hP
    exact ⟨t,(onMessage_envelopes U _).symm ▸ receive_envelopes_subset (params U) _ _ _ ht⟩
  split
  · split
    · exact (obs _).retry _
    · exact hU
  · exact hU

private theorem recordOwn_holds_envelope {L : Local ep p} (h : SeenEnvelopes L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) {E : Envelope p.n}
    (hm : o.msg = .data (.ac (.envelope E))) (ha : Wire.authentic o (.envelope E)) :
    (Family.recordOwn L o ds).node.ac.holds E := by
  classical
  let R := Family.noteProposals L [o] ds
  let W := Family.ingest R o ds
  let Z := Family.release W
  let U := Family.retry (if L.atTick then 0 else Z.pending.length) Z
  have hw : W.node.ac.holds E := by
    by_cases hn : o ∈ R.seen
    · have hw : ¬ Wire.Forwarding o := by rintro ⟨_, h | ⟨_, h⟩⟩ <;> rw [hm] at h <;> cases h
      have hW : W = R := by
        unfold W Family.ingest; dsimp only; rw [ite_eq_right hw, ite_eq_left hn]
      exact hW.symm ▸ h E ⟨o,hn,hm,ha⟩
    · exact ingest_envelope_of_fresh R o ds hm ha hn
  have hu : U.node.ac.holds E :=
    ⟨hw.choose, retry_envelopes_subset _ _ ((release_envelopes _).symm ▸ hw.choose_spec)⟩
  unfold Family.recordOwn
  rw [hm]
  dsimp only
  by_cases hb : E.signer = L.key ∧ Wire.authentic o (.envelope E) ∧
      ∃ B u, (B,u) ∈ U.node.ac.blocks ∧ E.Binds B id
  · rw [ite_eq_left hb]
    let m : Message p.n := .observation ⟨E.slot,E.root,E.payload⟩
    let T := Family.publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)
    have ht : T.node.ac.holds E := ⟨hu.choose,
      (onMessage_envelopes U m).symm ▸ receive_envelopes_subset (params U) _ _ _ hu.choose_spec⟩
    exact ⟨ht.choose, retry_envelopes_subset _ _ ht.choose_spec⟩
  · rw [ite_eq_right hb]
    exact hu

private theorem SeenEnvelopes.act {L : Local ep p} (h : SeenEnvelopes L) (d : Duty) :
    SeenEnvelopes (Family.act L d).1 := by
  have keep (U : Local ep p) (e : U.seen = L.seen)
      (hU : L.node.ac.envelopes ⊆ U.node.ac.envelopes) : SeenEnvelopes U := by
    intro E he
    obtain ⟨t,ht⟩ := h E (e ▸ he)
    exact ⟨t,hU ht⟩
  cases d with
  | tick t => exact keep _ rfl (act_envelopes_subset L (.tick t))
  | retry => exact h.retry _
  | release => exact h.release
  | receive t =>
    exact List.foldlRecOn (motive := SeenEnvelopes) L.inbox _
      (show SeenEnvelopes {L with time := t, inbox := []} from h) fun U hu (o, ds) _ =>
        hu.process o ds
  | propose s =>
    refine keep _ ?_ (act_envelopes_subset L (.propose s))
    simp only [Family.act]
    split <;> rfl
  | offer s =>
    refine keep _ ?_ (act_envelopes_subset L (.offer s))
    simp only [Family.act]
    split <;> rfl
  | attest =>
    refine keep _ ?_ (act_envelopes_subset L .attest)
    simp only [Family.act]
    split
    · rfl
    split
    · rfl
    · split <;> rfl

/-- Local pool provenance: every pool ballot is the node's own or comes from an authentic
object it has seen. -/
def LocallyBacked (L : Local ep p) : Prop :=
  PoolBacked L.node.ac (fun m => Wire.backed L.seen m ∨ OwnSigned L.key m)

theorem locallyBacked_iff {L : Local ep p} :
    LocallyBacked L ↔ PoolBacked L.node.ac (fun m => Wire.backed L.seen m ∨ OwnSigned L.key m) :=
  Iff.rfl

private theorem LocallyBacked.transition {L : Local ep p} (h : LocallyBacked L)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hstep : ∀ Q : Message p.n → Prop, (∀ m, Wire.backed L.seen m → Q m) →
      (∀ m, OwnSigned L.key m → Q m) → PoolBacked L.node.ac Q → PoolBacked r.1.ac Q) :
    LocallyBacked (Family.transition L r) :=
  hstep _ (fun _ h => Or.inl h) (fun _ h => Or.inr h) h

private theorem LocallyBacked.onMessage {L : Local ep p} {origin : Option (Wire.Object p.n)}
    (h : LocallyBacked L) (m : Message p.n)
    (hm : Wire.backed L.seen m ∨ (∃ o, m = .observation o)) :
    LocallyBacked (Family.publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  change LocallyBacked (Family.transition L (Goldilocks.Node.onMessage L.key L.node L.time m))
  apply h.transition
  intro Q hseen hown hQ
  let sp := params L
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let A := AC.receive sp (eraseState L.node.ac) L.time m
  have hr : PoolBacked A Q := by
    rcases hm with hm | ⟨o,rfl⟩
    · exact PoolBacked.receive sp hQ (hseen _ hm)
    · dsimp only [A, AC.receive]
      split <;> exact hQ
  change PoolBacked (AC.tryHead sp (AC.optimistic sp A Φ L.time) Φ L.time L.key).1 Q
  apply PoolBacked.tryHead sp
  · unfold PoolBacked
    rw [(optimistic_pools sp A Φ L.time).1, (optimistic_pools sp A Φ L.time).2]
    exact hr
  · exact fun e he => hown _ (tryHead_emits_own sp _ Φ L.time L.key e he)

private theorem LocallyBacked.onBlock {L : Local ep p} {origin : Option (Wire.Object p.n)}
    (h : LocallyBacked L) (B : Beacon p.n) :
    LocallyBacked (Family.publish L origin (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  classical
  change LocallyBacked (Family.transition L (Goldilocks.Node.onBlock L.key L.node L.time B))
  apply h.transition
  intro Q _ hown hQ
  simp only [Goldilocks.Node.onBlock]
  split
  · exact hQ
  · split
    · exact hQ
    · rename_i fg hfg
      let sp := params L
      let Φ := eraseFrame (Goldilocks.Node.frame {L.node with fg := fg})
      let A := eraseState L.node.ac
      let C := eraseBlock B
      let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
        {A with blocks := (C,L.time) :: A.blocks}
      change PoolBacked (AC.tryHead sp (AC.optimistic sp U Φ L.time) Φ L.time L.key).1 Q
      apply PoolBacked.tryHead sp
      · unfold PoolBacked
        rw [(optimistic_pools sp U Φ L.time).1, (optimistic_pools sp U Φ L.time).2]
        dsimp only [U]
        split <;> exact hQ
      · exact fun e he => hown _ (tryHead_emits_own sp _ Φ L.time L.key e he)

private theorem LocallyBacked.seen_cons {L : Local ep p} (h : LocallyBacked L)
    (o : Wire.Object p.n) (xs : List (Wire.Object p.n)) :
    LocallyBacked {L with seen := o :: L.seen, relay := xs} := by
  have mono : ∀ m, Wire.backed L.seen m → Wire.backed (o :: L.seen) m := by
    rintro m ⟨x,hx,hm,ha⟩
    exact ⟨x,List.mem_cons_of_mem _ hx,hm,ha⟩
  exact ⟨fun e he => (h.1 e he).imp_left (mono _), fun e he => (h.2 e he).imp_left (mono _)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem LocallyBacked.ingest {L : Local ep p} (h : LocallyBacked L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    LocallyBacked (Family.ingest L o ds) := by
  classical
  simp only [Family.ingest]
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h
  have hn := h.seen_cons o L.relay
  split
  next m hm =>
    split
    · rename_i ha
      exact (h.seen_cons o _).onMessage (origin := some o) m (Or.inl ⟨o,List.mem_cons_self,hm,ha⟩)
    · exact hn
  next =>
    split
    · apply (h.seen_cons o (o :: L.relay)).transition
      exact fun _ _ _ h => h
    · exact hn
  next => exact hn
  next i hi =>
    split
    next k slot digest hk hd =>
      split
      · have go (U : Local ep p) (hU : LocallyBacked U) (b : Prop) [Decidable b]
            (rl : List (Wire.Object p.n))
            (certs : List (Nat × PaymentEvidence p.n)) (rs : List (Bid p.n × Nat)) :
            LocallyBacked (if b then {U with relay := rl, certificates := certs, reservations := rs}
              else U) := by
          split <;> exact hU
        apply go
        apply LocallyBacked.onBlock
        exact hn
      · exact hn
    next => exact hn

private theorem LocallyBacked.release {L : Local ep p} (h : LocallyBacked L) :
    LocallyBacked (Family.release L) := by
  classical
  simp only [Family.release]
  split <;> exact h

private theorem LocallyBacked.retry {L : Local ep p} (h : LocallyBacked L) (k : Nat) :
    LocallyBacked (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      let U := {L with pending := L.pending.erase e}
      exact ih ((show LocallyBacked U from h).ingest e.1 e.2).release

private theorem LocallyBacked.process {L : Local ep p} (h : LocallyBacked L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    LocallyBacked (Family.process L o ds) := by
  unfold Family.process
  apply List.foldlRecOn (motive := LocallyBacked) _ _
    (show LocallyBacked (Family.noteProposals L o.parts ds) from h)
  intro U hu x _
  exact ((hu.ingest x ds).release).retry _

private theorem LocallyBacked.recordOwn {L : Local ep p} (h : LocallyBacked L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    LocallyBacked (Family.recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  have hR : LocallyBacked R := h
  have hr := ((hR.ingest o ds).release).retry
    (if L.atTick then 0 else (Family.release (Family.ingest R o ds)).pending.length)
  unfold Family.recordOwn
  dsimp only
  generalize Family.retry
    (if L.atTick then 0 else (Family.release (Family.ingest R o ds)).pending.length)
    (Family.release (Family.ingest R o ds)) = U at hr ⊢
  split
  · split
    · exact (hr.onMessage _ (Or.inr ⟨_,rfl⟩)).retry _
    · exact hr
  · exact hr

private theorem LocallyBacked.tick {L : Local ep p} (h : LocallyBacked L) (t : Time) :
    let rr := Goldilocks.Node.acCall L.key L.node t .tick
    LocallyBacked (Family.transition L (rr.1,[rr.2])) := by
  dsimp only
  apply h.transition
  intro Q _ hown hQ
  exact PoolBacked.tick (params L) hQ (fun e hem => hown _ (tick_emits_own _ _ _ _ _ e hem))

private theorem LocallyBacked.act_before_clear {L : Local ep p} (h : LocallyBacked L)
    (d : Duty) (clear : ∀ s, d ≠ .tick s ∧ d ≠ .receive s) (hrel : d ≠ .release) :
    LocallyBacked (Family.act L d).1 := by
  cases d with
  | tick t => exact (clear t).1.elim rfl
  | receive t => exact (clear t).2.elim rfl
  | retry => exact h.retry _
  | release => exact hrel.elim rfl
  | propose s =>
    have hAC : LocallyBacked {L with node := (Goldilocks.Node.acProposal L.node L.time).1} := by
      change PoolBacked (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1 _
      simp only [AC.proposal]
      split <;> exact h
    simp only [Family.act]
    split <;> exact hAC
  | offer s => simp only [Family.act]; split <;> exact h
  | attest =>
    simp only [Family.act]
    split
    · exact h
    split
    · exact h
    · split <;> exact h

private theorem LocallyBacked.receive {L : Local ep p} (h : LocallyBacked L) (t : Time) :
    let U := L.inbox.foldl (fun u (o, ds) => Family.process u o ds)
      {L with time := t, inbox := []}
    LocallyBacked U := by
  dsimp only
  have h₀ : LocallyBacked {L with time := t, inbox := []} := h
  apply List.foldlRecOn (motive := fun U => LocallyBacked U) _ _ h₀
  intro U hu x _
  exact hu.process x.1 x.2

private theorem LocallyBacked.act {L : Local ep p} (h : LocallyBacked L) (d : Duty) :
    LocallyBacked (Family.act L d).1 := by
  cases d with
  | receive t => exact h.receive t
  | tick t => exact h.tick t
  | release => exact h.release
  | _ => exact h.act_before_clear _ (fun _ => ⟨nofun, nofun⟩) nofun

private theorem LocallyBacked.init (k : Fin p.n) (own : Role → Bool) :
    LocallyBacked (Family.init ep p k own) :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

private theorem CastAppend.onMessage (L : Local ep p) (m : Message p.n)
    (hb : BlockCorrespondence L) :
    CastAppend (params L) L.node.ac
      (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac L.time := by
  let sp := params L
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let A := AC.receive sp (eraseState L.node.ac) L.time m
  change CastAppend sp L.node.ac
    (AC.tryHead sp (AC.optimistic sp A Φ L.time) Φ L.time L.key).1 L.time
  have h := receive_pools sp (eraseState L.node.ac) L.time m
  have hr : CastAppend sp L.node.ac A L.time :=
    ⟨BlocksKept.erase sp (receive_blocks sp _ L.time m ▸ List.Subset.refl _),
      h.1,h.2,receive_receipts sp (eraseState L.node.ac) L.time m ▸ List.Subset.refl _,
      receive_payload sp (eraseState L.node.ac) L.time m,[],receive_tallies sp _ _ _,by simp⟩
  exact (hr.trans sp
    (.optimistic sp A Φ L.time L.time)).trans sp
      (.tryHead sp _ Φ L.time L.key (erased_frame_root_unique L) hb.F_mem
        (fun B hB => by
          rw (config := {transparency := .default}) [optimistic_blocks]
          change ∃ t, (B,t) ∈ (AC.receive sp (eraseState L.node.ac) L.time m).blocks
          rw (config := {transparency := .default}) [receive_blocks, hb.erase]
          exact hb.frame hB)
        fun B u hB D hD hroot => by
          rw (config := {transparency := .default})
            [optimistic_blocks, receive_blocks, hb.erase] at hB
          exact hb.frame_eq hB hD hroot)

private theorem CastAppend.onBlock (L : Local ep p) (B : Beacon p.n)
    (hb : BlockCorrespondence L) :
    CastAppend (params L) L.node.ac
      (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac L.time := by
  classical
  simp only [Goldilocks.Node.onBlock]
  split
  · exact .of_eq _ rfl
  split
  · exact .of_eq _ rfl
  · rename_i fg hfg
    let sp := params L
    let Φ := eraseFrame (Goldilocks.Node.frame {L.node with fg := fg})
    let A := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C,L.time) :: A.blocks}
    change CastAppend sp L.node.ac
      (AC.tryHead sp (AC.optimistic sp U Φ L.time) Φ L.time L.key).1 L.time
    have hU : CastAppend sp L.node.ac U L.time := by
      dsimp only [U]
      split
      · exact .of_eq _ rfl
      · exact .of_eq _ rfl (hb := fun e he => Or.inr (List.mem_cons_of_mem _
          (List.mem_map_of_mem (f := Prod.map eraseBlock id) he)))
    have hpost := hb.onBlock B
    unfold Goldilocks.Node.onBlock at hpost
    rw [ite_eq_right (by assumption), hfg] at hpost
    change BlockCorrespondence {L with node := (Goldilocks.Node.acCall L.key
      {L.node with fg := fg} L.time (.block B)).1} at hpost
    exact (hU.trans sp (.optimistic sp U Φ L.time L.time)).trans sp
      (.tryHead sp _ Φ L.time L.key (erased_frame_root_unique {L with node := {L.node with fg}})
        hpost.F_mem
        (fun D hD => by
          obtain ⟨u,hu⟩ := hpost.frame hD
          change (D,u) ∈ (AC.tryHead sp (AC.optimistic sp U Φ L.time) Φ L.time L.key).1.blocks at hu
          rw (config := {transparency := .default}) [tryHead_blocks] at hu
          exact ⟨u,hu⟩)
        fun D u hD E hE hr => by
          have hd : (D,u) ∈
              (AC.tryHead sp (AC.optimistic sp U Φ L.time) Φ L.time L.key).1.blocks := by
            rw (config := {transparency := .default}) [tryHead_blocks]
            exact hD
          exact hpost.frame_eq hd hE hr)

set_option backward.isDefEq.respectTransparency false in
private theorem CastAppend.ingest (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (hb : BlockCorrespondence L) :
    CastAppend (params L) L.node.ac (Family.ingest L o ds).node.ac L.time := by
  classical
  let sp := params L
  unfold Family.ingest
  dsimp only
  by_cases hw : Wire.Forwarding o
  · rw [ite_eq_left hw]
    exact .of_eq _ rfl
  rw [ite_eq_right hw]
  by_cases hs : o ∈ L.seen
  · rw [ite_eq_left hs]
    exact .of_eq _ rfl
  rw [ite_eq_right hs]
  by_cases hf : Family.futureSlot L o
  · rw [ite_eq_left hf]
    exact .of_eq _ rfl
  rw [ite_eq_right hf]
  by_cases hd : Family.missingDependency L o
  · rw [ite_eq_left hd]
    exact .of_eq _ rfl
  rw [ite_eq_right hd]
  cases hm : o.msg with
  | data b =>
    cases b with
    | ac m =>
      dsimp only
      by_cases ha : Wire.authentic o m
      · rw [ite_eq_left ha]
        exact CastAppend.onMessage L m hb
      · rw [ite_eq_right ha]
        exact .of_eq _ rfl
    | fg a =>
      dsimp only
      by_cases ha : o.auth = .signed a.val .fg ∧ a.WellFormed
      · rw [ite_eq_left ha]
        exact .of_eq _ rfl
      · rw [ite_eq_right ha]
        exact .of_eq _ rfl
    | forwarded | forward _ | messageForward _ _ => exact .of_eq _ rfl
  | item i =>
    dsimp only
    cases ha : o.auth with
    | signed k role =>
      cases role <;> try exact CastAppend.of_eq _ rfl
      case proposer slot =>
        cases he : ds.lookup i with
        | none => exact .of_eq _ rfl
        | some digest =>
          dsimp only
          let B := i.beacon ep.genesisRoot digest k
          by_cases h : (L.node.fg.blocks B.root).isNone ∧ i.slot = slot ∧
              i.header.bid.slot = slot ∧
              (∃ P, L.node.fg.blocks (Wire.parentRoot ep.genesisRoot i.parent) = some P ∧
                (i.header.parentPayload = none ∨
                  i.header.parentPayload = some P.acPayload.bid.digest)) ∧
              (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts,
                x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
              (i.header.bid.builder = k ∨ Wire.backed o.parts (.bid i.header.bid))
          · have go (U : Local ep p) (hU : CastAppend sp L.node.ac U.node.ac L.time)
                (b : Prop) (db : Decidable b) (rl : List (Wire.Object p.n))
                (certs : List (Nat × PaymentEvidence p.n))
                (reservations : List (Bid p.n × Nat)) : CastAppend sp L.node.ac
                  (@ite _ b db {U with relay := rl, certificates := certs, reservations}
                    U).node.ac L.time := by
              cases db with
              | isTrue hb => rw [ite_eq_left hb]; exact hU
              | isFalse hb => rw [ite_eq_right hb]; exact hU
            rw [ite_eq_left h]
            apply go
            let held := i.header.heads.held.filter fun v => v.slot + 1 = slot
            let U : Local ep p := {L with node := {L.node with ac := {L.node.ac with
              declarations := Function.update L.node.ac.declarations B.root
                (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)}}}
            exact CastAppend.onBlock U B hb
          · rw [ite_eq_right h]
            exact .of_eq _ rfl
    | _ => exact .of_eq _ rfl

private theorem release_time (L : Local ep p) : (Family.release L).time = L.time := by
  simp only [Family.release]
  split <;> rfl

private theorem ingest_time (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : (Family.ingest L o ds).time = L.time :=
  congrArg Prod.snd (ingest_key_time L o ds)

private theorem CastAppend.release (L : Local ep p) :
    CastAppend (params L) L.node.ac (Family.release L).node.ac L.time := by
  simp only [Family.release]
  split <;> exact .of_eq _ rfl

private theorem CastAppend.retry (L : Local ep p) (k : Nat) (hb : BlockCorrespondence L) :
    CastAppend (params L) L.node.ac (retry k L).node.ac L.time ∧ (retry k L).time = L.time := by
  classical
  induction k generalizing L with
  | zero => exact ⟨.of_eq _ rfl,rfl⟩
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact ⟨.of_eq _ rfl,rfl⟩
    · rename_i e he
      let U := {L with pending := L.pending.erase e}
      let W := Family.ingest U e.1 e.2
      have hW : W.time = L.time := ingest_time U _ _
      have hZ : (Family.release W).time = L.time := (release_time W).trans hW
      have hZb : BlockCorrespondence (Family.release W) :=
        (BlockCorrespondence.ingest (L := U) hb _ _).release
      have hR := (ih (Family.release W) hZb).1
      rw [hZ] at hR
      exact ⟨((CastAppend.ingest U e.1 e.2 hb).trans _ (hW ▸ CastAppend.release W)).trans _
          hR, (ih (Family.release W) hZb).2.trans hZ⟩

private theorem CastAppend.foldl {α : Type} (L : Local ep p) (xs : List α)
    (f : Local ep p → α → Local ep p)
    (hb : BlockCorrespondence L)
    (h : ∀ L x, BlockCorrespondence L → CastAppend (params L) L.node.ac (f L x).node.ac L.time ∧
      (f L x).time = L.time ∧ BlockCorrespondence (f L x)) :
    CastAppend (params L) L.node.ac (xs.foldl f L).node.ac L.time ∧
      (xs.foldl f L).time = L.time := by
  induction xs generalizing L with
  | nil => exact ⟨.of_eq _ rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hc, ht, hb'⟩ := h L x hb
    exact ⟨hc.trans _ (ht ▸ (ih (f L x) hb').1), (ih (f L x) hb').2.trans ht⟩

private theorem noteProposals_receipts (L : Local ep p) (os : List (Wire.Object p.n))
    (ds : List (Wire.Item p.n × Nat)) :
    L.node.ac.proposalReceipts ⊆ (Family.noteProposals L os ds).node.ac.proposalReceipts := by
  classical
  unfold Family.noteProposals
  dsimp only
  apply List.foldlRecOn (motive := fun xs => L.node.ac.proposalReceipts ⊆ xs)
  · exact List.Subset.refl _
  · intro acc h o _
    split <;> (try split) <;> (try split)
    all_goals first | exact h | exact List.Subset.trans h (List.subset_insert _ _)

private theorem noteProposals_source (L : Local ep p) (os : List (Wire.Object p.n))
    (ds : List (Wire.Item p.n × Nat)) {s root : Nat}
    (h : (s, root) ∈ (Family.noteProposals L os ds).node.ac.proposalReceipts) :
    (s, root) ∈ L.node.ac.proposalReceipts ∨
      ∃ o ∈ os, ∃ i k d, o.msg = .item i ∧ o.auth = .signed k (.proposer s) ∧
        i.slot = s ∧ (i, d) ∈ ds ∧ root = Wire.taggedRoot ep.genesisRoot d := by
  classical
  unfold Family.noteProposals at h
  dsimp only at h
  let P : Prop := (s, root) ∈ L.node.ac.proposalReceipts ∨
    ∃ o ∈ os, ∃ i k d, o.msg = .item i ∧ o.auth = .signed k (.proposer s) ∧
      i.slot = s ∧ (i, d) ∈ ds ∧ root = Wire.taggedRoot ep.genesisRoot d
  refine (List.foldlRecOn (motive := fun acc : List (Nat × Nat) => (s, root) ∈ acc → P)
    os _ (b := L.node.ac.proposalReceipts) Or.inl ?_) h
  intro acc ih o ho hm
  split at hm
  next k s' i ha hmsg =>
    split at hm
    next d hd =>
      split at hm
      · rename_i hi
        rcases List.mem_insert_iff.mp hm with he | he
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          obtain ⟨l₁, l₂, hds, _⟩ := List.lookup_eq_some_iff.mp hd
          exact Or.inr ⟨o, ho, i, k, d, hmsg, ha, hi, hds ▸ List.mem_append_right _
            List.mem_cons_self, rfl⟩
        · exact ih he
      · exact ih hm
    next => exact ih hm
  next => exact ih hm

private theorem CastAppend.process (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (hb : BlockCorrespondence L) :
    CastAppend (params L) L.node.ac (process L o ds).node.ac L.time ∧
      (process L o ds).time = L.time := by
  let R := Family.noteProposals L o.parts ds
  have hr : BlockCorrespondence R := hb
  have hbase : CastAppend (params L) L.node.ac R.node.ac L.time :=
    .of_eq _ rfl (hr := noteProposals_receipts L o.parts ds)
  have h := foldl R o.parts.reverse (fun U x =>
    let W := Family.release (Family.ingest U x ds)
    Family.retry W.pending.length W) hr fun U x hu => by
    let W := Family.ingest U x ds
    let Z := Family.release W
    have hW : W.time = U.time := ingest_time U _ _
    have hZ : Z.time = U.time := (release_time W).trans hW
    have hZb : BlockCorrespondence Z := (hu.ingest x ds).release
    have hR := retry Z Z.pending.length hZb
    exact ⟨((ingest U x ds hu).trans _ (hW ▸ release W)).trans _ (hZ ▸ hR.1),
      hR.2.trans hZ, hZb.retry _⟩
  exact ⟨hbase.trans _ h.1, h.2⟩

private theorem process_receipts (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : (process L o ds).node.ac.proposalReceipts =
      (Family.noteProposals L o.parts ds).node.ac.proposalReceipts := by
  unfold Family.process
  apply List.foldlRecOn (motive := fun U : Local ep p => U.node.ac.proposalReceipts =
    (Family.noteProposals L o.parts ds).node.ac.proposalReceipts) _ _ rfl
  intro U h x _
  rw [retry_receipts, release_receipts, ingest_receipts, h]

set_option backward.isDefEq.respectTransparency false in
private theorem recordOwn_receipts (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : (Family.recordOwn L o ds).node.ac.proposalReceipts =
      (Family.noteProposals L [o] ds).node.ac.proposalReceipts := by
  let R := Family.noteProposals L [o] ds
  let W := Family.release (Family.ingest R o ds)
  let U := Family.retry (if L.atTick then 0 else W.pending.length) W
  have hU : U.node.ac.proposalReceipts = R.node.ac.proposalReceipts := by
    dsimp only [U, W]
    rw [retry_receipts, release_receipts, ingest_receipts]
  unfold Family.recordOwn
  dsimp only
  cases hm : o.msg with
  | item _ => exact hU
  | data b =>
    cases b <;> try exact hU
    rename_i m
    cases m <;> try exact hU
    case envelope e =>
    dsimp only
    by_cases he : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
        ∃ B u, (B,u) ∈ U.node.ac.blocks ∧ e.Binds B id
    · rw [ite_eq_left he, retry_receipts]
      change (AC.tryHead (params U) (AC.optimistic (params U)
        (AC.receive (params U) (eraseState U.node.ac) U.time (.observation _))
        (eraseFrame (Goldilocks.Node.frame U.node)) U.time)
        (eraseFrame (Goldilocks.Node.frame U.node)) U.time U.key).1.proposalReceipts = _
      rw [tryHead_receipts, optimistic_receipts, receive_receipts]
      exact hU
    · rw [ite_eq_right he]
      exact hU

set_option backward.isDefEq.respectTransparency false in
private theorem CastAppend.recordOwn (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (hb : BlockCorrespondence L) :
    CastAppend (params L) L.node.ac (Family.recordOwn L o ds).node.ac L.time := by
  let R := Family.noteProposals L [o] ds
  have hr : BlockCorrespondence R := hb
  have hbase : CastAppend (params L) L.node.ac R.node.ac L.time :=
    .of_eq _ rfl (hr := noteProposals_receipts L [o] ds)
  let W := Family.ingest R o ds
  let Z := Family.release W
  have hW : W.time = L.time := ingest_time R _ _
  have hZ : Z.time = L.time := (release_time W).trans hW
  have hZb : BlockCorrespondence Z := (hr.ingest o ds).release
  have hp : CastAppend (params L) L.node.ac
      (Family.retry (if L.atTick then 0 else Z.pending.length) Z).node.ac L.time :=
    ((hbase.trans _ (ingest R o ds hr)).trans _ (hW ▸ release W)).trans _
      (hZ ▸ (retry Z (if L.atTick then 0 else Z.pending.length) hZb).1)
  unfold Family.recordOwn
  dsimp only
  cases hm : o.msg with
  | item _ => exact hp
  | data b =>
    cases b with
    | ac m =>
      cases m <;> try exact hp
      case envelope e =>
        dsimp only
        let U := Family.retry (if L.atTick then 0 else Z.pending.length) Z
        by_cases he : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
            ∃ B u, (B,u) ∈ U.node.ac.blocks ∧ e.Binds B id
        · rw [ite_eq_left he]
          let m : Message p.n := Message.observation ⟨e.slot,e.root,e.payload⟩
          let T := Family.publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)
          have hUb : BlockCorrespondence U := hZb.retry _
          have hU : U.time = L.time :=
            (retry Z (if L.atTick then 0 else Z.pending.length) hZb).2.trans hZ
          have hT : T.time = L.time := hU
          exact (hp.trans _ (hU ▸ onMessage U m hUb)).trans _
            (hT ▸ (retry T (if L.atTick then 0 else T.pending.length) (hUb.onMessage m)).1)
        · rw [ite_eq_right he]
          exact hp
    | _ => exact hp

set_option maxHeartbeats 800000 in
-- The duty cases reduce both the AC adapter and the dependent node projections.
set_option backward.isDefEq.respectTransparency false in
private theorem CastAppend.act (L : Local ep p) (d : Duty) (hb : BlockCorrespondence L) :
    CastAppend (params L) L.node.ac (Family.act L d).1.node.ac
      (match d with | .receive t | .tick t => t | _ => L.time) := by
  cases d with
  | propose s =>
      have h : CastAppend (params L) L.node.ac
          (Goldilocks.Node.acProposal L.node L.time).1.ac L.time := by
        change CastAppend (params L) L.node.ac (AC.proposal (params L) (eraseState L.node.ac)
          (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1 L.time
        unfold AC.proposal
        dsimp only
        split <;> dsimp only
        · exact .of_eq _ rfl
        · refine ⟨BlocksKept.erase _ (List.Subset.refl _),
            List.Subset.refl _,List.Subset.refl _,List.Subset.refl _,PayloadKept.refl _,[_],rfl,?_⟩
          intro q hq
          obtain rfl := List.mem_singleton.mp hq
          exact ⟨castInput_none _ rfl,fun hn => (hn rfl).elim⟩
      simp only [Family.act]
      split <;> exact h
  | tick t =>
      change CastAppend (params L) L.node.ac (AC.tick (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).1 t
      exact (CastAppend.of_eq _ (U := eraseState L.node.ac) (A := L.node.ac) (t := t) rfl
        (hb := BlocksKept.erase _ (List.Subset.refl _))).trans _
        (CastAppend.tick (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) t L.key (erased_frame_root_unique L) hb.F_mem
          (fun B hB => hb.erase.symm ▸ hb.frame hB)
          (fun _ _ hB _ hD hr => hb.frame_eq (hb.erase ▸ hB) hD hr))
  | receive t =>
      let U := {L with time := t, inbox := []}
      exact (foldl U L.inbox (fun W (o, ds) => Family.process W o ds) hb
        (fun W (o, ds) h => ⟨(process W o ds h).1, (process W o ds h).2,h.process o ds⟩)).1
  | retry => exact (CastAppend.retry L _ hb).1
  | release => exact CastAppend.release _
  | offer s =>
      simp only [Family.act]
      by_cases h : ep.bidValue L.key.val ≤ ep.collateral L.key.val
      · rw [ite_eq_left h]; exact .of_eq _ rfl
      · rw [ite_eq_right h]; exact .of_eq _ rfl
  | attest =>
      simp only [Family.act]
      have hAC : (Goldilocks.Node.acToFG L.node L.time).1.ac.tallies = L.node.ac.tallies := rfl
      by_cases h : (params L).toParams.IsPublic L.time
      · rw [ite_eq_right (not_not_intro h)]
        cases hb : (Goldilocks.Node.acToFG L.node L.time).2.2 with
        | none => exact .of_eq _ hAC
        | some B =>
          dsimp only
          cases ha : (Goldilocks.Node.acToFG L.node L.time).1.fg.attest
            (Goldilocks.Node.acToFG L.node L.time).1.record L.key B with
          | none => exact .of_eq _ hAC
          | some ar => exact .of_eq _ hAC
      · rw [ite_eq_left h]
        exact .of_eq _ rfl

end Family

section Run

open Model
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
variable (r : (epbsSystem ep V).Run)

noncomputable abbrev RunProto := protoOf (epbsFamily ep) r.1

theorem BlockCorrespondence.clock {L : Family.Local ep (pubOf r.1)}
    (h : BlockCorrespondence L) (t : Time) (tx : List Tx) :
    BlockCorrespondence ((RunProto r).clock L t tx) := by
  exact h

def RelayKnown (nd : Model.Node (RunProto r)) : Prop :=
  RelayFrom (fun x => x ∈ closure nd.seen) nd.st ∧ ∀ x ∈ nd.st.inbox, x.1 ∈ closure nd.seen

private theorem closure_parts {seen : List (RunProto r).Object} {o x : (RunProto r).Object}
    (ho : o ∈ closure seen) (hx : x ∈ o.parts) : x ∈ closure seen := by
  obtain ⟨p,hp,hpo⟩ := (mem_closure_iff _ _).mp ho
  exact (mem_closure_iff _ _).mpr ⟨p,hp,hpo.trans hx⟩

private theorem relayKnown_releaseAll (v : V) (nd : Model.Node (RunProto r))
    (cs : List (RunProto r).Object) (h : RelayKnown r nd) :
    RelayKnown r (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).1 := by
  induction cs generalizing nd with
  | nil => exact h
  | cons c cs ih =>
    simp only [releaseAll]
    split
    · apply ih
      let ds := digests (P := RunProto r) r.2.hash c
      have incl {x : (RunProto r).Object} (hx : x ∈ closure nd.seen) :
          x ∈ closure (nd.seen ++ [c]) := closure_mono (fun _ hx => List.mem_append_left _ hx) hx
      have hc : c ∈ closure (nd.seen ++ [c]) := mem_closure_of_mem (by simp)
      refine ⟨RelayFrom.recordOwn ⟨fun _ hx => incl (h.1.1 _ hx),
        fun _ hx => incl (h.1.2 _ hx)⟩ c ds hc,?_⟩
      intro x hx
      exact incl (h.2 x (recordOwn_inbox _ _ _ ▸ hx))
    · exact ih nd h

private theorem relayKnown_runDuties (v : V) (nd : Model.Node (RunProto r)) (ds : List Duty)
    (h : RelayKnown r nd) : RelayKnown r (r.2.runDuties v nd ds).1 := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    rw (config := {transparency := .default}) [r.2.runDuties_cons]
    apply ih
    rw (config := {transparency := .default}) [r.2.dutyStep_eq]
    split
    · apply relayKnown_releaseAll r
      refine ⟨h.1.act d (fun x hx _ hx' => closure_parts r (h.2 x hx) hx'),?_⟩
      have hI : (Family.act nd.st d).1.inbox ⊆ nd.st.inbox := by
        classical
        cases d with
        | receive t =>
          let U : Family.Local ep (pubOf r.1) := {nd.st with inbox := [],time := t}
          have he : (Family.act nd.st (.receive t)).1.inbox = [] := by
            exact List.foldlRecOn (motive := fun W : Family.Local ep (pubOf r.1) => W.inbox = [])
              nd.st.inbox (fun W (o,dg) => Family.process W o dg) (b := U) rfl
              (fun W he (o,dg) _ => (process_inbox W o dg).trans he)
          rw (config := {transparency := .default}) [he]
          exact List.nil_subset _
        | tick _ => exact List.Subset.refl _
        | retry =>
          change (Family.retry nd.st.pending.length nd.st).inbox ⊆ nd.st.inbox
          rw (config := {transparency := .default}) [retry_inbox]
        | release =>
          change (Family.release nd.st).inbox ⊆ nd.st.inbox
          rw (config := {transparency := .default}) [release_inbox]
        | offer _ | propose _ => simp only [Family.act]; split <;> exact List.Subset.refl _
        | attest => simp only [Family.act]; split; · exact List.Subset.refl _
                    split; · exact List.Subset.refl _
                    split <;> exact List.Subset.refl _
      exact fun _ hx => h.2 _ (hI hx)
    · exact h

theorem relayKnown_atCut (v : V) (i : Nat) : RelayKnown r (r.2.stateBefore i v) := by
  induction i with
  | zero =>
    refine ⟨⟨?_,?_⟩,?_⟩ <;> intro _ h <;> cases h
  | succ i ih =>
    cases he : r.2.events[i]? with
    | none =>
      simpa only [Run.stateBefore,List.take_add_one,he,Option.toList_none,List.append_nil] using ih
    | some e =>
      rw (config := {transparency := .default}) [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          rw [Run.step,Function.update_self]
          let nd := r.2.stateBefore i v
          let U : Model.Node (RunProto r) :=
            ⟨(RunProto r).clock nd.st t (mempool r.2.inbox v t),nd.seen⟩
          have hU : RelayKnown r U := by
            refine ⟨⟨?_,ih.1.2⟩,ih.2⟩
            intro _ h
            cases h
          cases h : r.1.awake v t
          · rw (config := {transparency := .default}) [r.2.tick_of_asleep nd v t h]
            exact hU
          · rw (config := {transparency := .default}) [r.2.tick_of_awake nd v t h]
            exact relayKnown_releaseAll r v _ _ (relayKnown_runDuties r v U _ hU)
        | deliver w o t =>
          change w = v at hw
          subst w
          rw [Run.step,Function.update_self]
          let nd := r.2.stateBefore i v
          let U : Model.Node (RunProto r) :=
            ⟨(RunProto r).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
          have incl {x : (RunProto r).Object} (h : x ∈ closure nd.seen) : x ∈ closure U.seen :=
            closure_mono (fun _ hx => List.mem_append_left _ hx) h
          have hU : RelayKnown r U := by
            refine ⟨⟨?_,fun x hx => incl (ih.1.2 x hx)⟩,?_⟩
            · intro _ h
              cases h
            · intro x hx
              let entry : Wire.Object (Fintype.card V) × List (Wire.Item (Fintype.card V) × Nat) :=
                (o,digests r.2.hash o)
              change x ∈ nd.st.inbox ++ [entry] at hx
              rcases List.mem_append.mp hx with hx | hx
              · exact incl (ih.2 x hx)
              · obtain rfl := List.mem_singleton.mp hx
                exact mem_closure_of_mem (by change o ∈ nd.seen ++ [o]; simp)
          rw (config := {transparency := .default}) [r.2.deliver_eq nd v o t]
          exact relayKnown_releaseAll r v _ _ (relayKnown_runDuties r v U _ hU)
        | restart w t =>
          change w = v at hw
          subst w
          rw [Run.step,Function.update_self]
          exact ⟨⟨ih.1.1,fun _ h => nomatch h⟩,fun _ h => nomatch h⟩
      · cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step,Function.update_of_ne (Ne.symm hw)] <;> exact ih

theorem gossip_carries_relay (v : V) (nd : Model.Node (RunProto r)) (t : Time)
    (h : RelayKnown r nd) {E : Envelope (Fintype.card V)}
    (hE : Wire.backed nd.st.relay (.envelope E)) :
    ∃ o ∈ (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd
      (gossipCandidates (RunProto r) nd.st t)).2,
      ¬ (RunProto r).isFGAtt o ∧ Wire.backed o.parts (.envelope E) := by
  classical
  obtain ⟨x,hx,hm,ha⟩ := hE
  let o : (RunProto r).Object := .mk .none (.data .forwarded) nd.st.relay
  have hnil : nd.st.relay.isEmpty = false := by
    cases hl : nd.st.relay with
    | nil => cases hl ▸ hx
    | cons => rfl
  have hcs : gossipCandidates (RunProto r) nd.st t = [o] := by
    change (if nd.st.relay.isEmpty then [] else [(Msg.data Wire.Body.forwarded, nd.st.relay)] :
      List (Family.Candidate (Fintype.card V))).map _ = [o]
    rw [hnil]
    rfl
  have hReady : releasable nd.seen o = true :=
    List.all_eq_true.mpr (fun z hz => decide_eq_true (h.1.1 z hz))
  have hDep : (RunProto r).dependencies.ready (closure nd.seen) o = true := rfl
  refine ⟨o,?_,?_,x,Obj.Contains.step hx (Obj.Contains.refl x),hm,ha⟩
  · rw [hcs,releaseAll,hReady,hDep]
    exact List.mem_cons_self
  · rintro ⟨_,hmsg,_⟩
    cases hmsg

private theorem runDuties_envelope_source (v : V) (nd : Model.Node (RunProto r))
    (ds : List Duty) (t : Time) (htime : nd.st.time = t)
    (hReceive : ∀ u, Duty.receive u ∈ ds → u = t) (hPending : PendingItems nd.st)
    {E : Envelope (Fintype.card V)} {u : Time} :
    PendingItems (r.2.runDuties v nd ds).1.st ∧ (r.2.runDuties v nd ds).1.st.time = t ∧
    ((E,u) ∈ (r.2.runDuties v nd ds).1.st.node.ac.envelopes →
      (E,u) ∈ nd.st.node.ac.envelopes ∨ u = t ∧
        (Wire.backed (r.2.runDuties v nd ds).1.st.relay (.envelope E) ∨
          Wire.backed (r.2.runDuties v nd ds).2 (.envelope E))) := by
  let Q : Family.Local ep (pubOf r.1) → Prop := fun L => PendingItems L ∧ L.time = t
  have hr (L : Family.Local ep (pubOf r.1)) (o : Wire.Object (Fintype.card V)) dg
      (h : Q L) : Q (Family.recordOwn L o dg) :=
    ⟨(recordOwn_envelope_source (E := E) (u := u) h.1 o dg).1,
      (congrArg Prod.snd (Family.recordOwn_key_time L o dg)).trans h.2⟩
  have ha (L : Family.Local ep (pubOf r.1)) (d : Duty) (hd : d ∈ ds) (h : Q L) :
      Q (Family.act L d).1 := by
    refine ⟨(act_envelope_source (E := E) (u := u) h.1 d).1,?_⟩
    refine (congrArg Prod.snd (Family.act_key_time L d)).trans ?_
    cases d <;> first | exact h.2 | exact hReceive _ hd
  let final := r.2.runDuties v nd ds
  let S : Family.Local ep (pubOf r.1) → Prop := fun L => Q L ∧
    ((E,u) ∈ L.node.ac.envelopes → (E,u) ∈ nd.st.node.ac.envelopes ∨ u = t ∧
      (Wire.backed L.relay (.envelope E) ∨ Wire.backed final.2 (.envelope E)))
  have mono {xs ys : List (Wire.Object (Fintype.card V))} (h : xs ⊆ ys)
      (hb : Wire.backed xs (.envelope E)) : Wire.backed ys (.envelope E) := by
    obtain ⟨x,hx,hm,ha⟩ := hb
    exact ⟨x,h hx,hm,ha⟩
  have advance {L U : Family.Local ep (pubOf r.1)} (hL : S L) (hU : Q U)
      (hs : L.relay ⊆ U.relay) (hstep : (E,u) ∈ U.node.ac.envelopes →
        (E,u) ∈ L.node.ac.envelopes ∨ u = t ∧ (Wire.backed U.relay (.envelope E) ∨
          Wire.backed final.2 (.envelope E))) : S U := by
    refine ⟨hU,fun hx => ?_⟩
    rcases hstep hx with hold | hnew
    · exact (hL.2 hold).imp id (fun ⟨ht,hb⟩ => ⟨ht,hb.imp (mono hs) id⟩)
    · exact Or.inr hnew
  have hS : S final.1.st := r.2.runDuties_invariant S v ds nd (fun L d hd hL => by
    apply advance hL (ha L d hd hL.1) (act_relay_subset L d)
    intro hx
    rcases (act_envelope_source hL.1.1 d).2 hx with old | ⟨w,hdw,hw,hb⟩
    · exact Or.inl old
    · exact Or.inr ⟨hw.trans (hReceive w (hdw ▸ hd)),Or.inl hb⟩)
    (fun L o dg ho hL => by
      apply advance hL (hr L o dg hL.1) (recordOwn_relay_subset L o dg)
      intro hx
      rcases (recordOwn_envelope_source hL.1.1 o dg).2 hx with old | ⟨hw,hm,hb⟩
      · exact Or.inl old
      · exact Or.inr ⟨hw.trans hL.1.2,Or.inr ⟨o,ho,hm,hb⟩⟩)
    ⟨⟨hPending,htime⟩,Or.inl⟩
  exact ⟨hS.1.1,hS.1.2,hS.2⟩

theorem blockCorrespondence_atCut (v : V) (i : Nat) :
    BlockCorrespondence (Reads.atCut r v i) := by
  change BlockCorrespondence (r.2.stateBefore i v).st
  induction i with
  | zero => exact BlockCorrespondence.init _ _
  | succ i ih =>
    cases he : r.2.events[i]? with
    | none =>
      have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
      unfold Run.stateBefore at ih ⊢
      rwa [List.take_of_length_le (hlen.trans (Nat.le_succ i)), ← List.take_of_length_le hlen]
    | some e =>
      rw [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.tick_invariant BlockCorrespondence _ v t (fun _ d _ h => h.act d)
            (fun _ o ds _ h => h.recordOwn o ds) ih
        | deliver w o t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.deliver_invariant BlockCorrespondence _ v o t (fun _ d _ h => h.act d)
            (fun _ x ds _ h => h.recordOwn x ds) ih
        | restart w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact ih.keep rfl ih.erase
      · cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact ih

/-- Pool provenance at a reader: every HEAD and PTC ballot in the AC pools of `v` at event
cut `i` is the reader's own, or comes from an authentic object the reader has seen. -/
theorem locallyBacked_atCut (v : V) (i : Nat) : LocallyBacked (Reads.atCut r v i) := by
  change LocallyBacked (r.2.stateBefore i v).st
  induction i with
  | zero => exact LocallyBacked.init _ _
  | succ i ih =>
    cases he : r.2.events[i]? with
    | none =>
      have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
      unfold Run.stateBefore at ih ⊢
      rwa [List.take_of_length_le (hlen.trans (Nat.le_succ i)), ← List.take_of_length_le hlen]
    | some e =>
      rw [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.tick_invariant LocallyBacked _ v t (fun _ d _ h => h.act d)
            (fun _ o ds _ h => h.recordOwn o ds) ih
        | deliver w o t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.deliver_invariant LocallyBacked _ v o t (fun _ d _ h => h.act d)
            (fun _ x ds _ h => h.recordOwn x ds) ih
        | restart w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
      · cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact ih

/-- Every HEAD ballot in a reader's pool is its own or authentically seen. -/
theorem head_pool_backed_atCut (v : V) (i : Nat) {a : HeadVote (Fintype.card V)} {u : Time}
    (ha : (a, u) ∈ (Reads.atCut r v i).node.ac.heads) :
    Wire.backed (Reads.atCut r v i).seen (.head a) ∨ a.signer = (Reads.atCut r v i).key :=
  (locallyBacked_atCut r v i).1 _ ha

/-- Every PTC ballot in a reader's pool is its own or authentically seen. -/
theorem ptc_pool_backed_atCut (v : V) (i : Nat) {a : PtcVote (Fintype.card V)} {u : Time}
    (ha : (a, u) ∈ (Reads.atCut r v i).node.ac.ptc) :
    Wire.backed (Reads.atCut r v i).seen (.ptc a) ∨ a.signer = (Reads.atCut r v i).key :=
  (locallyBacked_atCut r v i).2 _ ha

private theorem seenEnvelopes_atCut (v : V) (i : Nat) : SeenEnvelopes (Reads.atCut r v i) := by
  change SeenEnvelopes (r.2.stateBefore i v).st
  induction i with
  | zero => rintro E ⟨o,ho,_,_⟩; cases ho
  | succ i ih =>
    cases he : r.2.events[i]? with
    | none =>
      have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
      unfold Run.stateBefore at ih ⊢
      rwa [List.take_of_length_le (hlen.trans (Nat.le_succ i)), ← List.take_of_length_le hlen]
    | some e =>
      rw [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.tick_invariant SeenEnvelopes _ v t (fun _ d _ h => h.act d)
            (fun _ o ds _ h => h.recordOwn o ds) ih
        | deliver w o t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.deliver_invariant SeenEnvelopes _ v o t (fun _ d _ h => h.act d)
            (fun _ x ds _ h => h.recordOwn x ds) ih
        | restart w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact ih
      · cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact ih

theorem restart_le_atCut (hv : (epbsSystem ep V).Valid r) (v : V) {k i : Nat}
    {u : Time} (hk : k < i) (he : r.2.events[k]? = some (.restart v u)) :
    (u : WithBot Time) ≤ (Reads.atCut r v i).node.ac.restartTime := by
  change (u : WithBot Time) ≤ (r.2.stateBefore i v).st.node.ac.restartTime
  induction i with
  | zero => omega
  | succ i ih =>
    rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with hi | rfl
    · specialize ih hi
      cases ht : r.2.events[i]? with
      | none =>
        have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp ht
        unfold Run.stateBefore at ih ⊢
        rwa [List.take_of_length_le (hlen.trans (Nat.le_succ i)), ← List.take_of_length_le hlen]
      | some e =>
        rw [r.2.stateBefore_succ ht]
        by_cases hw : e.node = v
        · let Q := fun L : Family.Local ep (pubOf r.1) => (u : WithBot Time) ≤ L.node.ac.restartTime
          have ha (L : Family.Local ep (pubOf r.1)) d (h : Q L) : Q (Family.act L d).1 := by
            unfold Q at h ⊢; rwa [act_restartTime]
          have hr (L : Family.Local ep (pubOf r.1)) o ds (h : Q L) :
              Q (Family.recordOwn L o ds) := by
            unfold Q at h ⊢; rwa [recordOwn_restartTime]
          cases e with
          | tick w t =>
            change w = v at hw; subst w
            rw [Run.step, Function.update_self]
            exact r.2.tick_invariant Q _ v t (fun L d _ => ha L d) (fun L o ds _ => hr L o ds) ih
          | deliver w o t =>
            change w = v at hw; subst w
            rw [Run.step, Function.update_self]
            exact r.2.deliver_invariant Q _ v o t
              (fun L d _ => ha L d) (fun L x ds _ => hr L x ds) ih
          | restart w t =>
            change w = v at hw; subst w
            rw [Run.step, Function.update_self]
            have ⟨hl, hh⟩ := List.getElem?_eq_some_iff.mp he
            have ⟨hl', hh'⟩ := List.getElem?_eq_some_iff.mp ht
            have h := List.pairwise_iff_getElem.mp hv.sorted k i hl hl' hi
            rw [hh, hh'] at h
            exact WithBot.coe_le_coe.mpr (h.elim LT.lt.le fun h' => h'.1.le)
        · cases e <;> simp only [Event.node] at hw <;>
            rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact ih
    · rw [r.2.stateBefore_succ he, Run.step, Function.update_self]
      exact le_rfl

private theorem releaseAll_holds_envelope (v : V) (nd : Model.Node (RunProto r))
    (cs : List (RunProto r).Object) (h : SeenEnvelopes nd.st)
    {E : Envelope (Fintype.card V)} {o : (RunProto r).Object}
    (hm : o.msg = .data (.ac (.envelope E))) (ha : Wire.authentic o (.envelope E))
    (ho : o ∈ (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).2) :
    (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).1.st.node.ac.holds E := by
  induction cs generalizing nd with
  | nil => exact (List.not_mem_nil ho).elim
  | cons c cs ih =>
    rw [releaseAll] at ho ⊢
    by_cases hready : (releasable nd.seen c &&
        (RunProto r).dependencies.ready (closure nd.seen) c) = true
    · rw [ite_eq_left hready] at ho ⊢
      let nd' : Model.Node (RunProto r) :=
        ⟨Family.recordOwn nd.st c (digests r.2.hash c), nd.seen ++ [c]⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · exact releaseAll_invariant (P := RunProto r) (fun U => U.node.ac.holds E) _ _ _ _
          (fun U x ds _ ⟨t,ht⟩ => ⟨t,recordOwn_envelopes_subset U x ds ht⟩)
          (recordOwn_holds_envelope h o _ hm ha)
      · exact ih nd' (h.recordOwn c _) ho
    · rw [ite_eq_right hready] at ho ⊢
      exact ih nd h ho

private theorem runDuties_holds_envelope (v : V) (nd : Model.Node (RunProto r))
    (ds : List Duty) (h : SeenEnvelopes nd.st)
    {E : Envelope (Fintype.card V)} {o : (RunProto r).Object}
    (hm : o.msg = .data (.ac (.envelope E))) (ha : Wire.authentic o (.envelope E))
    (ho : o ∈ (r.2.runDuties v nd ds).2) : (r.2.runDuties v nd ds).1.st.node.ac.holds E := by
  induction ds generalizing nd with
  | nil => exact (List.not_mem_nil ho).elim
  | cons d ds ih =>
    rw (config := {transparency := .default}) [r.2.runDuties_cons] at ho ⊢
    let mid := (r.2.dutyStep v nd d).1
    have hs : SeenEnvelopes mid.st := by
      unfold mid
      rw (config := {transparency := .default}) [r.2.dutyStep_eq]
      split
      · exact releaseAll_invariant (P := RunProto r) SeenEnvelopes _ _ _ _
          (fun U x dg _ hh => hh.recordOwn x dg) (h.act d)
      · exact h
    rcases List.mem_append.mp ho with ho | ho
    · apply r.2.runDuties_invariant (fun U => U.node.ac.holds E) v ds mid
        (fun U d _ ⟨t,ht⟩ => ⟨t,act_envelopes_subset U d ht⟩)
        (fun U x dg _ ⟨t,ht⟩ => ⟨t,recordOwn_envelopes_subset U x dg ht⟩)
      unfold mid
      rw (config := {transparency := .default}) [r.2.dutyStep_eq] at ho ⊢
      by_cases hsel : r.2.ownKey v ∈ r.2.sel ((RunProto r).role d)
      · rw [ite_eq_left hsel] at ho ⊢
        exact releaseAll_holds_envelope r v _ _ (h.act d) hm ha ho
      · rw [ite_eq_right hsel] at ho
        exact (List.not_mem_nil ho).elim
    · exact ih mid hs ho

private theorem event_holds_released_envelope {v : V} {i : Nat} {t : Time}
    {E : Envelope (Fintype.card V)} {o : (RunProto r).Object}
    (hm : o.msg = .data (.ac (.envelope E))) (ha : Wire.authentic o (.envelope E))
    (he : r.2.SendsAt v i t) (ho : o ∈ r.2.releasesAt i) :
    (Reads.atCut r v (i + 1)).node.ac.holds E := by
  let nd := r.2.stateBefore i v
  let Q : Family.Local ep (pubOf r.1) → Prop := fun U => U.node.ac.holds E
  have hg (U : Model.Node (RunProto r)) : o ∉
      (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) U
        (gossipCandidates (RunProto r) U.st t)).2 := by
    intro h
    obtain ⟨_,_,heq⟩ := mem_gossipCandidates.mp (releaseAll_subset r.2.hash (r.2.ownKey v) U _ _ h)
    rw [heq] at ha
    cases ha
  have finish (U : Model.Node (RunProto r)) (h : Q U.st) :
      Q (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) U
        (gossipCandidates (RunProto r) U.st t)).1.st :=
    releaseAll_invariant (P := RunProto r) Q _ _ _ _
      (fun S x dg _ hS => ⟨hS.choose,recordOwn_envelopes_subset S x dg hS.choose_spec⟩) h
  have hSeen := seenEnvelopes_atCut r v i
  change Q (r.2.stateBefore (i + 1) v).st
  rcases he with ht | ⟨x,hd⟩
  · rw [r.2.stateBefore_succ ht, Run.step, Function.update_self]
    simp only [Run.releasesAt, ht] at ho
    by_cases hw : r.1.awake v t = true
    · rw (config := {transparency := .default}) [r.2.tick_of_awake nd v t hw] at ho ⊢
      let U : Model.Node (RunProto r) :=
        ⟨(RunProto r).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
      have hU : SeenEnvelopes U.st := hSeen
      exact finish _ (runDuties_holds_envelope r v U _ hU hm ha
        ((List.mem_append.mp ho).resolve_right (hg _)))
    · have hfa : r.1.awake v t = false := Bool.eq_false_iff.mpr hw
      rw (config := {transparency := .default}) [r.2.tick_of_asleep nd v t hfa] at ho
      exact (List.not_mem_nil ho).elim
  · rw [r.2.stateBefore_succ hd, Run.step, Function.update_self]
    simp only [Run.releasesAt, hd] at ho
    rw (config := {transparency := .default}) [r.2.deliver_eq nd v x t] at ho ⊢
    let U : Model.Node (RunProto r) :=
      ⟨(RunProto r).process nd.st x (digests r.2.hash x), nd.seen ++ [x]⟩
    have hU : SeenEnvelopes U.st := hSeen
    exact finish _ (runDuties_holds_envelope r v U _ hU hm ha
      ((List.mem_append.mp ho).resolve_right (hg _)))

private theorem deliver_holds_part (hv : (epbsSystem ep V).Valid r)
    (v : V) (i : Nat) (o : Wire.Object (Fintype.card V)) (t : Time)
    (he : r.2.events[i]? = some (.deliver v o t)) {E : Envelope (Fintype.card V)}
    (hE : Wire.backed o.parts (.envelope E)) : (Reads.atCut r v (i+1)).node.ac.holds E := by
  classical
  let nd := r.2.stateBefore i v
  let p := RunProto r
  let x : Wire.Object (pubOf r.1).n := o
  let wire : (protoOf (epbsFamily ep) r.1).Object := o
  let d : List (Wire.Item (pubOf r.1).n × Nat) := Model.digests r.2.hash o
  let s : Family.Local ep (pubOf r.1) := {nd.st with
    atTick := false
    relay := []
    inbox := nd.st.inbox ++ [(x,d)]}
  have hsel : r.2.ownKey v ∈ r.2.sel (p.role (.receive t)) := by
    change r.2.ownKey v ∈ r.2.sel .localDuty
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  change (r.2.stateBefore (i+1) v).st.node.ac.holds E
  rw [r.2.stateBefore_succ he]
  change (Function.update (r.2.stateBefore i) v (r.2.deliver nd v o t).1 v).st.node.ac.holds E
  rw [Function.update_self]
  change (let nd₁ : Model.Node p := ⟨s,nd.seen ++ [wire]⟩
    let duties := r.2.runDuties v nd₁ [.receive t,.release]
    (releaseAll p r.2.hash (r.2.ownKey v) duties.1
      (gossipCandidates p duties.1.st t)).1.st.node.ac.holds E)
  dsimp only
  let Q := fun L : Family.Local ep (pubOf r.1) => L.node.ac.holds E
  have hr (U : Family.Local ep (pubOf r.1)) (x : Wire.Object (Fintype.card V)) ds (h : Q U) :
      Q (Family.recordOwn U x ds) := ⟨h.choose,recordOwn_envelopes_subset U x ds h.choose_spec⟩
  have ha (U : Family.Local ep (pubOf r.1)) d (h : Q U) : Q (Family.act U d).1 :=
    ⟨h.choose,act_envelopes_subset U d h.choose_spec⟩
  apply releaseAll_invariant (P := p) Q _ _ _ _ (fun U x ds _ => hr U x ds)
  rw (config := {transparency := .default}) [r.2.runDuties_cons]
  apply r.2.runDuties_invariant Q v _ _ (fun U d _ => ha U d) (fun U x ds _ => hr U x ds)
  rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_left hsel]
  apply releaseAll_invariant (P := p) Q _ _ _ _ (fun U x ds _ => hr U x ds)
  change Q (Family.act s (.receive t)).1
  change (s.inbox.foldl (fun (U : Family.Local ep (pubOf r.1)) (x, ds) => Family.process U x ds)
    {s with time := t, inbox := []}).node.ac.holds E
  rw [show s.inbox = nd.st.inbox ++ [(x,d)] from rfl, List.foldl_append]
  have h₀ : SeenEnvelopes {s with time := t, inbox := []} := seenEnvelopes_atCut r v i
  have hs : SeenEnvelopes (nd.st.inbox.foldl (fun U (x, ds) => Family.process U x ds)
      {s with time := t, inbox := []}) :=
    List.foldlRecOn (motive := SeenEnvelopes) _ _ h₀ (fun U h (x, ds) _ => h.process x ds)
  exact process_holds_part hs x d hE

private theorem envelopes_cut_subset (v : V) (i : Nat) :
    (Reads.atCut r v i).node.ac.envelopes ⊆ (Reads.atCut r v (i+1)).node.ac.envelopes := by
  change (r.2.stateBefore i v).st.node.ac.envelopes ⊆
    (r.2.stateBefore (i+1) v).st.node.ac.envelopes
  let Q := fun L : Family.Local ep (pubOf r.1) =>
    (r.2.stateBefore i v).st.node.ac.envelopes ⊆ L.node.ac.envelopes
  have ha (L : Family.Local ep (pubOf r.1)) (d : Duty) (h : Q L) : Q (Family.act L d).1 :=
    List.Subset.trans h (act_envelopes_subset L d)
  have hr (L : Family.Local ep (pubOf r.1)) (o : Wire.Object (Fintype.card V)) ds
      (h : Q L) : Q (Family.recordOwn L o ds) :=
    List.Subset.trans h (recordOwn_envelopes_subset L o ds)
  cases he : r.2.events[i]? with
  | none =>
    have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
    unfold Run.stateBefore
    rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ i))]
  | some e =>
    rw [r.2.stateBefore_succ he]
    by_cases hw : e.node = v
    · cases e with
      | tick w t =>
        change w = v at hw
        subst w
        rw [Run.step, Function.update_self]
        exact r.2.tick_invariant Q _ v t (fun L d _ => ha L d)
          (fun L o ds _ => hr L o ds) (List.Subset.refl _)
      | deliver w o t =>
        change w = v at hw
        subst w
        rw [Run.step, Function.update_self]
        exact r.2.deliver_invariant Q _ v o t (fun L d _ => ha L d)
          (fun L o ds _ => hr L o ds) (List.Subset.refl _)
      | restart w t =>
        change w = v at hw
        subst w
        rw [Run.step, Function.update_self]
        exact List.Subset.refl _
    · cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step, Function.update_of_ne (Ne.symm hw)]

private theorem envelopes_cut_mono (v : V) {i j : Nat} (hij : i ≤ j) :
    (Reads.atCut r v i).node.ac.envelopes ⊆ (Reads.atCut r v j).node.ac.envelopes := by
  induction j, hij using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ k _ ih => exact List.Subset.trans ih (envelopes_cut_subset r v k)

private theorem send_earlier_index (hv : (epbsSystem ep V).Valid r)
    {v : V} {i j : Nat} {t : Time} (hs : r.2.SendsAt v i t)
    {e : Event V (RunProto r).Object} (hj : r.2.events[j]? = some e) (ht : t < e.time) : i < j := by
  have earlier {src : Event V (RunProto r).Object} (hi : r.2.events[i]? = some src)
      (htime : src.time = t) : i < j := by
    obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj', hgetj⟩ := List.getElem?_eq_some_iff.mp hj
    by_contra hn
    rcases (Nat.le_of_not_gt hn).lt_or_eq with hji | rfl
    · have h := List.pairwise_iff_getElem.mp hv.sorted j i hj' hi' hji
      rw [hgetj, hgeti] at h
      change e.time < src.time ∨ _ at h
      rw [htime] at h
      exact h.elim (fun h => ht.not_gt h) (fun h => ht.ne h.1.symm)
    · rw [hgetj] at hgeti
      exact ht.ne (htime.symm.trans (congrArg Event.time hgeti).symm)
  rcases hs with hi | ⟨x,hi⟩
  · exact earlier hi rfl
  · exact earlier hi rfl

theorem envelope_at_cut_of_earlier_release (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {e : Event V (RunProto r).Object} (hj : r.2.events[j]? = some e)
    {t : Time} {o : Wire.Object (Fintype.card V)} (hs : r.2.releases v o t) (ht : t < e.time)
    {E : Envelope (Fintype.card V)} (hm : o.msg = .data (.ac (.envelope E)))
    (ha : Wire.authentic o (.envelope E)) : (Reads.atCut r v j).node.ac.holds E := by
  obtain ⟨i,hi,ho⟩ := hs
  obtain ⟨u,hu⟩ := event_holds_released_envelope r hm ha hi ho
  exact ⟨u,envelopes_cut_mono r v (send_earlier_index r hv hi hj ht) hu⟩

private theorem envelope_at_cut_of_receives (hv : (epbsSystem ep V).Valid r)
    {v : V} {i j : Nat} {t : Time} {o : Wire.Object (Fintype.card V)}
    (he : r.2.events[i]? = some (.deliver v o t)) (hij : i < j)
    {E : Envelope (Fintype.card V)} (hE : Wire.backed o.parts (.envelope E)) :
    (Reads.atCut r v j).node.ac.holds E := by
  obtain ⟨u,hu⟩ := deliver_holds_part r hv v i o t he hE
  exact ⟨u,envelopes_cut_mono r v hij hu⟩

theorem envelope_at_cut_of_earlier_receipt (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {e : Event V (RunProto r).Object} (hj : r.2.events[j]? = some e)
    {t : Time} {o : Wire.Object (Fintype.card V)} (hr : r.2.receives v o t) (ht : t < e.time)
    {E : Envelope (Fintype.card V)} (hE : Wire.backed o.parts (.envelope E)) :
    (Reads.atCut r v j).node.ac.holds E := by
  obtain ⟨i, hi⟩ := hr
  obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', hgetj⟩ := List.getElem?_eq_some_iff.mp hj
  apply envelope_at_cut_of_receives r hv hi _ hE
  by_contra hn
  have hji : j ≤ i := Nat.le_of_not_gt hn
  rcases hji.lt_or_eq with hji | rfl
  · have hs := List.pairwise_iff_getElem.mp hv.sorted j i hj' hi' hji
    rw [hgetj, hgeti] at hs
    exact hs.elim (fun h => ht.not_gt h) (fun h => ht.ne h.1.symm)
  · rw [hgetj] at hgeti
    exact ht.ne (congrArg Event.time hgeti).symm

/-- Delivery used for resolution needs the exact envelope, but not a fresh receipt or a
sample. The strict time bound places any earlier receipt before the target event. -/
theorem transported_envelope_at_cut (hv : (epbsSystem ep V).Valid r)
    {dl dlF : Time → Time} {cut : Time} (hnet : r.2.log.Delivers r.2.point dl dlF cut)
    {v w : V} {t a : Time} {o : Wire.Object (Fintype.card V)}
    (hs : r.2.releases v o t) (hn : ¬ (RunProto r).isFGAtt o)
    (hta : t ≤ a) (hc : dl a ≤ cut) (hh : dl a ≤ r.2.horizon)
    (hw : r.2.point.HonestAt w (dl a)) (ha : r.2.point.AwakeOnClosed w a (dl a))
    {j : Nat} {e : Event V (RunProto r).Object} (hj : r.2.events[j]? = some e)
    (hstrict : dl a < e.time) {E : Envelope (Fintype.card V)}
    (hE : Wire.backed o.parts (.envelope E))
    (hOwn : ∀ u, u ≤ dl a → r.2.releases w o u → (Reads.atCut r w j).node.ac.holds E) :
    (Reads.atCut r w j).node.ac.holds E := by
  have hvT : r.2.point.HonestAt v t := by
    obtain ⟨i, hi, _⟩ := hs
    rcases hi with he | ⟨x, he⟩
    · obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp he
      exact hv.honest_only _ (hget ▸ List.getElem_mem hlt)
    · obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp he
      exact hv.honest_only _ (hget ▸ List.getElem_mem hlt)
  obtain ⟨u, hu, hsend | hrecv, _⟩ := hnet.msgs v o t hs hvT hn w a hta hc hh hw ha
  · exact hOwn u hu hsend
  · exact envelope_at_cut_of_earlier_receipt r hv hj hrecv (hu.trans_lt hstrict) hE

private theorem castAppend_tick (nd : Model.Node (RunProto r)) (v : V) (t : Time)
    (hb : BlockCorrespondence nd.st) :
    CastAppend (Family.params nd.st) nd.st.node.ac (r.2.tick nd v t).1.st.node.ac t := by
  suffices hh : CastAppend (Family.params nd.st) nd.st.node.ac (r.2.tick nd v t).1.st.node.ac t ∧
      (r.2.tick nd v t).1.st.time = t ∧ BlockCorrespondence (r.2.tick nd v t).1.st from hh.1
  apply r.2.tick_invariant (fun U =>
    CastAppend (Family.params nd.st) nd.st.node.ac U.node.ac t ∧ U.time = t ∧ BlockCorrespondence U)
  · intro U d hd h
    have ht : ∀ u, (d = .tick u ∨ d = .receive u) → u = t := by
      intro u he
      change List.Mem d ([Duty.tick t] ++ (if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then
        [Duty.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
        (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then
          [Duty.offer ((t / (4 * r.1.ΔAC)).toNat + 1)] else []) ++
        [.receive t,.release,.attest,.retry]) at hd
      rcases he with rfl | rfl <;> split_ifs at hd <;>
        simp only [List.cons_append, List.nil_append] at hd <;>
        (repeat first | rfl | contradiction | cases ‹List.Mem _ _›)
    have ha := CastAppend.act U d h.2.2
    have hc := congrArg Prod.snd (Family.act_key_time U d)
    refine ⟨h.1.trans _ ?_, hc.trans ?_,h.2.2.act d⟩
    · cases d <;> first
      | exact h.2.1 ▸ ha
      | exact ht _ (Or.inl rfl) ▸ ha
      | exact ht _ (Or.inr rfl) ▸ ha
    · cases d <;> first | exact h.2.1 | exact ht _ (Or.inr rfl)
  · intro U o ds _ h
    exact ⟨h.1.trans _ (h.2.1 ▸ CastAppend.recordOwn U o ds h.2.2),
      (congrArg Prod.snd (Family.recordOwn_key_time U o ds)).trans h.2.1,h.2.2.recordOwn o ds⟩
  · exact ⟨.of_eq _ rfl,rfl,hb⟩

private theorem castAppend_deliver (hv : (epbsSystem ep V).Valid r)
    (nd : Model.Node (RunProto r)) (v : V)
    (o : Wire.Object (Fintype.card V)) (t : Time) (hb : BlockCorrespondence nd.st) :
    CastAppend (Family.params nd.st) nd.st.node.ac (r.2.deliver nd v o t).1.st.node.ac t := by
  -- The only change of clock in this event is the first duty, before it processes the packet.
  let wire : (RunProto r).Object := o
  let part : Wire.Object (pubOf r.1).n := o
  let ds : List (Wire.Item (pubOf r.1).n × Nat) := Model.digests r.2.hash wire
  let pre : Model.Node (RunProto r) := ⟨{nd.st with
    atTick := false
    relay := []
    inbox := nd.st.inbox ++ [(part,ds)]}, nd.seen ++ [wire]⟩
  let mid := (r.2.dutyStep v pre (.receive t)).1
  let Q := fun U : Family.Local ep (pubOf r.1) =>
    CastAppend (Family.params nd.st) nd.st.node.ac U.node.ac t ∧ U.time = t ∧ BlockCorrespondence U
  have hr : ∀ U x ds, Q U → Q (Family.recordOwn U x ds) := fun U x ds h =>
    ⟨h.1.trans _ (h.2.1 ▸ CastAppend.recordOwn U x ds h.2.2),
      (congrArg Prod.snd (Family.recordOwn_key_time U x ds)).trans h.2.1,h.2.2.recordOwn x ds⟩
  have hm : Q mid.st := by
    change Q (r.2.dutyStep v pre (.receive t)).1.st
    have hsel : r.2.ownKey v ∈ r.2.sel ((RunProto r).role (.receive t)) := by
      change r.2.ownKey v ∈ r.2.sel .localDuty
      rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
      exact Finset.mem_univ _
    rw (config := {transparency := .default}) [r.2.dutyStep_eq]
    rw [ite_eq_left hsel]
    apply releaseAll_invariant (P := RunProto r) Q _ _ _ _ (fun U x ds _ => hr U x ds)
    exact ⟨CastAppend.act pre.st (.receive t) hb,
      congrArg Prod.snd (Family.act_key_time pre.st (.receive t)),
      BlockCorrespondence.act (L := pre.st) hb (.receive t)⟩
  have hpost : Q (r.2.deliver nd v o t).1.st := by
    change Q (releaseAll (RunProto r) r.2.hash (r.2.ownKey v)
      (r.2.runDuties v pre [.receive t,.release]).1 _).1.st
    apply releaseAll_invariant (P := RunProto r) Q _ _ _ _ (fun U x ds _ => hr U x ds)
    rw (config := {transparency := .default}) [r.2.runDuties_cons]
    refine r.2.runDuties_invariant Q v [.release] mid ?_ (fun U x ds _ => hr U x ds) hm
    intro U d hd h
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨h.1.trans _ (h.2.1 ▸ CastAppend.act U .release h.2.2),
      (congrArg Prod.snd (Family.act_key_time U .release)).trans h.2.1,h.2.2.act .release⟩
  exact hpost.1

private theorem castAppend_cut (hv : (epbsSystem ep V).Valid r) (v : V) (j : Nat) :
    ∃ qs, (Reads.atCut r v (j+1)).node.ac.tallies = qs ++ (Reads.atCut r v j).node.ac.tallies ∧
      ∀ q ∈ qs,
        CastInput (Family.params (Reads.atCut r v j)) (Reads.atCut r v j).node.ac
          (Reads.atCut r v (j+1)).node.ac q ∧
          (q.emittedHead ≠ none → q.time = r.2.cutTime (j+1)) := by
  change ∃ qs, (r.2.stateBefore (j+1) v).st.node.ac.tallies =
      qs ++ (r.2.stateBefore j v).st.node.ac.tallies ∧ ∀ q ∈ qs,
      CastInput (Family.params (r.2.stateBefore j v).st) (r.2.stateBefore j v).st.node.ac
        (r.2.stateBefore (j+1) v).st.node.ac q ∧
        (q.emittedHead ≠ none → q.time = r.2.cutTime (j+1))
  cases he : r.2.events[j]? with
  | none =>
    have hlen : r.2.events.length ≤ j := List.getElem?_eq_none_iff.mp he
    refine ⟨[],?_,by simp⟩
    change (r.2.stateBefore (j+1) v).st.node.ac.tallies = (r.2.stateBefore j v).st.node.ac.tallies
    unfold Run.stateBefore
    rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ j))]
  | some e =>
    rw [r.2.stateBefore_succ he]
    rw [show r.2.cutTime (j+1) = e.time from by simp [Run.cutTime,he]]
    cases e with
    | tick w t =>
      by_cases hw : w = v
      · subst w
        rw [Run.step, Function.update_self]
        exact (castAppend_tick r (r.2.stateBefore j v) v t
          (blockCorrespondence_atCut r v j)).2.2.2.2.2
      · refine ⟨[],?_,by simp⟩
        rw [Run.step, Function.update_of_ne (Ne.symm hw)]
        rfl
    | deliver w o t =>
      by_cases hw : w = v
      · subst w
        rw [Run.step, Function.update_self]
        exact (castAppend_deliver r hv (r.2.stateBefore j v) v o t
          (blockCorrespondence_atCut r v j)).2.2.2.2.2
      · refine ⟨[],?_,by simp⟩
        rw [Run.step, Function.update_of_ne (Ne.symm hw)]
        rfl
    | restart w t =>
      by_cases hw : w = v
      · subst w
        refine ⟨[],?_,by simp⟩
        rw [Run.step, Function.update_self]
        rfl
      · refine ⟨[],?_,by simp⟩
        rw [Run.step, Function.update_of_ne (Ne.symm hw)]
        rfl

private theorem castInput_atCut (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) :
    CastInput (Family.params (Reads.atCut r v j)) (Reads.atCut r v j).node.ac
          (Reads.atCut r v (j+1)).node.ac q ∧
      (q.emittedHead ≠ none → q.time = r.2.cutTime (j+1)) := by
  obtain ⟨qs, hqs, hcast⟩ := castAppend_cut r hv v j
  simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
    List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
  exact hcast q (List.mem_reverse.mp hq)

theorem cast_event (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    ∃ e, r.2.events[j]? = some e ∧ e.time = q.time := by
  have ht := (castInput_atCut r hv hq).2 (by simp [hh])
  cases he : r.2.events[j]? with
  | some e => exact ⟨e, rfl, by simpa [Run.cutTime, he] using ht.symm⟩
  | none =>
    have hlen : r.2.events.length ≤ j := List.getElem?_eq_none_iff.mp he
    have hcuts : r.2.stateBefore (j+1) = r.2.stateBefore j := by
      unfold Run.stateBefore
      rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ j))]
    unfold Reads.talliesAt at hq
    change q ∈ (((r.2.stateBefore (j+1) v).st.node.ac.tallies.take
      ((r.2.stateBefore (j+1) v).st.node.ac.tallies.length -
        (r.2.stateBefore j v).st.node.ac.tallies.length)).reverse) at hq
    rw [hcuts, Nat.sub_self, List.take_zero, List.reverse_nil] at hq
    exact (List.not_mem_nil hq).elim

/-- The actual HEAD input retains all stamped envelopes and observations from before
the event, including when a cast follows earlier duties or received parts in that event. -/
theorem walkInput_of_head_cast_retains_payload (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    ∃ A, q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput sp q false A ∧ A.heads ⊆ (Reads.atCut r v (j+1)).node.ac.heads ∧
      A.ptc ⊆ (Reads.atCut r v (j+1)).node.ac.ptc ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
      (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      A.proposalReceipts ⊆ (Reads.atCut r v (j+1)).node.ac.proposalReceipts ∧
      (Reads.atCut r v j).node.ac.envelopes ⊆ A.envelopes ∧
      (Reads.atCut r v j).node.ac.observations ⊆ A.observations :=
  let ⟨A, _, h1, h2, h3, h4, h5, _, h6, h7, h8, h9, h10, h11, _, hR, hS, _⟩ :=
    (castInput_atCut r hv hq).1 h hh
  ⟨A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hR, hS⟩

/-- The emitted HEAD in an event tally comes from a concrete pre-cast walk, even when
the event subsequently processes other parts or retries. -/
theorem walkInput_of_head_cast (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    ∃ A, q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput sp q false A ∧ A.heads ⊆ (Reads.atCut r v (j+1)).node.ac.heads ∧
      A.ptc ⊆ (Reads.atCut r v (j+1)).node.ac.ptc ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
      (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      A.proposalReceipts ⊆ (Reads.atCut r v (j+1)).node.ac.proposalReceipts :=
  let ⟨A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hR, _⟩ :=
    walkInput_of_head_cast_retains_payload r hv hq hh
  ⟨A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hR⟩

/-- **The pre-cast state keeps the cut's pools.** `walkInput_of_head_cast`, with the state `A`
that the emitting `tryHead` reads also holding the voter's HEAD pool, AC blocks (possibly with
payment evidence erased), envelopes and observations at the cut before the event. -/
theorem walkInput_of_head_cast_lower (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    ∃ A, (L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
      (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations) ∧
      q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput sp q false A ∧ A.heads ⊆ (Reads.atCut r v (j+1)).node.ac.heads ∧
      A.ptc ⊆ (Reads.atCut r v (j+1)).node.ac.ptc ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
      (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      A.proposalReceipts ⊆ (Reads.atCut r v (j+1)).node.ac.proposalReceipts :=
  let ⟨A, ⟨l1, l2⟩, h1, h2, h3, h4, h5, _, h6, h7, h8, h9, h10, h11, _, hR, ⟨l3, l4⟩, _⟩ :=
    (castInput_atCut r hv hq).1 h hh
  ⟨A, ⟨l1, l2, fun _ hx => l3 hx, fun _ hx => l4 hx⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, hR⟩

/-- The envelope and sample pools used by the actual HEAD survive its event. -/
theorem head_cast_payload_at_next_cut (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    ∃ (A : State sp.n) (self : Fin sp.n) (e : AC.Em sp),
      e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h ∧
      A.envelopes ⊆ (Reads.atCut r v (j + 1)).node.ac.envelopes ∧
      A.observations ⊆ (Reads.atCut r v (j + 1)).node.ac.observations :=
  let ⟨A, _, _, _, _, _, _, _, _, _, _, _, _, ⟨self, e, he, hm⟩, _, _, _, hE⟩ :=
    (castInput_atCut r hv hq).1 h hh
  ⟨A, self, e, he, hm, hE⟩

/-- **A cast frame holds its root.** The frame of an emitted HEAD's tally is the erased frame
of the voter's store at the call, which holds its finalized block. -/
theorem cast_frame_F_mem (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) : q.frame.F ∈ q.frame.tree :=
  let ⟨_, _, _, _, _, _, _, hF, _⟩ := (castInput_atCut r hv hq).1 h hh
  hF

/-- **A cast frame's blocks are held at the next cut.** Every block of the frame of an
emitted HEAD's tally is held, possibly erased, by the voter's AC state at the next cut. -/
theorem cast_frame_blocks (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    ∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ (Reads.atCut r v (j+1)).node.ac.blocks ∨
      (eraseBlock B,t) ∈ (Reads.atCut r v (j+1)).node.ac.blocks := by
  intro B hB
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, hBl, -, -, hK, -, -, -⟩ :=
    (castInput_atCut r hv hq).1 h hh
  obtain ⟨t, ht⟩ := hBl B hB
  exact ⟨t, hK _ ht⟩

private def ReceiptsFrom (S : Set (RunProto r).Object) (L : Family.Local ep (pubOf r.1)) : Prop :=
  ∀ s root, (s, root) ∈ L.node.ac.proposalReceipts →
    ∃ o ∈ S, ∃ B, SignedProposal ep r o B ∧ B.slot = s ∧ B.root = root

private theorem ReceiptsFrom.note {S} {L : Family.Local ep (pubOf r.1)}
    (h : ReceiptsFrom r S L) (os : List (RunProto r).Object)
    (ds : List (Wire.Item (Fintype.card V) × Nat)) (ho : ∀ o ∈ os, o ∈ S)
    (hd : ∀ x ∈ ds, x.2 = r.2.hash x.1) : ReceiptsFrom r S (Family.noteProposals L os ds) := by
  intro s root hr
  rcases noteProposals_source L os ds hr with hold | ⟨o, hos, i, k, d, hm, ha, hi, hds, he⟩
  · exact h s root hold
  · have hd' : d = r.2.hash i := hd (i, d) hds
    subst d
    refine ⟨o, ho o hos, i.beacon ep.genesisRoot (r.2.hash i) k, ⟨i, hm, ?_, rfl⟩, hi, he.symm⟩
    change o.auth = .signed k (.proposer i.slot)
    rwa [hi]

set_option maxHeartbeats 800000 in
-- The duty branches reduce both the AC adapter and the dependent run projections.
set_option backward.isDefEq.respectTransparency false in
private theorem ReceiptsFrom.act {S} {L : Family.Local ep (pubOf r.1)}
    (h : ReceiptsFrom r S L) (d : Duty)
    (hi : ∀ e ∈ L.inbox, (∀ o ∈ e.1.parts, o ∈ S) ∧ ∀ x ∈ e.2, x.2 = r.2.hash x.1) :
    ReceiptsFrom r S (Family.act L d).1 := by
  classical
  cases d with
  | receive t =>
    exact List.foldlRecOn (motive := ReceiptsFrom r S) L.inbox
      (fun U (o, ds) => Family.process U o ds)
      (show ReceiptsFrom r S {L with inbox := [], time := t} from h) (fun U hU (o, ds) he => by
        intro s root hm
        rw [process_receipts] at hm
        exact (hU.note r o.parts ds (hi (o, ds) he).1 (hi (o, ds) he).2) s root hm)
  | tick t =>
    intro s root hm
    change (s, root) ∈ (AC.tick (Family.params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).1.proposalReceipts at hm
    rw (config := {transparency := .default}) [tick_receipts] at hm
    exact h s root hm
  | retry =>
    intro s root hm
    change (s, root) ∈ (Family.retry L.pending.length L).node.ac.proposalReceipts at hm
    rw [retry_receipts] at hm
    exact h s root hm
  | release =>
    intro s root hm
    change (s, root) ∈ (Family.release L).node.ac.proposalReceipts at hm
    rw [release_receipts] at hm
    exact h s root hm
  | offer _ => simp only [Family.act]; split <;> exact h
  | propose _ =>
    have he : (Goldilocks.Node.acProposal L.node L.time).1.ac.proposalReceipts =
        L.node.ac.proposalReceipts := by
      change (AC.proposal (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.proposalReceipts = _
      unfold AC.proposal
      split <;> rfl
    simp only [Family.act]
    split <;> exact fun s root hm => h s root (he ▸ hm)
  | attest => simp only [Family.act]; split; · exact h
              split; · exact h
              split <;> exact h

set_option maxHeartbeats 800000 in
-- The event induction elaborates the dependent protocol projections in each duty fold.
set_option backward.isDefEq.respectTransparency false in
/-- Proposal receipts have signed sources in the voter's own view, including sources
recorded before their dependencies allow admission to the frame. -/
theorem proposalReceipt_source_atCut (v : V) (j : Nat) {s root : Nat}
    (h : (s, root) ∈ (Reads.atCut r v j).node.ac.proposalReceipts) :
    ∃ o ∈ r.2.ViewIdx v j, ∃ B, SignedProposal ep r o B ∧ B.slot = s ∧ B.root = root := by
  suffices hh : ∀ j, ReceiptsFrom r (r.2.ViewIdx v j) (Reads.atCut r v j) from hh j s root h
  intro j
  induction j with
  | zero => intro _ _ hm; cases hm
  | succ j ih =>
    let S := r.2.ViewIdx v (j+1)
    let nd := r.2.stateBefore j v
    have hpre : ReceiptsFrom r S nd.st := by
      intro s root hr
      obtain ⟨o, ho, B, hB⟩ := ih s root hr
      exact ⟨o, r.2.viewIdx_mono (Nat.le_succ j) v ho, B, hB⟩
    let Q (L : Family.Local ep (pubOf r.1)) := ReceiptsFrom r S L ∧
      ∀ e ∈ L.inbox, (∀ o ∈ e.1.parts, o ∈ S) ∧ ∀ x ∈ e.2, x.2 = r.2.hash x.1
    have hQ : Q nd.st := by
      refine ⟨hpre, fun e he => ⟨fun o ho => ?_, ?_⟩⟩
      · exact r.2.viewIdx_mono (Nat.le_succ j) v
          (closure_parts r ((relayKnown_atCut r v j).2 e he) ho)
      · exact ((Family.seenFrom_iff _ _ _).mp (Family.seenFrom_atCut r v j)).2.1 e
          (List.mem_append_right _ he) |>.2
    have ha (L : Family.Local ep (pubOf r.1)) (d : Duty) (hL : Q L) :
        Q (Family.act L d).1 := by
      refine ⟨hL.1.act r d hL.2, ?_⟩
      classical
      cases d with
      | receive t =>
        have he : (Family.act L (.receive t)).1.inbox = [] :=
          List.foldlRecOn (motive := fun U : Family.Local ep (pubOf r.1) => U.inbox = [])
            L.inbox (fun U (o, ds) => Family.process U o ds)
            (b := {L with inbox := [], time := t}) rfl
            (fun U hU (o, ds) _ => (process_inbox U o ds).trans hU)
        rw [he]
        intro _ hm
        cases hm
      | tick _ => exact hL.2
      | retry =>
        change ∀ e ∈ (Family.retry L.pending.length L).inbox, _
        rw [retry_inbox]
        exact hL.2
      | release =>
        change ∀ e ∈ (Family.release L).inbox, _
        rw [release_inbox]
        exact hL.2
      | propose _ | offer _ => simp only [Family.act]; split <;> exact hL.2
      | attest => simp only [Family.act]; split; · exact hL.2
                  split; · exact hL.2
                  split <;> exact hL.2
    have hd (o : (RunProto r).Object) : ∀ x ∈ digests r.2.hash o, x.2 = r.2.hash x.1 := by
      intro x hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      rfl
    have hr (L : Family.Local ep (pubOf r.1)) (o : (RunProto r).Object) (ho : o ∈ S) (hL : Q L) :
        Q (Family.recordOwn L o (digests r.2.hash o)) := by
      refine ⟨?_, fun e he => hL.2 e (recordOwn_inbox .. ▸ he)⟩
      intro s root hm
      exact (hL.1.note r [o] _ (fun x hx => List.mem_singleton.mp hx ▸ ho) (hd o)) s root
        (recordOwn_receipts L o (digests (P := RunProto r) r.2.hash o) ▸ hm)
    change ReceiptsFrom r S (r.2.stateBefore (j+1) v).st
    cases he : r.2.events[j]? with
    | none =>
      dsimp only [nd, Run.stateBefore] at hpre
      simpa only [Run.stateBefore, List.take_add_one, he, Option.toList_none, List.append_nil]
        using hpre
    | some e =>
      rw (config := {transparency := .default}) [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          let start : Model.Node (RunProto r) :=
            ⟨(RunProto r).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
          have recOwn (L : Family.Local ep (pubOf r.1)) (o : (RunProto r).Object)
              (ho : o ∈ (r.2.tick nd v t).2) :=
            hr L o (r.2.mem_viewIdx_iff.mpr ⟨j,o,Nat.lt_succ_self j,
              Or.inl ⟨t,Or.inl he,by simpa only [Run.releasesAt,he] using ho⟩,
              Obj.Contains.refl o⟩)
          cases hw : r.1.awake v t
          · rw (config := {transparency := .default}) [r.2.tick_of_asleep _ _ _ hw]
            exact hpre
          · rw (config := {transparency := .default}) [r.2.tick_of_awake _ _ _ hw] at recOwn ⊢
            exact (Family.releaseAll_invariant_digests r v Q _ _
              (fun L o ho => recOwn L o (List.mem_append_right _ ho))
              (Family.runDuties_invariant_digests r v Q start ((RunProto r).duties t)
                ha (fun L o ho => recOwn L o (List.mem_append_left _ ho)) hQ)).1
        | deliver w o t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          let start : Model.Node (RunProto r) :=
            ⟨(RunProto r).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
          have hstart : Q start.st := by
            refine ⟨hpre, fun e hm => ?_⟩
            let entry : Wire.Object (Fintype.card V) × List (Wire.Item (Fintype.card V) × Nat) :=
              (o, digests r.2.hash o)
            change e ∈ nd.st.inbox ++ [entry] at hm
            rcases List.mem_append.mp hm with hm | hm
            · exact hQ.2 e hm
            · obtain rfl := List.mem_singleton.mp hm
              exact ⟨fun x hx => r.2.mem_viewIdx_iff.mpr ⟨j,o,Nat.lt_succ_self j,
                Or.inr ⟨t,he⟩,hx⟩, hd o⟩
          have recOwn (L : Family.Local ep (pubOf r.1)) (x : (RunProto r).Object)
              (hx : x ∈ (r.2.deliver nd v o t).2) :=
            hr L x (r.2.mem_viewIdx_iff.mpr ⟨j,x,Nat.lt_succ_self j,
              Or.inl ⟨t,Or.inr ⟨o,he⟩,by simpa only [Run.releasesAt,he] using hx⟩,
              Obj.Contains.refl x⟩)
          exact (Family.releaseAll_invariant_digests r v Q _ _
            (fun L x hx => recOwn L x (List.mem_append_right _ hx))
            (Family.runDuties_invariant_digests r v Q start ((RunProto r).deliverDuties t)
              ha (fun L x hx => recOwn L x (List.mem_append_left _ hx)) hstart)).1
        | restart w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact hpre
      · cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact hpre

end Run

end Consensus.EpbsGoldilocks

end
