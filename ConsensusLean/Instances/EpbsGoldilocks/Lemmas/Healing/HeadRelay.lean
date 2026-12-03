module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Calls
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # Relay of a HEAD ballot before the next slot's freeze

A HEAD ballot sent or admitted by an honest node before `ts(s) + 2Δ` reaches every honest node
whose relay deadline falls before the freeze `ts(s+1) − Δ = ts(s) + 3Δ` of the next slot; when the
receiver did not restart after `ts(s)`, its pool still holds the ballot, stamped before the
freeze, or two other slot-`s` ballots of the same signer (the equivocation cap of the pool)
(`head_held_before_freeze`). This is stock Goldilocks' `CarryAt.holds` under its `joined` premise
(`Milestones/Spec/AC/Premises.lean`), at the event cut of the receiver.

The AC pool only grows, with fixed stamps, except at a restart (`HeadStep`); an AC receipt of
the ballot, or the node's own emission of it, leaves it pooled or capped (`HeadIn`). -/

namespace Consensus.EpbsGoldilocks

namespace AC

variable {sp : Goldilocks.AC.ACParams}

/-- The pool holds `v` stamped at or before `T`, or two other ballots of its signer and slot so
stamped. -/
def HeadIn {n : Nat} (v : HeadVote n) (T : Time) (A : State n) : Prop :=
  (∃ u ≤ T, (v, u) ∈ A.heads) ∨ ∃ v₁ v₂ : HeadVote n, v₁ ≠ v₂ ∧ v₁ ≠ v ∧ v₂ ≠ v ∧
    v₁.signer = v.signer ∧ v₂.signer = v.signer ∧ v₁.slot = v.slot ∧ v₂.slot = v.slot ∧
    (∃ u ≤ T, (v₁, u) ∈ A.heads) ∧ ∃ u ≤ T, (v₂, u) ∈ A.heads

theorem headIn_iff {n : Nat} {v : HeadVote n} {T : Time} {A : State n} : HeadIn v T A ↔
    ((∃ u ≤ T, (v, u) ∈ A.heads) ∨ ∃ v₁ v₂ : HeadVote n, v₁ ≠ v₂ ∧ v₁ ≠ v ∧ v₂ ≠ v ∧
      v₁.signer = v.signer ∧ v₂.signer = v.signer ∧ v₁.slot = v.slot ∧ v₂.slot = v.slot ∧
      (∃ u ≤ T, (v₁, u) ∈ A.heads) ∧ ∃ u ≤ T, (v₂, u) ∈ A.heads) := Iff.rfl

theorem HeadIn.mono {n : Nat} {v : HeadVote n} {T : Time} {A B : State n} (h : HeadIn v T A)
    (hs : ∀ x ∈ A.heads, x ∈ B.heads) : HeadIn v T B := by
  rcases h with ⟨u, hu, hm⟩ | ⟨v₁, v₂, h1, h2, h3, h4, h5, h6, h7, ⟨u₁, hu₁, hm₁⟩, u₂, hu₂, hm₂⟩
  · exact Or.inl ⟨u, hu, hs _ hm⟩
  · exact Or.inr ⟨v₁, v₂, h1, h2, h3, h4, h5, h6, h7, ⟨u₁, hu₁, hs _ hm₁⟩, u₂, hu₂, hs _ hm₂⟩

/-- The pool's ballots are distinct. -/
def HeadsNodup {n : Nat} (A : State n) : Prop := (A.heads.map Prod.fst).Nodup

theorem headsNodup_iff {n : Nat} {A : State n} : HeadsNodup A ↔ (A.heads.map Prod.fst).Nodup :=
  Iff.rfl

/-- One AC step at time `t` from `A` to `B`: the pool grows; a new entry is stamped `t` with a
ballot of a slot at most `t`'s; distinctness is kept. -/
def HeadStep (t : Time) (A B : State sp.n) : Prop :=
  (∀ x ∈ A.heads, x ∈ B.heads) ∧
    (∀ x ∈ B.heads, x ∈ A.heads ∨ (x.2 = t ∧ x.1.slot ≤ sp.slot t)) ∧
    (HeadsNodup A → HeadsNodup B)

theorem headStep_iff {t : Time} {A B : State sp.n} : HeadStep (sp := sp) t A B ↔
    (∀ x ∈ A.heads, x ∈ B.heads) ∧
      (∀ x ∈ B.heads, x ∈ A.heads ∨ (x.2 = t ∧ x.1.slot ≤ sp.slot t)) ∧
      (HeadsNodup A → HeadsNodup B) := Iff.rfl

theorem HeadStep.of_eq {t : Time} {A B : State sp.n} (h : B.heads = A.heads) :
    HeadStep (sp := sp) t A B :=
  ⟨fun x hx => h ▸ hx, fun x hx => Or.inl (h ▸ hx), fun hn => by
    unfold HeadsNodup at hn ⊢; rw [h]; exact hn⟩

theorem HeadStep.trans {t : Time} {A B C : State sp.n} (h : HeadStep (sp := sp) t A B)
    (h' : HeadStep (sp := sp) t B C) : HeadStep (sp := sp) t A C :=
  ⟨fun x hx => h'.1 x (h.1 x hx), fun x hx => (h'.2.1 x hx).elim (h.2.1 x) Or.inr,
    fun hn => h'.2.2 (h.2.2 hn)⟩

private theorem optimistic_heads (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (optimistic sp A Φ t).heads = A.heads := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem receive_head_eq (A : State sp.n) (t : Time) (v : HeadVote sp.n) :
    (receive sp A t (.head v)).heads = A.heads.receive sp t (fun _ => True) v := rfl

/-- A receipt: a HEAD enters stamped `t` with its slot window; other messages keep the pool. -/
theorem headStep_receive (A : State sp.n) (t : Time) (m : Message sp.n) :
    HeadStep (sp := sp) t A (receive sp A t m) := by
  classical
  cases m with
  | head v =>
    rw [headStep_iff]
    unfold HeadsNodup
    rw [receive_head_eq]
    unfold Pool.receive
    dsimp only
    split_ifs with hc
    · refine ⟨fun x hx => List.mem_cons_of_mem _ hx, fun x hx => ?_, fun hn => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr ⟨rfl, hc.2.1⟩
        · exact Or.inl hx
      · rw [List.map_cons]
        refine List.nodup_cons.mpr ⟨fun hv => hc.2.2.2.1 ?_, hn⟩
        exact List.mem_filter.mpr ⟨hv, by simp⟩
    · exact ⟨fun x hx => hx, fun x hx => Or.inl hx, id⟩
  | ptc _ => exact HeadStep.of_eq rfl
  | bid _ => dsimp only [receive]; split <;> exact HeadStep.of_eq rfl
  | envelope _ => dsimp only [receive]; split <;> exact HeadStep.of_eq rfl
  | observation _ => dsimp only [receive]; split <;> exact HeadStep.of_eq rfl

/-- **A HEAD receipt in its window leaves it pooled or capped.** -/
theorem headIn_receive {A : State sp.n} {T t : Time} (hA : ∀ x ∈ A.heads, x.2 ≤ T) (ht : t ≤ T)
    (hn : HeadsNodup A) {v : HeadVote sp.n} (h1 : v.slot ≤ sp.slot t)
    (h2 : sp.slot t ≤ v.slot + 1) : HeadIn v T (receive sp A t (.head v)) := by
  classical
  rw [headIn_iff, receive_head_eq]
  unfold Pool.receive
  dsimp only
  split_ifs with hc
  · exact Or.inl ⟨t, ht, List.mem_cons_self⟩
  · simp only [true_and, h1, h2, not_and, not_lt] at hc
    by_cases hv : v ∈ (A.heads.map Prod.fst).filter fun w => w.slot = v.slot ∧ w.signer = v.signer
    · obtain ⟨hv, -⟩ := List.mem_filter.mp hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact Or.inl ⟨x.2, hA x hx, hx⟩
    · have hl := hc hv
      set prior := (A.heads.map Prod.fst).filter fun w => w.slot = v.slot ∧ w.signer = v.signer
      have hnd : prior.Nodup := hn.filter _
      obtain ⟨v₁, v₂, rest, hpre⟩ : ∃ v₁ v₂ rest, prior = v₁ :: v₂ :: rest := by
        rcases hp : prior with _ | ⟨v₁, _ | ⟨v₂, rest⟩⟩
        · rw [hp] at hl; simp at hl
        · rw [hp] at hl; simp at hl
        · exact ⟨v₁, v₂, rest, rfl⟩
      have hm₁ : v₁ ∈ prior := hpre ▸ List.mem_cons_self
      have hm₂ : v₂ ∈ prior := hpre ▸ List.mem_cons_of_mem _ List.mem_cons_self
      have hne : v₁ ≠ v₂ := by
        rw [hpre] at hnd
        exact fun he => (List.nodup_cons.mp hnd).1 (he ▸ List.mem_cons_self)
      obtain ⟨hm₁, hp₁⟩ := List.mem_filter.mp hm₁
      obtain ⟨hm₂, hp₂⟩ := List.mem_filter.mp hm₂
      simp only [decide_eq_true_eq] at hp₁ hp₂
      obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.mp hm₁
      obtain ⟨x₂, hx₂, rfl⟩ := List.mem_map.mp hm₂
      refine Or.inr ⟨x₁.1, x₂.1, hne, ?_, ?_, hp₁.2, hp₂.2, hp₁.1, hp₂.1,
        ⟨x₁.2, hA x₁ hx₁, hx₁⟩, x₂.2, hA x₂ hx₂, hx₂⟩
      · rintro rfl; exact hv (hpre ▸ List.mem_cons_self)
      · rintro rfl; exact hv (hpre ▸ List.mem_cons_of_mem _ List.mem_cons_self)

/-- A receipt then optimism, from a pool equal to `A`'s. -/
private theorem headStep_optimistic_receive {A U : State sp.n} (hU : U.heads = A.heads)
    (Φ : Frame sp.n) (t : Time) (v : HeadVote sp.n) :
    HeadStep (sp := sp) t A (optimistic sp (receive sp U t (.head v)) Φ t) :=
  ((HeadStep.of_eq hU).trans (headStep_receive U t (.head v))).trans
    (HeadStep.of_eq (optimistic_heads _ _ _))

/-- A HEAD attempt: the walk keeps the pool; the own ballot, if any, is received. Every emitted
HEAD is the received one, of the clock's slot. -/
theorem headStep_tryHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    HeadStep (sp := sp) t A (tryHead sp A Φ t i).1 ∧
      ∀ em ∈ (tryHead sp A Φ t i).2, ∀ v, em.msg = .head v → v.slot = sp.slot t ∧
        ∃ U : State sp.n, U.heads = A.heads ∧
          (tryHead sp A Φ t i).1.heads = (receive sp U t (.head v)).heads := by
  classical
  unfold tryHead
  dsimp only
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.heads = A.heads := by
    rw [← show (walk sp A Φ t false).1.heads = A.heads from rfl, hw]
  split
  · exact ⟨HeadStep.of_eq rfl, fun _ he => by cases he⟩
  split
  · exact ⟨HeadStep.of_eq rfl, fun _ he => by cases he⟩
  split
  · exact ⟨HeadStep.of_eq hU, fun _ he => by cases he⟩
  refine ⟨headStep_optimistic_receive (by exact hU) _ _ _, fun em hem v hv => ?_⟩
  obtain rfl := List.mem_singleton.mp hem
  cases hv
  refine ⟨rfl, _, ?_, by rw [optimistic_heads]⟩
  exact hU

/-- The AC tick: a HEAD attempt, a PTC ballot or nothing; its emitted HEADs are attempts'. -/
theorem headStep_tick (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    HeadStep (sp := sp) t A (tick sp A Φ t i).1 ∧
      ∀ em ∈ (tick sp A Φ t i).2, ∀ v, em.msg = .head v → v.slot = sp.slot t ∧
        ∃ U : State sp.n, U.heads = A.heads ∧
          (tick sp A Φ t i).1.heads = (receive sp U t (.head v)).heads := by
  classical
  unfold tick
  dsimp only
  split
  · exact ⟨HeadStep.of_eq rfl, fun _ he => by cases he⟩
  split
  · exact headStep_tryHead A Φ t i
  split
  · have hU : (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)).heads = A.heads := by
      split
      · rfl
      · unfold regular record
        dsimp only
        split <;> (try split_ifs) <;> rfl
    generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hU
    split
    · refine ⟨HeadStep.of_eq ?_, fun em hem v hv => ?_⟩
      · exact hU
      · obtain rfl := List.mem_singleton.mp hem
        cases hv
    · exact ⟨HeadStep.of_eq hU, fun _ he => by cases he⟩
  · exact ⟨HeadStep.of_eq rfl, fun _ he => by cases he⟩

/-- **Every AC call other than a restart** is a `HeadStep` at its time; its emitted HEADs are
received at that time, from a pool with the call's input pool. -/
theorem headStep_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    HeadStep (sp := sp) t A ((epbsAC sp).step i A Φ t call).1 ∧
      ∀ em ∈ ((epbsAC sp).step i A Φ t call).2, ∀ v, em.msg = .head v → v.slot = sp.slot t ∧
        ∃ U : State sp.n, (∀ x ∈ A.heads, x ∈ U.heads) ∧ HeadStep (sp := sp) t A U ∧
          ((epbsAC sp).step i A Φ t call).1.heads = (receive sp U t (.head v)).heads := by
  have msg (U : State sp.n) (hU : HeadStep (sp := sp) t A U) :
      HeadStep (sp := sp) t A
        (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i).1 ∧
      ∀ em ∈ (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i).2, ∀ v,
        em.msg = .head v → v.slot = sp.slot t ∧
        ∃ W : State sp.n, (∀ x ∈ A.heads, x ∈ W.heads) ∧ HeadStep (sp := sp) t A W ∧
          (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i).1.heads =
            (receive sp W t (.head v)).heads := by
    obtain ⟨h1, h2⟩ := headStep_tryHead (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i
    have hO : HeadStep (sp := sp) t A (optimistic sp U (eraseFrame Φ) t) :=
      hU.trans (HeadStep.of_eq (optimistic_heads _ _ _))
    refine ⟨hO.trans h1, fun em hem v hv => ?_⟩
    obtain ⟨hs, W, hW, he⟩ := h2 em hem v hv
    have hW' : HeadStep (sp := sp) t A W := hO.trans (HeadStep.of_eq hW)
    exact ⟨hs, W, hW'.1, hW', he⟩
  have hE : (eraseState A).heads = A.heads := rfl
  cases call with
  | tick =>
    obtain ⟨h1, h2⟩ := headStep_tick (eraseState A) (eraseFrame Φ) t i
    refine ⟨(HeadStep.of_eq hE).trans h1, fun em hem v hv => ?_⟩
    obtain ⟨hs, W, hW, he⟩ := h2 em hem v hv
    exact ⟨hs, W, fun x hx => hW ▸ hx, HeadStep.of_eq hW, he⟩
  | proposal =>
    refine ⟨HeadStep.of_eq ?_, fun em hem => by cases hem⟩
    change (proposal sp (eraseState A) (eraseFrame Φ) t).1.heads = A.heads
    unfold proposal
    dsimp only
    split <;> rfl
  | toFG => exact ⟨HeadStep.of_eq rfl, fun em hem => by cases hem⟩
  | message m =>
    exact msg _ ((HeadStep.of_eq hE).trans (headStep_receive (eraseState A) t m))
  | block B =>
    refine msg _ (HeadStep.of_eq ?_)
    split <;> rfl
  | restart => exact absurd rfl hc

/-- `step_message`: the pool a message call leaves contains the pool its receipt leaves. -/
theorem step_message_heads (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (m : Message sp.n) :
    ∀ x ∈ (receive sp (eraseState A) t m).heads,
      x ∈ ((epbsAC sp).step i A Φ t (.message m)).1.heads := by
  intro x hx
  have h := (headStep_tryHead (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Φ) t)
    (eraseFrame Φ) t i).1.1 x
  rw [optimistic_heads] at h
  exact h hx

end AC

namespace Family

open AC Model Wire

variable {ep : EpbsParams} {p : Public}

/-- The node's clock is in `[0, t]`, and every stamp of its pool is at most `t`. -/
private def Bound (t : Time) (L : Local ep p) : Prop :=
  0 ≤ L.time ∧ L.time ≤ t ∧ ∀ x ∈ L.node.ac.heads, x.2 ≤ t

/-- Every pooled ballot is of a slot at most its stamp's. -/
private def SlotOk (L : Local ep p) : Prop :=
  ∀ x ∈ L.node.ac.heads, x.1.slot ≤ (params L).slot x.2

/-- A logged AC call that receives or emits the ballot `a`. -/
private def HeadEntry {sp : Goldilocks.AC.ACParams} (a : HeadVote sp.n) (e : LogEntry sp) : Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ (ℓ.call = .message (.head a) ∨ ∃ em ∈ ℓ.emits, em.msg = .head a)

/-- A logged fragment from `L` to `U`: the pool grows with stamps and slots in bound and stays
distinct, and every logged receipt or emission of a ballot leaves it pooled or capped. -/
private structure HeadFrame (t : Time) (L U : Local ep p) (log : List (LogEntry (params L))) :
    Prop where
  grow : ∀ x ∈ L.node.ac.heads, x ∈ U.node.ac.heads
  bound : Bound t L → Bound t U
  slot : SlotOk L → SlotOk U
  nodup : HeadsNodup L.node.ac → HeadsNodup U.node.ac
  hit : Bound t L → HeadsNodup L.node.ac → ∀ a : HeadVote p.n, (params L).slot t ≤ a.slot + 1 →
    ∀ e ∈ log, HeadEntry a e → HeadIn a t U.node.ac

private theorem HeadFrame.empty {t : Time} {L U : Local ep p}
    (h : U.node.ac.heads = L.node.ac.heads) (ht : U.time = L.time) : HeadFrame t L U [] :=
  ⟨fun x hx => h ▸ hx, fun hb => ⟨ht ▸ hb.1, ht ▸ hb.2.1, fun x hx => hb.2.2 x (h ▸ hx)⟩,
    fun hs x hx => hs x (h ▸ hx), fun hn => by unfold HeadsNodup at hn ⊢; rw [h]; exact hn,
    fun _ _ _ _ _ he => by cases he⟩

private theorem HeadFrame.append {t : Time} {L U W : Local ep p}
    {pre : List (LogEntry (params L))} {post : List (LogEntry (params U))}
    (h : HeadFrame t L U pre) (k : HeadFrame t U W post) : HeadFrame t L W (pre ++ post) :=
  ⟨fun x hx => k.grow x (h.grow x hx), k.bound ∘ h.bound, k.slot ∘ h.slot, k.nodup ∘ h.nodup,
    fun hb hn a ha e he hE => (List.mem_append.mp he).elim
      (fun he => (h.hit hb hn a ha e he hE).mono k.grow)
      (fun he => k.hit (h.bound hb) (h.nodup hn) a ha e he hE)⟩

/-- A fragment whose log receives or emits no HEAD and whose pool and clock are unchanged. -/
private theorem HeadFrame.quiet {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))}
    (h : U.node.ac.heads = L.node.ac.heads) (ht : U.time = L.time)
    (hlog : ∀ e ∈ log, ∀ a, ¬ HeadEntry a e) : HeadFrame t L U log :=
  have h0 := HeadFrame.empty (t := t) h ht
  ⟨h0.grow, h0.bound, h0.slot, h0.nodup, fun _ _ a _ e he hE => (hlog e he a hE).elim⟩

private theorem not_headEntry_fg {sp : Goldilocks.AC.ACParams} {e : LogEntry sp}
    {f : Goldilocks.FGLabel sp.toParams (epbsAC sp).Payload} (he : e.cut = .fg f) (a) :
    ¬ HeadEntry a e := fun ⟨ℓ, hℓ, _⟩ => by rw [he] at hℓ; cases hℓ

/-- An AC call at time `τ ∈ [0, t]`, other than a restart, on a node with `L`'s AC state, after
FG cuts `cs`. -/
private theorem HeadFrame.acCall {t : Time} (L : Local ep p) (origin : Origin p.n)
    (nd : Goldilocks.NodeState (epbsAC (params L))) (hnd : nd.ac = L.node.ac) (τ : Time)
    (hτ : 0 ≤ L.time → L.time ≤ t → 0 ≤ τ ∧ τ ≤ t) (c : (epbsAC (params L)).Call)
    (hc : c ≠ .restart) (hwin : ∀ a, c = .message (.head a) → a.slot ≤ (params L).slot τ)
    (cs : List (Goldilocks.Cut (epbsAC (params L)))) (hcs : ∀ x ∈ cs, ∀ ℓ, x ≠ .ac ℓ) :
    HeadFrame t L (transition L ((Goldilocks.Node.acCall L.key nd τ c).1,
      cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2]))
      (CallLog.entries L origin ((Goldilocks.Node.acCall L.key nd τ c).1,
        cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2])) := by
  obtain ⟨hS, hE⟩ := headStep_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ
    L.key c hc
  rw [hnd] at hS hE
  have hac : (transition L ((Goldilocks.Node.acCall L.key nd τ c).1,
      cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2])).node.ac =
      ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) τ c).1 := rfl
  rw [hnd] at hac
  refine ⟨fun x hx => hac ▸ hS.1 x hx, fun hb => ⟨hb.1, hb.2.1, fun x hx => ?_⟩,
    fun hs x hx => ?_, fun hn => hac ▸ hS.2.2 hn, ?_⟩
  · rw [hac] at hx
    rcases hS.2.1 x hx with hx | ⟨he, -⟩
    · exact hb.2.2 x hx
    · rw [he]; exact (hτ hb.1 hb.2.1).2
  · rw [hac] at hx
    rcases hS.2.1 x hx with hx | ⟨he, hsl⟩
    · exact hs x hx
    · rw [he]; exact hsl
  · intro hb hn a ha e he hE
    simp only [CallLog.entries, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at he
    obtain ⟨ℓ, hℓ, hcall⟩ := hE
    rcases he with he | he
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact absurd hℓ (hcs x hx ℓ)
    subst he
    simp only [Goldilocks.Node.acCall, Goldilocks.Cut.ac.injEq] at hℓ
    subst hℓ
    obtain ⟨hτ0, hτt⟩ := hτ hb.1 hb.2.1
    have hslot : (params L).slot τ ≤ (params L).slot t :=
      ProtocolBlocks.slot_mono (params L) hτ0 hτt
    rw [hac]
    rcases hcall with hcall | ⟨em, hem, hm⟩
    · change c = _ at hcall
      subst hcall
      have hin := headIn_receive (sp := params L) (A := eraseState L.node.ac) (T := t)
        hb.2.2 hτt hn (hwin a rfl) (hslot.trans ha)
      have hsub := step_message_heads (sp := params L) L.node.ac (Goldilocks.Node.frame nd) τ L.key
        (.head a)
      exact hin.mono hsub
    · change em ∈ ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) τ c).2 at hem
      rw [hnd] at hem
      obtain ⟨hsa, W, -, hSW, heq⟩ := hE em hem a hm
      have hin := headIn_receive (sp := params L) (A := W) (T := t)
        (fun x hx => (hSW.2.1 x hx).elim (hb.2.2 x) fun h => h.1 ▸ hτt) hτt (hSW.2.2 hn)
        (le_of_eq hsa) (hsa ▸ hslot.trans ha)
      exact hin.mono fun x hx => by rw [heq]; exact hx

private theorem fg_ne_ac {sp : Goldilocks.AC.ACParams} (f : Goldilocks.FGLabel sp.toParams
    (epbsAC sp).Payload) : ∀ ℓ, (Goldilocks.Cut.fg f : Goldilocks.Cut (epbsAC sp)) ≠ .ac ℓ :=
  fun _ h => by cases h

/-- `on_block` at the node's clock. -/
private theorem HeadFrame.onBlock {t : Time} (L : Local ep p) (origin : Origin p.n)
    (B : Beacon p.n) :
    HeadFrame t L (transition L (Goldilocks.Node.onBlock L.key L.node L.time B))
      (CallLog.entries L origin (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  unfold Goldilocks.Node.onBlock
  split
  · exact HeadFrame.quiet rfl rfl (by simp [CallLog.entries])
  split
  · refine HeadFrame.quiet rfl rfl ?_
    simp only [CallLog.entries, List.map_cons, List.map_nil, List.mem_singleton]
    rintro e rfl a
    exact not_headEntry_fg rfl a
  · rename_i fg' _
    exact HeadFrame.acCall L origin {L.node with fg := fg'} rfl L.time (fun h0 ht => ⟨h0, ht⟩)
      (.block B) (by intro h; cases h) (by intro a h; cases h) [.fg (.block B true)]
      (by simp only [List.mem_singleton]; rintro x rfl ℓ; exact fg_ne_ac _ ℓ)


/-- `on_ac_message` at the node's clock, of a message whose HEAD, if any, is not of a later
slot. -/
private theorem HeadFrame.onMessage {t : Time} (L : Local ep p) (origin : Origin p.n)
    (m : Message p.n) (hwin : ∀ a, m = .head a → a.slot ≤ (params L).slot L.time) :
    HeadFrame t L (transition L (Goldilocks.Node.onMessage L.key L.node L.time m))
      (CallLog.entries L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) :=
  HeadFrame.acCall L origin L.node rfl L.time (fun h0 ht => ⟨h0, ht⟩) (.message m)
    (by intro h; cases h) (fun a h => hwin a (by cases h; rfl)) [] (by simp)

/-- A quiet change of local fields, then a fragment. -/
private theorem HeadFrame.pre {t : Time} {L M U : Local ep p}
    (hh : M.node.ac.heads = L.node.ac.heads) (ht : M.time = L.time)
    {log : List (LogEntry (params M))} (k : HeadFrame t M U log) : HeadFrame t L U log := by
  have h := (HeadFrame.empty (t := t) (L := L) (U := M) hh ht).append k
  exact h

private theorem HeadFrame.ingest {t : Time} (L : Local ep p) (o : Object p.n) (ds)
    (origin : Origin p.n) :
    HeadFrame t L (CallLog.ingestLog L o ds origin).1 (CallLog.ingestLog L o ds origin).2 := by
  classical
  unfold CallLog.ingestLog
  split
  · exact HeadFrame.empty rfl rfl
  split
  · exact HeadFrame.empty rfl rfl
  rename_i hfut
  split
  · exact HeadFrame.empty rfl rfl
  dsimp only
  split
  · rename_i m hm
    split
    · let M : Local ep p := {L with
        seen := o :: L.seen
        relay := if o.auth = .none then L.relay else o :: L.relay}
      refine HeadFrame.pre (L := L) (M := M) rfl rfl (HeadFrame.onMessage M origin m ?_)
      intro a ha
      subst ha
      exact Nat.le_of_not_lt fun hlt => hfut (Or.inl ⟨a, hm, hlt⟩)
    · exact HeadFrame.empty rfl rfl
  · split
    · refine HeadFrame.quiet rfl rfl ?_
      simp only [CallLog.entries, Goldilocks.Node.onAttestation, List.map_cons, List.map_nil,
        List.mem_singleton]
      rintro e rfl a
      exact not_headEntry_fg rfl a
    · exact HeadFrame.empty rfl rfl
  · exact HeadFrame.empty rfl rfl
  · split <;> try exact HeadFrame.empty rfl rfl
    split
    · rename_i i _ _ _ k s digest _ _ _
      let B := i.beacon ep.genesisRoot digest k
      let held := i.header.heads.held.filter fun v => v.slot + 1 = s
      let decl : Nat → Declaration p.n Node := Function.update L.node.ac.declarations B.root
        ⟨held, i.header.heads.support ∩ held⟩
      let M : Local ep p := {L with
        seen := o :: L.seen
        relay := if o.auth = .none then L.relay else o :: L.relay
        node := {L.node with ac := {L.node.ac with declarations := decl}}}
      have h := HeadFrame.pre (t := t) (L := L) (M := M) rfl rfl (HeadFrame.onBlock M origin B)
      by_cases hc : (transition M (Goldilocks.Node.onBlock M.key M.node M.time B)).node.fg.blocks
          B.root = some B
      · repeat erw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        exact ⟨h.grow, h.bound, h.slot, h.nodup, h.hit⟩
      · repeat erw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        exact h
    · exact HeadFrame.empty rfl rfl

private theorem HeadFrame.release {t : Time} (L : Local ep p) :
    HeadFrame t L (Family.release L) [] :=
  HeadFrame.empty (by rw [(FGProjection.Calls.release_node L).1])
    (FGProjection.Calls.release_node L).2.2

private theorem HeadFrame.retry {t : Time} (k : Nat) (L : Local ep p) :
    HeadFrame t L (CallLog.retryLog k L).1 (CallLog.retryLog k L).2 := by
  classical
  induction k generalizing L with
  | zero => exact HeadFrame.empty rfl rfl
  | succ k ih =>
    unfold CallLog.retryLog
    split
    · exact HeadFrame.empty rfl rfl
    · rename_i e he
      let M := {L with pending := L.pending.erase e}
      let a := CallLog.ingestLog M e.1 e.2 (.retry e.1)
      exact HeadFrame.pre (L := L) (M := M) rfl rfl ((HeadFrame.ingest M e.1 e.2 (.retry e.1)).append
        (HeadFrame.pre (L := a.1) (M := Family.release a.1)
          (by rw [(FGProjection.Calls.release_node a.1).1])
          (FGProjection.Calls.release_node a.1).2.2 (ih (Family.release a.1))))

private theorem HeadFrame.fold {t : Time} {α β : Type} (state : β → Local ep p) (b : β)
    (f : β → α → β × List (LogEntry (params (state b))))
    (xs : List α) (hf : ∀ b, ∀ a ∈ xs, HeadFrame t (state b) (state (f b a).1) (f b a).2) :
    HeadFrame t (state b) (state (CallLog.foldLog f b xs).1) (CallLog.foldLog f b xs).2 := by
  let step := fun (u : β × _) a => let v := f u.1 a; (v.1, u.2 ++ v.2)
  suffices ∀ u, HeadFrame t (state b) (state u.1) u.2 →
      HeadFrame t (state b) (state (xs.foldl step u).1) (xs.foldl step u).2 from
    this (b, []) (HeadFrame.empty rfl rfl)
  induction xs with
  | nil => intro u hu; exact hu
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih (fun b a ha => hf b a (List.mem_cons_of_mem _ ha)) (step u a)
      (hu.append (hf u.1 a List.mem_cons_self))

private theorem HeadFrame.process {t : Time} (L : Local ep p) (o : Object p.n) (ds)
    (origin : Origin p.n) :
    HeadFrame t L (CallLog.processLog L o ds origin).1 (CallLog.processLog L o ds origin).2 := by
  unfold CallLog.processLog
  let M := Family.noteProposals L o.parts ds
  let f := fun (U : Local ep p) (x : Object p.n) =>
    let a := CallLog.ingestLog U x ds origin
    let b := Family.release a.1
    let c := CallLog.retryLog b.pending.length b
    (c.1, a.2 ++ c.2)
  have hf U x : HeadFrame t U (f U x).1 (f U x).2 := by
    let a := CallLog.ingestLog U x ds origin
    let b := Family.release a.1
    exact (HeadFrame.ingest U x ds origin).append (HeadFrame.pre (L := a.1) (M := b)
      (by rw [(FGProjection.Calls.release_node a.1).1]) (FGProjection.Calls.release_node a.1).2.2
      (HeadFrame.retry b.pending.length b))
  have h := HeadFrame.fold id M f o.parts.reverse fun U x _ => hf U x
  exact HeadFrame.pre (L := L) (M := M) rfl rfl h

private theorem HeadFrame.recordOwn {t : Time} (L : Local ep p) (o : Object p.n) (ds) (d) :
    HeadFrame t L (CallLog.recordOwnLog L o ds d).1 (CallLog.recordOwnLog L o ds d).2 := by
  classical
  let M := Family.noteProposals L [o] ds
  let a := CallLog.ingestLog M o ds (.own d o true)
  let b := Family.release a.1
  let c := CallLog.retryLog (if L.atTick then 0 else b.pending.length) b
  have h : HeadFrame t L c.1 (a.2 ++ c.2) :=
    HeadFrame.pre (L := L) (M := M) rfl rfl ((HeadFrame.ingest M o ds (.own d o true)).append
      (HeadFrame.pre (L := a.1) (M := b) (by rw [(FGProjection.Calls.release_node a.1).1])
        (FGProjection.Calls.release_node a.1).2.2 (HeadFrame.retry _ b)))
  unfold CallLog.recordOwnLog
  dsimp only
  split <;> try exact h
  rename_i e _
  by_cases he : e.signer = L.key ∧ authentic o (.envelope e) ∧
      (∃ B u, (B,u) ∈ c.1.node.ac.blocks ∧ e.Binds B id)
  · repeat erw [ite_eq_left_of_eq_true _ _ (eq_true he)]
    let result := Goldilocks.Node.onMessage c.1.key c.1.node c.1.time
      (.observation ⟨e.slot,e.root,e.payload⟩)
    let U := transition c.1 result
    have hs : HeadFrame t c.1 U (CallLog.entries c.1 (.own d o false) result) :=
      HeadFrame.acCall c.1 _ c.1.node rfl c.1.time (fun h0 ht => ⟨h0, ht⟩) _
        (by intro h; cases h) (by intro a h; cases h) [] (by simp)
    exact (h.append hs).append (HeadFrame.retry _ U)
  · repeat erw [ite_eq_right_of_eq_false _ _ (eq_false he)]
    exact h


/-- An entry of a call that neither receives nor emits a HEAD. -/
private theorem not_headEntry_ac {sp : Goldilocks.AC.ACParams} {e : LogEntry sp}
    {ℓ : Goldilocks.ACLabel (epbsAC sp)} (he : e.cut = .ac ℓ)
    (hc : ∀ m, ℓ.call ≠ .message m) (hm : ℓ.emits = []) (a) : ¬ HeadEntry a e := by
  rintro ⟨ℓ', hℓ', hcall | ⟨em, hem, -⟩⟩ <;> rw [he] at hℓ' <;> cases hℓ'
  · exact hc _ hcall
  · rw [hm] at hem; cases hem

private theorem proposal_heads {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) : (AC.proposal sp (eraseState A) Φ t).1.heads = A.heads := by
  unfold AC.proposal
  dsimp only
  split <;> rfl

private theorem HeadFrame.act {t : Time} (L : Local ep p) (d : Duty)
    (hd : ∀ u, d = .receive u ∨ d = .tick u → 0 ≤ u ∧ u ≤ t) :
    HeadFrame t L (CallLog.actLog L d).1.1 (CallLog.actLog L d).2 := by
  classical
  cases d with
  | retry => exact HeadFrame.retry L.pending.length L
  | receive u =>
    obtain ⟨hu0, hut⟩ := hd u (Or.inl rfl)
    let M := {L with time := u, inbox := []}
    let f := fun (U : Local ep p) (x : Object p.n × List (Item p.n × Nat)) =>
      CallLog.processLog U x.1 x.2 (.duty (.receive u))
    have h := HeadFrame.fold (t := t) id M f L.inbox fun U x _ => HeadFrame.process U x.1 x.2 _
    have h0 : HeadFrame t L M [] :=
      ⟨fun x hx => hx, fun hb => ⟨hu0, hut, hb.2.2⟩, id, id, fun _ _ _ _ _ he => by cases he⟩
    have h1 := h0.append h
    exact ⟨h1.grow, h1.bound, h1.slot, h1.nodup, h1.hit⟩
  | tick u =>
    obtain ⟨hu0, hut⟩ := hd u (Or.inr rfl)
    have h := HeadFrame.acCall (t := t) L (.duty (.tick u)) L.node rfl u (fun _ _ => ⟨hu0, hut⟩)
      .tick (by intro h; cases h) (by intro a h; cases h) [] (by simp)
    exact ⟨h.grow, h.bound, h.slot, h.nodup, h.hit⟩
  | propose s =>
    unfold CallLog.actLog
    dsimp only
    have hq : ∀ e ∈ CallLog.entries L (.duty (.propose s))
        ((Goldilocks.Node.acProposal L.node L.time).1,
          [(Goldilocks.Node.acProposal L.node L.time).2.1]), ∀ a, ¬ HeadEntry a e := by
      simp only [CallLog.entries, List.map_cons, List.map_nil, List.mem_singleton]
      rintro e rfl a
      exact not_headEntry_ac (ℓ := ⟨.proposal, _, []⟩) rfl (fun _ h => by cases h) rfl a
    split
    · exact HeadFrame.quiet (proposal_heads _ _ _) rfl hq
    · exact HeadFrame.quiet (proposal_heads _ _ _) rfl hq
  | offer s =>
    simp only [CallLog.actLog, Family.act]
    split <;> exact HeadFrame.empty rfl rfl
  | release =>
    refine HeadFrame.quiet ?_ ?_ (fun _ he => by cases he)
    · change (Family.release L).node.ac.heads = L.node.ac.heads
      rw [(FGProjection.Calls.release_node L).1]
    · exact (FGProjection.Calls.release_node L).2.2
  | attest =>
    unfold CallLog.actLog
    by_cases hp : ¬ (params L).toParams.IsPublic L.time
    · repeat erw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
      exact HeadFrame.empty rfl rfl
    · repeat erw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
      dsimp only
      have hq : ∀ e ∈ CallLog.entries L (.duty .attest)
          ((Goldilocks.Node.acToFG L.node L.time).1,
            [(Goldilocks.Node.acToFG L.node L.time).2.1]), ∀ a, ¬ HeadEntry a e := by
        simp only [CallLog.entries, List.map_cons, List.map_nil, List.mem_singleton]
        rintro e rfl a
        exact not_headEntry_ac (ℓ := ⟨.toFG, _, []⟩) rfl (fun _ h => by cases h) rfl a
      split
      · exact HeadFrame.quiet rfl rfl hq
      · split
        · refine HeadFrame.quiet rfl rfl fun e he a => ?_
          rcases List.mem_append.mp he with he | he
          · exact hq e he a
          · obtain rfl := List.mem_singleton.mp he
            exact not_headEntry_fg rfl a
        · refine HeadFrame.quiet rfl rfl fun e he a => ?_
          rcases List.mem_append.mp he with he | he
          · exact hq e he a
          · obtain rfl := List.mem_singleton.mp he
            exact not_headEntry_fg rfl a


section Engine

variable {W : Type} [Fintype W] {E : Env W} (ρ : Model.Run (epbsFamily ep) E)

private theorem HeadFrame.releaseAll {t : Time} (y : W) (d) (nd : CallLog.EngineNode ep E) (cs) :
    HeadFrame t nd.st (CallLog.releaseAllLog ρ y d nd cs).1.1.st
      (CallLog.releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact HeadFrame.empty rfl rfl
  | cons c cs ih =>
    unfold CallLog.releaseAllLog
    dsimp only
    split
    · let a := CallLog.recordOwnLog nd.st c (digests (P := protoOf (epbsFamily ep) E) ρ.hash c) d
      exact (HeadFrame.recordOwn nd.st c _ d).append (ih ⟨a.1, nd.seen ++ [c]⟩)
    · exact ih nd

private theorem HeadFrame.dutyStep {t : Time} (y : W) (nd : CallLog.EngineNode ep E) (d : Duty)
    (hd : ∀ u, d = .receive u ∨ d = .tick u → 0 ≤ u ∧ u ≤ t) :
    HeadFrame t nd.st (CallLog.dutyStepLog ρ y nd d).1.1.st (CallLog.dutyStepLog ρ y nd d).2 := by
  unfold CallLog.dutyStepLog
  dsimp only
  split
  · let a := CallLog.actLog nd.st d
    exact (HeadFrame.act nd.st d hd).append
      (HeadFrame.releaseAll ρ y (some d) ⟨a.1.1, nd.seen⟩ (ρ.signedCandidate y d a.1.2))
  · exact HeadFrame.empty rfl rfl

private theorem HeadFrame.runDuties {t : Time} (y : W) (nd : CallLog.EngineNode ep E)
    (ds : List Duty) (hds : ∀ d ∈ ds, ∀ u, d = .receive u ∨ d = .tick u → 0 ≤ u ∧ u ≤ t) :
    HeadFrame t nd.st (CallLog.runDutiesLog ρ y nd ds).1.1.st
      (CallLog.runDutiesLog ρ y nd ds).2 := by
  unfold CallLog.runDutiesLog
  let f (u : CallLog.EngineNode ep E × List (protoOf (epbsFamily ep) E).Object) d :=
    let a := CallLog.dutyStepLog ρ y u.1 d
    ((a.1.1, u.2 ++ a.1.2), a.2)
  exact HeadFrame.fold (fun u => u.1.st) (nd, []) f ds
    (fun u d hd => HeadFrame.dutyStep ρ y u.1 d (hds d hd))

/-- The tick and delivery duties at `t` carry no other time. -/
private theorem duty_time {t : Time} {d : Duty}
    (hd : d ∈ (protoOf (epbsFamily ep) E).duties t ∨
      d ∈ (protoOf (epbsFamily ep) E).deliverDuties t) {u : Time}
    (hu : d = .receive u ∨ d = .tick u) : u = t := by
  have hd' : d ∈ (List.append ([.tick t] ++
      (if t > 0 ∧ t % (4*E.ΔAC) = 0 then [.propose (t / (4*E.ΔAC)).toNat] else []) ++
      (if t % (4*E.ΔAC) = 2*E.ΔAC then [.offer ((t / (4*E.ΔAC)).toNat+1)] else []))
      [.receive t, .release, .attest, .retry] : List Duty) ∨
      d ∈ ([.receive t, .release] : List Duty) := hd
  rcases hu with rfl | rfl <;> rcases hd' with hd | hd <;> (try split_ifs at hd) <;>
    simp only [List.append_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Duty.receive.injEq, Duty.tick.injEq, reduceCtorEq, false_or] at hd <;> exact hd

private theorem HeadFrame.tick {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E) :
    HeadFrame t nd.st (CallLog.tickLog ρ nd y t).1.1.st (CallLog.tickLog ρ nd y t).2 := by
  unfold CallLog.tickLog
  dsimp only
  split
  · let P := protoOf (epbsFamily ep) E
    let start : CallLog.EngineNode ep E := ⟨P.clock nd.st t (mempool ρ.inbox y t), nd.seen⟩
    let a := CallLog.runDutiesLog ρ y start (P.duties t)
    have h0 : HeadFrame t nd.st start.st [] :=
      ⟨fun x hx => hx, fun hb => ⟨ht, le_rfl, hb.2.2⟩, id, id, fun _ _ _ _ _ he => by cases he⟩
    have hrun := HeadFrame.runDuties ρ y start (P.duties t) fun d hd u hu => by
      obtain rfl := duty_time (Or.inl hd) hu; exact ⟨ht, le_rfl⟩
    exact (h0.append hrun).append
      (HeadFrame.releaseAll ρ y none a.1.1 (gossipCandidates P a.1.1.st t))
  · exact ⟨fun x hx => hx, fun hb => ⟨ht, le_rfl, hb.2.2⟩, id, id, fun _ _ _ _ _ he => by cases he⟩

private theorem HeadFrame.deliver {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E)
    (o : (protoOf (epbsFamily ep) E).Object) :
    HeadFrame t nd.st (CallLog.deliverLog ρ nd y o t).1.1.st (CallLog.deliverLog ρ nd y o t).2 := by
  let P := protoOf (epbsFamily ep) E
  let start : CallLog.EngineNode ep E := ⟨P.process nd.st o (digests ρ.hash o), nd.seen ++ [o]⟩
  let a := CallLog.runDutiesLog ρ y start (P.deliverDuties t)
  have hrun := HeadFrame.runDuties ρ y start (P.deliverDuties t) fun d hd u hu => by
    obtain rfl := duty_time (Or.inr hd) hu; exact ⟨ht, le_rfl⟩
  exact HeadFrame.pre (L := nd.st) (M := start.st) rfl rfl (hrun.append
    (HeadFrame.releaseAll ρ y none a.1.1 (gossipCandidates P a.1.1.st t)))

end Engine

end Family

end Consensus.EpbsGoldilocks

end
