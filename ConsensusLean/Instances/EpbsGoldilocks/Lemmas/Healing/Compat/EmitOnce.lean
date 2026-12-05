module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # An honest signer emits one HEAD ballot per slot (`HonestEmitsOnce`)

Only `AC.tryHead` records an emitted HEAD in a tally, and only when the guard `voted` is not the
clock's slot; it then sets `voted` to that slot. `EmitOnce c A`: the guard is at most `c`, every
recorded emission is of a slot at most the guard, and two recorded emissions of one slot are
equal. Every AC call at a time of slot `c` keeps it (an emission needs `voted ≠ c`, so `voted < c`
and every earlier emission is of an earlier slot); between events `c` grows with the event time.

A restart keeps the guard and the tallies (`eraseState`, Spec/AC.lean:410: it clears the pools and
sets `restartTime`, not `voted`), so it keeps `EmitOnce`. A node restarted after `ts(s-1)` is not
`joined` for slot `s` either, which `tryHead` also requires; the argument does not need it. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams)

namespace Compat

variable {sp : ACParams}

/-- Emissions recorded in `A`'s tallies are unique per slot and at most the guard `voted ≤ c`. -/
def EmitOnce (c : Nat) (A : State sp.n) : Prop :=
  A.voted ≤ c ∧ (∀ q ∈ A.tallies, ∀ a, q.emittedHead = some a → (a.slot : Int) ≤ A.voted) ∧
    ∀ q ∈ A.tallies, ∀ q' ∈ A.tallies, ∀ a b, q.emittedHead = some a →
      q'.emittedHead = some b → a.slot = b.slot → a = b

theorem emitOnce_iff {c : Nat} {A : State sp.n} : EmitOnce c A ↔
    A.voted ≤ c ∧ (∀ q ∈ A.tallies, ∀ a, q.emittedHead = some a → (a.slot : Int) ≤ A.voted) ∧
      ∀ q ∈ A.tallies, ∀ q' ∈ A.tallies, ∀ a b, q.emittedHead = some a →
        q'.emittedHead = some b → a.slot = b.slot → a = b := Iff.rfl

/-- A step that keeps the guard and adds only tallies without an emission. -/
theorem EmitOnce.quiet {c : Nat} {A U : State sp.n} (h : EmitOnce c A) (hv : U.voted = A.voted)
    (ht : ∃ qs, U.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.emittedHead = none) :
    EmitOnce c U := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨qs, hqs, hn⟩ := ht
  have old : ∀ q ∈ U.tallies, ∀ a, q.emittedHead = some a → q ∈ A.tallies := by
    intro q hq a ha
    rw [hqs] at hq
    rcases List.mem_append.mp hq with hq | hq
    · rw [hn q hq] at ha; cases ha
    · exact hq
  refine ⟨hv ▸ h1, fun q hq a ha => hv ▸ h2 q (old q hq a ha) a ha,
    fun q hq q' hq' a b ha hb => h3 q (old q hq a ha) q' (old q' hq' b hb) a b ha hb⟩

theorem EmitOnce.mono {c d : Nat} {A : State sp.n} (h : EmitOnce c A) (hcd : c ≤ d) :
    EmitOnce d A :=
  ⟨h.1.trans (by exact_mod_cast hcd), h.2⟩

private theorem receive_quiet (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).voted = A.voted ∧ (AC.receive sp A t m).tallies = A.tallies := by
  cases m <;> dsimp only [AC.receive] <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩

private theorem optimistic_quiet (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).voted = A.voted ∧ ∃ qs, (AC.optimistic sp A Φ t).tallies =
      qs ++ A.tallies ∧ ∀ q ∈ qs, q.emittedHead = none := by
  classical
  refine ⟨?_, ?_⟩
  · unfold AC.optimistic AC.record
    dsimp only
    split <;> split_ifs <;> rfl
  · unfold AC.optimistic AC.record
    dsimp only
    split <;> split_ifs <;> first
      | exact ⟨[], rfl, by simp⟩
      | exact ⟨[_], rfl, by simp⟩

private theorem regular_quiet (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (AC.regular sp A Φ t s).voted = A.voted ∧ ∃ qs, (AC.regular sp A Φ t s).tallies =
      qs ++ A.tallies ∧ ∀ q ∈ qs, q.emittedHead = none := by
  unfold AC.regular
  dsimp only
  split
  · exact ⟨rfl, [_], rfl, by simp⟩
  · simp only [AC.record]
    split_ifs <;> exact ⟨rfl, [_], rfl, by simp⟩

private theorem walk_quiet (A : State sp.n) (Φ : Frame sp.n) (t : Time) (p a : Bool) :
    (AC.walk sp A Φ t p a).1.voted = A.voted ∧ ∃ q, (AC.walk sp A Φ t p a).1.tallies =
      q :: A.tallies ∧ q.emittedHead = none :=
  ⟨rfl, _, rfl, rfl⟩

/-- The cast: the guard moves from below `c` to `c`, and one new tally records a ballot of `c`. -/
private theorem EmitOnce.cast {c : Nat} {A W : State sp.n} (h : EmitOnce c A)
    (hne : A.voted ≠ c) (hv : W.voted = c) {q₀ : Tally sp.n} {b : HeadVote sp.n}
    {T : List (Tally sp.n)} (hT : T = q₀ :: A.tallies)
    (ht' : W.tallies = T.modifyHead fun q => { q with emittedHead := some b }) (hb : b.slot = c) :
    EmitOnce c W := by
  have ht : W.tallies = { q₀ with emittedHead := some b } :: A.tallies := by
    rw [ht', hT]; rfl
  obtain ⟨h1, h2, h3⟩ := h
  have hlt : A.voted < c := lt_of_le_of_ne h1 hne
  have cases : ∀ q ∈ W.tallies, ∀ a, q.emittedHead = some a → a = b ∨ q ∈ A.tallies := by
    intro q hq a ha
    rw [ht] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Or.inl (Option.some.inj ha).symm
    · exact Or.inr hq
  refine ⟨hv ▸ le_rfl, fun q hq a ha => ?_, fun q hq q' hq' a a' ha ha' hs => ?_⟩
  · rw [hv]
    rcases cases q hq a ha with rfl | hq
    · rw [hb]
    · exact (h2 q hq a ha).trans hlt.le
  · rcases cases q hq a ha with rfl | hq <;> rcases cases q' hq' a' ha' with rfl | hq'
    · rfl
    · have := h2 q' hq' a' ha'
      rw [← hs, hb] at this
      omega
    · have := h2 q hq a ha
      rw [hs, hb] at this
      omega
    · exact h3 q hq q' hq' a a' ha ha' hs

/-- **A HEAD attempt keeps `EmitOnce`** at the clock's slot. -/
theorem EmitOnce.tryHead {A : State sp.n} (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (h : EmitOnce (sp.slot t) A) : EmitOnce (sp.slot t) (AC.tryHead sp A Φ t self).1 := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · exact h
  rename_i hgate
  have hne : A.voted ≠ (sp.slot t : Int) := (not_or.mp (not_or.mp hgate).2).1
  obtain ⟨hwv, q₀, hwt, hq₀⟩ := walk_quiet A Φ t false false
  generalize hw : AC.walk sp A Φ t false = w at hwv hwt
  obtain ⟨U, H, d⟩ := w
  dsimp only at hwv hwt ⊢
  split
  · exact h
  split
  · refine ⟨le_rfl, fun q hq a ha => ?_, fun q hq q' hq' a b ha hb hs => ?_⟩
    · change q ∈ U.tallies at hq
      rw [hwt] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [hq₀] at ha; cases ha
      · exact (h.2.1 q hq a ha).trans h.1
    · change q ∈ U.tallies at hq
      change q' ∈ U.tallies at hq'
      rw [hwt] at hq hq'
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [hq₀] at ha; cases ha
      rcases List.mem_cons.mp hq' with rfl | hq'
      · rw [hq₀] at hb; cases hb
      exact h.2.2 q hq q' hq' a b ha hb hs
  · obtain ⟨hov, hot⟩ := optimistic_quiet (AC.receive sp _ t _) Φ t
    obtain ⟨hrv, hrt⟩ := receive_quiet (sp := sp) _ t _
    refine EmitOnce.quiet ?_ (hov.trans hrv) (by rw [hrt] at hot; exact hot)
    exact EmitOnce.cast h hne rfl hwt rfl rfl

/-- **A tick keeps `EmitOnce`**: a HEAD attempt, or the regular step and a PTC ballot. -/
theorem EmitOnce.tick {A : State sp.n} (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (h : EmitOnce (sp.slot t) A) : EmitOnce (sp.slot t) (AC.tick sp A Φ t self).1 := by
  classical
  unfold AC.tick
  dsimp only
  split
  · exact h
  split
  · exact h.tryHead Φ t self
  split
  · have hU : EmitOnce (sp.slot t)
        (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact h
      · obtain ⟨hv, ht⟩ := regular_quiet A Φ t (sp.slot t - 1)
        exact h.quiet hv ht
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    split
    · obtain ⟨hwv, q, hwt, hq⟩ := walk_quiet U Φ t false true
      obtain ⟨hrv, hrt⟩ := receive_quiet (sp := sp) _ t _
      refine hU.quiet ?_ ⟨[q], ?_, by simpa using hq⟩
      · change (AC.receive sp _ t _).voted = U.voted
        rw [hrv]
      · change (AC.receive sp _ t _).tallies = _
        rw [hrt]
        exact hwt
    · exact hU
  · exact h

/-- **Every AC call but a restart keeps `EmitOnce`** at its clock's slot. -/
theorem EmitOnce.step {A : State sp.n} (Ψ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) (h : EmitOnce (sp.slot t) A) :
    EmitOnce (sp.slot t) ((epbsAC sp).step self A Ψ t c).1 := by
  classical
  have hE : EmitOnce (sp.slot t) (eraseState A) := h
  have msg : ∀ U : State sp.n, EmitOnce (sp.slot t) U → EmitOnce (sp.slot t)
      (AC.tryHead sp (AC.optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1 := by
    intro U hU
    obtain ⟨hov, hot⟩ := optimistic_quiet U (eraseFrame Ψ) t
    exact (hU.quiet hov hot).tryHead _ t self
  cases c with
  | tick => exact hE.tick _ t self
  | proposal =>
    change EmitOnce _ (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1
    unfold AC.proposal
    dsimp only
    split
    · exact hE
    · obtain ⟨hwv, q, hwt, hq⟩ := walk_quiet (eraseState A) (eraseFrame Ψ) t true false
      exact hE.quiet rfl ⟨[q], hwt, by simpa using hq⟩
  | toFG => exact hE
  | message m =>
    obtain ⟨hrv, hrt⟩ := receive_quiet (eraseState A) t m
    exact msg _ (hE.quiet hrv ⟨[], hrt, by simp⟩)
  | block B =>
    refine msg _ ?_
    split
    · exact hE
    · exact hE.quiet rfl ⟨[], rfl, by simp⟩
  | restart => exact absurd rfl hc

/-- **A restart keeps `EmitOnce`**: it keeps the guard and the tallies. -/
theorem EmitOnce.restart {c : Nat} {A : State sp.n} (Ψ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (h : EmitOnce c A) : EmitOnce c ((epbsAC sp).step self A Ψ t .restart).1 := h

/-! ### Through node events and cuts -/

/-- A block call keeps the AC state, or makes the AC block call on the grown store. -/
theorem onBlock_ac {sp' : ACParams} (self : Fin sp'.n) (nd : Goldilocks.NodeState (epbsAC sp'))
    (t : Time) (B : Beacon sp'.n) :
    (Goldilocks.Node.onBlock self nd t B).1.ac = nd.ac ∨
      ∃ fg', (Goldilocks.Node.onBlock self nd t B).1.ac =
        (Goldilocks.Node.acCall self { nd with fg := fg' } t (.block B)).1.ac := by
  unfold Goldilocks.Node.onBlock
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

open Family in
/-- **`EmitOnce` at the slot of the event time lifts through the node events at that time.** -/
theorem emitOnce_step {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    (r : (epbsSystem ep V).Run) (T : Time) (ok : Wire.Object (Model.pubOf r.1).n → Prop) :
    NodeStepOn ok (fun τ => τ = T)
      (fun L : Local ep (Model.pubOf r.1) => EmitOnce ((params L).slot T) L.node.ac) := by
  have acStep : ∀ (L : Local ep (Model.pubOf r.1)) (nd : Goldilocks.NodeState (epbsAC (params L)))
      (c : (epbsAC (params L)).Call), c ≠ .restart → EmitOnce ((params L).slot T) nd.ac →
      EmitOnce ((params L).slot T) (Goldilocks.Node.acCall L.key nd T c).1.ac :=
    fun L nd c hc h => EmitOnce.step (sp := params L) (A := nd.ac) (Goldilocks.Node.frame nd) T
      L.key c hc h
  refine ⟨fun L U _ _ hq hk hn => ?_, fun L U _ _ hq hk _ hac => ?_,
    fun L m _ _ hq hG _ => ?_, fun L B _ _ hq hG _ => ?_, fun L a _ _ hq _ => hq,
    fun L t _ _ hq hG => ?_⟩
  · rw [hn]; exact hq
  · obtain ⟨tal, dec, rcp, inp, blk, ha⟩ := hac
    rw [ha]
    refine hq.quiet rfl ⟨_, rfl, fun q hq' => ?_⟩
    obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq'
    rfl
  · subst hG
    exact acStep L L.node (.message m) nofun hq
  · subst hG
    have hcase := onBlock_ac L.key L.node L.time B
    generalize (Goldilocks.Node.onBlock L.key L.node L.time B).1 = X at hcase ⊢
    change EmitOnce ((params L).slot L.time) X.ac
    rcases hcase with h | ⟨fg', h⟩ <;> rw [h]
    · exact hq
    · exact acStep L { L.node with fg := fg' } (.block B) nofun hq
  · subst hG
    exact acStep L L.node .tick nofun hq

end Compat

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

private theorem cutTime_nonneg (hv : (epbsSystem ep V).Valid r) {i : Nat}
    (hi : i ≤ r.2.events.length) : 0 ≤ r.2.cutTime i := by
  cases i with
  | zero => exact le_rfl
  | succ j =>
    have hj : j < r.2.events.length := hi
    have hv' : r.2.ExecutionValid := hv
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hj]
    exact (hv'.in_horizon _ (List.getElem_mem hj)).1

/-- **`EmitOnce` at every cut**, at the slot of the cut's time. -/
theorem emitOnce_atCut (hv : (epbsSystem ep V).Valid r) (v : V) : ∀ i, i ≤ r.2.events.length →
    Compat.EmitOnce ((Family.params (Reads.atCut r v i)).slot (r.2.cutTime i))
      (Reads.atCut r v i).node.ac := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨?_, fun q hq => ?_, fun q hq => ?_⟩
    · change (-1 : Int) ≤ _
      omega
    · change q ∈ ([] : List _) at hq; cases hq
    · change q ∈ ([] : List _) at hq; cases hq
  | succ j ih =>
    intro hj
    have hjl : j < r.2.events.length := hj
    have hmono : r.2.cutTime j ≤ r.2.cutTime (j + 1) :=
      ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono j (j + 1)
        (by omega) hj
    have hslot := ProtocolBlocks.slot_mono (Family.params (Reads.atCut r v j))
      (cutTime_nonneg hv hjl.le) hmono
    have h0 := (ih hjl.le).mono hslot
    by_cases hr : ∃ t, r.2.events[j]? = some (.restart v t)
    · obtain ⟨t, he⟩ := hr
      obtain ⟨-, hn⟩ := Compat.atCut_succ_restart he
      rw [hn]
      exact h0
    · exact Family.nodeStepOn_succ_exact r hv (Compat.emitOnce_step r _ _) v j
        (fun e he _ => by simp only [Model.Run.cutTime, he]) (fun t h => hr ⟨t, h⟩) h0

/-- **Named input `HonestEmitsOnce`, discharged**: two emitted HEAD ballots of one signer and
slot are equal. Both are recorded in the signer's node's tallies (`talliesAt`), which only grow,
and `EmitOnce` holds at the end of the execution. -/
theorem honestEmitsOnce_of_run (hv : (epbsSystem ep V).Valid r) : HonestEmitsOnce r := by
  rw [honestEmitsOnce_iff]
  intro a b j j' ha hb hs hsl
  have grow : ∀ (w : V) (i k : Nat), i ≤ k → ∀ q ∈ (Reads.atCut r w i).node.ac.tallies,
      q ∈ (Reads.atCut r w k).node.ac.tallies := by
    intro w i k hik
    induction hik with
    | refl => exact fun q hq => hq
    | @step m _ ih =>
      intro q hq
      obtain ⟨qs, hqs, -⟩ := Compat.wMoved_iff.mp (wMoved_atCut_succ (r := r) w (j := m))
      rw [hqs]
      exact List.mem_append_right _ (ih q hq)
  have recorded : ∀ {c : HeadVote (Fintype.card V)} {i : Nat}, EmittedAt r c i →
      ∃ q ∈ (Reads.atCut r (r.2.key c.signer) r.2.events.length).node.ac.tallies,
        q.emittedHead = some c := by
    intro c i hc
    obtain ⟨q, hq, he, -⟩ := emittedAt_iff.mp hc
    have hi := emittedAt_lt_length hv hc
    unfold Reads.talliesAt at hq
    dsimp only at hq
    exact ⟨q, grow _ (i + 1) _ hi _ (List.mem_of_mem_take (List.mem_reverse.mp hq)), he⟩
  obtain ⟨q, hq, hqa⟩ := recorded ha
  obtain ⟨q', hq', hqb⟩ := recorded hb
  rw [← hs] at hq'
  exact (emitOnce_atCut hv _ _ le_rfl).2.2 q hq q' hq' a b hqa hqb hsl

/-- **Joint locks of one slot are comparable under the network service**: the relay inputs
from `NetService` (F2) and one emission per slot discharged. -/
theorem jointLocks_sameSlot_of_netService (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} {σ : Nat} (hnet : NetService r g z)
    (hF : CommitteeHonestHalf r σ) (hg : g ≤ 4 * r.1.ΔAC * σ) :
    ∀ l₁ n₁ l₂ n₂, JointLock r σ l₁ n₁ → JointLock r σ l₂ n₂ → l₁.slot = l₂.slot →
      4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z →
      RootsComparable r l₁.target.root l₂.target.root :=
  jointLocks_sameSlot_roots hv hnc (regularRelayed_of_netService hv hnet)
    (optimisticRelayed_of_netService hv hnet) hF (honestEmitsOnce_of_run hv) hg

/-- **Source locks of one slot are comparable at the refined level under the network service**
(fast and slow locks held at cuts, and the joint locks). -/
theorem sourceLocks_sameSlot_of_netService (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} {σ : Nat} (hnet : NetService r g z)
    (hF : CommitteeHonestHalf r σ) (hg : g ≤ 4 * r.1.ΔAC * σ) :
    ∀ l₁ n₁ l₂ n₂, SourceLock r σ l₁ n₁ → SourceLock r σ l₂ n₂ → l₁.slot = l₂.slot →
      4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z → NodesComparable r l₁.target l₂.target :=
  sourceLocks_sameSlot hv hnc (regularRelayed_of_netService hv hnet)
    (optimisticRelayed_of_netService hv hnet) hF (honestEmitsOnce_of_run hv) hg

end Consensus.EpbsGoldilocks

end
