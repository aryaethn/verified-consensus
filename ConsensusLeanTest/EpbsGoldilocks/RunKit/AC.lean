module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.MergedSplit

@[expose] public section

/-! # Run kit: clean AC states

Reusable facts about the ePBS AC (`Spec/AC`) for L1 witnesses. A state is `Clean` for a genesis
root `g` when no held envelope names root `g`, no HEAD vote targets `(g, FULL)`, no PTC vote
says YES on root `g`, and every tally it recorded reads only such votes in a frame satisfying a
caller-chosen predicate `FOK`. Every AC call keeps a clean state clean when its frame satisfies
`FOK` (`Clean.receive`, `Clean.optimistic`, `Clean.regular`, `Clean.walk`, `Clean.tryHead`,
`Clean.tick`, `Clean.proposal`). The HEAD vote of `tryHead` is clean because a vote on
`(g, FULL)` would need a sample of an envelope on root `g` (`tryHead_target`). -/

namespace Consensus.EpbsGoldilocks.Kit

open Goldilocks.AC (ACParams ETime)

variable {n : Nat} (g : Nat)

def GoodHead (v : HeadVote n) : Prop := v.target ≠ ⟨g, .full⟩

def GoodPtc (w : PtcVote n) : Prop := w.target.root = g → w.target.yes = false

def GoodMsg : Message n → Prop
  | .head v => GoodHead g v
  | .ptc w => GoodPtc g w
  | .envelope p => p.root ≠ g
  | _ => True

/-- What the AC emits: clean HEAD and PTC votes, nothing else. -/
def GoodEmit : Message n → Prop
  | .head v => GoodHead g v
  | .ptc w => GoodPtc g w
  | _ => False

theorem GoodEmit.msg {m : Message n} (h : GoodEmit g m) : GoodMsg g m := by
  cases m <;> first | exact h | exact h.elim

/-- A tally reads clean votes in a frame satisfying `FOK`. -/
structure TallyOK (FOK : Frame n → Time → Prop) (q : Tally n) : Prop where
  heads : ∀ v ∈ q.heads.held, GoodHead g v
  ptc : ∀ p, q.ptc = some p → p.target.root ≠ g
  frame : FOK q.frame q.time

theorem TallyOK.ptc_score_genesis {g : Nat} {FOK : Frame n → Time → Prop} {q : Tally n}
    (h : TallyOK g FOK q) {p : PtcCount n} (hp : q.ptc = some p) (d : Nat) :
    p.score (· = ⟨g, d, true⟩) = 0 := by
  rw [PtcCount.score, ite_eq_right fun e => h.ptc _ hp (congrArg Sample.root e)]

structure Clean (FOK : Frame n → Time → Prop) (A : State n) : Prop where
  env : ∀ e ∈ A.envelopes, e.1.root ≠ g
  heads : ∀ e ∈ A.heads, GoodHead g e.1
  ptc : ∀ e ∈ A.ptc, GoodPtc g e.1
  declH : ∀ r, ∀ v ∈ (A.declarations r).held, GoodHead g v
  tallies : ∀ q ∈ A.tallies, TallyOK g FOK q

variable {g}

/-! ## Pools and declarations -/

theorem Pool.mem_receive {α : Type} {pool : Pool n α} {sp : ACParams} {t : Time}
    {va : Ballot n α → Prop} {v : Ballot n α} {e : Ballot n α × Time}
    (h : e ∈ pool.receive sp t va v) : e ∈ pool ∨ e = (v, t) := by
  unfold Pool.receive at h
  dsimp only at h
  split_ifs at h with hc
  · rcases List.mem_cons.1 h with h | h
    · exact Or.inr h
    · exact Or.inl h
  · exact Or.inl h

theorem Pool.mem_read {α : Type} {pool : Pool n α} {s : Nat} {cut : ETime}
    {res : Ballot n α → ETime} {v : Ballot n α} (h : v ∈ (pool.read s cut res).held) :
    ∃ t, (v, t) ∈ pool := by
  classical
  unfold Pool.read at h
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨w, t⟩, ⟨hw, -⟩, rfl⟩ := h
  exact ⟨t, hw⟩

theorem Declaration.mem_merge {α : Type} {base : Declaration n α} {s : Nat}
    {ds : List (Declaration n α)} {va res : Ballot n α → Prop} {v : Ballot n α}
    (h : v ∈ (base.merge s ds va res).held) : v ∈ base.held ∨ ∃ d ∈ ds, v ∈ d.held := by
  classical
  unfold Declaration.merge at h
  induction ds generalizing base with
  | nil => exact Or.inl h
  | cons d ds ih =>
    rw [List.foldl_cons] at h
    rcases ih h with h | ⟨d', hd', h⟩
    · simp only [Finset.mem_union, Finset.mem_filter] at h
      rcases h with h | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨d, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd', h⟩


/-! ## Clean states -/

section Generic

variable {FOK : Frame n → Time → Prop}

/-- Cleanliness reads five fields. -/
theorem Clean.congr {A B : State n} (h : Clean g FOK A) (he : B.envelopes = A.envelopes)
    (hh : B.heads = A.heads) (hp : B.ptc = A.ptc) (hd : B.declarations = A.declarations)
    (ht : ∀ q ∈ B.tallies, q ∈ A.tallies ∨ TallyOK g FOK q) : Clean g FOK B where
  env e he' := h.env e (he ▸ he')
  heads e he' := h.heads e (hh ▸ he')
  ptc e he' := h.ptc e (hp ▸ he')
  declH r := hd ▸ h.declH r
  tallies q hq := (ht q hq).elim (h.tallies q) id

theorem Clean.cons {A : State n} (h : Clean g FOK A) {q : Tally n} (hq : TallyOK g FOK q) :
    Clean g FOK {A with tallies := q :: A.tallies} :=
  h.congr rfl rfl rfl rfl fun _ h' => by
    rcases List.mem_cons.1 h' with rfl | h'
    · exact Or.inr hq
    · exact Or.inl h'

theorem Clean.same {A B : State n} (h : Clean g FOK A) (he : B.envelopes = A.envelopes)
    (hh : B.heads = A.heads) (hp : B.ptc = A.ptc) (hd : B.declarations = A.declarations)
    (ht : B.tallies = A.tallies) : Clean g FOK B :=
  h.congr he hh hp hd fun _ h' => Or.inl (ht ▸ h')

theorem Clean.headView {A : State n} (h : Clean g FOK A) {Φ : Frame n} {s : Nat} {cut : ETime} :
    ∀ v ∈ (A.headView Φ s cut).held, GoodHead g v := fun v hv => by
  obtain ⟨t, ht⟩ := Pool.mem_read hv
  exact h.heads _ ht

end Generic

section Calls

variable {sp : ACParams} {FOK : Frame sp.n → Time → Prop}

theorem Clean.views {A : State sp.n} (h : Clean g FOK A) {Φ : Frame sp.n} {t : Time}
    {p : Bool} : ∀ v ∈ (AC.views sp A Φ t p).held, GoodHead g v := by
  unfold AC.views
  dsimp only
  split_ifs with h0 hp
  · simp
  · exact h.headView
  · intro v hv
    rcases Declaration.mem_merge hv with hv | ⟨d, hd, hv⟩
    · exact h.headView v hv
    · obtain ⟨B, -, rfl⟩ := List.mem_map.1 hd
      exact h.declH _ v hv

theorem Clean.receive {A : State sp.n} (h : Clean g FOK A) {t : Time} {m : Message sp.n}
    (hm : GoodMsg g m) : Clean g FOK (AC.receive sp A t m) := by
  cases m <;> dsimp only [AC.receive]
  case head v =>
    refine ⟨h.env, fun e he => ?_, h.ptc, h.declH, h.tallies⟩
    rcases Pool.mem_receive (pool := A.heads) (va := fun _ => True) he with he | rfl
    · exact h.heads e he
    · exact hm
  case ptc v =>
    refine ⟨h.env, h.heads, fun e he => ?_, h.declH, h.tallies⟩
    rcases Pool.mem_receive (pool := A.ptc) (va := fun _ => True) he with he | rfl
    · exact h.ptc e he
    · exact hm
  case bid b =>
    split_ifs
    · exact h
    · exact h.same rfl rfl rfl rfl rfl
  case envelope p =>
    split_ifs
    · exact h
    all_goals
      refine ⟨fun e he => ?_, h.heads, h.ptc, h.declH, h.tallies⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact hm
      · exact h.env e he
  case observation o => exact h

theorem Clean.record {A : State sp.n} (h : Clean g FOK A) {Φ : Frame sp.n} {x : Node} :
    Clean g FOK (AC.record sp A Φ x) := by
  unfold AC.record; split_ifs
  · exact h
  · exact h.same rfl rfl rfl rfl rfl

theorem Clean.unlock {A : State sp.n} (h : Clean g FOK A) {Φ : Frame sp.n} {t : Time}
    {V : Declaration sp.n Node} {b : Nat} : Clean g FOK (AC.unlock sp A Φ t V b) :=
  h.same rfl rfl rfl rfl rfl

theorem Clean.optimistic {A : State sp.n} (h : Clean g FOK A) {Φ : Frame sp.n} {t : Time}
    (hΦ : FOK Φ t) : Clean g FOK (AC.optimistic sp A Φ t) := by
  classical
  unfold AC.optimistic
  dsimp only
  have hq : TallyOK g FOK ⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤, none,
      none, none⟩ := ⟨h.headView, (fun _ hp => by cases hp), hΦ⟩
  split <;> split_ifs
  · exact h.cons hq
  · exact h
  · refine Clean.same (A := AC.record sp _ Φ _) ?_ rfl rfl rfl rfl rfl
    exact Clean.record (h.cons hq)
  · refine Clean.same (A := AC.record sp _ Φ _) ?_ rfl rfl rfl rfl rfl
    exact Clean.record h

theorem Clean.regular {A : State sp.n} (h : Clean g FOK A) {Φ : Frame sp.n} {t : Time}
    (hΦ : FOK Φ t) {s : Nat} : Clean g FOK (AC.regular sp A Φ t s) := by
  classical
  unfold AC.regular
  dsimp only
  generalize hV : ({A.headView Φ s ⊤ with
    support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support} :
      Declaration sp.n Node) = V
  have hq : TallyOK g FOK ⟨.regular, Φ, t, s, V, none, none, none⟩ :=
    ⟨fun v hv => h.headView (Φ := Φ) (s := s) (cut := ⊤) v (by rw [← hV] at hv; exact hv),
      (fun _ hp => by cases hp), hΦ⟩
  have hU := h.cons hq
  split
  · exact hU.same rfl rfl rfl rfl rfl
  · split_ifs
    · exact hU.same rfl rfl rfl rfl rfl
    · refine Clean.same (A := AC.record sp _ Φ _) ?_ rfl rfl rfl rfl rfl
      apply Clean.record; exact hU.same rfl rfl rfl rfl rfl

theorem Clean.walk {A : State sp.n} (h : Clean g FOK A) {Φ : Frame sp.n} {t : Time}
    (hΦ : FOK Φ t) {p a : Bool} : Clean g FOK (AC.walk sp A Φ t p a).1 := by
  classical
  unfold AC.walk
  dsimp only
  refine h.unlock.cons ⟨h.views, ?_, hΦ⟩
  suffices ∀ (s : Nat) (a H : Node) (c : PtcCount sp.n),
      AC.recordedPtc sp A Φ s p a H = some c → c.target.root ≠ g from this _ _ _
  intro s a H c hc
  unfold AC.recordedPtc at hc
  dsimp only at hc
  split_ifs at hc with crossed ready
  · cases hc
    obtain ⟨P, ⟨u, hu⟩, hb, _⟩ := ready.1
    exact fun he => h.env (P,u) hu (hb.2.2.1.trans he)

theorem deepest_spec {Φ : Frame sp.n} {p : Node → Prop} {x : Node}
    (h : Confirmation.deepest Φ p = some x) : p x := by
  classical
  unfold Confirmation.deepest at h
  split_ifs at h with hx
  cases h
  exact hx.choose_spec.1

/-- A ready node on root `g` is never FULL when no held envelope names `g`. -/
theorem not_ready_full {A : State sp.n} (henv : ∀ e ∈ A.envelopes, e.1.root ≠ g)
    {Φ : Frame sp.n} (hG : ∃ C ∈ Φ.tree, C.root = g) {obs : Envelope sp.n → Prop}
    (hr : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ ⟨g, .full⟩ → ReadyPayload C A.holds obs id) :
    False := by
  obtain ⟨C, hC, rfl⟩ := hG
  obtain ⟨P, ⟨u, hu⟩, hb, -⟩ := hr C hC Relation.ReflTransGen.refl
  exact henv _ hu hb.2.2.1

theorem Clean.modifyHead {A : State sp.n} (h : Clean g FOK A) {b : HeadVote sp.n} {v : Int} :
    Clean g FOK {A with voted := v, tallies := A.tallies.modifyHead fun q =>
      {q with emittedHead := some b}} := by
  refine h.congr rfl rfl rfl rfl fun q hq => ?_
  cases hA : A.tallies with
  | nil => rw [hA] at hq; cases hq
  | cons q₀ l =>
    rw [hA] at hq
    simp only [List.modifyHead_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · have := h.tallies q₀ (by rw [hA]; exact List.mem_cons_self ..)
      exact Or.inr ⟨this.heads, this.ptc, this.frame⟩
    · exact Or.inl (hA ▸ List.mem_cons_of_mem _ hq)

/-- The vote of `tryHead` (a ready target, a ready ancestor or a PENDING default) is clean. -/
theorem choice_good {A : State sp.n} (henv : ∀ e ∈ A.envelopes, e.1.root ≠ g)
    {Φ : Frame sp.n} (hG : ∃ C ∈ Φ.tree, C.root = g) {obs : Envelope sp.n → Prop}
    {tgt : Node} [Decidable (∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ tgt →
      ReadyPayload C A.holds obs id)] {Q : Node → Prop}
    (hQ : ∀ x, Q x → ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ x → ReadyPayload C A.holds obs id)
    {r : Nat} :
    (if (∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ tgt → ReadyPayload C A.holds obs id) then tgt
      else (Confirmation.deepest Φ Q).getD ⟨r, .pending⟩) ≠ ⟨g, .full⟩ := by
  split_ifs with hr
  · rintro rfl; exact not_ready_full henv hG hr
  · cases hd : Confirmation.deepest Φ Q with
    | none => simp
    | some y =>
      rintro (rfl : y = _)
      exact not_ready_full henv hG (hQ _ (deepest_spec hd))

theorem Clean.tryHead {A : State sp.n} (h : Clean g FOK A) {Φ : Frame sp.n} {t : Time}
    (hΦ : FOK Φ t) (hG : ∃ C ∈ Φ.tree, C.root = g) {self : Fin sp.n} :
    Clean g FOK (AC.tryHead sp A Φ t self).1 ∧
      ∀ e ∈ (AC.tryHead sp A Φ t self).2, GoodEmit g e.msg := by
  classical
  unfold AC.tryHead
  dsimp only
  have hw := h.walk (Φ := Φ) (t := t) (p := false) (a := false) hΦ
  generalize AC.walk sp A Φ t false = w at hw
  obtain ⟨U, H, d⟩ := w
  split
  · exact ⟨h, by simp⟩
  split
  · exact ⟨h, by simp⟩
  split
  · exact ⟨hw.congr rfl rfl rfl rfl (fun _ hq => Or.inl hq), by simp⟩
  refine ⟨Clean.optimistic (Clean.receive hw.modifyHead ?_) hΦ, ?_⟩
  · exact choice_good h.env hG (fun _ hx => hx.2.2)
  · simp only [List.mem_singleton, forall_eq]
    exact choice_good h.env hG (fun _ hx => hx.2.2)

theorem ballot_good {A : State sp.n} (henv : ∀ e ∈ A.envelopes, e.1.root ≠ g) {i : Fin sp.n}
    {s : Nat} {B : Beacon sp.n} {obs : Envelope sp.n → Prop} :
    GoodPtc g (payloadBallot i s B A.holds obs id) := by
  intro hr
  simp only [payloadBallot, decide_eq_false_iff_not]
  rintro ⟨P, ⟨u, hu⟩, hb, -⟩
  exact henv _ hu (hb.2.2.1.trans hr)

theorem Clean.tick {A : State sp.n} (h : Clean g FOK A) {Φ : Frame sp.n} {t : Time}
    (hΦ : FOK Φ t) (hG : ∃ C ∈ Φ.tree, C.root = g) {self : Fin sp.n} :
    Clean g FOK (AC.tick sp A Φ t self).1 ∧
      ∀ e ∈ (AC.tick sp A Φ t self).2, GoodEmit g e.msg := by
  classical
  unfold AC.tick
  dsimp only
  split
  · exact ⟨h, by simp⟩
  split
  · exact h.tryHead hΦ hG
  split
  · have hU : Clean g FOK (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact h
      · exact h.regular hΦ
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU
    split
    · have hw := hU.walk (Φ := Φ) (t := t) (p := false) (a := true) hΦ
      generalize AC.walk sp U Φ t false true = w at hw
      obtain ⟨sc, H, d⟩ := w
      have hU' : Clean g FOK {U with tallies := sc.tallies} :=
        hU.congr rfl rfl rfl rfl fun q hq => Or.inr (hw.tallies q hq)
      refine ⟨(hU'.receive (m := .ptc _) (ballot_good hU.env)).same rfl rfl rfl rfl rfl, ?_⟩
      simp only [List.mem_singleton, forall_eq]
      exact ballot_good hU.env
    · exact ⟨hU, by simp⟩
  · exact ⟨h, by simp⟩

theorem Clean.proposal {A : State sp.n} (h : Clean g FOK A) {Φ : Frame sp.n} {t : Time}
    (hΦ : FOK Φ t) : Clean g FOK (AC.proposal sp A Φ t).1 ∧
      ∀ dh (hd : Header sp.n), (AC.proposal sp A Φ t).2 = some (dh, hd) →
        ∀ v ∈ hd.heads.held, GoodHead g v := by
  classical
  unfold AC.proposal
  dsimp only
  split
  · exact ⟨h, by simp⟩
  have hw := h.walk (Φ := Φ) (t := t) (p := true) (a := false) hΦ
  generalize AC.walk sp A Φ t true = w at hw
  obtain ⟨sc, H, d⟩ := w
  refine ⟨h.congr rfl rfl rfl rfl fun q hq => Or.inr (hw.tallies q hq), ?_⟩
  rintro dh hd ⟨⟩
  exact h.views

theorem Clean.erase {A : State sp.n} (h : Clean g FOK A) : Clean g FOK (eraseState A) :=
  h.same rfl rfl rfl rfl rfl

end Calls

/-! ## The AC calls of the node -/

section Node

variable {sp : ACParams} {FOK : Frame sp.n → Time → Prop}

/-- One AC call of the node: clean when the erased frame satisfies `FOK`, holds a root-`g`
block, and a delivered message or block is clean. -/
theorem Clean.step {A : State sp.n} (h : Clean g FOK A) {Φ : Frame sp.n} {t : Time}
    (hΦ : FOK (eraseFrame Φ) t) (hG : ∃ C ∈ (eraseFrame Φ).tree, C.root = g) {self : Fin sp.n}
    {c : (epbsAC sp).Call} (hc : ∀ m, c = .message m → GoodMsg g m) :
    Clean g FOK ((epbsAC sp).step self A Φ t c).1 ∧
      ∀ e ∈ ((epbsAC sp).step self A Φ t c).2, GoodEmit g e.msg := by
  classical
  cases c with
  | tick => exact h.erase.tick hΦ hG
  | proposal => exact ⟨(h.erase.proposal hΦ).1, by simp [Goldilocks.ACInterface.step]⟩
  | toFG => exact ⟨h.erase, by simp [Goldilocks.ACInterface.step]⟩
  | message m =>
    exact ((h.erase.receive (hc m rfl)).optimistic hΦ).tryHead hΦ hG
  | block B =>
    refine Clean.tryHead (Clean.optimistic ?_ hΦ) hΦ hG
    split
    · exact h.erase
    · exact h.erase.same rfl rfl rfl rfl rfl
  | restart =>
    exact ⟨⟨h.env, fun _ he => absurd he (List.not_mem_nil (a := _)),
      fun _ he => absurd he (List.not_mem_nil (a := _)), h.declH, h.tallies⟩,
      fun _ he => absurd he (List.not_mem_nil (a := _))⟩

/-! ## Blocks and locks

No AC call but `ac_on_block` adds a block; erasure maps the store. In slot `0` no call writes a
lock (optimism needs a positive slot and the tick skips the confirmation update). -/

section Fields

variable {sp : ACParams}

theorem blocks_optimistic (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).blocks = A.blocks := by
  classical
  unfold AC.optimistic AC.record; dsimp only
  split <;> split_ifs <;> rfl

theorem blocks_regular (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (AC.regular sp A Φ t s).blocks = A.blocks := by
  classical
  unfold AC.regular AC.record; dsimp only
  split
  · rfl
  · split_ifs <;> rfl

theorem blocks_walk (A : State sp.n) (Φ : Frame sp.n) (t : Time) (p a : Bool) :
    (AC.walk sp A Φ t p a).1.blocks = A.blocks := rfl

theorem blocks_receive (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).blocks = A.blocks := by
  cases m <;> dsimp only [AC.receive] <;> (try split_ifs) <;> rfl

theorem blocks_tryHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    (AC.tryHead sp A Φ t self).1.blocks = A.blocks := by
  classical
  unfold AC.tryHead; dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.blocks = A.blocks := by
    have := blocks_walk A Φ t false false; rw [hw] at this; exact this
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  rw [blocks_optimistic, blocks_receive]; exact hU

theorem blocks_tick (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    (AC.tick sp A Φ t self).1.blocks = A.blocks := by
  classical
  unfold AC.tick; dsimp only
  split
  · rfl
  split
  · exact blocks_tryHead ..
  split
  · have hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).blocks =
        A.blocks := by split <;> simp [blocks_regular]
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU
    split
    · generalize AC.walk sp U Φ t false true = w
      obtain ⟨sc, H, d⟩ := w
      simp only [blocks_receive]; exact hU
    · exact hU
  · rfl

theorem blocks_proposal (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.proposal sp A Φ t).1.blocks = A.blocks := by
  classical
  unfold AC.proposal; dsimp only
  split
  · rfl
  · generalize AC.walk sp A Φ t true = w
    obtain ⟨sc, H, d⟩ := w
    rfl

/-- The blocks after a node call: erased, plus the delivered block for `ac_on_block`. -/
theorem blocks_step (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) (e : Beacon sp.n × Time)
    (he : e ∈ ((epbsAC sp).step self A Φ t c).1.blocks) :
    e ∈ (eraseState A).blocks ∨ ∃ B, c = .block B ∧ e = (eraseBlock B, t) := by
  classical
  cases c with
  | tick =>
    have h' : e ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t self).1.blocks := he
    exact Or.inl (by rwa [blocks_tick] at h')
  | proposal =>
    have h' : e ∈ (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1.blocks := he
    exact Or.inl (by rwa [blocks_proposal] at h')
  | toFG => exact Or.inl he
  | message m =>
    have h' : e ∈ (AC.tryHead sp (AC.optimistic sp (AC.receive sp (eraseState A) t m)
      (eraseFrame Φ) t) (eraseFrame Φ) t self).1.blocks := he
    rw [blocks_tryHead, blocks_optimistic] at h'
    exact Or.inl ((blocks_receive (eraseState A) t m) ▸ h')
  | block B =>
    have h' : e ∈ (AC.tryHead sp (AC.optimistic sp
      (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
        else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
      (eraseFrame Φ) t) (eraseFrame Φ) t self).1.blocks := he
    rw [blocks_tryHead, blocks_optimistic] at h'
    split at h'
    · exact Or.inl h'
    · rcases List.mem_cons.1 h' with rfl | h'
      · exact Or.inr ⟨B, rfl, rfl⟩
      · exact Or.inl h'
  | restart => exact Or.inl he

/-- Erased blocks persist through a node call. -/
theorem blocks_step_mono (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) (e : Beacon sp.n × Time) (he : e ∈ (eraseState A).blocks) :
    e ∈ ((epbsAC sp).step self A Φ t c).1.blocks := by
  classical
  cases c with
  | tick =>
    change e ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t self).1.blocks
    rw [blocks_tick]; exact he
  | proposal =>
    change e ∈ (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1.blocks
    rw [blocks_proposal]; exact he
  | toFG => exact he
  | message m =>
    change e ∈ (AC.tryHead sp (AC.optimistic sp (AC.receive sp (eraseState A) t m)
      (eraseFrame Φ) t) (eraseFrame Φ) t self).1.blocks
    rw [blocks_tryHead, blocks_optimistic]
    exact (blocks_receive (eraseState A) t m) ▸ he
  | block B =>
    change e ∈ (AC.tryHead sp (AC.optimistic sp
      (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
        else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
      (eraseFrame Φ) t) (eraseFrame Φ) t self).1.blocks
    rw [blocks_tryHead, blocks_optimistic]
    split
    · exact he
    · exact List.mem_cons_of_mem _ he
  | restart => exact he

/-- A block with a new root is recorded at the call time. -/
theorem onBlock_adds (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (B : Beacon sp.n) (hB : ∀ e ∈ A.blocks, (eraseBlock e.1).root ≠ (eraseBlock B).root) :
    (eraseBlock B, t) ∈ ((epbsAC sp).step self A Φ t (.block B)).1.blocks := by
  classical
  change (eraseBlock B, t) ∈ (AC.tryHead sp (AC.optimistic sp
    (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
      else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
    (eraseFrame Φ) t) (eraseFrame Φ) t self).1.blocks
  rw [blocks_tryHead, blocks_optimistic, ite_eq_right_of_eq_false _ _ (eq_false ?_)]
  · exact List.mem_cons_self
  · rintro ⟨C, u, hC, hr⟩
    obtain ⟨⟨X, τ⟩, hX, he⟩ := List.mem_map.1 hC
    cases he
    exact hB _ hX hr

theorem locks_receive (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).locks = A.locks := by
  cases m <;> dsimp only [AC.receive] <;> (try split_ifs) <;> rfl

theorem locks_unlock {A : State sp.n} (h : A.locks = []) {Φ : Frame sp.n} {t : Time}
    {V : Declaration sp.n Node} {b : Nat} : (AC.unlock sp A Φ t V b).locks = [] := by
  simp [AC.unlock, AC.live, h]

theorem live_nil {A : State sp.n} (h : A.locks = []) {Φ : Frame sp.n} {t : Time} :
    AC.live sp A Φ t = [] := by
  simp [AC.live, h]

theorem locks_optimistic {A : State sp.n} (h : A.locks = []) {Φ : Frame sp.n} {t : Time}
    (hs : sp.slot t = 0) : (AC.optimistic sp A Φ t).locks = [] := by
  classical
  unfold AC.optimistic Confirmation.optimisticSelect; dsimp only
  simp only [hs, lt_irrefl, false_and, and_false, ite_false]
  exact h

theorem locks_tryHead {A : State sp.n} (h : A.locks = []) {Φ : Frame sp.n} {t : Time}
    (hs : sp.slot t = 0) (self : Fin sp.n) : (AC.tryHead sp A Φ t self).1.locks = [] := by
  classical
  unfold AC.tryHead; dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.locks = [] := by
    have : (AC.walk sp A Φ t false false).1.locks = [] := locks_unlock h
    rw [hw] at this; exact this
  split
  · exact h
  split
  · exact h
  split
  · exact hU
  exact locks_optimistic (by rw [locks_receive]; exact hU) hs

theorem locks_tick {A : State sp.n} (h : A.locks = []) {Φ : Frame sp.n} {t : Time}
    (hs : sp.slot t = 0) (self : Fin sp.n) : (AC.tick sp A Φ t self).1.locks = [] := by
  classical
  unfold AC.tick; dsimp only
  split
  · exact h
  split
  · exact locks_tryHead h hs self
  split
  · simp only [hs]
    split
    · generalize AC.walk sp A Φ t false true = w
      obtain ⟨sc, H, d⟩ := w
      dsimp only
      rw [locks_receive]; exact h
    · exact h
  · exact h

/-- Away from the two duty times of its slot, a tick changes nothing. -/
theorem tick_idle (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (h1 : t ≠ sp.ts (sp.slot t) + sp.Δ) (h2 : t ≠ sp.ts (sp.slot t) + 2 * sp.Δ) :
    AC.tick sp A Φ t self = (A, []) := by
  unfold AC.tick; dsimp only
  simp only [h1, h2, ite_false, ite_self]

theorem locks_proposal (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.proposal sp A Φ t).1.locks = A.locks := by
  classical
  unfold AC.proposal; dsimp only
  split
  · rfl
  · generalize AC.walk sp A Φ t true = w
    obtain ⟨sc, H, d⟩ := w
    rfl

theorem heads_proposal (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.proposal sp A Φ t).1.heads = A.heads := by
  classical
  unfold AC.proposal; dsimp only
  split
  · rfl
  · generalize AC.walk sp A Φ t true = w
    obtain ⟨sc, H, d⟩ := w
    rfl

theorem toFG_none {A : State sp.n} (h : A.locks = []) (Φ : Frame sp.n) (t : Time) :
    ((epbsAC sp).toFG A Φ t).2 = none := by
  classical
  change (if AC.joined sp (eraseState A) t then _ else none) = none
  split
  · rw [Option.map_eq_none_iff]
    unfold Confirmation.deepest
    refine dite_eq_right_iff.2 fun hx => ?_
    exfalso
    revert hx
    rintro ⟨x, ⟨-, l, hl, -⟩, -⟩
    rw [live_nil (A := eraseState A) h] at hl
    cases hl
  · rfl

theorem locks_step {A : State sp.n} (h : A.locks = []) {Φ : Frame sp.n} {t : Time}
    (hs : sp.slot t = 0) (self : Fin sp.n) {c : (epbsAC sp).Call} (hc : ∀ B, c ≠ .block B) :
    ((epbsAC sp).step self A Φ t c).1.locks = [] := by
  cases c with
  | tick => exact locks_tick (A := eraseState A) h hs self
  | proposal => exact (locks_proposal (eraseState A) (eraseFrame Φ) t).trans h
  | toFG => exact h
  | message m =>
    exact locks_tryHead (locks_optimistic ((locks_receive (eraseState A) t m).trans h) hs) hs self
  | block B => exact absurd rfl (hc B)
  | restart => exact h

/-! ## The proposal's parent status -/

/-- A head walk ends FULL only at its given status or at a FULL node of its domain. -/
theorem headWalk_full {Φ : Frame n} {anchor : Node} {slot : Nat} {heads : Declaration n Node}
    {ptc : Beacon n → PtcCount n} {bv : Declaration n Node} {dom : Node → Prop}
    {signed : Envelope n → Prop} {digest : Nat → Nat} :
    ∀ fuel B init, (headWalk Φ anchor slot heads ptc bv dom signed digest fuel B init).status =
      .full → init = .full ∨
        dom ⟨(headWalk Φ anchor slot heads ptc bv dom signed digest fuel B init).root, .full⟩ := by
  classical
  have here : ∀ (B : Beacon n) init, (if init = .pending then
      chooseStatus Φ anchor slot B heads (ptc B) dom signed digest bv else init) = .full →
      init = .full ∨ dom ⟨B.root, .full⟩ := by
    intro B init h
    split at h
    · exact Or.inr (chooseStatus_full_mem_domain h)
    · exact Or.inl h
  intro fuel
  induction fuel with
  | zero => intro B init h; rw [headWalk] at h ⊢; exact here B init h
  | succ k ih =>
    intro B init h
    rw [headWalk] at h ⊢
    dsimp only at h ⊢
    by_cases hc : ∃ C, (C ∈ Φ.tree ∧ dom ⟨C.root, .pending⟩ ∧
        ChildBinds B C (if init = .pending then
          chooseStatus Φ anchor slot B heads (ptc B) dom signed digest bv else init) ∧
        (B ∉ Φ.viableHeads ∨ C.slot = slot ∨
          bv.participants.card < 2 * bv.score (Extends Φ ⟨C.root, .pending⟩) true)) ∧
        ∀ D, (D ∈ Φ.tree ∧ dom ⟨D.root, .pending⟩ ∧
          ChildBinds B D (if init = .pending then
            chooseStatus Φ anchor slot B heads (ptc B) dom signed digest bv else init) ∧
          (B ∉ Φ.viableHeads ∨ D.slot = slot ∨
            bv.participants.card < 2 * bv.score (Extends Φ ⟨D.root, .pending⟩) true)) →
          bv.score (Extends Φ ⟨D.root, .pending⟩) true <
            bv.score (Extends Φ ⟨C.root, .pending⟩) true ∨
          (bv.score (Extends Φ ⟨D.root, .pending⟩) true =
            bv.score (Extends Φ ⟨C.root, .pending⟩) true ∧ C.root ≤ D.root)
    · rw [dite_eq_left_of_eq_true (eq_true hc)] at h ⊢
      rcases ih _ _ h with h' | h'
      · cases h'
      · exact Or.inr h'
    · rw [dite_eq_right_of_eq_false (eq_false hc)] at h ⊢
      exact here B init h

theorem beacon_mem (Φ : Frame sp.n) (x : Node) :
    AC.beacon sp Φ x ∈ Φ.tree ∨ AC.beacon sp Φ x = Φ.F := by
  classical
  unfold AC.beacon
  split
  · rename_i h; exact Or.inl h.choose_spec.1
  · exact Or.inr rfl

theorem anchor_nil {U : State sp.n} (h : U.locks = []) {Φ : Frame sp.n} {t : Time} :
    AC.anchor sp U Φ t = ⟨Φ.F.root, .pending⟩ := by
  classical
  unfold AC.anchor
  rw [Option.getD_eq_iff]
  right
  refine ⟨?_, rfl⟩
  unfold Confirmation.deepest
  refine dite_eq_right_iff.2 fun hx => absurd hx ?_
  rintro ⟨x, ⟨l, hl', -⟩, -⟩
  rw [live_nil h] at hl'
  cases hl'

/-- When every held offer is the proposer's own, a proposal self-builds. -/
theorem proposal_bid {A : State sp.n} {Φ : Frame sp.n} {t : Time}
    {dh : Goldilocks.DutyHead sp.n (List (Goldilocks.FG.Att sp.n)) (Header sp.n)}
    {hd : Header sp.n} (h : (AC.proposal sp A Φ t).2 = some (dh, hd))
    (hoff : ∀ b ∈ A.offers, b.builder = A.proposerKey) :
    hd.bid = ⟨sp.slot t, A.proposerKey, A.input, 0⟩ := by
  classical
  unfold AC.proposal at h
  dsimp only at h
  split at h
  · cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  dsimp only
  have hnil : (A.offers.filter fun b => decide (b.slot = sp.slot t ∧ b.builder ≠ A.proposerKey)) =
      [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb
    simp [hoff b hb]
  rw [hnil]; rfl

/-- Without locks and with a frame of root-`g` blocks only, a proposal binds its parent EMPTY:
FULL would need a held envelope on root `g`. -/
theorem proposal_parent {A : State sp.n} (henv : ∀ e ∈ A.envelopes, e.1.root ≠ g)
    (hl : A.locks = []) {Φ : Frame sp.n} (htree : ∀ C ∈ Φ.tree, C.root = g) {t : Time}
    {dh : Goldilocks.DutyHead sp.n (List (Goldilocks.FG.Att sp.n)) (Header sp.n)}
    {hd : Header sp.n} (h : (AC.proposal sp A Φ t).2 = some (dh, hd)) :
    hd.parentPayload = none ∧ (dh.head ∈ Φ.tree ∨ dh.head = Φ.F) := by
  classical
  unfold AC.proposal at h
  dsimp only at h
  split at h
  · cases h
  unfold AC.walk at h
  dsimp only at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, beacon_mem _ _⟩
  dsimp only
  rw [ite_eq_right_iff]
  intro hfull
  rcases headWalk_full _ _ _ hfull with h' | h'
  · rw [anchor_nil (locks_unlock hl)] at h'; cases h'
  · obtain ⟨S, hS, B, hB, hroot, hst⟩ : ∃ S ⊆ Φ.tree, AC.domain sp A Φ S _ := by
      rcases h'.1 with ⟨hd, -⟩ | ⟨-, -, -, hd⟩
      · refine ⟨_, ?_, hd⟩
        split
        · exact subset_rfl
        · exact fun _ h => h.1
      · exact ⟨_, subset_rfl, hd⟩
    rcases hst with hst | ⟨hst, -⟩
    · cases hst
    obtain ⟨P, ⟨u, hu⟩, hb, -⟩ := hst rfl
    exact (henv _ hu (hb.2.2.1.trans (htree B (hS hB.1)))).elim

/-! ## No vote in a later slot -/

theorem walk_head (A : State sp.n) (Φ : Frame sp.n) (t : Time) (p a : Bool) :
    (AC.walk sp A Φ t p a).2.2.head = AC.beacon sp Φ (AC.walk sp A Φ t p a).2.1 := rfl

/-- Before its HEAD deadline in a positive slot, a node whose frame holds only slot-0 blocks
waits: its walk's head is not of the current slot. -/
theorem tryHead_wait {A : State sp.n} {Φ : Frame sp.n} {t : Time}
    (htree : ∀ C ∈ Φ.tree, C.slot = 0) (hF : Φ.F.slot = 0) (hs : sp.slot t ≠ 0)
    (ht : t < sp.ts (sp.slot t) + sp.Δ) (self : Fin sp.n) : AC.tryHead sp A Φ t self = (A, []) := by
  classical
  have hB : (AC.walk sp A Φ t false false).2.2.head.slot = 0 := by
    rw [walk_head]
    rcases beacon_mem Φ (AC.walk sp A Φ t false false).2.1 with h | h
    · exact htree _ h
    · rw [h]; exact hF
  unfold AC.tryHead; dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hd : d.head.slot = 0 := by
    have := hB; rw [show AC.walk sp A Φ t false false = (U, H, d) from hw] at this; exact this
  split
  · rfl
  split
  · rfl
  · rename_i h1 h2
    exact absurd ⟨ht, Or.inr (Or.inl (by rw [hd]; exact Ne.symm hs))⟩ h2

/-- Without a pool vote of the current slot, optimism writes no lock. -/
theorem locks_optimistic' {A : State sp.n} (h : ∀ e ∈ A.heads, e.1.slot = 0) {Φ : Frame sp.n}
    {t : Time} (hs : sp.slot t ≠ 0) (hc : 0 < sp.committeeSize) :
    (AC.optimistic sp A Φ t).locks = A.locks := by
  classical
  have hnone : ∀ j vt, Confirmation.optimisticSelect sp Φ t j vt
      (A.headView Φ (sp.slot t) ⊤) = none := by
    intro j vt
    unfold Confirmation.optimisticSelect
    dsimp only
    split_ifs
    · unfold Confirmation.deepest
      refine dite_eq_right_iff.2 fun hx => absurd hx ?_
      rintro ⟨x, ⟨-, -, hx⟩, -⟩
      let D := A.headView Φ (sp.slot t) ⊤
      have : (Confirmation.actual Φ { D with held := D.support } x).card = 0 := by
        rw [Finset.card_eq_zero]
        unfold Confirmation.actual
        rw [Finset.image_eq_empty, Finset.filter_eq_empty_iff]
        intro v hv
        exfalso
        have hv : v ∈ D.held := (Finset.mem_filter.mp hv).1
        dsimp only [D] at hv
        unfold State.headView Pool.read at hv
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hv
        obtain ⟨⟨w, τ⟩, ⟨hw, hsl⟩, rfl⟩ := hv
        simp only [decide_eq_true_eq] at hsl
        exact hs (hsl.1 ▸ h _ hw)
      rw [this] at hx
      omega
    · rfl
  unfold AC.optimistic; dsimp only
  rw [hnone]
  split_ifs <;> rfl

/-! ## Restart time and observations

`ObsKeep t A B`: `B` keeps `A`'s restart time and observations and records new observations
only at `t`. Every node call but the restart keeps them this way (`obsKeep_step`). -/

def ObsKeep (t : Time) (A B : State sp.n) : Prop :=
  B.restartTime = A.restartTime ∧ (∀ e ∈ A.observations, e ∈ B.observations) ∧
    ∀ e ∈ B.observations, e ∈ A.observations ∨ e.2 = t

theorem ObsKeep.refl' {t : Time} {A B : State sp.n} (hr : B.restartTime = A.restartTime)
    (ho : B.observations = A.observations) : ObsKeep t A B :=
  ⟨hr, fun _ he => ho ▸ he, fun _ he => Or.inl (ho ▸ he)⟩

theorem ObsKeep.trans {t : Time} {A B C : State sp.n} (h1 : ObsKeep t A B) (h2 : ObsKeep t B C) :
    ObsKeep t A C :=
  ⟨h2.1.trans h1.1, fun e he => h2.2.1 e (h1.2.1 e he), fun e he =>
    (h2.2.2 e he).elim (h1.2.2 e) Or.inr⟩

theorem obsKeep_receive (A : State sp.n) (t : Time) (m : Message sp.n) :
    ObsKeep t A (AC.receive sp A t m) := by
  cases m <;> dsimp only [AC.receive]
  case envelope p =>
    split_ifs
    · exact .refl' rfl rfl
    · exact .refl' rfl rfl
    · exact ⟨rfl, fun e he => List.mem_cons_of_mem _ he, fun e he => by
        rcases List.mem_cons.1 he with rfl | he
        · exact Or.inr rfl
        · exact Or.inl he⟩
  all_goals first | exact .refl' rfl rfl | (split_ifs <;> exact .refl' rfl rfl)

/-- Receiving a new envelope stamps its payload, from its first stamp. -/
theorem obs_receive (A : State sp.n) (t : Time) (p : Envelope sp.n) (hn : ¬ A.holds p)
    (hg : p.root ≠ sp.genesisRoot) :
    ∃ u, ((⟨p.slot, p.root, p.payload⟩ : SampleObs), u) ∈
        (AC.receive sp A t (.envelope p)).observations ∧
      ((⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations ∨ u = t) := by
  dsimp only [AC.receive]
  split_ifs with h h'
  · exact (h.elim hn hg).elim
  · obtain ⟨u, hu⟩ := h'; exact ⟨u, hu, Or.inl hu⟩
  · exact ⟨t, List.mem_cons_self, Or.inr rfl⟩

theorem obsKeep_optimistic (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    ObsKeep t A (AC.optimistic sp A Φ t) := by
  classical
  unfold AC.optimistic AC.record; dsimp only
  split <;> split_ifs <;> exact .refl' rfl rfl

theorem obsKeep_tryHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    ObsKeep t A (AC.tryHead sp A Φ t self).1 := by
  classical
  unfold AC.tryHead; dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.restartTime = A.restartTime ∧ U.observations = A.observations := by
    have : (AC.walk sp A Φ t false false).1.restartTime = A.restartTime ∧
      (AC.walk sp A Φ t false false).1.observations = A.observations := ⟨rfl, rfl⟩
    rw [hw] at this; exact this
  split
  · exact .refl' rfl rfl
  split
  · exact .refl' rfl rfl
  split
  · exact .refl' hU.1 hU.2
  refine ObsKeep.trans ?_ ((obsKeep_receive _ _ _).trans (obsKeep_optimistic _ _ _))
  exact .refl' hU.1 hU.2

theorem obsKeep_tick (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    ObsKeep t A (AC.tick sp A Φ t self).1 := by
  classical
  unfold AC.tick; dsimp only
  split
  · exact .refl' rfl rfl
  split
  · exact obsKeep_tryHead ..
  split
  · have hU : ObsKeep t A (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact .refl' rfl rfl
      · unfold AC.regular AC.record; dsimp only
        split
        · exact .refl' rfl rfl
        · split_ifs <;> exact .refl' rfl rfl
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU
    split
    · generalize AC.walk sp U Φ t false true = w
      obtain ⟨sc, H, d⟩ := w
      refine hU.trans (ObsKeep.trans ?_ ((obsKeep_receive _ _ _).trans (.refl' rfl rfl)))
      exact .refl' rfl rfl
    · exact hU
  · exact .refl' rfl rfl

theorem obsKeep_step (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    ObsKeep t A ((epbsAC sp).step self A Φ t c).1 := by
  classical
  have he : ObsKeep t A (eraseState A) := .refl' rfl rfl
  cases c with
  | tick => exact he.trans (obsKeep_tick ..)
  | proposal =>
    refine he.trans ?_
    change ObsKeep t _ (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1
    unfold AC.proposal; dsimp only
    split
    · exact .refl' rfl rfl
    · generalize AC.walk sp (eraseState A) (eraseFrame Φ) t true = w
      obtain ⟨sc, H, d⟩ := w
      exact .refl' rfl rfl
  | toFG => exact he
  | message m =>
    exact he.trans ((obsKeep_receive _ _ _).trans ((obsKeep_optimistic _ _ _).trans
      (obsKeep_tryHead ..)))
  | block B =>
    refine he.trans (ObsKeep.trans ?_ ((obsKeep_optimistic _ _ _).trans (obsKeep_tryHead ..)))
    split
    · exact .refl' rfl rfl
    · exact .refl' rfl rfl
  | restart => exact absurd rfl hc

/-- A new envelope delivered to the node has its payload stamped after the call, from its first
stamp. -/
theorem obs_step (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time) (p : Envelope sp.n)
    (hn : ¬ A.holds p) (hg : p.root ≠ sp.genesisRoot) :
    ∃ u, ((⟨p.slot, p.root, p.payload⟩ : SampleObs), u) ∈
        ((epbsAC sp).step self A Φ t (.message (.envelope p))).1.observations ∧
      ((⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations ∨ u = t) := by
  obtain ⟨u, hu, hu'⟩ := obs_receive (eraseState A) t p hn hg
  exact ⟨u, ((obsKeep_optimistic _ _ _).trans (obsKeep_tryHead ..)).2.1 _ hu, hu'⟩

/-! ## Where pool votes come from -/

theorem heads_receive {A : State sp.n} {t : Time} {m : Message sp.n} {e : HeadVote sp.n × Time}
    (he : e ∈ (AC.receive sp A t m).heads) : e ∈ A.heads ∨ m = .head e.1 := by
  cases m <;> dsimp only [AC.receive] at he
  case head v =>
    rcases Pool.mem_receive (pool := A.heads) (va := fun _ => True) he with he | rfl
    · exact Or.inl he
    · exact Or.inr rfl
  all_goals first | exact Or.inl he | (split_ifs at he <;> exact Or.inl he)

theorem heads_optimistic (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).heads = A.heads := by
  classical
  unfold AC.optimistic AC.record; dsimp only
  split <;> split_ifs <;> rfl

/-- A vote enters the pool of `tryHead` only as its own emitted vote, of the current slot. -/
theorem heads_tryHead {A : State sp.n} {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} :
    (∀ e ∈ (AC.tryHead sp A Φ t self).1.heads, e ∈ A.heads ∨
      ∃ em ∈ (AC.tryHead sp A Φ t self).2, em.msg = .head e.1) ∧
    ∀ em ∈ (AC.tryHead sp A Φ t self).2, ∀ v, em.msg = .head v → v.slot = sp.slot t := by
  classical
  unfold AC.tryHead; dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.heads = A.heads := by
    have : (AC.walk sp A Φ t false false).1.heads = A.heads := rfl
    rw [hw] at this; exact this
  split
  · simp
  split
  · simp
  split
  · simp [hU]
  refine ⟨fun e he => ?_, ?_⟩
  · rw [heads_optimistic] at he
    rcases heads_receive he with he | he
    · exact Or.inl (hU ▸ he)
    · exact Or.inr ⟨_, List.mem_singleton_self _, he⟩
  · intro em hem v hv
    rw [List.mem_singleton] at hem; subst hem
    cases hv; rfl

theorem heads_tick {A : State sp.n} {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} :
    (∀ e ∈ (AC.tick sp A Φ t self).1.heads, e ∈ A.heads ∨
      ∃ em ∈ (AC.tick sp A Φ t self).2, em.msg = .head e.1) ∧
    ∀ em ∈ (AC.tick sp A Φ t self).2, ∀ v, em.msg = .head v → v.slot = sp.slot t := by
  classical
  unfold AC.tick; dsimp only
  split
  · simp
  split
  · exact heads_tryHead
  split
  · have hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).heads =
        A.heads := by
      split
      · rfl
      · unfold AC.regular AC.record; dsimp only
        split
        · rfl
        · split_ifs <;> rfl
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU
    split
    · generalize AC.walk sp U Φ t false true = w
      obtain ⟨sc, H, d⟩ := w
      refine ⟨fun e he => ?_, ?_⟩
      · rcases heads_receive he with he | he
        · exact Or.inl (hU ▸ he)
        · cases he
      · intro em hem v hv
        rw [List.mem_singleton] at hem; subst hem; cases hv
    · exact ⟨fun e he => Or.inl (hU ▸ he), by simp⟩
  · simp

/-- Pool votes after a node call: kept, delivered, or the call's own emitted votes of the
current slot. -/
theorem heads_step (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) :
    (∀ e ∈ ((epbsAC sp).step self A Φ t c).1.heads, e ∈ A.heads ∨
      (∃ m, c = .message m ∧ m = .head e.1) ∨
      ∃ em ∈ ((epbsAC sp).step self A Φ t c).2, em.msg = .head e.1) ∧
    ∀ em ∈ ((epbsAC sp).step self A Φ t c).2, ∀ v, em.msg = .head v → v.slot = sp.slot t := by
  cases c with
  | tick =>
    obtain ⟨h1, h2⟩ := heads_tick (A := eraseState A) (Φ := eraseFrame Φ) (t := t) (self := self)
    exact ⟨fun e he => (h1 e he).elim Or.inl (Or.inr ∘ Or.inr), h2⟩
  | proposal =>
    refine ⟨fun e he => Or.inl ?_, by simp [Goldilocks.ACInterface.step]⟩
    have : ((AC.proposal sp (eraseState A) (eraseFrame Φ) t).1).heads = A.heads := by
      unfold AC.proposal; dsimp only
      split
      · rfl
      · generalize AC.walk sp (eraseState A) (eraseFrame Φ) t true = w
        obtain ⟨sc, H, d⟩ := w
        rfl
    exact this ▸ he
  | toFG => exact ⟨fun e he => Or.inl he, by simp [Goldilocks.ACInterface.step]⟩
  | message m =>
    obtain ⟨h1, h2⟩ := heads_tryHead (A := AC.optimistic sp (AC.receive sp (eraseState A) t m)
      (eraseFrame Φ) t) (Φ := eraseFrame Φ) (t := t) (self := self)
    refine ⟨fun e he => ?_, h2⟩
    rcases h1 e he with he | he
    · rw [heads_optimistic] at he
      rcases heads_receive he with he | he
      · exact Or.inl he
      · exact Or.inr (Or.inl ⟨m, rfl, he⟩)
    · exact Or.inr (Or.inr he)
  | block B =>
    classical
    obtain ⟨h1, h2⟩ := heads_tryHead (A := AC.optimistic sp
      (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
        else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
      (eraseFrame Φ) t) (Φ := eraseFrame Φ) (t := t) (self := self)
    refine ⟨fun e he => ?_, h2⟩
    rcases h1 e he with he | he
    · rw [heads_optimistic] at he
      split at he
      · exact Or.inl he
      · exact Or.inl he
    · exact Or.inr (Or.inr he)
  | restart =>
    exact ⟨fun e he => absurd he List.not_mem_nil, fun _ he => absurd he List.not_mem_nil⟩

end Fields

/-! ## Where observations come from

`ObsFrom extra A B`: every observation of `B` is one of `A` or names a payload satisfying
`extra`. A node call adds only the payload stamp of a delivered envelope (`obsFrom_step`). -/

section ObsSource

variable {sp : ACParams}

def ObsFrom (extra : SampleObs → Prop) (A B : State sp.n) : Prop :=
  ∀ e ∈ B.observations, e ∈ A.observations ∨ extra e.1

theorem ObsFrom.refl' {extra : SampleObs → Prop} {A B : State sp.n}
    (ho : B.observations = A.observations) : ObsFrom extra A B :=
  fun _ h => Or.inl (ho ▸ h)

theorem ObsFrom.trans {e : SampleObs → Prop} {A B C : State sp.n} (h1 : ObsFrom e A B)
    (h2 : ObsFrom e B C) : ObsFrom e A C :=
  fun x hx => (h2 x hx).elim (h1 x) Or.inr

theorem ObsFrom.mono {e e' : SampleObs → Prop} {A B : State sp.n} (h : ObsFrom e A B)
    (he : ∀ p, e p → e' p) : ObsFrom e' A B :=
  fun x hx => (h x hx).imp_right (he x.1)

theorem obsFrom_receive (A : State sp.n) (t : Time) (m : Message sp.n) :
    ObsFrom (fun q => ∃ p, m = .envelope p ∧ q = ⟨p.slot, p.root, p.payload⟩) A
      (AC.receive sp A t m) := by
  cases m <;> dsimp only [AC.receive]
  case envelope p =>
    split_ifs
    · exact .refl' rfl
    · exact .refl' rfl
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inr ⟨p, rfl, rfl⟩
      · exact Or.inl he
  all_goals first | exact .refl' rfl | (split_ifs <;> exact .refl' rfl)

theorem obsFrom_optimistic {e : SampleObs → Prop} (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    ObsFrom e A (AC.optimistic sp A Φ t) := by
  classical
  unfold AC.optimistic AC.record; dsimp only
  split <;> split_ifs <;> exact .refl' rfl

theorem obsFrom_tryHead {e : SampleObs → Prop} (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (self : Fin sp.n) : ObsFrom e A (AC.tryHead sp A Φ t self).1 := by
  classical
  unfold AC.tryHead; dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.observations = A.observations := by
    have : (AC.walk sp A Φ t false false).1.observations = A.observations := rfl
    rw [hw] at this; exact this
  split
  · exact .refl' rfl
  split
  · exact .refl' rfl
  split
  · exact .refl' hU
  refine ObsFrom.trans (.refl' hU) (ObsFrom.trans ?_ (obsFrom_optimistic _ _ _))
  exact (obsFrom_receive _ _ _).mono fun _ ⟨_, h, _⟩ => by cases h

theorem obsFrom_tick {e : SampleObs → Prop} (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (self : Fin sp.n) : ObsFrom e A (AC.tick sp A Φ t self).1 := by
  classical
  unfold AC.tick; dsimp only
  split
  · exact .refl' rfl
  split
  · exact obsFrom_tryHead _ _ _ _
  split
  · have hU : ObsFrom e A (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact .refl' rfl
      · unfold AC.regular AC.record; dsimp only
        split
        · exact .refl' rfl
        · split_ifs <;> exact .refl' rfl
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU
    split
    · generalize AC.walk sp U Φ t false true = w
      obtain ⟨sc, H, d⟩ := w
      refine hU.trans (ObsFrom.trans (.refl' rfl) (ObsFrom.trans ?_ (.refl' rfl)))
      exact (obsFrom_receive _ _ _).mono fun _ ⟨_, h, _⟩ => by cases h
    · exact hU
  · exact .refl' rfl

/-- A node call adds only the payload stamp of a delivered envelope. -/
theorem obsFrom_step (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) :
    ObsFrom (fun q => ∃ p, c = .message (.envelope p) ∧ q = ⟨p.slot, p.root, p.payload⟩) A
      ((epbsAC sp).step self A Φ t c).1 := by
  classical
  have he : ObsFrom (fun q => ∃ p, c = .message (.envelope p) ∧ q = ⟨p.slot, p.root, p.payload⟩)
    A (eraseState A) := .refl' rfl
  cases c with
  | tick => exact he.trans (obsFrom_tick _ _ _ _)
  | proposal =>
    refine he.trans ?_
    change ObsFrom _ _ (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1
    unfold AC.proposal; dsimp only
    split
    · exact .refl' rfl
    · generalize AC.walk sp (eraseState A) (eraseFrame Φ) t true = w
      obtain ⟨sc, H, d⟩ := w
      exact .refl' rfl
  | toFG => exact he
  | message m =>
    exact he.trans (((obsFrom_receive (eraseState A) t m).mono
      fun _ ⟨p, h, hq⟩ => ⟨p, by rw [h], hq⟩).trans
      ((obsFrom_optimistic _ _ _).trans (obsFrom_tryHead _ _ _ _)))
  | block B =>
    refine he.trans (ObsFrom.trans ?_ ((obsFrom_optimistic _ _ _).trans (obsFrom_tryHead _ _ _ _)))
    split
    · exact .refl' rfl
    · exact .refl' rfl
  | restart => exact .refl' rfl

end ObsSource

/-! ## Where envelopes come from

`EnvFrom extra t A B`: every held envelope of `B` is one of `A`, or satisfies `extra` and is
stamped `t`. A node call at `t` adds only a delivered envelope (`envFrom_step`). -/

section EnvSource

variable {sp : ACParams}

def EnvFrom (extra : Envelope sp.n → Prop) (t : Time) (A B : State sp.n) : Prop :=
  ∀ e ∈ B.envelopes, e ∈ A.envelopes ∨ (extra e.1 ∧ e.2 = t)

theorem EnvFrom.refl' {extra : Envelope sp.n → Prop} {t : Time} {A B : State sp.n}
    (ho : B.envelopes = A.envelopes) : EnvFrom extra t A B :=
  fun _ h => Or.inl (ho ▸ h)

theorem EnvFrom.trans {e : Envelope sp.n → Prop} {t : Time} {A B C : State sp.n}
    (h1 : EnvFrom e t A B) (h2 : EnvFrom e t B C) : EnvFrom e t A C :=
  fun x hx => (h2 x hx).elim (h1 x) Or.inr

theorem EnvFrom.mono {e e' : Envelope sp.n → Prop} {t : Time} {A B : State sp.n}
    (h : EnvFrom e t A B) (he : ∀ p, e p → e' p) : EnvFrom e' t A B :=
  fun x hx => (h x hx).imp_right fun h' => ⟨he x.1 h'.1, h'.2⟩

theorem envFrom_receive (A : State sp.n) (t : Time) (m : Message sp.n) :
    EnvFrom (fun p => m = .envelope p) t A (AC.receive sp A t m) := by
  cases m <;> dsimp only [AC.receive]
  case envelope o =>
    split_ifs
    · exact .refl' rfl
    all_goals
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl he
  all_goals first | exact .refl' rfl | (split_ifs <;> exact .refl' rfl)

theorem envFrom_optimistic {e : Envelope sp.n → Prop} {t' : Time} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) :
    EnvFrom e t' A (AC.optimistic sp A Φ t) := by
  classical
  unfold AC.optimistic AC.record; dsimp only
  split <;> split_ifs <;> exact .refl' rfl

theorem envFrom_tryHead {e : Envelope sp.n → Prop} {t' : Time} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    EnvFrom e t' A (AC.tryHead sp A Φ t self).1 := by
  classical
  unfold AC.tryHead; dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.envelopes = A.envelopes := by
    have : (AC.walk sp A Φ t false false).1.envelopes = A.envelopes := rfl
    rw [hw] at this; exact this
  split
  · exact .refl' rfl
  split
  · exact .refl' rfl
  split
  · exact .refl' hU
  refine EnvFrom.trans (.refl' hU) (EnvFrom.trans ?_ (envFrom_optimistic _ _ _))
  intro x hx
  rcases envFrom_receive _ _ _ x hx with h | ⟨h, -⟩
  · exact Or.inl h
  · cases h

theorem envFrom_tick {e : Envelope sp.n → Prop} {t' : Time} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) : EnvFrom e t' A (AC.tick sp A Φ t self).1 := by
  classical
  unfold AC.tick; dsimp only
  split
  · exact .refl' rfl
  split
  · exact envFrom_tryHead _ _ _ _
  split
  · have hU : EnvFrom e t' A
        (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact .refl' rfl
      · unfold AC.regular AC.record; dsimp only
        split
        · exact .refl' rfl
        · split_ifs <;> exact .refl' rfl
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU
    split
    · generalize AC.walk sp U Φ t false true = w
      obtain ⟨sc, H, d⟩ := w
      refine hU.trans (EnvFrom.trans (.refl' rfl) (EnvFrom.trans ?_ (.refl' rfl)))
      intro x hx
      rcases envFrom_receive _ _ _ x hx with h | ⟨h, -⟩
      · exact Or.inl h
      · cases h
    · exact hU
  · exact .refl' rfl

/-- A node call at `t` adds only a delivered envelope, stamped `t`. -/
theorem envFrom_step (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) :
    EnvFrom (fun p => c = .message (.envelope p)) t A ((epbsAC sp).step self A Φ t c).1 := by
  classical
  have he : EnvFrom (fun p => c = .message (.envelope p)) t A (eraseState A) := .refl' rfl
  cases c with
  | tick => exact he.trans (envFrom_tick _ _ _ _)
  | proposal =>
    refine he.trans ?_
    change EnvFrom _ _ _ (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1
    unfold AC.proposal; dsimp only
    split
    · exact .refl' rfl
    · generalize AC.walk sp (eraseState A) (eraseFrame Φ) t true = w
      obtain ⟨sc, H, d⟩ := w
      exact .refl' rfl
  | toFG => exact he
  | message m =>
    exact he.trans (((envFrom_receive (eraseState A) t m).mono fun p h => by rw [h]).trans
      ((envFrom_optimistic _ _ _).trans (envFrom_tryHead _ _ _ _)))
  | block B =>
    refine he.trans (EnvFrom.trans ?_ ((envFrom_optimistic _ _ _).trans (envFrom_tryHead _ _ _ _)))
    split
    · exact .refl' rfl
    · exact .refl' rfl
  | restart => exact .refl' rfl

end EnvSource

/-! ## Held envelopes are kept

`EnvKeep A B`: `B` holds every envelope `A` holds, with its stamp. Every node call keeps them
(`envKeep_step`); a delivered envelope of a non-genesis root is held afterwards (`env_step`). -/

section EnvKeep

variable {sp : Goldilocks.AC.ACParams}

def EnvKeep (A B : State sp.n) : Prop := ∀ e ∈ A.envelopes, e ∈ B.envelopes

theorem EnvKeep.refl' {A B : State sp.n} (h : B.envelopes = A.envelopes) : EnvKeep A B :=
  fun _ he => h ▸ he

theorem EnvKeep.trans {A B C : State sp.n} (h1 : EnvKeep A B) (h2 : EnvKeep B C) :
    EnvKeep A C := fun e he => h2 e (h1 e he)

theorem envKeep_receive (A : State sp.n) (t : Time) (m : Message sp.n) :
    EnvKeep A (AC.receive sp A t m) := by
  cases m <;> dsimp only [AC.receive]
  case envelope o =>
    split_ifs
    · exact .refl' rfl
    all_goals exact fun e he => List.mem_cons_of_mem _ he
  all_goals first | exact .refl' rfl | (split_ifs <;> exact .refl' rfl)

theorem env_receive (A : State sp.n) (t : Time) (p : Envelope sp.n)
    (hg : p.root ≠ sp.genesisRoot) :
    ∃ u, (p, u) ∈ (AC.receive sp A t (.envelope p)).envelopes ∧ ((p, u) ∈ A.envelopes ∨ u = t) := by
  dsimp only [AC.receive]
  split_ifs with h
  · obtain ⟨u, hu⟩ := h.resolve_right hg; exact ⟨u, hu, Or.inl hu⟩
  all_goals exact ⟨t, List.mem_cons_self, Or.inr rfl⟩

theorem envKeep_optimistic (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    EnvKeep A (AC.optimistic sp A Φ t) := by
  classical
  unfold AC.optimistic AC.record; dsimp only
  split <;> split_ifs <;> exact .refl' rfl

theorem envKeep_tryHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    EnvKeep A (AC.tryHead sp A Φ t self).1 := by
  classical
  unfold AC.tryHead; dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.envelopes = A.envelopes := by
    have : (AC.walk sp A Φ t false false).1.envelopes = A.envelopes := rfl
    rw [hw] at this; exact this
  split
  · exact .refl' rfl
  split
  · exact .refl' rfl
  split
  · exact .refl' hU
  refine EnvKeep.trans ?_ ((envKeep_receive _ _ _).trans (envKeep_optimistic _ _ _))
  exact .refl' hU

theorem envKeep_tick (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    EnvKeep A (AC.tick sp A Φ t self).1 := by
  classical
  unfold AC.tick; dsimp only
  split
  · exact .refl' rfl
  split
  · exact envKeep_tryHead _ _ _ _
  split
  · have hU : EnvKeep A (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact .refl' rfl
      · unfold AC.regular AC.record; dsimp only
        split
        · exact .refl' rfl
        · split_ifs <;> exact .refl' rfl
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU
    split
    · generalize AC.walk sp U Φ t false true = w
      obtain ⟨sc, H, d⟩ := w
      refine hU.trans (EnvKeep.trans ?_ ((envKeep_receive _ _ _).trans (.refl' rfl)))
      exact .refl' rfl
    · exact hU
  · exact .refl' rfl

theorem envKeep_step (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) : EnvKeep A ((epbsAC sp).step self A Φ t c).1 := by
  classical
  have he : EnvKeep A (eraseState A) := .refl' rfl
  cases c with
  | tick => exact he.trans (envKeep_tick _ _ _ _)
  | proposal =>
    refine he.trans ?_
    change EnvKeep _ (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1
    unfold AC.proposal; dsimp only
    split
    · exact .refl' rfl
    · generalize AC.walk sp (eraseState A) (eraseFrame Φ) t true = w
      obtain ⟨sc, H, d⟩ := w
      exact .refl' rfl
  | toFG => exact he
  | message m =>
    exact he.trans ((envKeep_receive _ _ _).trans ((envKeep_optimistic _ _ _).trans
      (envKeep_tryHead _ _ _ _)))
  | block B =>
    refine he.trans (EnvKeep.trans ?_ ((envKeep_optimistic _ _ _).trans (envKeep_tryHead _ _ _ _)))
    split
    · exact .refl' rfl
    · exact .refl' rfl
  | restart => exact .refl' rfl

/-- A delivered envelope is held after the call, from its first receipt. -/
theorem env_step (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (p : Envelope sp.n) (hg : p.root ≠ sp.genesisRoot) :
    ∃ u, (p, u) ∈ ((epbsAC sp).step self A Φ t (.message (.envelope p))).1.envelopes ∧
      ((p, u) ∈ A.envelopes ∨ u = t) := by
  obtain ⟨u, hu, hu'⟩ := env_receive (eraseState A) t p hg
  exact ⟨u, ((envKeep_optimistic _ _ _).trans (envKeep_tryHead _ _ _ _)) _ hu, hu'⟩

/-- Every held envelope's payload is stamped, also after a call: receipt stamps a new envelope,
and stamps persist. -/
theorem stamped_step (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) (hr : c ≠ .restart)
    (hg : ∀ p, c = .message (.envelope p) → p.root ≠ sp.genesisRoot)
    (hA : ∀ e ∈ A.envelopes, ∃ u, ((⟨e.1.slot, e.1.root, e.1.payload⟩ : SampleObs), u) ∈
      A.observations) :
    ∀ e ∈ ((epbsAC sp).step self A Φ t c).1.envelopes,
      ∃ u, ((⟨e.1.slot, e.1.root, e.1.payload⟩ : SampleObs), u) ∈
        ((epbsAC sp).step self A Φ t c).1.observations := by
  intro e he
  have hk := (obsKeep_step self A Φ t c hr).2.1
  rcases envFrom_step self A Φ t c e he with he' | ⟨hc, -⟩
  · obtain ⟨u, hu⟩ := hA e he'
    exact ⟨u, hk _ hu⟩
  · subst hc
    by_cases hn : A.holds e.1
    · obtain ⟨τ, hτ⟩ := hn
      obtain ⟨u, hu⟩ := hA _ hτ
      exact ⟨u, hk _ hu⟩
    · obtain ⟨u, hu, -⟩ := obs_step self A Φ t e.1 hn (hg _ rfl)
      exact ⟨u, hu⟩

end EnvKeep

end Node


end Consensus.EpbsGoldilocks.Kit
