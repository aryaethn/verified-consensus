module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Calls
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

/-! # PTC pool frames

The PTC analogue of `HeadFrame`'s `grow` and `admit` (HeadRelayFrame.lean): through a node's
local actions and call log, the PTC pool only grows, and every new entry is admitted by a logged
non-restart AC call that receives it (it was not held before and is held after), or emits it. At
the AC level a non-restart call adds only the received or emitted ballot, stamped at the call
(`AC.ptc_step`). -/

namespace Consensus.EpbsGoldilocks
namespace AC

variable {sp : Goldilocks.AC.ACParams}

private theorem optimistic_ptc' (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (optimistic sp A Φ t).ptc = A.ptc := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem regular_ptc' (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (regular sp A Φ t s).ptc = A.ptc := by
  classical
  unfold regular record
  dsimp only
  split <;> (try split_ifs) <;> rfl

/-- A receipt adds to the PTC pool only the received ballot, stamped at the call, when no entry
of it was held. -/
private theorem receive_ptc (A : State sp.n) (t : Time) (m : Message sp.n) :
    (∀ x ∈ A.ptc, x ∈ (receive sp A t m).ptc) ∧
      ∀ x ∈ (receive sp A t m).ptc, x ∉ A.ptc →
        m = .ptc x.1 ∧ x.2 = t ∧ ¬ ∃ u, (x.1, u) ∈ A.ptc := by
  classical
  cases m with
  | ptc v =>
    change (∀ x ∈ A.ptc, x ∈ A.ptc.receive sp t (fun _ => True) v) ∧
      ∀ x ∈ A.ptc.receive sp t (fun _ => True) v, x ∉ A.ptc → _
    unfold Pool.receive
    dsimp only
    split_ifs with hc
    · refine ⟨fun x hx => List.mem_cons_of_mem _ hx, fun x hx hn => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨rfl, rfl, fun ⟨u, hu⟩ => hc.2.2.2.1 ?_⟩
        exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hu, rfl⟩, by simp⟩
      · exact absurd hx hn
    · exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
  | head _ => exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
  | bid _ =>
    dsimp only [receive]
    split <;> exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
  | envelope _ =>
    dsimp only [receive]
    split <;> exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
  | observation _ =>
    dsimp only [receive]
    split <;> exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩

private theorem tryHead_ptc (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (tryHead sp A Φ t i).1.ptc = A.ptc := by
  classical
  unfold tryHead
  dsimp -zeta only
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.ptc = A.ptc := by
    rw [← show (walk sp A Φ t false).1.ptc = A.ptc from rfl, hw]
  extract_lets
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  rw [optimistic_ptc']
  exact hU

/-- **A non-restart AC call grows the PTC pool and adds only its received or emitted ballot**,
stamped at the call and not held before. -/
theorem ptc_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    (∀ x ∈ A.ptc, x ∈ ((epbsAC sp).step i A Φ t call).1.ptc) ∧
      ∀ x ∈ ((epbsAC sp).step i A Φ t call).1.ptc, x ∉ A.ptc → x.2 = t ∧
        (¬ ∃ u, (x.1, u) ∈ A.ptc) ∧
        (call = .message (.ptc x.1) ∨
          ∃ em ∈ ((epbsAC sp).step i A Φ t call).2, em.msg = .ptc x.1) := by
  classical
  have hE : (eraseState A).ptc = A.ptc := rfl
  cases call with
  | tick =>
    change (∀ x ∈ A.ptc, x ∈ (tick sp (eraseState A) (eraseFrame Φ) t i).1.ptc) ∧
      ∀ x ∈ (tick sp (eraseState A) (eraseFrame Φ) t i).1.ptc, x ∉ A.ptc → x.2 = t ∧ _ ∧
        (_ ∨ ∃ em ∈ (tick sp (eraseState A) (eraseFrame Φ) t i).2, _)
    unfold tick
    dsimp only
    split
    · exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
    split
    · rw [tryHead_ptc]; exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
    split
    · have hU : (if sp.slot t = 0 then eraseState A else
          regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).ptc = A.ptc := by
        split
        · rfl
        · exact regular_ptc' _ _ _ _
      generalize (if sp.slot t = 0 then eraseState A else
        regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at hU ⊢
      split
      · obtain ⟨hg, hn⟩ := receive_ptc {U with tallies :=
          (walk sp U (eraseFrame Φ) t false true).1.tallies} t
          (.ptc (payloadBallot i (sp.slot t) (walk sp U (eraseFrame Φ) t false true).2.2.head
            U.holds U.sampled id))
        refine ⟨fun x hx => hg x (by change x ∈ U.ptc; rw [hU]; exact hx), fun x hx hxn => ?_⟩
        obtain ⟨hm, ht, hnu⟩ := hn x hx (by change x ∉ U.ptc; rw [hU]; exact hxn)
        refine ⟨ht, fun ⟨u, hu⟩ => hnu ⟨u, by change _ ∈ U.ptc; rw [hU]; exact hu⟩,
          Or.inr ⟨_, List.mem_singleton_self _, ?_⟩⟩
        exact hm
      · rw [hU]; exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
    · exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
  | proposal =>
    have : ((epbsAC sp).step i A Φ t .proposal).1.ptc = A.ptc := by
      change (proposal sp (eraseState A) (eraseFrame Φ) t).1.ptc = A.ptc
      unfold proposal
      dsimp only
      split <;> rfl
    rw [this]; exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
  | toFG => exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
  | message m =>
    change (∀ x ∈ A.ptc, x ∈ (tryHead sp (optimistic sp (receive sp (eraseState A) t m)
      (eraseFrame Φ) t) (eraseFrame Φ) t i).1.ptc) ∧ ∀ x ∈ (tryHead sp (optimistic sp
        (receive sp (eraseState A) t m) (eraseFrame Φ) t) (eraseFrame Φ) t i).1.ptc, _
    rw [tryHead_ptc, optimistic_ptc']
    obtain ⟨hg, hn⟩ := receive_ptc (eraseState A) t m
    refine ⟨fun x hx => hg x (hE ▸ hx), fun x hx hxn => ?_⟩
    obtain ⟨hm, ht, hnu⟩ := hn x hx (hE ▸ hxn)
    exact ⟨ht, hnu, Or.inl (by rw [hm])⟩
  | block B =>
    have : ((epbsAC sp).step i A Φ t (.block B)).1.ptc = A.ptc := by
      change (tryHead sp (optimistic sp _ (eraseFrame Φ) t) (eraseFrame Φ) t i).1.ptc = A.ptc
      rw [tryHead_ptc, optimistic_ptc']
      split <;> rfl
    rw [this]; exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
  | restart => exact absurd rfl hc

/-- The PTC pool's ballots are distinct. -/
def PtcNodup {n : Nat} (A : State n) : Prop := (A.ptc.map Prod.fst).Nodup

theorem ptcNodup_iff {n : Nat} {A : State n} : PtcNodup A ↔ (A.ptc.map Prod.fst).Nodup :=
  Iff.rfl

theorem counts_mono {n : Nat} {α : Type} {P Q : Pool n α} {v : Ballot n α} (h : P.counts v)
    (hs : ∀ x ∈ P, x ∈ Q) : Q.counts v := by
  have hm : ∀ w ∈ P.map Prod.fst, w ∈ Q.map Prod.fst := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact List.mem_map.mpr ⟨x, hs x hx, rfl⟩
  rcases h with h | ⟨a, ha, b, hb, hr⟩
  · exact Or.inl (hm _ h)
  · exact Or.inr ⟨a, hm _ ha, b, hm _ hb, hr⟩

/-- A receipt keeps the PTC ballots distinct, adds only ballots of slot at most the call's, and
leaves a PTC ballot received in its window counted. -/
private theorem receive_more (A : State sp.n) (t : Time) (m : Message sp.n) :
    (PtcNodup A → PtcNodup (receive sp A t m)) ∧
      (∀ x ∈ (receive sp A t m).ptc, x ∉ A.ptc → x.1.slot ≤ sp.slot t) ∧
      (PtcNodup A → ∀ a, m = .ptc a → a.slot ≤ sp.slot t → sp.slot t ≤ a.slot + 1 →
        (receive sp A t m).ptc.counts a) := by
  classical
  cases m with
  | ptc v =>
    change (PtcNodup A → (List.map Prod.fst (A.ptc.receive sp t (fun _ => True) v)).Nodup) ∧
      (∀ x ∈ A.ptc.receive sp t (fun _ => True) v, x ∉ A.ptc → x.1.slot ≤ sp.slot t) ∧
      (PtcNodup A → ∀ a, Message.ptc v = .ptc a → a.slot ≤ sp.slot t →
        sp.slot t ≤ a.slot + 1 → (A.ptc.receive sp t (fun _ => True) v).counts a)
    unfold Pool.receive
    dsimp only
    split_ifs with hc
    · refine ⟨fun hn => ?_, fun x hx hn => ?_, fun _ a ha _ _ => ?_⟩
      · rw [List.map_cons]
        refine List.nodup_cons.mpr ⟨fun hv => hc.2.2.2.1 ?_, hn⟩
        exact List.mem_filter.mpr ⟨hv, by simp⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hc.2.1
        · exact absurd hx hn
      · cases ha
        exact Or.inl (List.mem_cons_self ..)
    · refine ⟨id, fun x hx hn => absurd hx hn, fun hn a ha h1 h2 => ?_⟩
      cases ha
      simp only [true_and, h1, h2, not_and, not_lt] at hc
      by_cases hv : v ∈ (A.ptc.map Prod.fst).filter fun w => w.slot = v.slot ∧ w.signer = v.signer
      · exact Or.inl (List.mem_filter.mp hv).1
      · have hl := hc hv
        set prior := (A.ptc.map Prod.fst).filter fun w => w.slot = v.slot ∧ w.signer = v.signer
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
        exact Or.inr ⟨v₁, hm₁, v₂, hm₂, hne, hp₁.1, hp₂.1, hp₁.2, hp₂.2⟩
  | head _ => exact ⟨id, fun x hx hn => absurd hx hn, fun _ _ h => by cases h⟩
  | bid _ =>
    dsimp only [receive]
    split <;> exact ⟨id, fun x hx hn => absurd hx hn, fun _ _ h => by cases h⟩
  | envelope _ =>
    dsimp only [receive]
    split <;> exact ⟨id, fun x hx hn => absurd hx hn, fun _ _ h => by cases h⟩
  | observation _ =>
    dsimp only [receive]
    split <;> exact ⟨id, fun x hx hn => absurd hx hn, fun _ _ h => by cases h⟩

private theorem tryHead_emits' (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    ∀ em ∈ (tryHead sp A Φ t i).2, ∃ v, em.msg = .head v := by
  classical
  unfold tryHead
  dsimp only
  split
  · exact fun _ he => by cases he
  split
  · exact fun _ he => by cases he
  split
  · exact fun _ he => by cases he
  intro em hem
  obtain rfl := List.mem_singleton.mp hem
  exact ⟨_, rfl⟩

/-- The three facts of `ptc_step_inv` for a call that keeps the pool and emits no PTC ballot. -/
private theorem keep_inv {A R : State sp.n} {E : List (Em sp)} {call : (epbsAC sp).Call}
    {t : Time} (hR : R.ptc = A.ptc) (hE : ∀ em ∈ E, ∃ v, em.msg = .head v)
    (hcall : ∀ a, call ≠ .message (.ptc a)) :
    (PtcNodup A → PtcNodup R) ∧ (∀ x ∈ R.ptc, x ∉ A.ptc → x.1.slot ≤ sp.slot t) ∧
      (PtcNodup A → ∀ a, sp.slot t ≤ a.slot + 1 →
        (call = .message (.ptc a) ∧ a.slot ≤ sp.slot t ∨ ∃ em ∈ E, em.msg = .ptc a) →
        R.ptc.counts a) := by
  refine ⟨fun h => by unfold PtcNodup; rw [hR]; exact h, fun x hx hn => absurd (hR ▸ hx) hn,
    fun _ a _ h => ?_⟩
  rcases h with ⟨h, -⟩ | ⟨em, hem, hm⟩
  · exact absurd h (hcall a)
  · obtain ⟨v, hv⟩ := hE em hem
    rw [hv] at hm; cases hm

/-- **A non-restart AC call keeps the PTC ballots distinct, adds only ballots of slot at most its
own, and leaves a PTC ballot it receives in its window, or emits, counted.** -/
theorem ptc_step_inv (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    (PtcNodup A → PtcNodup ((epbsAC sp).step i A Φ t call).1) ∧
      (∀ x ∈ ((epbsAC sp).step i A Φ t call).1.ptc, x ∉ A.ptc → x.1.slot ≤ sp.slot t) ∧
      (PtcNodup A → ∀ a, sp.slot t ≤ a.slot + 1 →
        (call = .message (.ptc a) ∧ a.slot ≤ sp.slot t ∨
          ∃ em ∈ ((epbsAC sp).step i A Φ t call).2, em.msg = .ptc a) →
        ((epbsAC sp).step i A Φ t call).1.ptc.counts a) := by
  classical
  have hE : (eraseState A).ptc = A.ptc := rfl
  cases call with
  | tick =>
    change (PtcNodup A → PtcNodup (tick sp (eraseState A) (eraseFrame Φ) t i).1) ∧
      (∀ x ∈ (tick sp (eraseState A) (eraseFrame Φ) t i).1.ptc, x ∉ A.ptc → _) ∧
      (PtcNodup A → ∀ a, sp.slot t ≤ a.slot + 1 →
        (_ ∨ ∃ em ∈ (tick sp (eraseState A) (eraseFrame Φ) t i).2, em.msg = .ptc a) →
        (tick sp (eraseState A) (eraseFrame Φ) t i).1.ptc.counts a)
    unfold tick
    dsimp only
    split
    · exact keep_inv rfl (fun _ h => by cases h) (fun _ h => by cases h)
    split
    · exact keep_inv (tryHead_ptc _ _ _ _) (tryHead_emits' _ _ _ _) (fun _ h => by cases h)
    split
    · have hU : (if sp.slot t = 0 then eraseState A else
          regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).ptc = A.ptc := by
        split
        · rfl
        · exact regular_ptc' _ _ _ _
      generalize (if sp.slot t = 0 then eraseState A else
        regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at hU ⊢
      split
      · let U' : State sp.n := {U with tallies :=
          (walk sp U (eraseFrame Φ) t false true).1.tallies}
        let b := payloadBallot i (sp.slot t) (walk sp U (eraseFrame Φ) t false true).2.2.head
          U'.holds U'.sampled id
        obtain ⟨h1, h2, h3⟩ := receive_more U' t (.ptc b)
        have hU' : U'.ptc = A.ptc := hU
        refine ⟨fun hn => h1 (by unfold PtcNodup; rw [hU']; exact hn),
          fun x hx hxn => h2 x hx (by rw [hU']; exact hxn), fun hn a ha h => ?_⟩
        rcases h with ⟨h, -⟩ | ⟨em, hem, hm⟩
        · cases h
        · obtain rfl := List.mem_singleton.mp hem
          cases hm
          exact h3 (by unfold PtcNodup; rw [hU']; exact hn) _ rfl le_rfl ha
      · exact keep_inv hU (fun _ h => by cases h) (fun _ h => by cases h)
    · exact keep_inv rfl (fun _ h => by cases h) (fun _ h => by cases h)
  | proposal =>
    have : ((epbsAC sp).step i A Φ t .proposal).1.ptc = A.ptc := by
      change (proposal sp (eraseState A) (eraseFrame Φ) t).1.ptc = A.ptc
      unfold proposal
      dsimp only
      split <;> rfl
    exact keep_inv this (fun _ h => by cases h) (fun _ h => by cases h)
  | toFG => exact keep_inv rfl (fun _ h => by cases h) (fun _ h => by cases h)
  | message m =>
    change (PtcNodup A → PtcNodup (tryHead sp (optimistic sp
      (receive sp (eraseState A) t m) (eraseFrame Φ) t) (eraseFrame Φ) t i).1) ∧
      (∀ x ∈ (tryHead sp (optimistic sp (receive sp (eraseState A) t m)
        (eraseFrame Φ) t) (eraseFrame Φ) t i).1.ptc, x ∉ A.ptc → _) ∧
      (PtcNodup A → ∀ a, sp.slot t ≤ a.slot + 1 → (_ ∨ ∃ em ∈ (tryHead sp (optimistic sp
        (receive sp (eraseState A) t m) (eraseFrame Φ) t) (eraseFrame Φ) t i).2,
          em.msg = .ptc a) → (tryHead sp (optimistic sp (receive sp (eraseState A) t m)
            (eraseFrame Φ) t) (eraseFrame Φ) t i).1.ptc.counts a)
    have hem := tryHead_emits' (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Φ) t)
      (eraseFrame Φ) t i
    unfold PtcNodup
    rw [tryHead_ptc, optimistic_ptc']
    obtain ⟨h1, h2, h3⟩ := receive_more (eraseState A) t m
    refine ⟨h1, fun x hx hxn => h2 x hx (hE ▸ hxn), fun hn a ha h => ?_⟩
    rcases h with ⟨h, hs⟩ | ⟨em, he, hm⟩
    · cases h
      exact h3 hn a rfl hs ha
    · obtain ⟨v, hv⟩ := hem em he
      rw [hv] at hm; cases hm
  | block B =>
    have : ((epbsAC sp).step i A Φ t (.block B)).1.ptc = A.ptc := by
      change (tryHead sp (optimistic sp _ (eraseFrame Φ) t) (eraseFrame Φ) t i).1.ptc = A.ptc
      rw [tryHead_ptc, optimistic_ptc']
      split <;> rfl
    exact keep_inv this (tryHead_emits' _ _ _ _) (fun _ h => by cases h)
  | restart => exact absurd rfl hc

end AC

namespace Family

open AC Model Wire

variable {ep : EpbsParams} {p : Public}

/-- A logged AC call admits the PTC ballot `v`: it emits it, or, not a restart, it holds `v`
after and not before. -/
def PtcAdmit {sp : Goldilocks.AC.ACParams} (v : PtcVote sp.n) (e : LogEntry sp) : Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ ((∃ em ∈ ℓ.emits, em.msg = .ptc v) ∨ (ℓ.call ≠ .restart ∧
    ¬ (∃ u, (v, u) ∈ e.acPre.ptc) ∧ ∃ u, (v, u) ∈ e.acPost.ptc))

theorem ptcAdmit_iff {sp : Goldilocks.AC.ACParams} {v : PtcVote sp.n} {e : LogEntry sp} :
    PtcAdmit v e ↔ ∃ ℓ, e.cut = .ac ℓ ∧ ((∃ em ∈ ℓ.emits, em.msg = .ptc v) ∨
      (ℓ.call ≠ .restart ∧ ¬ (∃ u, (v, u) ∈ e.acPre.ptc) ∧ ∃ u, (v, u) ∈ e.acPost.ptc)) :=
  Iff.rfl

/-- A logged AC call that receives or emits the PTC ballot `a`. -/
def PtcEntry {sp : Goldilocks.AC.ACParams} (a : PtcVote sp.n) (e : LogEntry sp) : Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ (ℓ.call = .message (.ptc a) ∨ ∃ em ∈ ℓ.emits, em.msg = .ptc a)

theorem ptcEntry_iff {sp : Goldilocks.AC.ACParams} {a : PtcVote sp.n} {e : LogEntry sp} :
    PtcEntry a e ↔
      ∃ ℓ, e.cut = .ac ℓ ∧ (ℓ.call = .message (.ptc a) ∨ ∃ em ∈ ℓ.emits, em.msg = .ptc a) :=
  Iff.rfl

/-- The node's clock is in `[0, t]`. -/
def TimeOk (t : Time) (L : Local ep p) : Prop := 0 ≤ L.time ∧ L.time ≤ t

theorem timeOk_iff {t : Time} {L : Local ep p} : TimeOk t L ↔ 0 ≤ L.time ∧ L.time ≤ t := Iff.rfl

/-- Every PTC entry has a stamp from time `0` on, and a slot at most its stamp's. -/
def PtcSlotOk (L : Local ep p) : Prop :=
  ∀ x ∈ L.node.ac.ptc, 0 ≤ x.2 ∧ x.1.slot ≤ (params L).slot x.2

theorem ptcSlotOk_iff {L : Local ep p} :
    PtcSlotOk L ↔ ∀ x ∈ L.node.ac.ptc, 0 ≤ x.2 ∧ x.1.slot ≤ (params L).slot x.2 := Iff.rfl

/-- **PTC pool frame** up to time `t`: from `L` to `U` with log `log`, the PTC pool grows, every
new entry is admitted by a logged call, the clock stays in `[0, t]`, the entries keep their slot
bound and stay distinct, and every logged receipt or emission of a ballot whose slot window
contains `t` leaves it counted. -/
structure PtcFrame (t : Time) (L U : Local ep p) (log : List (LogEntry (params L))) : Prop where
  pgrow : ∀ x ∈ L.node.ac.ptc, x ∈ U.node.ac.ptc
  padmit : ∀ x ∈ U.node.ac.ptc, x ∉ L.node.ac.ptc → ∃ e ∈ log, PtcAdmit x.1 e
  ppost : ∀ e ∈ log, ∀ x ∈ e.acPost.ptc, x ∈ U.node.ac.ptc
  pbound : TimeOk t L → TimeOk t U
  pslot : TimeOk t L → PtcSlotOk L → PtcSlotOk U
  pnodup : PtcNodup L.node.ac → PtcNodup U.node.ac
  phit : TimeOk t L → PtcNodup L.node.ac → ∀ a : PtcVote p.n, (params L).slot t ≤ a.slot + 1 →
    ∀ e ∈ log, PtcEntry a e → U.node.ac.ptc.counts a

/-- The entries of a handler result whose AC state keeps the PTC pool post no new PTC entry. -/
theorem entries_post {L : Local ep p} {origin : Origin p.n}
    {r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))}
    (hU : r.1.ac.ptc = L.node.ac.ptc) :
    ∀ e ∈ CallLog.entries L origin r, ∀ x ∈ e.acPost.ptc, x ∈ L.node.ac.ptc := by
  intro e he x hx
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp he
  cases c with
  | fg _ => exact hx
  | ac _ => exact hU ▸ hx

/-- The entries of a handler result whose AC cuts neither receive a message nor emit log no PTC
receipt or emission. -/
theorem entries_noEntry {L : Local ep p} {origin : Origin p.n}
    {r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))}
    (h : ∀ ℓ, Goldilocks.Cut.ac ℓ ∈ r.2 → (∀ m, ℓ.call ≠ .message m) ∧ ℓ.emits = []) :
    ∀ e ∈ CallLog.entries L origin r, ∀ a, ¬ PtcEntry a e := by
  intro e he a ⟨ℓ, hℓ, hc⟩
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
  change c = _ at hℓ
  subst hℓ
  obtain ⟨h1, h2⟩ := h ℓ hcm
  rcases hc with hc | ⟨em, hem, -⟩
  · exact h1 _ hc
  · rw [h2] at hem; cases hem

/-- A change that keeps the PTC pool, with a clock bound, is a frame with any log posting no new
PTC entry and logging no PTC receipt or emission. -/
theorem PtcFrame.keep {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))}
    (h : U.node.ac.ptc = L.node.ac.ptc) (hb : TimeOk t L → TimeOk t U)
    (hlog : ∀ e ∈ log, ∀ x ∈ e.acPost.ptc, x ∈ L.node.ac.ptc)
    (hno : ∀ e ∈ log, ∀ a, ¬ PtcEntry a e) : PtcFrame t L U log :=
  ⟨fun _ hx => h ▸ hx, fun _ hx hn => absurd (h ▸ hx) hn, fun e he x hx => h ▸ hlog e he x hx,
    hb, fun _ hs x hx => hs x (h ▸ hx), fun hn => by unfold PtcNodup; rw [h]; exact hn,
    fun _ _ a _ e he hE => absurd hE (hno e he a)⟩

/-- A change that keeps the PTC pool and the clock. -/
theorem PtcFrame.of_eq {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))}
    (h : U.node.ac.ptc = L.node.ac.ptc) (htime : U.time = L.time := by rfl)
    (hlog : ∀ e ∈ log, ∀ x ∈ e.acPost.ptc, x ∈ L.node.ac.ptc := by
      first
      | exact entries_post rfl
      | exact entries_post ‹_›
      | (intro e he; cases he; done))
    (hno : ∀ e ∈ log, ∀ a, ¬ PtcEntry a e := by
      first
      | (intro e he; cases he; done)
      | exact entries_noEntry (by simp)) : PtcFrame t L U log :=
  PtcFrame.keep h (fun hb => by unfold TimeOk; rw [htime]; exact hb) hlog hno

theorem PtcFrame.append {t : Time} {L U W : Local ep p} {pre : List (LogEntry (params L))}
    {post : List (LogEntry (params U))} (h : PtcFrame t L U pre) (k : PtcFrame t U W post) :
    PtcFrame t L W (pre ++ post) := by
  refine ⟨fun x hx => k.pgrow x (h.pgrow x hx), fun x hx hn => ?_, fun e he x hx => ?_,
    fun hb => k.pbound (h.pbound hb), fun hb hs => k.pslot (h.pbound hb) (h.pslot hb hs),
    fun hn => k.pnodup (h.pnodup hn), fun hb hn a ha e he hE => ?_⟩
  · by_cases hU : x ∈ U.node.ac.ptc
    · obtain ⟨e, he, hE⟩ := h.padmit x hU hn
      exact ⟨e, List.mem_append_left _ he, hE⟩
    · obtain ⟨e, he, hE⟩ := k.padmit x hx hU
      exact ⟨e, List.mem_append_right _ he, hE⟩
  · rcases List.mem_append.mp he with he | he
    · exact k.pgrow x (h.ppost e he x hx)
    · exact k.ppost e he x hx
  · rcases List.mem_append.mp he with he | he
    · exact counts_mono (h.phit hb hn a ha e he hE) k.pgrow
    · exact k.phit (h.pbound hb) (h.pnodup hn) a ha e he hE

theorem PtcFrame.congr {t : Time} {L U U' : Local ep p} {log : List (LogEntry (params L))}
    (h : PtcFrame t L U log) (hn : U'.node = U.node) (ht : U'.time = U.time := by rfl) :
    PtcFrame t L U' log :=
  ⟨fun x hx => hn ▸ h.pgrow x hx, fun x hx hxn => h.padmit x (hn ▸ hx) hxn,
    fun e he x hx => hn ▸ h.ppost e he x hx,
    fun hb => by unfold TimeOk; rw [ht]; exact h.pbound hb,
    fun hb hs x hx => h.pslot hb hs x (hn ▸ hx),
    fun hnd => by unfold PtcNodup; rw [hn]; exact h.pnodup hnd,
    fun hb hnd a ha e he hE => by rw [hn]; exact h.phit hb hnd a ha e he hE⟩

theorem PtcFrame.pre {t : Time} {L M U : Local ep p} (hh : M.node.ac.ptc = L.node.ac.ptc)
    (ht : M.time = L.time) {log : List (LogEntry (params M))} (k : PtcFrame t M U log) :
    PtcFrame t L U log := by
  have hb : TimeOk t L → TimeOk t M := fun hb => by unfold TimeOk; rw [ht]; exact hb
  have hn : PtcNodup L.node.ac → PtcNodup M.node.ac := fun hn => by
    unfold PtcNodup; rw [hh]; exact hn
  exact ⟨fun x hx => k.pgrow x (hh ▸ hx), fun x hx hn => k.padmit x hx (hh ▸ hn), k.ppost,
    fun h => k.pbound (hb h), fun h hs => k.pslot (hb h) (fun x hx => hs x (hh ▸ hx)),
    fun h => k.pnodup (hn h), fun h h' a ha e he hE => k.phit (hb h) (hn h') a ha e he hE⟩

/-- An AC call other than a restart, at a clock in `[0, t]`, after FG cuts `cs`. -/
theorem PtcFrame.acCall {t : Time} (L : Local ep p) (origin : Origin p.n)
    (nd : Goldilocks.NodeState (epbsAC (params L))) (hnd : nd.ac = L.node.ac) (τ : Time)
    (hτ : 0 ≤ L.time → L.time ≤ t → 0 ≤ τ ∧ τ ≤ t)
    (c : (epbsAC (params L)).Call) (hc : c ≠ .restart)
    (hwin : ∀ a, c = .message (.ptc a) → a.slot ≤ (params L).slot τ)
    (cs : List (Goldilocks.Cut (epbsAC (params L)))) (hcs : ∀ x ∈ cs, ∀ ℓ, x ≠ .ac ℓ) :
    PtcFrame t L (transition L ((Goldilocks.Node.acCall L.key nd τ c).1,
      cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2]))
      (CallLog.entries L origin ((Goldilocks.Node.acCall L.key nd τ c).1,
        cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2])) := by
  obtain ⟨hg, hn⟩ := ptc_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
  obtain ⟨hi1, hi2, hi3⟩ :=
    ptc_step_inv (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
  rw [hnd] at hg hn hi1 hi2 hi3
  have hac : (transition L ((Goldilocks.Node.acCall L.key nd τ c).1,
      cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2])).node.ac =
      ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) τ c).1 := rfl
  rw [hnd] at hac
  have hmem : (⟨origin, (Goldilocks.Node.acCall L.key nd τ c).2, L.node.ac,
      ((Goldilocks.Node.acCall L.key nd τ c).1).ac⟩ : LogEntry (params L)) ∈
      CallLog.entries L origin ((Goldilocks.Node.acCall L.key nd τ c).1,
        cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2]) := by
    simp only [CallLog.entries, List.map_append, List.map_cons, List.map_nil]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  refine ⟨fun x hx => hac ▸ hg x hx, fun x hx hxL => ?_, fun e he x hx => ?_, fun hb => hb,
    fun hb hs x hx => ?_, fun hnd' => ?_, fun hb hnd' a ha e he hE => ?_⟩
  · have hx0 := hx
    rw [hac] at hx
    obtain ⟨-, hnu, hcase⟩ := hn x hx hxL
    refine ⟨_, hmem, _, rfl, ?_⟩
    rcases hcase with hcall | ⟨em, hem, hm⟩
    · exact Or.inr ⟨hc, hnu, x.2, hx0⟩
    · refine Or.inl ⟨em, ?_, hm⟩
      change em ∈ ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) τ c).2
      rw [hnd]; exact hem
  · simp only [CallLog.entries, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨y, -, rfl⟩ := List.mem_map.mp he
      cases y with
      | fg _ => exact hac ▸ hg x hx
      | ac _ => exact hx
    · exact hx
  · rw [hac] at hx
    by_cases hxL : x ∈ L.node.ac.ptc
    · exact hs x hxL
    · obtain ⟨hx2, -, -⟩ := hn x hx hxL
      rw [hx2]
      exact ⟨(hτ hb.1 hb.2).1, hx2 ▸ hi2 x hx hxL⟩
  · unfold PtcNodup; rw [hac]; exact hi1 hnd'
  · simp only [CallLog.entries, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at he
    obtain ⟨ℓ, hℓ, hcall⟩ := hE
    rcases he with he | he
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact absurd hℓ (hcs x hx ℓ)
    subst he
    simp only [Goldilocks.Node.acCall, Goldilocks.Cut.ac.injEq] at hℓ
    subst hℓ
    obtain ⟨hτ0, hτt⟩ := hτ hb.1 hb.2
    have hslot : (params L).slot τ ≤ (params L).slot t :=
      ProtocolBlocks.slot_mono (params L) hτ0 hτt
    rw [hac]
    refine hi3 hnd' a (hslot.trans ha) ?_
    rcases hcall with hcall | ⟨em, hem, hm⟩
    · change c = _ at hcall
      exact Or.inl ⟨hcall, hwin a hcall⟩
    · change em ∈ ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) τ c).2 at hem
      rw [hnd] at hem
      exact Or.inr ⟨em, hem, hm⟩

private theorem PtcFrame.onBlock {t : Time} (L : Local ep p) (origin : Origin p.n)
    (B : Beacon p.n) :
    PtcFrame t L (transition L (Goldilocks.Node.onBlock L.key L.node L.time B))
      (CallLog.entries L origin (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  unfold Goldilocks.Node.onBlock
  split
  · exact PtcFrame.of_eq rfl
  split
  · exact PtcFrame.of_eq rfl
  · rename_i fg' _
    exact PtcFrame.acCall L origin {L.node with fg := fg'} rfl L.time (fun h0 ht => ⟨h0, ht⟩)
      (.block B) (by intro h; cases h) (fun a h => by cases h) [.fg (.block B true)] (by simp)

private theorem PtcFrame.onMessage {t : Time} (L : Local ep p) (origin : Origin p.n)
    (m : Message p.n) (hwin : ∀ a, m = .ptc a → a.slot ≤ (params L).slot L.time) :
    PtcFrame t L (transition L (Goldilocks.Node.onMessage L.key L.node L.time m))
      (CallLog.entries L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) :=
  PtcFrame.acCall L origin L.node rfl L.time (fun h0 ht => ⟨h0, ht⟩) (.message m)
    (by intro h; cases h) (fun a h => hwin a (by cases h; rfl)) [] (by simp)

private theorem PtcFrame.ingest {t : Time} (L : Local ep p) (o : Object p.n) (ds)
    (origin : Origin p.n) :
    PtcFrame t L (CallLog.ingestLog L o ds origin).1 (CallLog.ingestLog L o ds origin).2 := by
  classical
  unfold CallLog.ingestLog
  split
  · exact PtcFrame.of_eq rfl
  split
  · exact PtcFrame.of_eq rfl
  split
  · exact PtcFrame.of_eq rfl
  rename_i hfut
  split
  · exact PtcFrame.of_eq rfl
  dsimp only
  split
  · rename_i m hm
    split
    · let M : Local ep p := {L with
        seen := o :: L.seen
        relay := if ∀ x, m ≠ .observation x then o :: L.relay else L.relay}
      refine PtcFrame.pre (L := L) (M := M) rfl rfl
        ((PtcFrame.onMessage M origin m ?_).congr rfl)
      intro a ha
      subst ha
      exact Nat.le_of_not_lt fun hlt => hfut (Or.inr (Or.inl ⟨a, hm, hlt⟩))
    · exact PtcFrame.of_eq rfl
  · split
    · refine PtcFrame.of_eq rfl (hlog := fun e he x hx => ?_)
        (hno := fun e he => ?_)
      · obtain ⟨c, -, rfl⟩ := List.mem_map.mp he
        cases c with
        | fg _ => exact hx
        | ac _ => exact hx
      · exact entries_noEntry (L := {L with seen := o :: L.seen}) (fun ℓ hℓ => by
          simp [Goldilocks.Node.onAttestation] at hℓ) e he
    · exact PtcFrame.of_eq rfl
  · exact PtcFrame.of_eq rfl
  · split <;> try exact PtcFrame.of_eq rfl
    split
    · rename_i i _ _ _ k s digest _ _ _
      let B := i.beacon ep.genesisRoot digest k
      let held := i.header.heads.held.filter fun v => v.slot + 1 = s
      let decl : Nat → Declaration p.n Node := Function.update L.node.ac.declarations B.root
        ⟨held, i.header.heads.support ∩ held⟩
      let M : Local ep p := {L with
        seen := o :: L.seen
        node := {L.node with ac := {L.node.ac with declarations := decl}}}
      have h := PtcFrame.pre (t := t) (L := L) (M := M) rfl rfl
        ((PtcFrame.onBlock M origin B).congr (U' := Family.publish M (some o) _) rfl)
      by_cases hc : (Family.publish M (some o)
          (Goldilocks.Node.onBlock M.key M.node M.time B)).node.fg.blocks
          B.root = some B
      · repeat erw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        exact ⟨h.pgrow, h.padmit, h.ppost, h.pbound, h.pslot, h.pnodup, h.phit⟩
      · repeat erw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        exact h
    · exact PtcFrame.of_eq rfl

private theorem PtcFrame.retry {t : Time} (k : Nat) (L : Local ep p) :
    PtcFrame t L (CallLog.retryLog k L).1 (CallLog.retryLog k L).2 := by
  classical
  induction k generalizing L with
  | zero => exact PtcFrame.of_eq rfl
  | succ k ih =>
    unfold CallLog.retryLog
    split
    · exact PtcFrame.of_eq rfl
    · rename_i e he
      let M := {L with pending := L.pending.erase e}
      let a := CallLog.ingestLog M e.1 e.2 (.retry e.1)
      exact PtcFrame.pre (L := L) (M := M) rfl rfl
        ((PtcFrame.ingest M e.1 e.2 (.retry e.1)).append
          (PtcFrame.pre (L := a.1) (M := Family.release a.1)
            (by rw [(FGProjection.Calls.release_node a.1).1])
            (FGProjection.Calls.release_node a.1).2.2 (ih (Family.release a.1))))

private theorem PtcFrame.fold {t : Time} {α β : Type} (state : β → Local ep p) (b : β)
    (f : β → α → β × List (LogEntry (params (state b))))
    (xs : List α) (hf : ∀ b, ∀ a ∈ xs, PtcFrame t (state b) (state (f b a).1) (f b a).2) :
    PtcFrame t (state b) (state (CallLog.foldLog f b xs).1) (CallLog.foldLog f b xs).2 := by
  let step := fun (u : β × _) a => let v := f u.1 a; (v.1, u.2 ++ v.2)
  suffices ∀ u, PtcFrame t (state b) (state u.1) u.2 →
      PtcFrame t (state b) (state (xs.foldl step u).1) (xs.foldl step u).2 from
    this (b, []) (PtcFrame.of_eq rfl)
  induction xs with
  | nil => intro u hu; exact hu
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih (fun b a ha => hf b a (List.mem_cons_of_mem _ ha)) (step u a)
      (hu.append (hf u.1 a List.mem_cons_self))

private theorem PtcFrame.process {t : Time} (L : Local ep p) (o : Object p.n) (ds)
    (origin : Origin p.n) :
    PtcFrame t L (CallLog.processLog L o ds origin).1 (CallLog.processLog L o ds origin).2 := by
  unfold CallLog.processLog
  let M := Family.noteProposals L o.parts ds
  let f := fun (U : Local ep p) (x : Object p.n) =>
    let a := CallLog.ingestLog U x ds origin
    let b := Family.release a.1
    let c := CallLog.retryLog b.pending.length b
    (c.1, a.2 ++ c.2)
  have hf U x : PtcFrame t U (f U x).1 (f U x).2 := by
    let a := CallLog.ingestLog U x ds origin
    let b := Family.release a.1
    exact (PtcFrame.ingest U x ds origin).append (PtcFrame.pre (L := a.1) (M := b)
      (by rw [(FGProjection.Calls.release_node a.1).1])
            (FGProjection.Calls.release_node a.1).2.2
      (PtcFrame.retry b.pending.length b))
  have h := PtcFrame.fold id M f o.parts.reverse fun U x _ => hf U x
  exact PtcFrame.pre (L := L) (M := M) rfl rfl h

private theorem PtcFrame.recordOwn {t : Time} (L : Local ep p) (o : Object p.n) (ds) (d) :
    PtcFrame t L (CallLog.recordOwnLog L o ds d).1 (CallLog.recordOwnLog L o ds d).2 := by
  classical
  let M := Family.noteProposals L [o] ds
  let a := CallLog.ingestLog M o ds (.own d o true)
  let b := Family.release a.1
  let c := CallLog.retryLog (if L.atTick then 0 else b.pending.length) b
  have h : PtcFrame t L c.1 (a.2 ++ c.2) :=
    PtcFrame.pre (L := L) (M := M) rfl rfl ((PtcFrame.ingest M o ds (.own d o true)).append
      (PtcFrame.pre (L := a.1) (M := b) (by rw [(FGProjection.Calls.release_node a.1).1])
            (FGProjection.Calls.release_node a.1).2.2
        (PtcFrame.retry _ b)))
  unfold CallLog.recordOwnLog
  dsimp only
  split <;> try exact h
  rename_i e _
  by_cases he : e.signer = L.key ∧ authentic o (.envelope e) ∧
      (∃ B u, (B,u) ∈ c.1.node.ac.blocks ∧ e.Binds B id)
  · repeat erw [ite_eq_left_of_eq_true _ _ (eq_true he)]
    let result := Goldilocks.Node.onMessage c.1.key c.1.node c.1.time
      (.observation ⟨e.slot,e.root,e.payload⟩)
    let U := Family.publish c.1 none result
    have hs : PtcFrame t c.1 U (CallLog.entries c.1 (.own d o false) result) :=
      (PtcFrame.acCall c.1 _ c.1.node rfl c.1.time (fun h0 ht => ⟨h0, ht⟩) _
        (by intro h; cases h) (fun a h => by cases h) [] (by simp)).congr rfl
    exact (h.append hs).append (PtcFrame.retry _ U)
  · repeat erw [ite_eq_right_of_eq_false _ _ (eq_false he)]
    exact h

private theorem proposal_ptc {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) : (AC.proposal sp (eraseState A) Φ t).1.ptc = A.ptc := by
  unfold AC.proposal
  dsimp only
  split <;> rfl

private theorem PtcFrame.act {t : Time} (L : Local ep p) (d : Duty)
    (hd : ∀ u, d = .receive u ∨ d = .tick u → 0 ≤ u ∧ u ≤ t) :
    PtcFrame t L (CallLog.actLog L d).1.1 (CallLog.actLog L d).2 := by
  classical
  cases d with
  | retry =>
    have h := PtcFrame.retry (t := t) L.pending.length L
    exact ⟨h.pgrow, h.padmit, h.ppost, h.pbound, h.pslot, h.pnodup, h.phit⟩
  | receive u =>
    obtain ⟨hu0, hut⟩ := hd u (Or.inl rfl)
    let M := {L with time := u, inbox := []}
    let f := fun (U : Local ep p) (x : Object p.n × List (Item p.n × Nat)) =>
      CallLog.processLog U x.1 x.2 (.duty (.receive u))
    have h := PtcFrame.fold (t := t) id M f L.inbox fun U x _ => PtcFrame.process U x.1 x.2 _
    have h0 : PtcFrame t L M [] :=
      PtcFrame.keep rfl (fun _ => ⟨hu0, hut⟩) (fun e he => by cases he) (fun e he => by cases he)
    have h1 := h0.append h
    exact ⟨h1.pgrow, h1.padmit, h1.ppost, h1.pbound, h1.pslot, h1.pnodup, h1.phit⟩
  | tick u =>
    obtain ⟨hu0, hut⟩ := hd u (Or.inr rfl)
    have h := PtcFrame.acCall (t := t) L (.duty (.tick u)) L.node rfl u (fun _ _ => ⟨hu0, hut⟩)
      .tick (by intro h; cases h) (fun a h => by cases h) [] (by simp)
    exact ⟨h.pgrow, h.padmit, h.ppost, h.pbound, h.pslot, h.pnodup, h.phit⟩
  | propose s =>
    unfold CallLog.actLog
    dsimp only
    have hno : ∀ e ∈ CallLog.entries L (.duty (.propose s))
        ((Goldilocks.Node.acProposal L.node L.time).1,
          [(Goldilocks.Node.acProposal L.node L.time).2.1]), ∀ a, ¬ PtcEntry a e :=
      entries_noEntry fun ℓ hℓ => by
        simp only [Goldilocks.Node.acProposal, List.mem_singleton,
          Goldilocks.Cut.ac.injEq] at hℓ
        subst hℓ
        exact ⟨fun m h => by simp at h, rfl⟩
    split <;> exact PtcFrame.of_eq (proposal_ptc _ _ _)
      (hlog := entries_post (proposal_ptc _ _ _)) (hno := hno)
  | offer s =>
    simp only [CallLog.actLog, Family.act]
    split <;> exact PtcFrame.of_eq rfl
  | release =>
    refine PtcFrame.of_eq ?_ (htime := (FGProjection.Calls.release_node L).2.2)
    change (Family.release L).node.ac.ptc = L.node.ac.ptc
    rw [(FGProjection.Calls.release_node L).1]
  | attest =>
    unfold CallLog.actLog
    by_cases hp : ¬ (params L).toParams.IsPublic L.time
    · repeat erw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
      exact PtcFrame.of_eq rfl
    · repeat erw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
      dsimp only
      have hno : ∀ e ∈ CallLog.entries L (.duty .attest)
          ((Goldilocks.Node.acToFG L.node L.time).1,
            [(Goldilocks.Node.acToFG L.node L.time).2.1]), ∀ a, ¬ PtcEntry a e :=
        entries_noEntry fun ℓ hℓ => by
          simp only [Goldilocks.Node.acToFG, List.mem_singleton,
            Goldilocks.Cut.ac.injEq] at hℓ
          subst hℓ
          exact ⟨fun m h => by simp at h, rfl⟩
      split
      · exact PtcFrame.of_eq rfl (hno := hno)
      · split <;> refine PtcFrame.of_eq rfl (hlog := fun e he => ?_) (hno := fun e he => ?_) <;>
          rcases List.mem_append.mp he with he | he
        all_goals first
          | exact entries_post rfl e he
          | exact hno e he
          | (obtain rfl := List.mem_singleton.mp he; exact fun x hx => hx)
          | (obtain rfl := List.mem_singleton.mp he; exact fun a ⟨ℓ, hℓ, _⟩ => by cases hℓ)

section Engine

variable {W : Type} [Fintype W] {E : Env W} (ρ : Model.Run (epbsFamily ep) E)

private theorem PtcFrame.releaseAll {t : Time} (y : W) (d) (nd : CallLog.EngineNode ep E) (cs) :
    PtcFrame t nd.st (CallLog.releaseAllLog ρ y d nd cs).1.1.st
      (CallLog.releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact PtcFrame.of_eq rfl
  | cons c cs ih =>
    unfold CallLog.releaseAllLog
    dsimp only
    split
    · let a := CallLog.recordOwnLog nd.st c (digests (P := protoOf (epbsFamily ep) E) ρ.hash c) d
      exact (PtcFrame.recordOwn nd.st c _ d).append (ih ⟨a.1, nd.seen ++ [c]⟩)
    · exact ih nd

/-- A duty step's PTC frame, its tick or receipt time in `[0, t]`. -/
theorem PtcFrame.dutyStep {t : Time} (y : W) (nd : CallLog.EngineNode ep E) (d : Duty)
    (hd : ∀ u, d = .receive u ∨ d = .tick u → 0 ≤ u ∧ u ≤ t) :
    PtcFrame t nd.st (CallLog.dutyStepLog ρ y nd d).1.1.st (CallLog.dutyStepLog ρ y nd d).2 := by
  unfold CallLog.dutyStepLog
  dsimp only
  split
  · let a := CallLog.actLog nd.st d
    exact (PtcFrame.act nd.st d hd).append
      (PtcFrame.releaseAll ρ y (some d) ⟨a.1.1, nd.seen⟩ (ρ.signedCandidate y d a.1.2))
  · exact PtcFrame.of_eq rfl

private theorem PtcFrame.runDuties {t : Time} (y : W) (nd : CallLog.EngineNode ep E)
    (ds : List Duty) (hds : ∀ d ∈ ds, ∀ u, d = .receive u ∨ d = .tick u → 0 ≤ u ∧ u ≤ t) :
    PtcFrame t nd.st (CallLog.runDutiesLog ρ y nd ds).1.1.st
      (CallLog.runDutiesLog ρ y nd ds).2 := by
  unfold CallLog.runDutiesLog
  let f (u : CallLog.EngineNode ep E × List (protoOf (epbsFamily ep) E).Object) d :=
    let a := CallLog.dutyStepLog ρ y u.1 d
    ((a.1.1, u.2 ++ a.1.2), a.2)
  exact PtcFrame.fold (fun u => u.1.st) (nd, []) f ds
    (fun u d hd => PtcFrame.dutyStep ρ y u.1 d (hds d hd))

/-- The tick and delivery duties at `t` carry no other time. -/
private theorem duty_time' {t : Time} {d : Duty}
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

/-- **A tick event's PTC frame.** -/
theorem PtcFrame.tick {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E) :
    PtcFrame t nd.st (CallLog.tickLog ρ nd y t).1.1.st (CallLog.tickLog ρ nd y t).2 := by
  unfold CallLog.tickLog
  dsimp only
  let P := protoOf (epbsFamily ep) E
  let start : CallLog.EngineNode ep E := ⟨P.clock nd.st t (mempool ρ.inbox y t), nd.seen⟩
  have h0 : PtcFrame t nd.st start.st [] :=
    PtcFrame.keep rfl (fun _ => ⟨ht, le_rfl⟩) (fun e he => by cases he) (fun e he => by cases he)
  split
  · let a := CallLog.runDutiesLog ρ y start (P.duties t)
    have hrun := PtcFrame.runDuties ρ y start (P.duties t) fun d hd u hu => by
      obtain rfl := duty_time' (Or.inl hd) hu; exact ⟨ht, le_rfl⟩
    exact (h0.append hrun).append
      (PtcFrame.releaseAll ρ y none a.1.1 (gossipCandidates P a.1.1.st t))
  · exact h0

/-- **A delivery event's PTC frame.** -/
theorem PtcFrame.deliver {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E)
    (o : (protoOf (epbsFamily ep) E).Object) :
    PtcFrame t nd.st (CallLog.deliverLog ρ nd y o t).1.1.st (CallLog.deliverLog ρ nd y o t).2 := by
  let P := protoOf (epbsFamily ep) E
  let start : CallLog.EngineNode ep E := ⟨P.process nd.st o (digests ρ.hash o), nd.seen ++ [o]⟩
  let a := CallLog.runDutiesLog ρ y start (P.deliverDuties t)
  have hrun := PtcFrame.runDuties ρ y start (P.deliverDuties t) fun d hd u hu => by
    obtain rfl := duty_time' (Or.inr hd) hu; exact ⟨ht, le_rfl⟩
  exact PtcFrame.pre (L := nd.st) (M := start.st) rfl rfl (hrun.append
    (PtcFrame.releaseAll ρ y none a.1.1 (gossipCandidates P a.1.1.st t)))

end Engine

end Family

end Consensus.EpbsGoldilocks

end
