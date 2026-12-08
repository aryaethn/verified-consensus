module
public import ConsensusLean.Proofs.RegimesRealizable.Selection

public section

/-! # Witness selections around a given fault index

The stock witnesses move the faulty validator to an index of their choice. A witness whose fault
index `z` is given instead (a light slot of a stake table) keeps `z` and chooses the rest around
it: the participation committee `placedCommittee` (a fixed set as it is, a sized set avoiding `z`
whenever the size leaves room), and the selection `placeSel`, in which an honest index `q`
proposes every slot outside a chosen set of bad slots, where `z` proposes. -/

namespace Consensus.Shape

open Blocks
open Consensus.Model (SelSpec pubOf protoOf)

variable {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]

/-- An admissible key set for a specification that avoids index `z` unless the specification
forces it: the fixed set, or the keys `1, …, m` with `0` and `z` exchanged. -/
def placeKeys {N : Nat} (z : Fin N) : SelSpec N → Finset (Fin N)
  | .fixed T => T
  | .sized m => (extremalKeys (.sized m)).map (Equiv.swap ⟨0, z.pos⟩ z).toEmbedding

theorem placeKeys_admits {N : Nat} (z : Fin N) (s : SelSpec N) : s.Admits (placeKeys z s) := by
  cases s with
  | fixed T => rfl
  | sized m =>
    change (Finset.map _ (extremalKeys (.sized m))).card = min m N
    rw [Finset.card_map]
    exact extremalKeys_admits (.sized m)

/-- A placed key set is nonempty, and it avoids `z` or has at least three keys, when a fixed set
does so and a sized set asks for at least one key. -/
theorem placeKeys_fit {N : Nat} (hN : 3 ≤ N) (z : Fin N) (s : SelSpec N)
    (hfix : ∀ T, s = .fixed T → T.Nonempty ∧ (z ∉ T ∨ 3 ≤ T.card))
    (hsz : ∀ m, s = .sized m → 1 ≤ m) :
    (placeKeys z s).Nonempty ∧ (z ∉ placeKeys z s ∨ 3 ≤ (placeKeys z s).card) := by
  cases s with
  | fixed T => exact hfix T rfl
  | sized m =>
    have hm := hsz m rfl
    have hcard : (placeKeys z (.sized m)).card = min m N := placeKeys_admits z (.sized m)
    refine ⟨Finset.card_pos.mp (by omega), ?_⟩
    by_cases hmN : m < N
    · left
      intro hz
      obtain ⟨k, hk, hke⟩ := Finset.mem_map.mp hz
      have hk0 : k = ⟨0, z.pos⟩ := by
        simpa only [Equiv.toEmbedding_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
          using hke
      rw [extremalKeys_sized, ite_eq_left hmN, hk0] at hk
      simp at hk
    · right; omega

/-- Send three distinct indices to three distinct targets. -/
theorem exists_perm_triple {N : Nat} (hN : 3 ≤ N) {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ∃ e : Equiv.Perm (Fin N), e ⟨0, by omega⟩ = a ∧ e ⟨1, by omega⟩ = b ∧ e ⟨2, by omega⟩ = c := by
  obtain ⟨e, he0, he1⟩ := exists_perm_pair (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
    (by simp) a b hab
  have hd0 : e ⟨2, by omega⟩ ≠ a := fun h => by
    have := e.injective (h.trans he0.symm); simp at this
  have hd1 : e ⟨2, by omega⟩ ≠ b := fun h => by
    have := e.injective (h.trans he1.symm); simp at this
  refine ⟨e.trans (Equiv.swap (e ⟨2, by omega⟩) c), ?_, ?_, ?_⟩
  · simp only [Equiv.trans_apply, he0]
    exact Equiv.swap_apply_of_ne_of_ne hd0.symm hac
  · simp only [Equiv.trans_apply, he1]
    exact Equiv.swap_apply_of_ne_of_ne hd1.symm hbc
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]

variable (F : ChainShapeFamily O Info) {V : Type} [Fintype V]

/-- The participation committee around `z`: every key without a participation kind, else the
placed keys of the participation kind's specification. -/
def placedCommittee (E : Env V) (z : Fin (Fintype.card V)) : Finset (Fin (Fintype.card V)) :=
  (F (pubOf E)).skel.participationKind.elim Finset.univ
    fun k => placeKeys z ((F (pubOf E)).skel.kindSel k)

/-- The placed committee depends only on the delays, not on the awake profile. -/
theorem placedCommittee_awake {Δ ΔF : Time} (hΔ : 0 < Δ) (hΔF : 0 < ΔF)
    (awake awake' : V → Time → Bool) (z : Fin (Fintype.card V)) :
    placedCommittee F ⟨Δ, hΔ, ΔF, hΔF, awake⟩ z = placedCommittee F ⟨Δ, hΔ, ΔF, hΔF, awake'⟩ z := by
  unfold placedCommittee
  rfl

/-- The placed committee is nonempty, and it avoids `z` or has at least three keys, when every
fixed participation set does so and every sized one asks for at least one key. -/
theorem placedCommittee_fit (E : Env V) (hn : 3 ≤ Fintype.card V) (z : Fin (Fintype.card V))
    (hfix : ∀ k T, (F (pubOf E)).skel.participationKind = some k →
      (F (pubOf E)).skel.kindSel k = .fixed T → T.Nonempty ∧ (z ∉ T ∨ 3 ≤ T.card))
    (hsz : ∀ k m, (F (pubOf E)).skel.participationKind = some k →
      (F (pubOf E)).skel.kindSel k = .sized m → 1 ≤ m) :
    (placedCommittee F E z).Nonempty ∧
      (z ∉ placedCommittee F E z ∨ 3 ≤ (placedCommittee F E z).card) := by
  unfold placedCommittee
  cases hk : (F (pubOf E)).skel.participationKind with
  | none =>
    refine ⟨Finset.univ_nonempty_iff.mpr ⟨z⟩, Or.inr ?_⟩
    change 3 ≤ (Finset.univ : Finset (Fin (Fintype.card V))).card
    rw [Finset.card_univ, Fintype.card_fin]; exact hn
  | some k =>
    exact placeKeys_fit hn z _ (fun T h => hfix k T hk h) (fun m h => hsz k m hk h)

/-- The placed selection: index `z` proposes at the slots with `bad s`, index `q` at every other
slot, the participation kind selects `placedCommittee` at every slot, and every other role is
selected as by `extremalSel`. -/
def placeSel (E : Env V) (bad : Slot → Bool) (z q : Fin (Fintype.card V)) :
    (protoOf (compiled F) E).Role → Finset (Fin (Fintype.card V)) :=
  fun r => match r with
    | .proposer s => if bad s then {z} else {q}
    | .duty _ k => if (F (pubOf E)).skel.participationKind = some k then placedCommittee F E z
        else extremalSel F E r
    | .poll => extremalSel F E r

theorem placeSel_proposer (E : Env V) (bad : Slot → Bool) (z q : Fin (Fintype.card V))
    (s : Slot) :
    placeSel F E bad z q (ShapeRole.proposer s : ShapeRole (F (pubOf E)).skel.Kind) =
      if bad s then {z} else {q} := by rfl

/-- With one proposer per slot, the placed selection is admissible. -/
theorem placeSel_admits (E : Env V) (bad : Slot → Bool) (z q : Fin (Fintype.card V))
    (hF : ∀ s, (F (pubOf E)).skel.proposerSel s = .sized 1) :
    (protoOf (compiled F) E).SelAdmits (placeSel F E bad z q) := by
  intro r
  cases r with
  | proposer s =>
    change SelSpec.Admits ((F (pubOf E)).skel.proposerSel s) (if bad s then {z} else {q})
    rw [hF]
    change (if bad s then {z} else {q} : Finset (Fin (Fintype.card V))).card =
      min 1 (Fintype.card V)
    have := z.pos
    split_ifs <;> rw [Finset.card_singleton] <;> omega
  | poll => exact extremalSel_admits F E .poll
  | duty s k =>
    change ((F (pubOf E)).skel.kindSel k).Admits
      (if (F (pubOf E)).skel.participationKind = some k then placedCommittee F E z
        else extremalSel F E (.duty s k))
    split_ifs with hk
    · unfold placedCommittee
      rw [hk]
      exact placeKeys_admits z _
    · exact extremalSel_admits F E (.duty s k)

/-- Under the placed selection every selected committee is the placed committee. -/
theorem placeSel_selected [DecidableEq V] (E : Env V) (bad : Slot → Bool)
    (z q : Fin (Fintype.card V)) (key : Fin (Fintype.card V) ≃ V) (t : Time) :
    (shapeProgress F V).selected E (key, placeSel F E bad z q) t =
      (placedCommittee F E z).map key.toEmbedding := by
  unfold placedCommittee
  cases hk : (F (pubOf E)).skel.participationKind with
  | none => simp [shapeProgress, Model.sysExternal, protoOf, compiled, compile, hk]
  | some k => simp [shapeProgress, Model.sysExternal, protoOf, compiled, compile, placeSel,
      placedCommittee, hk]

/-- A recurrence holds under the placed selection when the proposer `q` is always ready and
honest and the bad slots are none, or the periodic bad slots of a recurrence with slack. -/
theorem placeSel_holds [DecidableEq V] (p : EnvPoint V) (key : Fin (Fintype.card V) ≃ V)
    (ρ : Recurrence) (bad : Slot → Bool) (z q : Fin (Fintype.card V))
    (hbad : bad = (fun _ => false) ∨ ρ.BadSlotSlack ∧
      bad = fun s => decide (s % (ρ.pattern.span + 2) = ρ.pattern.span + 1))
    (hq : ∀ c t h, p.Ready c (key q) t ∧ p.HonestAt (key q) (p.lookAhead h t))
    (c s e : Time) :
    shapeHolds F (.recur ρ) c s e p (key, placeSel F p.env bad z q) := by
  have hgood : ∀ sl c t h, bad sl = false →
      HonestReadyIn p key (fun s => placeSel F p.env bad z q (ShapeRole.proposer s)) sl c t h := by
    intro sl c t h hsl
    have he : placeSel F p.env bad z q (ShapeRole.proposer sl) = {q} := by
      rw [placeSel_proposer, hsl]; rfl
    unfold HonestReadyIn
    dsimp only
    rw [he]
    exact ⟨Finset.singleton_nonempty q, fun k hk => Finset.mem_singleton.mp hk ▸ hq c t h⟩
  rcases hbad with rfl | ⟨hρ, rfl⟩
  · exact patternRecurrence_of_all fun sl j _ => hgood _ _ _ _ rfl
  · exact patternRecurrence_of_periodic hρ fun sl j hsl hj =>
      hgood _ _ _ _ (decide_eq_false (Recurrence.pattern_good hsl hj))

/-- Under the placed selection with the periodic bad slots of a recurrence with slack, every
progress window holds a slot proposed by the faulty index `z`. -/
theorem placeSel_badProposerEvery (K : Contract ProgressReq) (cap : Capability)
    (i : K.Idx) {ρ : Recurrence} (hreq : K.progress cap i = .recur ρ) (hρ : ρ.BadSlotSlack)
    {E : Env V} (rho : Model.Run (compiled F) E) (z q : Fin (Fintype.card V))
    (hs : rho.sel = placeSel F E
      (fun s => decide (s % (ρ.pattern.span + 2) = ρ.pattern.span + 1)) z q)
    (hz : rho.key z ∈ rho.faultyAt 0) :
    BadProposerEvery F K cap i rho := by
  unfold BadProposerEvery
  rw [hreq]
  intro a
  obtain ⟨s, h1, h2, h3⟩ := Recurrence.exists_bad_slot hρ a
  have hb : rho.sel (ShapeRole.proposer s) = {z} := by
    rw [hs, placeSel_proposer, decide_eq_true h3]; rfl
  refine ⟨s, h1, h2, ?_, ?_⟩
  · rw [hb]; exact Finset.singleton_nonempty z
  · rw [hb]
    intro k hk
    rw [Finset.mem_singleton.mp hk]
    exact hz

end Consensus.Shape

end
