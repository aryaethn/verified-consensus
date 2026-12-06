module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk

/-! # An honest next-slot HEAD vote stays on the candidate's line

The cut-down A1.1 step of G4(b): a voter of a later slot whose merged view of the candidate's
slot holds more than two thirds of the seats as unique resolved votes for the candidate, whose
anchor after the batch unlock is on the candidate's line, and whose walk domain contains that
line, votes at or above the candidate. The domain hypothesis is the FG viability of the line;
the readiness hypothesis is the sample timeliness of its FULL ancestors. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- The beacon of a node with a root in the frame carries that root. -/
theorem beacon_spec {x : Node} (h : ∃ B ∈ Φ.tree, B.root = x.root) :
    beacon sp Φ x ∈ Φ.tree ∧ (beacon sp Φ x).root = x.root := by
  classical
  unfold beacon
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- Presenting a node moves at most one status step down. -/
theorem extends_present {x : Node} (hx : ∃ B ∈ Φ.tree, B.root = x.root) (keep : Bool) :
    Extends Φ x (present x keep) := by
  unfold present
  by_cases h : x.status = .pending ∧ !keep
  · obtain ⟨B, hB, hr⟩ := hx
    rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact .single ⟨B, hB, hr, Or.inl ⟨h.1, hr.symm, fun e => by cases e⟩⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- A presented EMPTY node is the EMPTY node of the presented node's root. -/
theorem present_eq_of_empty {x : Node} {b : Bool} (h : (present x b).status = .empty) :
    present x b = ⟨x.root, .empty⟩ := by
  rw [← h]
  rfl

/-- The anchor has a root in the frame. -/
theorem anchor_root (hF : Φ.F ∈ Φ.tree) :
    ∃ B ∈ Φ.tree, B.root = (anchor sp A Φ t).root := by
  rcases anchor_cases (sp := sp) (A := A) (Φ := Φ) (t := t) with h | ⟨l, hl, h⟩
  · rw [h]; exact ⟨Φ.F, hF, rfl⟩
  · rw [← h]; exact live_root hl

/-- A walk from a node on the candidate's line, under a supermajority for the candidate, ends
at or above it. -/
theorem headWalk_of_comparable (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {a : Node}
    (hroot : ∃ B ∈ Φ.tree, B.root = a.root) {s : Nat}
    {V : Declaration sp.n Node} {P : Beacon sp.n → PtcCount sp.n} {dom : Node → Prop}
    {held : Envelope sp.n → Prop} {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot < s)
    (seats Hn : Finset (Fin sp.n)) (hHs : Hn ⊆ seats) (hFault : 2 * (seats \ Hn).card < seats.card)
    (hPart : V.participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ a ∈ V.held, a.signer = k ∧ a ∈ V.support ∧
      a.target = ⟨b.root, .pending⟩ ∧ ∀ a' ∈ V.held, a'.signer = k → a' = a)
    (hAnchor : Extends Φ ⟨b.root, .pending⟩ a ∨ Extends Φ a ⟨b.root, .pending⟩)
    (hDom : ∀ x, Extends Φ x ⟨b.root, .pending⟩ → dom x) :
    Extends Φ ⟨b.root, .pending⟩
      (headWalk Φ a s V P V dom held id Φ.tree.ncard (beacon sp Φ a) a.status) := by
  obtain ⟨hB, hBr⟩ := beacon_spec (sp := sp) hroot
  have ha : (⟨(beacon sp Φ a).root, a.status⟩ : Node) = a := by rw [hBr]
  rcases hAnchor with h | h
  · have hw := headWalk_extends a s V V P dom held Φ.tree.ncard (beacon sp Φ a) a.status hB
    rw [ha] at hw
    exact h.trans hw
  · rw [← ha] at h
    exact headWalk_majority hTree hRoot hb hbs seats Hn hHs hFault hPart hVotes hDom hB h

/-- **The voter's walk head is at or above the candidate.** -/
theorem walk_extends (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot < sp.slot t)
    (seats Hn : Finset (Fin sp.n)) (hHs : Hn ⊆ seats) (hFault : 2 * (seats \ Hn).card < seats.card)
    (hPart : (views sp A Φ t false).participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ a ∈ (views sp A Φ t false).held, a.signer = k ∧
      a ∈ (views sp A Φ t false).support ∧ a.target = ⟨b.root, .pending⟩ ∧
      ∀ a' ∈ (views sp A Φ t false).held, a'.signer = k → a' = a)
    (hWalk : ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      (Extends Φ ⟨b.root, .pending⟩ a ∨ Extends Φ a ⟨b.root, .pending⟩) ∧
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .pending⟩ → d x)
    (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y) :
    Extends Φ ⟨b.root, .pending⟩ (walk sp A Φ t false).2.1 := by
  classical
  unfold walk at hWalk ⊢
  dsimp only at hWalk ⊢
  obtain ⟨hAnchor, hDom'⟩ := hWalk _ _ rfl
  have hDom := fun x (hx : Extends Φ x ⟨b.root, .pending⟩) =>
    hDom' x (hAnch x (root_of_extends_left ⟨b, hb, rfl⟩ hx)) hx
  generalize unlock sp A Φ t _ _ = U at hAnchor hDom ⊢
  exact headWalk_of_comparable hTree hRoot (anchor_root hF) hb hbs seats Hn hHs hFault hPart hVotes
    hAnchor hDom

open Classical in
/-- The retreat from an unready head keeps a ready candidate below the head. -/
theorem retreat_extends (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {ready : Node → Prop} {b H : Node} (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ b)
    (hbH : Extends Φ b H) (hb : ready b) :
    Extends Φ b (if ready H then H else (Confirmation.deepest Φ fun x =>
      Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x H ∧ ready x).getD ⟨Φ.F.root, .pending⟩) := by
  split
  · exact hbH
  let p := fun x => Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x H ∧ ready x
  have hroots : ∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root :=
    fun y hy => root_of_extends ⟨Φ.F, hF, rfl⟩ hy.1
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree (p := p) ⟨hFb, hbH, hb⟩ hroots
  change Extends Φ b ((Confirmation.deepest Φ p).getD _)
  rw [hm]
  exact Confirmation.extends_deepest hTree hRoot hm ⟨hFb, hbH, hb⟩
    (extends_total hRoot hbH (Confirmation.deepest_spec hm).1.2.1)

/-- **An honest later-slot HEAD vote is at or above the candidate.** The voter's merged view of
the candidate's slot holds more than two thirds of the seats as unique resolved votes for the
candidate; the walk recorded for the cast has its anchor on the candidate's line and its domain
containing that line (FG viability); every FULL ancestor of the candidate was sampled before
the deadline (sample timeliness). -/
theorem tryHead_target_extends (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot < sp.slot t)
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨b.root, .pending⟩)
    (seats Hn : Finset (Fin sp.n)) (hHs : Hn ⊆ seats) (hFault : 2 * (seats \ Hn).card < seats.card)
    (hPart : (views sp A Φ t false).participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ a ∈ (views sp A Φ t false).held, a.signer = k ∧
      a ∈ (views sp A Φ t false).support ∧ a.target = ⟨b.root, .pending⟩ ∧
      ∀ a' ∈ (views sp A Φ t false).held, a'.signer = k → a' = a)
    (hWalk : ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      (Extends Φ ⟨b.root, .pending⟩ a ∨ Extends Φ a ⟨b.root, .pending⟩) ∧
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .pending⟩ → d x)
    (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (hReady : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A Φ t self).2, ∀ a, e.msg = .head a →
      Extends Φ ⟨b.root, .pending⟩ a.target := by
  classical
  have hH := walk_extends hTree hRoot hF hb hbs seats Hn hHs hFault hPart hVotes hWalk hAnch
  unfold tryHead
  dsimp only
  split
  · intro e he; exact (List.not_mem_nil he).elim
  generalize walk sp A Φ t false = w at hH ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hH ⊢
  split
  · intro e he; exact (List.not_mem_nil he).elim
  split
  · intro e he; exact (List.not_mem_nil he).elim
  intro e he a ha
  obtain rfl := List.mem_singleton.mp he
  cases ha
  dsimp only
  have hx := retreat_extends hTree hRoot hF (ready := fun x => ∀ C ∈ Φ.tree,
    Extends Φ ⟨C.root, .full⟩ x → ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) hFb hH hReady
  exact extends_relabel hRoot ⟨b, hb, rfl⟩ (fun _ _ => by simp)
    (hx.trans (extends_present (root_of_extends ⟨b, hb, rfl⟩ hx) _)) fun h => h.1

open Classical in
private theorem chooseStatus_empty_domain {n : Nat} {Φ : Frame n} {a : Node} {s : Nat}
    {B : Beacon n} {H V : Declaration n Node} {P : PtcCount n} {d : Node → Prop}
    {held : Envelope n → Prop}
    (h : chooseStatus Φ a s B H P d held id V = .empty) : d ⟨B.root, .empty⟩ := by
  unfold chooseStatus at h
  split at h
  · contradiction
  split at h
  · dsimp only at h
    split at h
    · split at h
      · contradiction
      · rename_i hne
        exact Classical.not_not.mp (not_or.mp hne).1
    · split at h
      · assumption
      · contradiction
  · unfold ForkChoice.olderStatus at h
    dsimp only at h
    split at h
    · contradiction
    split at h
    · assumption
    · contradiction

open Classical in
private theorem headWalk_here_empty {n : Nat} {Φ : Frame n} {a : Node} {s : Nat}
    {H V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {B : Beacon n} {st c : Status}
    (e : (if st = .pending then chooseStatus Φ a s B H (P B) dom held id V else st) = c)
    (hc : c = .empty) :
    dom ⟨B.root, .empty⟩ ∨ ((⟨B.root, c⟩ : Node) = ⟨B.root, st⟩ ∧ st = .empty) := by
  subst hc
  split at e
  · exact Or.inl (chooseStatus_empty_domain e)
  · exact Or.inr ⟨by rw [e], e⟩

open Classical in
/-- An EMPTY head of the refined walk is in the walk's domain, or is its start node. -/
private theorem headWalk_empty {n : Nat} {Φ : Frame n} {a : Node} {s : Nat}
    {H V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} (fuel : Nat) (B : Beacon n) (st : Status) :
    (headWalk Φ a s H P V dom held id fuel B st).status = .empty →
      dom ⟨(headWalk Φ a s H P V dom held id fuel B st).root, .empty⟩ ∨
        (headWalk Φ a s H P V dom held id fuel B st = ⟨B.root, st⟩ ∧ st = .empty) := by
  induction fuel generalizing B st with
  | zero =>
    rw [headWalk]
    exact headWalk_here_empty rfl
  | succ k ih =>
    rw [headWalk]
    dsimp only
    generalize hc : (if st = .pending then chooseStatus Φ a s B H (P B) dom held id V
      else st) = c
    split
    · intro h
      rcases ih _ _ h with h | ⟨-, h⟩
      · exact Or.inl h
      · cases h
    · exact headWalk_here_empty hc

open Classical in
/-- **An EMPTY walk head may be cast as EMPTY**: it is in the walk's recorded domain or is the
walk's anchor. -/
theorem walk_head_emptyOk {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {t : Time} (hF : Φ.F ∈ Φ.tree)
    (h : (walk sp A Φ t false).2.1.status = .empty) :
    ∃ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) ∧
      (d ⟨(walk sp A Φ t false).2.1.root, .empty⟩ ∨
        a = ⟨(walk sp A Φ t false).2.1.root, .empty⟩) := by
  refine ⟨_, _, rfl, ?_⟩
  unfold walk at h ⊢
  dsimp only at h ⊢
  rcases headWalk_empty _ _ _ h with hd | ⟨he, hs⟩
  · exact Or.inl hd
  · right
    rw [he]
    generalize unlock sp A Φ t _ _ = U at hs ⊢
    obtain ⟨-, hr⟩ := beacon_spec (sp := sp) (Φ := Φ) (anchor_root (A := U) (t := t) hF)
    rw [hr]
    generalize anchor sp U Φ t = x at hs ⊢
    obtain ⟨xr, xs⟩ := x
    simp only at hs ⊢
    rw [hs]

open Classical in
/-- **A deepest ready retreat strictly below the head is not EMPTY**: the PENDING child the
path to the head takes after an EMPTY node has the same FULL ancestors, hence is ready and
deeper. -/
theorem deepest_ready_not_empty (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {s : Beacon sp.n → Prop}
    {H m : Node}
    (hm : Confirmation.deepest Φ (fun x => Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x H ∧
      ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ x → s C) = some m)
    (he : m.status = .empty) : m = H := by
  obtain ⟨⟨hFm, hmH, hrm⟩, hmax⟩ := Confirmation.deepest_spec hm
  by_contra hne
  rcases hmH.cases_head with h | ⟨z, hz, hzH⟩
  · exact hne h
  obtain ⟨B, hB, hBm, ⟨hp, -, -⟩ | ⟨hzp, C, hC, hCz, hbind⟩⟩ := id hz
  · rw [he] at hp; cases hp
  have hmz : Extends Φ m z := .single hz
  have hready : ∀ C' ∈ Φ.tree, Extends Φ ⟨C'.root, .full⟩ z → s C' := by
    intro C' hC' hpath
    rcases hpath.cases_tail with h | ⟨w, hw, hwz⟩
    · rw [h] at hzp; cases hzp
    obtain ⟨B', hB', hB'w, ⟨-, -, hz'⟩ | ⟨-, C'', hC'', hC''z, hbind'⟩⟩ := hwz
    · exact (hz' hzp).elim
    obtain rfl : C'' = C := hRoot hC'' hC (hC''z.trans hCz.symm)
    have hpar := hbind'.1.symm.trans hbind.1
    obtain rfl : B' = B := hRoot hB' hB (Option.some.inj hpar)
    have hws : w.status = .empty := by
      rw [he] at hbind
      have h2 := hbind.2.2
      have h3 := hbind'.2.2
      cases hst : w.status <;> rw [hst] at h3 <;> simp_all [ChildBinds]
    have hwm : w = m := by
      obtain ⟨wr, ws⟩ := w; obtain ⟨mr, ms⟩ := m
      simp only at hB'w hBm hws he
      subst hws he hB'w hBm
      rfl
    exact hrm C' hC' (hwm ▸ hw)
  have hle := hmax z ⟨hFm.trans hmz, hzH, hready⟩
  have hlt := rank_lt_of_extends hTree hRoot hmz (fun h => by rw [← h, he] at hzp; cases hzp)
  omega

end Consensus.EpbsGoldilocks.AC

end
