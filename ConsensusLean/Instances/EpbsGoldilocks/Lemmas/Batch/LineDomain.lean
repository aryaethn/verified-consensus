module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.ProposalViability
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable

/-! # A viable beacon line is in the voter's walk domain

The FG side of G4(b) gives the beacon line of the candidate `b` in the viable tree of the
voter's domain `S`. The walk domain is over refined nodes: a PENDING or EMPTY node on `b`'s line
is in it by the line alone; a FULL node also needs its local sample and its timing clause, the
separate status checks. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat} {Φ : Frame n}

/-- Refined ancestry gives beacon ancestry. -/
theorem anc_of_extends (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {B : Beacon n} (hB : B ∈ Φ.tree) {i : Status} {y : Node} (h : Extends Φ ⟨B.root, i⟩ y) :
    ∃ C ∈ Φ.tree, C.root = y.root ∧ Φ.Anc B C := by
  induction h with
  | refl => exact ⟨B, hB, rfl, .refl⟩
  | tail _ he ih =>
    obtain ⟨C, hC, hCr, hBC⟩ := ih
    obtain ⟨A, hA, hAr, he | ⟨-, D, hD, hDr, hbind⟩⟩ := he
    · exact ⟨C, hC, hCr.trans (hAr.symm.trans he.2.1.symm), hBC⟩
    · obtain rfl := hRoot hA hC (hAr.trans hCr.symm)
      exact ⟨D, hD, hDr, hBC.tail ⟨hA, hD, hbind.1⟩⟩

/-- The viable tree grows with its domain. -/
theorem viableTree_mono {S T : Set (Beacon n)} (h : S ⊆ T) : Φ.viableTree S ⊆ Φ.viableTree T :=
  fun _ ⟨hB, hFB, W, hW, hWv, hBW⟩ => ⟨h hB, hFB, W, h hW, hWv, hBW⟩

/-- **The FG line in the erased AC frame.** The FG viable tree of the preimage of a domain `S`
maps into the viable tree of `S` in the erased frame, for every block of the line in `S`. -/
theorem viableTree_erase (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) {S : Set (Beacon n)} {b₀ : Beacon n} (hb : b₀ ∈ Φ.tree)
    (hFG : ∀ B₀ ∈ {B ∈ Φ.tree | eraseBlock B ∈ S}, Φ.Anc Φ.F B₀ → Φ.Anc B₀ b₀ →
      B₀ ∈ Φ.viableTree {B ∈ Φ.tree | eraseBlock B ∈ S})
    {B : Beacon n} (hB : B ∈ (eraseFrame Φ).tree) (hBS : B ∈ S)
    (hFB : (eraseFrame Φ).Anc (eraseFrame Φ).F B) (hBb : (eraseFrame Φ).Anc B (eraseBlock b₀)) :
    B ∈ (eraseFrame Φ).viableTree S := by
  obtain ⟨B₀, hB₀, rfl⟩ := hB
  obtain ⟨B₁, hB₁, hB₁e, hFB₁⟩ := anc_of_anc_erase hRoot hF hFB
  have : B₁ = B₀ := hRoot hB₁ hB₀ (root_of_erase hB₁e)
  subst this
  obtain ⟨b₁, hb₁, hb₁e, hBb₁⟩ := anc_of_anc_erase hRoot hB₁ hBb
  have : b₁ = b₀ := hRoot hb₁ hb (root_of_erase hb₁e)
  subst this
  obtain ⟨-, -, W, ⟨hW, hWS⟩, hWv, hBW⟩ := hFG B₁ ⟨hB₁, hBS⟩ hFB₁ hBb₁
  exact ⟨hBS, hFB, eraseBlock W, hWS, ⟨W, hWv, rfl⟩, anc_erase hBW⟩

namespace AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- **The line in the AC domain.** With every beacon between `F` and `b` in the viable tree of
`S`, every refined node between `F` and `⟨b, PENDING⟩` is in `domain S`, FULL nodes given their
local sample. -/
theorem domain_of_line (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {S : Set (Beacon sp.n)} {b : Beacon sp.n} (hb : b ∈ Φ.tree)
    (hLine : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B → Φ.Anc B b → B ∈ Φ.viableTree S)
    (hFull : ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload B A.holds A.sampled id)
    {x : Node} (hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x)
    (hxb : Extends Φ x ⟨b.root, .pending⟩) : domain sp A Φ S x := by
  obtain ⟨B, hB, hBr, hFB⟩ := anc_of_extends hRoot hF hFx
  have hx : x = ⟨B.root, x.status⟩ := by rw [hBr]
  rw [hx] at hxb
  have hpend : Extends Φ ⟨B.root, .pending⟩ ⟨B.root, x.status⟩ :=
    split_extends hB .pending x.status (fun h => (h rfl).elim)
  obtain ⟨C, hC, hCr, hBb⟩ := anc_of_extends hRoot hB (hpend.trans hxb)
  rw [hRoot hC hb hCr] at hBb
  refine ⟨B, hLine B hB hFB hBb, hBr, ?_⟩
  by_cases hs : x.status = .pending
  · exact Or.inl hs
  right
  have hne : (⟨b.root, Status.pending⟩ : Node).root ≠ B.root := by
    intro he
    have hback : Extends Φ ⟨B.root, .pending⟩ ⟨B.root, x.status⟩ := hpend
    rw [← he] at hxb hback
    have := extends_antisymm hTree hRoot hxb hback
    simp only [Node.mk.injEq] at this
    exact hs this.2
  obtain ⟨st, D, hD, hbind, hist, hDb⟩ := extends_child hRoot hB hxb hne
  have hst : x.status = st := hist.resolve_left hs
  refine ⟨fun hfull => hFull B hB (hfull ▸ hxb), Or.inr ⟨D, ?_, hst ▸ hbind⟩⟩
  obtain ⟨E, hE, hEr, hDE⟩ := anc_of_extends hRoot hD hDb
  rw [hRoot hE hb hEr] at hDE
  exact hLine D hD (hFB.tail ⟨hB, hD, hbind.1⟩) hDE

/-- **The voter's walk domain holds the line.** For the walk of a cast, every refined node between
`F` and `⟨b, PENDING⟩` is in the recorded walk domain when every beacon between `F` and `b` is in
the viable tree of the frozen domain, and every FULL node of the line passes its separate status
checks: the local sample, an early stamp or a current-slot descendant, and the frozen receipts
of a fresh FULL edge. -/
theorem walkDomain_of_line (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {b : Beacon sp.n} (hb : b ∈ Φ.tree)
    (hLine : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B → Φ.Anc B b → B ∈ Φ.viableTree
      {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ < ETime.of (Goldilocks.AC.freeze sp
        (sp.slot t)) ∨ ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C})
    (hFull : ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload B A.holds A.sampled id ∧
      (A.targetStamp ⟨B.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ ⟨B.root, .full⟩ ⟨C.root, .pending⟩) ∧
      freshFullReady sp A Φ (sp.slot t) ⟨B.root, .full⟩) :
    ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .pending⟩ → d x := by
  classical
  intro a d hd x hFx hxb
  unfold walk at hd
  simp only [List.head?_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨-, rfl⟩ := hd
  have hrdy (B : Beacon sp.n) (hB : B ∈ Φ.tree)
      (h : Extends Φ ⟨B.root, .full⟩ ⟨b.root, .pending⟩) := (hFull B hB h).1
  refine ⟨Or.inl ⟨?_, ?_⟩, ?_⟩
  · split
    · exact domain_of_line hTree hRoot hF hb
        (fun B hB hFB hBb => viableTree_mono (fun _ h => h.1) (hLine B hB hFB hBb))
        hrdy hFx hxb
    · exact domain_of_line hTree hRoot hF hb hLine hrdy hFx hxb
  · by_cases hs : x.status = .full
    · obtain ⟨B, hB, hBr, -⟩ := anc_of_extends hRoot hF hFx
      have hx : x = ⟨B.root, .full⟩ := by
        cases x; simp only [Node.mk.injEq] at hBr hs ⊢; exact ⟨hBr.symm, hs⟩
      subst hx
      exact Or.inr (Or.inr (hFull B hB hxb).2.1)
    · exact Or.inr (Or.inl hs)
  · by_cases hs : x.status = .full
    · obtain ⟨B, hB, hBr, -⟩ := anc_of_extends hRoot hF hFx
      have hx : x = ⟨B.root, .full⟩ := by
        cases x; simp only [Node.mk.injEq] at hBr hs ⊢; exact ⟨hBr.symm, hs⟩
      subst hx
      exact Or.inr (Or.inr (Or.inl (hFull B hB hxb).2.2))
    · refine Or.inr (Or.inr (Or.inl fun B _ _ hxB => (hs ?_).elim))
      rw [hxB]

/-- **The voter's walk domain holds the line after an FG reset.** The S4 domain hypothesis at an
AC frame erased from a reachable FG store: a held descendant `W` of `b`, in the frozen domain,
meeting (H1) `LineAboveReset` and (H2) `HighEntriesBelow` for the reset height `hz`, with the line
of `b` in the frozen domain and the FULL status checks of the line. -/
theorem walkDomain_of_reset {st : Goldilocks.Store sp.toParams (Header sp.n)}
    {acp₀ : Header sp.n}
    (hr : st.Reachable acp₀) (hTree : (eraseFrame st.toFrame).tree.Finite)
    (hRoot₀ : Set.InjOn (fun B : Beacon sp.n => B.root) st.toFrame.tree)
    {b W : Beacon sp.n} (hb : b ∈ st.tree) (hFb : st.Anc st.F b)
    (hW : W ∈ st.tree) (hbW : st.Anc b W) {hz : Nat}
    (hHigh : Goldilocks.Store.Growing.LineAboveReset st hz W)
    (hCross : Goldilocks.Store.Growing.HighEntriesBelow st hz W)
    (hS : let Φ := eraseFrame st.toFrame
      let S := {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ <
        ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
          ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C}
      eraseBlock W ∈ S ∧ ∀ B ∈ st.tree, st.Anc st.F B → st.Anc B b → eraseBlock B ∈ S)
    (hFull : let Φ := eraseFrame st.toFrame
      ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload B A.holds A.sampled id ∧
      (A.targetStamp ⟨B.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ ⟨B.root, .full⟩ ⟨C.root, .pending⟩) ∧
      freshFullReady sp A Φ (sp.slot t) ⟨B.root, .full⟩) :
    let Φ := eraseFrame st.toFrame
    ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .pending⟩ → d x := by
  intro Φ
  obtain ⟨hWS, hLineS⟩ := hS
  have hFt : st.F ∈ st.toFrame.tree := by
    obtain ⟨hFm, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hr
    exact ⟨hFm, .refl⟩
  have hbt : b ∈ st.toFrame.tree := ⟨hb, hFb⟩
  have hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ he
    rw [hRoot₀ hX hY he]
  have hFG := Goldilocks.Store.Growing.proposal_line_mem_viableTree_of_entries_below
    (S := {B ∈ st.toFrame.tree | eraseBlock B ∈ _}) hr hFb hW ⟨⟨hW, hFb.trans hbW⟩, hWS⟩ hbW
    hHigh hCross
  refine walkDomain_of_line hTree hRoot ⟨st.F, hFt, rfl⟩ (b := eraseBlock b) ⟨b, hbt, rfl⟩
    ?_ hFull
  intro B hB hFB hBb
  obtain ⟨B₀, hB₀, rfl⟩ := hB
  obtain ⟨B₁, hB₁, hB₁e, hFB₁⟩ := anc_of_anc_erase hRoot₀ hFt hFB
  obtain ⟨b₁, hb₁, hb₁e, hBb₁⟩ := anc_of_anc_erase hRoot₀ hB₁ (hB₁e ▸ hBb)
  have hb₁ : b₁ = b := hRoot₀ hb₁ hbt (root_of_erase hb₁e)
  subst hb₁
  have hBS := hLineS B₁ hB₁.1 hB₁.2 (Goldilocks.Anc.mono (fun _ h => h.1) hBb₁)
  rw [hB₁e] at hBS
  exact viableTree_erase hRoot₀ hFt hbt hFG ⟨B₀, hB₀, rfl⟩ hBS hFB hBb

/-- Store ancestry in a bound tree raises the slot, strictly unless it is trivial. -/
theorem slot_lt_of_store_anc {st : Goldilocks.Store sp.toParams (Header sp.n)}
    (hB : BoundTree st.tree) {X Y : Beacon sp.n} (h : st.Anc X Y) :
    X = Y ∨ X.slot < Y.slot := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ he ih =>
    obtain ⟨st', hbind⟩ := boundTree_iff.mp hB _ he.2.1 _ he.1 he.2.2
    rcases ih with rfl | h
    · exact Or.inr hbind.2.1
    · exact Or.inr (h.trans hbind.2.1)

/-- **(H2) at a store one slot past the line witness.** In a bound tree whose blocks have slots
at most `c ≤ W.slot + 1`, every high left entry comparable with `W` is below `W`: a block
strictly above `W` has no strict descendant. -/
theorem highEntriesBelow_of_slots {st : Goldilocks.Store sp.toParams (Header sp.n)}
    (hB : BoundTree st.tree) {c : Nat} (hc : ∀ B ∈ st.tree, B.slot ≤ c) {W : Beacon sp.n}
    (hWc : c ≤ W.slot + 1) {hz : Nat}
    (hcmp : ∀ E ∈ st.tree, ∀ C, (st.σ E.root).Th = E.root → hz + 1 ≤ (st.σ E.root).h →
      st.Anc E C → (st.σ E.root).h < (st.σ C.root).h → st.Anc E W ∨ st.Anc W E) :
    Goldilocks.Store.Growing.HighEntriesBelow st hz W := by
  refine Goldilocks.Store.Growing.highEntriesBelow_of_comparable hcmp fun E C hWE hEW hEC => ?_
  rcases slot_lt_of_store_anc hB hEC with h | h
  · exact h.symm
  have hC : C ∈ st.tree := by
    rcases Relation.ReflTransGen.cases_tail hEC with he | ⟨_, _, hp⟩
    · subst he; exact absurd h (lt_irrefl _)
    · exact hp.2.1
  have := (slot_lt_of_store_anc hB hWE).resolve_left (Ne.symm hEW)
  have := hc C hC
  omega

/-- **High left entries on the line, from honest targets.** At a reachable store with fewer than
`q` faulty validators, if every honest attestation of a held block above height `H` names a
block comparable with `Pb`, then every held entry of height at least `H + 1` that a held
descendant has left is comparable with `Pb`: leaving it took a quorum naming it, with an honest
member (`ProtocolBlocks.entry_att_of_lt`). -/
theorem highEntries_comparable_of_line {st : Goldilocks.Store sp.toParams (Header sp.n)}
    {acp₀ : Header sp.n} (hr : st.Reachable acp₀) {Hs : Set (Fin sp.toParams.n)}
    (hq : Hsᶜ.ncard < sp.toParams.fg.q) (H : Nat) {Pb : Beacon sp.n}
    (hT : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, a.val ∈ Hs → H < a.h →
      ∀ E ∈ st.tree, E.root = a.T → st.Anc E Pb ∨ st.Anc Pb E) :
    ∀ E ∈ st.tree, ∀ C, (st.σ E.root).Th = E.root → H + 1 ≤ (st.σ E.root).h →
      st.Anc E C → (st.σ E.root).h < (st.σ C.root).h → st.Anc E Pb ∨ st.Anc Pb E := by
  intro E hE C hET hEh hEC hlt
  have hC : C ∈ st.tree := by
    rcases Relation.ReflTransGen.cases_tail hEC with he | ⟨_, _, hp⟩
    · subst he; exact absurd hlt (lt_irrefl _)
    · exact hp.2.1
  obtain ⟨Z, -, hZC, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
    ProtocolBlocks.entry_att_of_lt hr hq hC _ (by omega) hlt
  have hZT : (st.σ Z.root).Th = E.root := by
    have hcoh := (Goldilocks.Store.accepted_tree _ _ acp₀ _ hr).2.1
    rcases Goldilocks.Anc.total hcoh hZC hEC with h | h
    · exact (Goldilocks.Healing.Th_eq_of_anc hr h hZh.symm).symm.trans hET
    · exact (Goldilocks.Healing.Th_eq_of_anc hr h hZh).trans hET
  exact hT Y hY a ha haH (by omega) E hE (haT.trans hZT).symm

/-- **(H1) and (H2) for the candidate at a voter's store** (the per-cast V2 core, `W = b`). In a
bound reachable store whose blocks have slots at most `c ≤ b.slot + 1`, with fewer than `q`
faulty validators, honest attestations above `hz` naming blocks comparable with `b`, and `b`'s
state above `hz`, both reset obligations of `tryHead_target_extends_of_reset` hold. -/
theorem lineReset_of_store {st : Goldilocks.Store sp.toParams (Header sp.n)} {acp₀ : Header sp.n}
    (hr : st.Reachable acp₀) (hB : BoundTree st.tree) {c : Nat} (hc : ∀ B ∈ st.tree, B.slot ≤ c)
    {b : Beacon sp.n} (hbc : c ≤ b.slot + 1) {Hs : Set (Fin sp.toParams.n)}
    (hq : Hsᶜ.ncard < sp.toParams.fg.q) {hz : Nat}
    (hT : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, a.val ∈ Hs → hz < a.h →
      ∀ E ∈ st.tree, E.root = a.T → st.Anc E b ∨ st.Anc b E)
    (hh : hz + 1 ≤ (st.σ b.root).h) :
    Goldilocks.Store.Growing.LineAboveReset st hz b ∧
      Goldilocks.Store.Growing.HighEntriesBelow st hz b :=
  ⟨Goldilocks.Store.Growing.lineAboveReset_iff.mpr hh,
    highEntriesBelow_of_slots hB hc hbc (highEntries_comparable_of_line hr hq hz hT)⟩

end AC

end Consensus.EpbsGoldilocks

end
