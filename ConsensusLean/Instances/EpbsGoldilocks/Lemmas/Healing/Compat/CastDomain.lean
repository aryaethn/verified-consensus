module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Reads
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCutBounded
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum

/-! # A frozen viable witness at a cast

The FG caches determine which left entry needs an earlier source. With a gap below the maximum,
the entry just below the maximum suffices; without a gap, use the justified entry. The source
is needed only if that entry is not already on the candidate's line. The selected witness stays
on the candidate's line and in the frozen domain; the caller can additionally require a strict
descendant to bind the candidate's status. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {sp : Goldilocks.AC.ACParams}

/-- **Frozen cast-domain witness.** A high, frozen candidate has a frozen viable descendant
if every high left entry lies below the candidate or below a frozen descendant of it. The
descendant is either the candidate itself or one supplied by the left-entry premise. -/
theorem castWalkDomain {st : Store sp.toParams (Header sp.n)} {acp₀ : Header sp.n}
    (hr : st.Reachable acp₀) {S : Set (Beacon sp.n)} {P : Beacon sp.n}
    (hP : P ∈ st.tree) (hFP : st.Anc st.F P) (hPS : eraseBlock P ∈ S)
    {H : Nat} (hPh : H + 1 ≤ (st.σ P.root).h) {good : Beacon sp.n → Prop}
    (hGood : good P)
    (hLeft : ∀ E ∈ st.tree, ∀ C ∈ st.tree, (st.σ E.root).Th = E.root →
      H + 1 ≤ (st.σ E.root).h → st.Anc E C → (st.σ E.root).h < (st.σ C.root).h →
      st.Anc E P ∨ ∃ W ∈ st.tree, eraseBlock W ∈ S ∧ good W ∧ st.Anc P W ∧ st.Anc E W) :
    ∃ W ∈ st.tree, eraseBlock W ∈ S ∧ good W ∧ st.Anc P W ∧
      eraseBlock W ∈ (eraseFrame st.toFrame).viableHeads := by
  have hjm := ProtocolBlocks.hj_lt_hmax_of_reachable hr
  have hinj := (Store.accepted_tree _ _ _ _ hr).2.1.1
  have pack (W) (hW : W ∈ st.tree) (hWS : eraseBlock W ∈ S) (hgW : good W)
      (hPW : st.Anc P W) (hvW : st.IsViable W) :
      ∃ W ∈ st.tree, eraseBlock W ∈ S ∧ good W ∧ st.Anc P W ∧
        eraseBlock W ∈ (eraseFrame st.toFrame).viableHeads :=
    ⟨W, hW, hWS, hgW, hPW, W, ⟨hW, hFP.trans hPW, hvW⟩, rfl⟩
  by_cases hm : st.hmax ≤ (st.σ P.root).h
  · exact pack P hP hPS hGood .refl (Or.inl hm)
  obtain ⟨-, hJ, -, ⟨K, hK, hKJ, hKhj⟩, -, ⟨X, hX, hXh⟩, -⟩ :=
    Store.cache_invariants _ _ _ _ hr
  by_cases hgap : st.hj + 1 < st.hmax
  · have viable (W : Beacon sp.n) (hW : st.hmax - 1 ≤ (st.σ W.root).h) :
        st.IsViable W := by
      by_cases hw : st.hmax ≤ (st.σ W.root).h
      · exact Or.inl hw
      · exact Or.inr ⟨by omega, Or.inl hgap⟩
    by_cases hnear : st.hmax - 1 ≤ (st.σ P.root).h
    · exact pack P hP hPS hGood .refl (viable P hnear)
    obtain ⟨E, hE, hEX, hEh, hET⟩ :=
      Store.entry_at_height _ _ hr hX (h := st.hmax - 1) (by omega) (by omega)
    rcases hLeft E hE X hX hET (by omega) hEX (by omega) with hep | ⟨W, hw, hws, hg, hpw, hew⟩
    · have := Healing.h_le_of_store_anc hr hep
      omega
    · have := Healing.h_le_of_store_anc hr hew
      exact pack W hw hws hg hpw (viable W (by omega))
  · have hjH : H + 1 ≤ st.hj := by omega
    obtain ⟨J, hJ', hJr, hJK, hjcase⟩ := Store.J_entry_hj _ _ hr hK
    obtain rfl : J = st.J := hinj hJ' hJ (hJr.trans hKJ)
    rcases hjcase with ⟨-, hz⟩ | ⟨hJh, hJT⟩
    · omega
    have viable (W : Beacon sp.n) (hJW : st.Anc st.J W) : st.IsViable W := by
      have := Healing.h_le_of_store_anc hr hJW
      by_cases hw : st.hmax ≤ (st.σ W.root).h
      · exact Or.inl hw
      · exact Or.inr ⟨by omega, Or.inr hJW⟩
    have hKh := ProtocolBlocks.hj_lt_h hr hK
    rcases hLeft st.J hJ K hK hJT (by omega) hJK (by omega) with hjp | ⟨W, hw, hws, hg, hpw, hjw⟩
    · exact pack P hP hPS hGood .refl (viable P hjp)
    · exact pack W hw hws hg hpw (viable W hjw)

/-- A high self-entry of a chain that advanced past its height has a row on its exact root,
signed by a validator outside the faulty set. -/
theorem cast_left_entry_row {st : Store sp.toParams (Header sp.n)} {acp₀ : Header sp.n}
    (hr : st.Reachable acp₀) {Hs : Set (Fin sp.n)} (hq : Hsᶜ.ncard < sp.toParams.fg.q)
    {E C : Beacon sp.n} (hC : C ∈ st.tree) (hET : (st.σ E.root).Th = E.root)
    (hEh : 1 ≤ (st.σ E.root).h) (hEC : st.Anc E C)
    (hlt : (st.σ E.root).h < (st.σ C.root).h) :
    ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, a.val ∈ Hs ∧ a.h = (st.σ E.root).h ∧ a.T = E.root := by
  obtain ⟨Z, -, hZC, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
    ProtocolBlocks.entry_att_of_lt hr hq hC _ hEh hlt
  have hZT : (st.σ Z.root).Th = E.root := by
    rcases Anc.total (Store.accepted_tree _ _ _ _ hr).2.1 hZC hEC with h | h
    · exact (Healing.Th_eq_of_anc hr h hZh.symm).symm.trans hET
    · exact (Healing.Th_eq_of_anc hr h hZh).trans hET
  exact ⟨Y, hY, a, ha, haH, hah, haT.trans hZT⟩

/-- A frozen viable witness puts each frozen block below the candidate and above the finalized
tip in the erased viable tree. Unfrozen intermediate blocks need not be added to the domain. -/
theorem cast_frozen_line {st : Store sp.toParams (Header sp.n)} {acp₀ : Header sp.n}
    (hr : st.Reachable acp₀) {S : Set (Beacon sp.n)} {P W : Beacon sp.n}
    (hP : P ∈ st.tree) (hFP : st.Anc st.F P) (hPW : st.Anc P W) (hWS : eraseBlock W ∈ S)
    (hWv : eraseBlock W ∈ (eraseFrame st.toFrame).viableHeads)
    (hS : ∀ B ∈ st.tree, st.Anc st.F B → st.Anc B P → eraseBlock B ∈ S) :
    let Φ := eraseFrame st.toFrame
    ∀ B ∈ Φ.tree, Φ.Anc Φ.F B → Φ.Anc B (eraseBlock P) → B ∈ Φ.viableTree S := by
  intro Φ B _ hFB hBP
  have hinj := (Store.accepted_tree _ _ _ _ hr).2.1.1.mono
    (show st.toFrame.tree ⊆ st.tree from fun _ h => h.1)
  have hF : st.F ∈ st.toFrame.tree := ⟨(Store.cache_invariants _ _ _ _ hr).1, .refl⟩
  obtain ⟨B₀, hB₀, rfl, -⟩ := anc_of_anc_erase hinj hF hFB
  obtain ⟨P₀, hP₀, hPe, hBP₀⟩ := anc_of_anc_erase hinj hB₀ hBP
  have hEq : P₀ = P := hinj hP₀ ⟨hP, hFP⟩ (root_of_erase hPe)
  subst P₀
  have onLine (X : Beacon sp.n) (hPX : st.Anc P X) : st.toFrame.Anc B₀ X := by
    induction hPX with
    | refl => exact hBP₀
    | tail _ he ih =>
      exact ih.tail ⟨⟨he.1, hFP.trans ‹st.Anc P _›⟩,
        ⟨he.2.1, (hFP.trans ‹st.Anc P _›).tail he⟩, he.2.2⟩
  exact ⟨hS B₀ hB₀.1 hB₀.2 (hBP₀.mono (fun _ h => h.1)), hFB,
    eraseBlock W, hWS, hWv, anc_erase (onLine W hPW)⟩

/-- **The frozen line supplies the recorded walk domain.** Only high honest rows matter for
the FG witness. A row whose entry is not below `P` must supply a frozen common descendant.
The FULL checks on the already frozen line are independent of this FG argument. -/
theorem walkDomain_of_frozen_rows {st : Store sp.toParams (Header sp.n)} {acp₀ : Header sp.n}
    (hr : st.Reachable acp₀) {Hs : Set (Fin sp.n)} (hq : Hsᶜ.ncard < sp.toParams.fg.q)
    {P : Beacon sp.n} (hP : P ∈ st.tree) (hFP : st.Anc st.F P)
    {H : Nat} (hPh : H + 1 ≤ (st.σ P.root).h) {A : State sp.n} {t : Time} :
    let Φ := eraseFrame st.toFrame
    let s := sp.slot t
    let f := Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp s)
    let S := {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ < f ∨
      ∃ C ∈ Φ.tree, C.slot = s ∧ Φ.Anc B C}
    (∀ B ∈ st.tree, st.Anc st.F B → st.Anc B P → eraseBlock B ∈ S) →
    (∀ Y ∈ st.tree, ∀ att ∈ Y.fgPayload, att.val ∈ Hs → H < att.h →
      ∀ E ∈ st.tree, E.root = att.T → ¬ st.Anc E P →
        ∃ W ∈ st.tree, eraseBlock W ∈ S ∧ st.Anc P W ∧ st.Anc E W) →
    (∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ ⟨(eraseBlock P).root, .pending⟩ →
      ReadyPayload B A.holds A.sampled id ∧ A.targetStamp ⟨B.root, .full⟩ < f ∧
      AC.freshFullReady sp A Φ s ⟨B.root, .full⟩) →
    ∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x →
        Extends Φ x ⟨(eraseBlock P).root, .pending⟩ → d x := by
  intro Φ s f S hLine hRow hFull
  obtain ⟨W, -, hWS, -, hPW, hWv⟩ :=
    castWalkDomain hr hP hFP (hLine P hP hFP .refl) hPh (good := fun _ => True) trivial (by
      intro E hE C hC hET hEh hEC hlt
      by_cases hEP : st.Anc E P
      · exact Or.inl hEP
      · obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ := cast_left_entry_row hr hq hC hET (by omega) hEC hlt
        obtain ⟨W, hW, hWS, hPW, hEW⟩ := hRow Y hY a ha haH (by omega) E hE haT.symm hEP
        exact Or.inr ⟨W, hW, hWS, trivial, hPW, hEW⟩)
  have hsub : st.toFrame.tree ⊆ st.tree := fun _ h => h.1
  have hTree : Φ.tree.Finite := ((Store.accepted_tree _ _ _ _ hr).1.subset hsub).image _
  have hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree := by
    rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ he
    rw [(Store.accepted_tree _ _ _ _ hr).2.1.1 hU.1 hV.1 he]
  have hF : Φ.F ∈ Φ.tree := ⟨_, ⟨(Store.cache_invariants _ _ _ _ hr).1, .refl⟩, rfl⟩
  refine AC.walkDomain_of_line hTree hRoot hF ⟨P, ⟨hP, hFP⟩, rfl⟩
    (cast_frozen_line hr hP hFP hPW hWS hWv hLine) (fun B hB hp => ?_)
  obtain ⟨hSample, hStamp, hFresh⟩ := hFull B hB hp
  exact ⟨hSample, Or.inl hStamp, hFresh⟩

open Family Goldilocks.AC FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An earlier counted row gives a frozen witness.** If the exact row entry is not
below the candidate, its compatible source lies above the candidate. A counted ballot gives
that source an honest holder by the earlier slot's deadline; relay supplies its early stamp. -/
theorem cast_frozen_witness_of_counted (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hvh : r.2.point.HonestAt v (evtTime r j)) (hjz : evtTime r j ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    {st : Store (params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (params (Reads.atCut r v j))).genesisPayload)
    (hlo : (Reads.atCut r v j).node.fg.tree ⊆ st.tree)
    (hhi : st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree)
    {P E L : Beacon (Fintype.card V)} (hP : P ∈ st.tree)
    (hEP : ¬ st.Anc E P) (hEL : Goldilocks.Anc (HeldBlocks r) E L)
    (hL : L ∈ HeldBlocks r) (hPL : RootsComparable r L.root P.root)
    (hFP : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F P)
    {Q : Lock → Nat → Prop} (hC : CountedBefore r Q) {l : Lock} {n : Nat}
    (hl : Q l n) (hlr : l.target.root = L.root) (hls : l.slot < a.slot)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r v j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    L ∈ st.tree ∧ st.Anc P L ∧ st.Anc E L ∧
      A.targetStamp ⟨L.root, .pending⟩ < ETime.of (freeze (params (Reads.atCut r v j))
        ((params (Reads.atCut r v j)).slot q.time)) := by
  have hcoh := heldBlocks_coherent hv hnc
  have held : st.tree ⊆ HeldBlocks r := fun _ h => mem_heldBlocks.mpr ⟨_, _, hhi h⟩
  have localAnc {X Y : Beacon (Fintype.card V)} (h : Goldilocks.Anc (HeldBlocks r) X Y)
      (hY : Y ∈ st.tree) : st.Anc X Y := by
    induction h with
    | refl => exact .refl
    | tail _ he ih =>
      obtain ⟨Z, hZ, hZr⟩ := Consensus.EpbsGoldilocks.Store.parent_held hr hY he.2.2
      obtain rfl := hcoh.1 (held hZ) he.1 hZr
      exact (ih hZ).tail ⟨hZ, hY, he.2.2⟩
  have hPL' : Goldilocks.Anc (HeldBlocks r) P L := by
    rcases rootsComparable_iff.mp hPL L hL rfl P (held hP) rfl with h | h
    · exact (hEP (localAnc (hEL.trans h) hP)).elim
    · exact h
  obtain ⟨c, i, -, hc, hcs, hab⟩ := countedBefore_iff.mp hC l n hl
  obtain ⟨X, hX, hXr, T, hT, hTr, hXT⟩ := ballotAbove_iff.mp hab
  have hXL : X = L := hcoh.1 (honestBlocks_subset_held hX) hL (hXr.trans hlr)
  subst X
  obtain ⟨p, hp, he, hh⟩ := emittedAt_iff.mp hc
  obtain ⟨T', hT', hT'r⟩ := emitted_target_held hv hp he
  obtain rfl : T = T' := hcoh.1 (honestBlocks_subset_held hT) (mem_heldBlocks.mpr ⟨_, _, hT'⟩)
    (hTr.trans hT'r.symm)
  have hi := emittedAt_lt_length hv hc
  have hih : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (i + 1)) := by
    change r.2.point.HonestAt (r.2.key c.signer) (evtTime r i)
    rwa [(head_cast_sends hv hp he).2.1]
  have hLi : L ∈ (Reads.atCut r (r.2.key c.signer) (i + 1)).node.fg.tree := by
    by_cases h : L = T
    · exact h ▸ hT'
    · have hLT := store_anc_of_held_anc hcoh (hXT.mono honestBlocks_subset_held) hT'
      exact (Goldilocks.Anc.mem hLT h).1
  have hFLa : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F L := by
    have hHT := store_subset_honestBlocks hv hi hih
    have hPLi := store_anc_of_held_anc hcoh hPL' hLi
    exact hFP.trans (hPLi.mono hHT)
  obtain ⟨k, hkj, hLk, hkt⟩ := line_stored_before_cast_freeze hv hnet hvh hjz hq ha hg hls
    ⟨_, _, hi, hih, hLi, hcs ▸ (emittedAt_time hv hc).2⟩ hFLa
  have hLs := hlo (fg_blocks_mono hv v hkj hLk)
  obtain ⟨-, hfreeze, -⟩ := cast_times hv hq ha (by omega)
  exact ⟨hLs, localAnc hPL' hLs, localAnc hEL hLs,
    cast_pending_stamp_of_early_cut hv (head_cast_sends hv hq ha).1.2.1 hkj hLk
      (hkt.trans_eq hfreeze.symm) hKeep⟩

/-- **The recorded domain at an honest HEAD cast.** Earlier row sources relay before freeze;
same-slot rows can instead use a current-slot carrier in the actual cast store. -/
theorem cast_walk_domain_of_rows (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hvh : r.2.point.HonestAt v (evtTime r j)) (hjz : evtTime r j ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    {st : Store (params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (params (Reads.atCut r v j))).genesisPayload)
    (hf : q.frame = eraseFrame st.toFrame)
    (hlo : (Reads.atCut r v j).node.fg.tree ⊆ st.tree)
    (hhi : st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree)
    {P : Beacon (Fintype.card V)} (hP : P ∈ st.tree) (hFP : st.Anc st.F P)
    (hFpre : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F P)
    {l : Nat} (hl : l < a.slot)
    (hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      P ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l + r.1.ΔAC)
    {H : Nat} (hPh : H + 1 ≤ (st.σ P.root).h) {Hs : Set (Fin (Fintype.card V))}
    (hquorum : Hsᶜ.ncard < (params (Reads.atCut r v j)).toParams.fg.q)
    {Q : Lock → Nat → Prop} (hC : CountedBefore r Q)
    (hrows : ∀ Y ∈ st.tree, ∀ att ∈ Y.fgPayload, att.val ∈ Hs → H < att.h →
      ∃ L n, n ≤ j ∧ Q L n ∧ L.slot ≤ a.slot ∧
        (L.slot < a.slot ∨ ∃ T ∈ st.tree, T.root = att.T ∧
          (st.Anc T P ∨ ∃ W ∈ st.tree, W.slot = a.slot ∧ st.Anc T W ∧ st.Anc P W)) ∧
        ∃ T ∈ HeldBlocks r, T.root = att.T ∧
          ∃ O ∈ HeldBlocks r, O.root = L.target.root ∧ Goldilocks.Anc (HeldBlocks r) T O)
    (hlines : ∀ L n, n ≤ j → Q L n → RootsComparable r L.target.root P.root)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r v j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    (hEnv : ∀ e ∈ (Reads.atCut r v j).node.ac.envelopes, e ∈ A.envelopes)
    (hObs : ∀ e ∈ (Reads.atCut r v j).node.ac.observations, e ∈ A.observations) :
    let sp := params (Reads.atCut r v j)
    ∀ a' d, (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
      some (a', d) → ∀ x, Extends q.frame ⟨q.frame.F.root, .pending⟩ x →
        Extends q.frame x ⟨(eraseBlock P).root, .pending⟩ → d x := by
  intro sp
  obtain ⟨hs, hfreeze, -⟩ := cast_times hv hq ha (by omega)
  have hjl := (head_cast_sends hv hq ha).1.2.1
  obtain ⟨k, hkj, hPk, hkt⟩ := line_stored_before_cast_freeze hv hnet hvh hjz hq ha hg hl hx hFpre
  have hkf := hkt.trans_eq hfreeze.symm
  have hPs : P.slot < a.slot := by
    obtain ⟨x, i, hi, -, hPi, hti⟩ := hx
    have hb := Family.lockSlot_atCut r hv x hi l (by
      intro m hm e he _ _
      have hcut : r.2.cutTime (m + 1) = e.time := by simp only [Model.Run.cutTime, he]
      have ht := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
        (m + 1) i (by omega) hi
      change r.2.cutTime (m + 1) ≤ r.2.cutTime i at ht
      rw [hcut] at ht
      have hΔ := r.1.ΔAC_pos
      push_cast
      linarith)
    exact ((AC.lockSlot_iff.mp hb).1 P hPi).trans_lt hl
  have hinj := (Store.accepted_tree _ _ _ _ hr).2.1.1
  have hroot : Set.InjOn (fun B : Beacon _ => B.root) q.frame.tree := by
    rw [hf]
    rintro _ ⟨U, hU, rfl⟩ _ ⟨W, hW, rfl⟩ h
    rw [hinj hU.1 hW.1 h]
  have hfull := cast_full_checks_of_early_cut hv hq ha (by omega) hkj hPk hPs
    hKeep hEnv hObs hkf hroot
  rw [hf] at hfull ⊢
  refine walkDomain_of_frozen_rows hr hquorum hP hFP hPh ?_ ?_ hfull
  · intro B hB hFB hBP
    have hBk := anc_stored hv v (show k ≤ j + 1 by omega) hPk (hBP.mono hhi)
    exact ⟨⟨B, ⟨hB, hFB⟩, rfl⟩, Or.inl (cast_pending_stamp_of_early_cut hv hjl hkj hBk hkf hKeep)⟩
  · intro Y hY att hatt hah hH E hE hEr hEP
    obtain ⟨L, n, hnj, hLn, -, hCase, T, hT, hTr, O, hO, hOr, hTO⟩ := hrows Y hY att hatt hah hH
    rcases hCase with hLt | ⟨T', hT', hT'r, hfrozen⟩
    · have hET : E = T := (heldBlocks_coherent hv hnc).1
        (mem_heldBlocks.mpr ⟨_, _, hhi hE⟩) hT (hEr.trans hTr.symm)
      subst T
      obtain ⟨hOs, hPO, hEO, hstamp⟩ := cast_frozen_witness_of_counted hv hnc hnet hq ha hvh hjz hg
        hr hlo hhi hP hEP hTO hO (hOr.symm ▸ hlines L n hnj hLn) hFpre hC hLn hOr.symm hLt hKeep
      exact ⟨O, hOs, ⟨⟨O, ⟨hOs, hFP.trans hPO⟩, rfl⟩, Or.inl hstamp⟩, hPO, hEO⟩
    · have hET : E = T' := hinj hE hT' (hEr.trans hT'r.symm)
      subst T'
      rcases hfrozen with h | ⟨W, hW, hWs, hEW, hPW⟩
      · exact (hEP h).elim
      have hWΦ : eraseBlock W ∈ (eraseFrame st.toFrame).tree := ⟨W, ⟨hW, hFP.trans hPW⟩, rfl⟩
      exact ⟨W, hW, ⟨hWΦ, Or.inr ⟨eraseBlock W, hWΦ, hWs.trans hs.symm, .refl⟩⟩, hPW, hEW⟩

/-- A tally's finalized block is above the cut's finalized block. Use the actual call
witness and root injectivity to identify its finalized block in any matching cast store. -/
theorem cast_pre_finalized_anc (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {st : Store (params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (params (Reads.atCut r v j))).genesisPayload)
    (hf : q.frame = eraseFrame st.toFrame)
    (hhi : st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree) :
    (Reads.atCut r v (j + 1)).node.fg.Anc (Reads.atCut r v j).node.fg.F st.F := by
  obtain ⟨s, hs, hsub, hanc, -, hre⟩ := frameAbove_iff.mp (mem_talliesAt hv hq ha).2.2.2
  have hr' := (AC.nodeChain_iff.mp (nodeChain_atCut r v (j + 1))).1
  have hr₀ := (AC.nodeChain_iff.mp (nodeChain_atCut r v j)).1
  have he : s.F = st.F := (Store.accepted_tree _ _ _ _ hr').2.1.1
    (hsub _ (Store.cache_invariants _ _ _ _ (hre _ hr₀)).1)
    (hhi (Store.cache_invariants _ _ _ _ hr).1)
    (congrArg (fun Φ : Frame _ => Φ.F.root) (hs.symm.trans hf))
  exact he ▸ hanc

/-- Height at an honest holder transports into the actual cast store. -/
theorem cast_high_of_highAt (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {v : V} {j : Nat} {st : Store (params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (params (Reads.atCut r v j))).genesisPayload)
    (hhi : st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree)
    {P : Beacon (Fintype.card V)} (hP : P ∈ st.tree) {H : Nat} (h : HighAt r H P.root) :
    H + 1 ≤ (st.σ P.root).h := by
  obtain ⟨x, i, -, -, X, hX, hXr, hh⟩ := highAt_iff.mp h
  have hinj := (heldBlocks_coherent hv hnc).1
  have hsub : st.tree ⊆ HeldBlocks r := fun _ h => mem_heldBlocks.mpr ⟨_, _, hhi h⟩
  have hxi : (Reads.atCut r x i).node.fg.tree ⊆ HeldBlocks r :=
    fun _ h => mem_heldBlocks.mpr ⟨_, _, h⟩
  have he : X = P := hinj (hxi hX) (hsub hP) hXr
  subst X
  have hreach := (AC.nodeChain_iff.mp (nodeChain_atCut r x i)).1
  rw [← ProtocolBlocks.σ_eq_of_mem hreach hr hinj hxi hsub hX hP]
  exact hh

/-- A drained run has fewer horizon-faulty validators than the FG quorum threshold. -/
theorem cast_fg_honest_quorum {g aR z : Time} {u : Nat} (hD : DrainedAt ep r g aR u z)
    (v : V) (j : Nat) :
    {k : Fin (Fintype.card V) | r.2.point.HonestAt (r.2.key k) r.2.horizon}ᶜ.ncard <
      (params (Reads.atCut r v j)).toParams.fg.q := by
  have he : {k : Fin (Fintype.card V) | r.2.point.HonestAt (r.2.key k) r.2.horizon}ᶜ =
      r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
    ext k
    simp [EnvPoint.HonestAt]
  have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V := hD.2.2.1.2.1.1
  have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [hf])
  rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
  · change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  · rw [r.2.key.surjective.range_eq]
    exact Set.subset_univ _

/-- A released FG row in the half-open first delta of a slot was signed at its start. -/
theorem fg_release_time_eq_slot_start {v : V} {i s : Nat} {t : Time}
    (hs : r.2.SendsAt v i t) {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (ho : o ∈ r.2.releasesAt i) {att : Goldilocks.FG.Att (Fintype.card V)}
    (hm : o.msg = .data (.fg att))
    (hlo : 4 * r.1.ΔAC * s ≤ t) (hhi : t < 4 * r.1.ΔAC * s + r.1.ΔAC) :
    t = 4 * r.1.ΔAC * s := by
  obtain ⟨he, -, hw, -, pre, post, hds, hatt⟩ :=
    FGProjection.RunCuts.released_fg_attest r.2 hs ho hm
  let L := (Family.tickPre r v i t pre).1.st
  have hA : FGProjection.Calls.AttestsAt L att := by
    rw [show L = _ from congrArg (fun x => x.1.st) (Family.tickPre_eq r v i t pre)]
    exact hatt
  have ht := (Family.nodeStepOn_tickPre r
    ((Family.nodeLift_true _).on fun _ => True).toStep v he hw trivial hds trivial).2.2
  have hp := (FGProjection.Calls.attestsAt_iff.mp hA).1
  rw [show L.time = t from ht] at hp
  change r.1.ΔAC ∣ t at hp
  have hdvd : r.1.ΔAC ∣ t - 4 * r.1.ΔAC * s :=
    dvd_sub hp (dvd_mul_of_dvd_left (dvd_mul_left r.1.ΔAC 4) _)
  exact Int.eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_nonneg_of_lt (sub_nonneg.mpr hlo)
    (by linarith only [hhi]) hdvd)

/-- A source indexed by its row's release has a slot-start counted ballot no later than its
attest tick if the release precedes the source slot's HEAD deadline. The counted ballot also
rules out a release before slot start. -/
private theorem counted_at_slot_start_of_release_event (hv : (epbsSystem ep V).Valid r)
    {Q : Lock → Nat → Prop} {R : HeadVote (Fintype.card V) → Prop}
    (hC : ∀ L n, Q L n → ∃ c j, j < n ∧ EmittedAt r c j ∧ c.slot = L.slot ∧
      BallotAbove r L.target.root c ∧ R c) {L : Lock}
    {v : V} {i : Nat} {t : Time} (hs : r.2.SendsAt v i t)
    {o : (Model.protoOf (epbsFamily ep) r.1).Object} (ho : o ∈ r.2.releasesAt i)
    {att : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg att))
    (hL : Q L (i + 1)) (hhi : t < 4 * r.1.ΔAC * L.slot + r.1.ΔAC) :
    t = 4 * r.1.ΔAC * L.slot ∧ r.2.events[i]? = some (.tick v t) ∧
      ∃ c j, j ≤ i ∧ EmittedAt r c j ∧ c.slot = L.slot ∧
        BallotAbove r L.target.root c ∧ evtTime r j = t ∧ R c := by
  obtain ⟨c, j, hj, hc, hcS, hAbove, hR⟩ := hC L (i + 1) hL
  obtain ⟨he, -, -, -, -⟩ := FGProjection.RunCuts.released_fg_attest r.2 hs ho hm
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have ht : r.2.cutTime (i + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
  have hjt := cutTime_le hv (a := j + 1) (b := i + 1) (by omega) hi
  rw [ht] at hjt
  have hlo := (emittedAt_time hv hc).1
  rw [hcS] at hlo
  have hstart := fg_release_time_eq_slot_start hs ho hm (hlo.trans hjt) hhi
  exact ⟨hstart, he, c, j, by omega, hc, hcS, hAbove, le_antisymm hjt (hstart.symm ▸ hlo), hR⟩

/-- The slot-start timing of the release and its counted ballot. -/
theorem counted_at_slot_start_of_release (hv : (epbsSystem ep V).Valid r)
    {Q : Lock → Nat → Prop} (hC : CountedBefore r Q) {L : Lock}
    {v : V} {i : Nat} {t : Time} (hs : r.2.SendsAt v i t)
    {o : (Model.protoOf (epbsFamily ep) r.1).Object} (ho : o ∈ r.2.releasesAt i)
    {att : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg att))
    (hL : Q L (i + 1)) (hhi : t < 4 * r.1.ΔAC * L.slot + r.1.ΔAC) :
    t = 4 * r.1.ΔAC * L.slot ∧ ∃ c j, EmittedAt r c j ∧ c.slot = L.slot ∧
      BallotAbove r L.target.root c ∧ evtTime r j = t := by
  obtain ⟨hstart, -, c, j, -, hc, hcS, hAbove, hjt, -⟩ :=
    counted_at_slot_start_of_release_event hv (R := fun _ => True) (fun L n h => by
      obtain ⟨c, j, hj, hc, hcs, ha⟩ := countedBefore_iff.mp hC L n h
      exact ⟨c, j, hj, hc, hcs, ha, trivial⟩) hs ho hm hL hhi
  exact ⟨hstart, c, j, hc, hcS, hAbove, hjt⟩

open FGProjection.Calls in
/-- Before a voter's deadline tick, an item was seen at a strictly earlier time.
Deliveries at the deadline follow that tick; an own proposal is only released at a slot start. -/
theorem held_row_released_before_deadline_tick (hv : (epbsSystem ep V).Valid r)
    {v : V} {j s : Nat} {d : Time}
    (he : r.2.events[j]? = some (.tick v (4 * r.1.ΔAC * s + r.1.ΔAC)))
    (hd : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ d)
    {Y : Beacon (Fintype.card V)} (hY : Y ∈ (Reads.atCut r v (j + 1)).node.fg.tree)
    {att : Goldilocks.FG.Att (Fintype.card V)} (ha : att ∈ Y.fgPayload)
    (hh : r.2.point.HonestAt (r.2.key att.val) d) :
    ∃ i < j, ∃ t o, t < 4 * r.1.ΔAC * s + r.1.ΔAC ∧
      r.2.SendsAt (r.2.key att.val) i t ∧ o ∈ r.2.releasesAt i ∧ o.msg = .data (.fg att) := by
  let T : Time := 4 * r.1.ΔAC * s + r.1.ΔAC
  have hj := (List.getElem?_eq_some_iff.mp he).1
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hv' : r.2.ExecutionValid := hv
  obtain rfl | ⟨o, ho, item, hm, hau, -, hatt⟩ :=
    FGProjection.Calls.prov_iff.mp ((treeFrom_stateBefore r.2 (hn' := hn) (j + 1) v).prov hY)
  · cases ha
  obtain ⟨x, hx, hxa, hxm⟩ := hatt att ha
  have hsrc : Src r.2 v (j + 1) o :=
    ((held_iff.mp (held_stateBefore r.2 (j + 1) v)).1 o ho).self
  have hphase {k : Nat} {O : Wire.Object (Fintype.card V)} {t : Time}
      (hk : k < j + 1) (hd : r.2.events[k]? = some (.deliver v O t)) : t < T := by
    have hkl := (List.getElem?_eq_some_iff.mp hd).1
    have hne : k ≠ j := by rintro rfl; rw [he] at hd; cases hd
    have hp := List.pairwise_iff_getElem.mp hv'.sorted k j hkl hj (by omega)
    rw [Option.some.inj ((List.getElem?_eq_getElem hkl).symm.trans hd),
      Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans he)] at hp
    rcases hp with h | ⟨-, h⟩
    · exact h
    · exact (by decide : ¬ (2 : Nat) ≤ 1) h |>.elim
  have hret {k : Nat} {τ : Time} {O : Wire.Object (Fintype.card V)}
      (hk : k < j + 1) (ht : τ < T)
      (hc : (r.2.SendsAt v k τ ∧ O ∈ r.2.releasesAt k) ∨
        r.2.events[k]? = some (.deliver v O τ)) (hxO : x ∈ O.parts) :
      ∃ i < j, ∃ t o, t < T ∧ r.2.SendsAt (r.2.key att.val) i t ∧
        o ∈ r.2.releasesAt i ∧ o.msg = .data (.fg att) := by
    have hkT : evTime r.2 k = τ := hc.elim (fun h => sendsAt_time r.2 h.1) evTime_of
    obtain ⟨i, hik, t, hs, ho⟩ := signed_part_released r.2 hv' hc hxO hxa
      (fun hf => hh (r.2.faultyAt_mono (ht.le.trans hd) hf))
    have hle := evTime_mono r.2 hv hik
    rw [sendsAt_time r.2 hs, hkT] at hle
    have hlt : i < j := lt_of_le_of_ne (by omega) (by
      rintro rfl
      have h : T = t := (evTime_of he).symm.trans (sendsAt_time r.2 hs)
      exact (not_lt_of_ge h.le) (hle.trans_lt ht))
    exact ⟨i, hlt, t, x, hle.trans_lt ht, hs, ho, hxm⟩
  rcases (src_iff r.2).mp hsrc with ⟨k, hk, O, τ, hd, hO⟩ | ⟨k, hk, τ, hs, hO⟩
  · exact hret hk (hphase hk hd) (Or.inr hd) (Model.Obj.Contains.trans hO hx)
  have htime := (released_proposer_item_tick (r := r) ⟨k, hs, hO⟩ hm hau).2.1
  have hle := evTime_mono r.2 hv (Nat.le_of_lt_succ hk)
  rw [sendsAt_time r.2 hs, evTime_of he] at hle
  refine hret hk (lt_of_le_of_ne hle ?_) (Or.inl ⟨hs, hO⟩) hx
  intro hEq
  have hdvd : 4 * r.1.ΔAC ∣ T := ⟨Y.slot, hEq.symm.trans htime⟩
  have hΔ : (0 : Time) < r.1.ΔAC := r.1.ΔAC_pos
  have hdiv : 4 * r.1.ΔAC ∣ r.1.ΔAC := by
    simpa [T] using dvd_sub hdvd (dvd_mul_right (4 * r.1.ΔAC) (s : Time))
  exact hΔ.ne' (Int.eq_zero_of_dvd_of_nonneg_of_lt hΔ.le (by linarith) hdiv)

/-- Before its deadline a HEAD names a beacon of the current slot. The status of the
anchor is immaterial here: the early gate requires readiness, so no retreat occurs. -/
theorem early_cast_target_slot (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (ht : q.time < 4 * r.1.ΔAC * a.slot + r.1.ΔAC) :
    ∃ B ∈ q.frame.tree, B.root = a.target.root ∧ B.slot = a.slot := by
  classical
  let sp := params (Reads.atCut r v j)
  obtain ⟨A, -, hs, -, -, hinj, -, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq ha
  have hearly : q.time < sp.ts (sp.slot q.time) + sp.Δ := by
    rw [← hs]; exact ht
  have hW := walk_root_mem A q.frame q.time (cast_frame_F_mem r hv hq ha) false
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  rcases hw : AC.walk sp A q.frame q.time false with ⟨U, X, d⟩
  rw [hw] at hW he
  dsimp only at hW he
  obtain ⟨B, hB, hBr⟩ := hW
  obtain ⟨hbM, hbR⟩ := AC.beacon_spec (sp := sp) (Φ := q.frame) (x := X) ⟨B, hB, hBr⟩
  have hb : AC.beacon sp q.frame X = B := hinj hbM hB (hbR.trans hBr.symm)
  have hd : d.head = AC.beacon sp q.frame X :=
    (congrArg (fun w : State sp.n × Node × _ => w.2.2.head) hw).symm.trans
      (congrArg (fun w : State sp.n × Node × _ => AC.beacon sp q.frame w.2.1) hw)
  split at he
  · cases he
  rename_i hgate
  have hwins := not_or.mp (not_or.mp (not_and.mp hgate hearly)).2
  rw [ite_eq_left (Classical.not_not.mp hwins.2)] at he
  split at he
  · cases he
  rw [List.mem_singleton] at he
  subst e
  cases hm
  exact ⟨B, hB, by rw [relabel_root]; simpa [AC.present] using hBr,
    (hd.trans hb) ▸ Classical.not_not.mp hwins.1⟩

/-- At an early HEAD cast, a held honest row comes from an earlier slot or from a
slot-start attest tick. In the latter case its counted HEAD precedes or is in that tick. -/
theorem early_cast_row_source_by (hv : (epbsSystem ep V).Valid r)
    {v : V} {j s : Nat} (hj : j < r.2.events.length)
    (ht : evtTime r j < 4 * r.1.ΔAC * s + r.1.ΔAC)
    {Y : Beacon (Fintype.card V)} (hY : Y ∈ (Reads.atCut r v (j + 1)).node.fg.tree)
    {att : Goldilocks.FG.Att (Fintype.card V)} (hatt : att ∈ Y.fgPayload)
    (hh : r.2.point.HonestAt (r.2.key att.val) r.2.horizon)
    {Q : Lock → Nat → Prop}
    (hC : ∀ L n, Q L n → ∃ c k, k < n ∧ EmittedAt r c k ∧ c.slot = L.slot ∧
      BallotAbove r L.target.root c ∧ r.2.point.HonestAt (r.2.key c.signer) r.2.horizon)
    {H : Nat} (hA : ∀ i w t o, i < j → r.2.SendsAt w i t → o ∈ r.2.releasesAt i →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → H < a.h →
        ∃ l, Q l (i + 1) ∧ ∃ T ∈ HeldBlocks r, T.root = a.T ∧
          ∃ L ∈ HeldBlocks r, L.root = l.target.root ∧ Goldilocks.Anc (HeldBlocks r) T L)
    (hH : H < att.h) :
    ∃ L i, i < j ∧ Q L (i + 1) ∧
      (L.slot < s ∨ L.slot = s ∧
        r.2.events[i]? = some (.tick (r.2.key att.val) (4 * r.1.ΔAC * s)) ∧
        ∃ c k, k ≤ i ∧ EmittedAt r c k ∧ c.slot = s ∧
          BallotAbove r L.target.root c ∧ evtTime r k = 4 * r.1.ΔAC * s ∧
          r.2.point.HonestAt (r.2.key c.signer) r.2.horizon) ∧
      ∃ T ∈ HeldBlocks r, T.root = att.T ∧
        ∃ O ∈ HeldBlocks r, O.root = L.target.root ∧ Goldilocks.Anc (HeldBlocks r) T O := by
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨i, hij, t, o, hs, ho, hm⟩ := held_att_released_before hv hn hY hatt hh
  obtain ⟨L, hL, hline⟩ := hA i _ t o hij hs ho hh att hm hH
  refine ⟨L, i, hij, hL, ?_, hline⟩
  rcases lt_or_ge L.slot s with hlt | hge
  · exact Or.inl hlt
  have hΔ := r.1.ΔAC_pos
  have hmono (k l : Nat) (hkl : k ≤ l) : 4 * r.1.ΔAC * k ≤ 4 * r.1.ΔAC * l :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hkl) (by linarith)
  obtain ⟨hit, -, -, -, -⟩ := FGProjection.RunCuts.released_fg_attest r.2 hs ho hm
  have hitime : r.2.cutTime (i + 1) = t := by simp only [Model.Run.cutTime, hit]; rfl
  have htj : t ≤ evtTime r j := hitime ▸ cutTime_le hv (Nat.succ_le_succ hij.le) hj
  obtain ⟨hstart, he, c, k, hki, hc, hcs, hAbove, hct, hHon⟩ :=
    counted_at_slot_start_of_release_event hv hC hs ho hm hL (by linarith [hmono s L.slot hge])
  have hEq : L.slot = s := by
    by_contra hne
    have hgap := hmono (s + 1) L.slot (by omega)
    push_cast at hgap
    linarith
  rw [hEq] at hstart hcs
  exact Or.inr ⟨hEq, hstart ▸ he, c, k, hki, hc, hcs, hAbove, hct.trans hstart, hHon⟩

/-- Early row provenance from run-wide attestation sourcing. -/
theorem early_cast_row_source (hv : (epbsSystem ep V).Valid r)
    {v : V} {j s : Nat} (hj : j < r.2.events.length)
    (ht : evtTime r j < 4 * r.1.ΔAC * s + r.1.ΔAC)
    {Y : Beacon (Fintype.card V)} (hY : Y ∈ (Reads.atCut r v (j + 1)).node.fg.tree)
    {att : Goldilocks.FG.Att (Fintype.card V)} (hatt : att ∈ Y.fgPayload)
    (hh : r.2.point.HonestAt (r.2.key att.val) r.2.horizon)
    {Q : Lock → Nat → Prop}
    (hC : ∀ L n, Q L n → ∃ c k, k < n ∧ EmittedAt r c k ∧ c.slot = L.slot ∧
      BallotAbove r L.target.root c ∧ r.2.point.HonestAt (r.2.key c.signer) r.2.horizon)
    {H : Nat} (hA : AttSourcedByLock r Q H)
    (hH : H < att.h) :
    ∃ L i, i < j ∧ Q L (i + 1) ∧
      (L.slot < s ∨ L.slot = s ∧
        r.2.events[i]? = some (.tick (r.2.key att.val) (4 * r.1.ΔAC * s)) ∧
        ∃ c k, k ≤ i ∧ EmittedAt r c k ∧ c.slot = s ∧
          BallotAbove r L.target.root c ∧ evtTime r k = 4 * r.1.ΔAC * s ∧
          r.2.point.HonestAt (r.2.key c.signer) r.2.horizon) ∧
      ∃ T ∈ HeldBlocks r, T.root = att.T ∧
        ∃ O ∈ HeldBlocks r, O.root = L.target.root ∧ Goldilocks.Anc (HeldBlocks r) T O :=
  early_cast_row_source_by hv hj ht hY hatt hh hC
    (fun i w t o _ => attSourcedByLock_iff.mp hA i w t o) hH

/-- **Same-slot carrier at an early cast.** The receiver already has a current-slot block
in its cast frame. When the source's line extends to the honest proposal of that slot,
this local block is the proposal and carries the line without waiting for relay. -/
theorem early_cast_carrier_of_proposed (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (ht : q.time < 4 * r.1.ΔAC * a.slot + r.1.ΔAC) (hs : 0 < a.slot)
    {st : Store (params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (params (Reads.atCut r v j))).genesisPayload)
    (hf : q.frame = eraseFrame st.toFrame)
    (hhi : st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree)
    {P E O W : Beacon (Fintype.card V)} (hP : P ∈ st.tree)
    (hEO : Goldilocks.Anc (HeldBlocks r) E O) (hO : O ∈ HeldBlocks r)
    (hOP : RootsComparable r O.root P.root) (hOW : Goldilocks.Anc (HeldBlocks r) O W)
    (hW : W ∈ HeldBlocks r) (hWs : W.slot = a.slot)
    {i : Nat} (hPr : Proposed ep r i W)
    (hh : r.2.point.HonestAt (r.2.key W.proposer) q.time) :
    st.Anc E P ∨ ∃ C ∈ st.tree, C.slot = a.slot ∧ st.Anc E C ∧ st.Anc P C := by
  have hcoh := heldBlocks_coherent hv hnc
  have hsub : st.tree ⊆ HeldBlocks r := fun _ h => mem_heldBlocks.mpr ⟨_, _, hhi h⟩
  rcases rootsComparable_iff.mp hOP O hO rfl P (hsub hP) rfl with h | hPO
  · exact Or.inl (storeAnc_of_held_anc hcoh hr hsub (hEO.trans h) hP)
  obtain ⟨B, hB, -, hBs⟩ := early_cast_target_slot hv hq ha ht
  have hWslot : W.slot = (a.slot - 1) + 1 := by omega
  have hBslot : B.slot = (a.slot - 1) + 1 := by omega
  have hBW := slot_succ_tree_unique r hv hWslot hPr hq ha hh B hB hBslot
  rw [hf] at hB
  obtain ⟨C, hC, rfl⟩ := hB
  have hCr := congrArg (fun B : Beacon (Fintype.card V) => B.root) hBW
  obtain rfl : C = W := hcoh.1 (hsub hC.1) hW hCr
  exact Or.inr ⟨C, hC.1, hBs, storeAnc_of_held_anc hcoh hr hsub (hEO.trans hOW) hC.1,
    storeAnc_of_held_anc hcoh hr hsub (hPO.trans hOW) hC.1⟩

/-- **Slot-start relay by the HEAD deadline.** A block held by an honest node at slot start
reaches a joined voter strictly before its deadline cast, when above its pre-event finalized
block. Unlike the preceding-slot relay, this does not assert a pre-freeze timestamp. -/
theorem slot_start_block_at_deadline_cast (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {B : Beacon (Fintype.card V)}
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hvh : r.2.point.HonestAt v (evtTime r j)) (hjz : evtTime r j ≤ z)
    (hj : evtTime r j = 4 * r.1.ΔAC * a.slot + r.1.ΔAC)
    (hg : g ≤ 4 * r.1.ΔAC * a.slot)
    {x : V} {i : Nat} (hi : i ≤ r.2.events.length)
    (hxh : r.2.point.HonestAt x (r.2.cutTime i))
    (hB : B ∈ (Reads.atCut r x i).node.fg.tree)
    (hit : r.2.cutTime i ≤ 4 * r.1.ΔAC * a.slot)
    (hFB : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F B) :
    B ∈ (Reads.atCut r v j).node.fg.tree := by
  obtain ⟨⟨-, hjl, e, he, -⟩, -, -, -⟩ := head_cast_sends hv hq ha
  rcases tree_first x hB with h0 | ⟨k, hk, hnew, hheld⟩
  · have hb : B ∈ (Reads.atCut r v 0).node.fg.tree := h0
    exact fg_blocks_mono hv v (Nat.zero_le _) hb
  obtain ⟨haccept, -⟩ := new_block hv x hnew hheld
  have hki : evtTime r k ≤ r.2.cutTime i :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (k + 1) i (Nat.succ_le_of_lt hk) hi
  have hxk : r.2.point.HonestAt x (evtTime r k) :=
    fun hf => hxh (r.2.point.faultyAt_mono hki hf)
  have hprev : (4 * r.1.ΔAC * (a.slot - 1 : Nat) : Time) ≤ 4 * r.1.ΔAC * a.slot := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le a.slot 1)
      (by linarith [r.1.ΔAC_pos])
  have hd (m) (hm : m ≤ j) :
      deadline r v m (max (evtTime r k) g) r.1.ΔAC ≤ evtTime r j := by
    rw [hj]
    have h := deadline_le (r := r) (y := v) (k := m) (τ := max (evtTime r k) g)
      (δ := r.1.ΔAC) (S := 4 * r.1.ΔAC * a.slot) (fun l hl hR =>
        (head_cast_restarts hv hq ha l (hl.trans hm) hR).trans hprev)
    exact h.trans (add_le_add_left (max_le (max_le (hki.trans hit) hg) le_rfl) _)
  obtain ⟨m, hm, haM, htM⟩ := hnet.block x k B hxk (Or.inl haccept) v j hvh
    ⟨hjl, List.ne_nil_of_mem he⟩ hjz (hd j le_rfl) hFB
  have hlt : m < j := lt_of_le_of_ne hm (by rintro rfl; exact (htM.trans_le (hd m le_rfl)).false)
  exact fg_blocks_mono hv v (Nat.succ_le_of_lt hlt) (accept_tree hv haM)

/-- **Same-slot carrier at a deadline cast.** A counted ballot for the row's source,
emitted by slot start, supplies the current-slot carrier if the entry is not below `P`. -/
theorem deadline_cast_carrier (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hvh : r.2.point.HonestAt v (evtTime r j)) (hjz : evtTime r j ≤ z)
    (hj : evtTime r j = 4 * r.1.ΔAC * a.slot + r.1.ΔAC)
    (hg : g ≤ 4 * r.1.ΔAC * a.slot)
    {st : Store (params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (params (Reads.atCut r v j))).genesisPayload)
    (hlo : (Reads.atCut r v j).node.fg.tree ⊆ st.tree)
    (hhi : st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree)
    {P E O : Beacon (Fintype.card V)} (hP : P ∈ st.tree)
    (hFP : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F P)
    (hEO : Goldilocks.Anc (HeldBlocks r) E O) (hO : O ∈ HeldBlocks r)
    (hOP : RootsComparable r O.root P.root)
    {c : HeadVote (Fintype.card V)} {i : Nat} (hc : EmittedAt r c i)
    (hcS : c.slot = a.slot) (hci : evtTime r i ≤ 4 * r.1.ΔAC * a.slot)
    (hcO : BallotAbove r O.root c) :
    st.Anc E P ∨ ∃ W ∈ st.tree, W.slot = a.slot ∧ st.Anc E W ∧ st.Anc P W := by
  have hcoh := heldBlocks_coherent hv hnc
  have hsub : st.tree ⊆ HeldBlocks r := fun _ h => mem_heldBlocks.mpr ⟨_, _, hhi h⟩
  have localAnc {A B : Beacon (Fintype.card V)} (h : Goldilocks.Anc (HeldBlocks r) A B)
      (hB : B ∈ st.tree) : st.Anc A B := by
    induction h with
    | refl => exact .refl
    | tail _ he ih =>
      obtain ⟨X, hX, hXr⟩ := Consensus.EpbsGoldilocks.Store.parent_held hr hB he.2.2
      obtain rfl := hcoh.1 (hsub hX) he.1 hXr
      exact (ih hX).tail ⟨hX, hB, he.2.2⟩
  rcases rootsComparable_iff.mp hOP O hO rfl P (hsub hP) rfl with h | hPO
  · exact Or.inl (localAnc (hEO.trans h) hP)
  right
  obtain ⟨X, hX, hXr, W, hW, hWr, hXW⟩ := ballotAbove_iff.mp hcO
  obtain rfl : X = O := hcoh.1 (honestBlocks_subset_held hX) hO hXr
  obtain ⟨p, hp, hpc, hph⟩ := emittedAt_iff.mp hc
  obtain ⟨W', hW', hWr'⟩ := emitted_target_held hv hp hpc
  obtain rfl : W = W' := hcoh.1 (honestBlocks_subset_held hW)
    (mem_heldBlocks.mpr ⟨_, _, hW'⟩) (hWr.trans hWr'.symm)
  have ht := (head_cast_sends hv hp hpc).2.1
  have hpi : p.time ≤ 4 * r.1.ΔAC * a.slot := ht ▸ hci
  have hΔ := r.1.ΔAC_pos
  obtain ⟨D, hD, hDr, hDs⟩ := early_cast_target_slot hv hp hpc (by rw [hcS]; linarith)
  obtain ⟨S, hf, hS, -, -, -, -, -⟩ := castFrame_facts hv hp hpc
  rw [hf] at hD
  obtain ⟨C, hC, rfl⟩ := hD
  have hCs : C = W := hcoh.1 (mem_heldBlocks.mpr ⟨_, _, hS hC.1⟩)
    (honestBlocks_subset_held hW) (hDr.trans hWr.symm)
  have hWh : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (i + 1)) := by
    change r.2.point.HonestAt _ (evtTime r i)
    rwa [ht]
  have hi := emittedAt_lt_length hv hc
  have hPOW := hPO.trans (hXW.mono honestBlocks_subset_held)
  have haw := store_anc_of_held_anc hcoh hPOW hW'
  have hFs := hFP.trans (haw.mono (store_subset_honestBlocks hv hi hWh))
  have hWs := hlo (slot_start_block_at_deadline_cast hv hnet hq ha hvh hjz hj hg hi hWh hW' hci hFs)
  exact ⟨W, hWs, hCs ▸ hDs.trans hcS, localAnc (hEO.trans (hXW.mono honestBlocks_subset_held)) hWs,
    localAnc hPOW hWs⟩

/-- **A high row's witness at the deadline tick.** Every high held row is either sourced
by an earlier lock or has its same-slot carrier at this tick. -/
theorem deadline_tick_row_carrier_by (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hvh : r.2.point.HonestAt v (evtTime r j)) (hjz : evtTime r j ≤ z)
    (he : r.2.events[j]? = some (.tick v (4 * r.1.ΔAC * a.slot + r.1.ΔAC)))
    (hg : g ≤ 4 * r.1.ΔAC * a.slot)
    {st : Store (params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (params (Reads.atCut r v j))).genesisPayload)
    (hlo : (Reads.atCut r v j).node.fg.tree ⊆ st.tree)
    (hhi : st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree)
    {P Y : Beacon (Fintype.card V)} (hP : P ∈ st.tree) (hY : Y ∈ st.tree)
    (hFP : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F P)
    {Q : Lock → Nat → Prop} (hC : CountedBefore r Q) {H : Nat} (hA : AttSourcedByLockBy r Q H z)
    (hLines : ∀ L n, n ≤ j → Q L n → RootsComparable r L.target.root P.root)
    {att : Goldilocks.FG.Att (Fintype.card V)} (hatt : att ∈ Y.fgPayload)
    (hh : r.2.point.HonestAt (r.2.key att.val) r.2.horizon) (hH : H < att.h) :
    ∃ L n, n ≤ j ∧ Q L n ∧ L.slot ≤ a.slot ∧
      ∃ E ∈ HeldBlocks r, E.root = att.T ∧
        (L.slot < a.slot ∨ st.Anc E P ∨ ∃ W ∈ st.tree, W.slot = a.slot ∧ st.Anc E W ∧ st.Anc P W) ∧
        ∃ O ∈ HeldBlocks r, O.root = L.target.root ∧ Goldilocks.Anc (HeldBlocks r) E O := by
  have hhor := (show r.2.ExecutionValid from hv).in_horizon _ (List.mem_of_getElem? he)
  obtain ⟨i, hij, t, o, ht, hs, ho, hm⟩ :=
    held_row_released_before_deadline_tick hv he hhor.2 (hhi hY) hatt hh
  have hj : evtTime r j = 4 * r.1.ΔAC * a.slot + r.1.ΔAC := by
    simp only [evtTime, Model.Run.cutTime, he]; rfl
  have hiz : r.2.cutTime (i + 1) ≤ z :=
    (cutTime_le hv (by omega : i + 1 ≤ j + 1) (List.getElem?_eq_some_iff.mp he).1).trans hjz
  obtain ⟨L, hL, T, hT, hTr, O, hO, hOr, hTO⟩ :=
    attSourcedByLockBy_iff.mp hA i _ t o hs ho hiz hh att hm hH
  rcases lt_or_ge L.slot a.slot with hlt | hge
  · exact ⟨L, i + 1, hij, hL, hlt.le, T, hT, hTr, Or.inl hlt, O, hO, hOr, hTO⟩
  have hΔ := r.1.ΔAC_pos
  have hTs : 4 * r.1.ΔAC * (a.slot : Time) ≤ 4 * r.1.ΔAC * L.slot :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hge) (by linarith)
  obtain ⟨hstart, c, k, hc, hcL, hcO, hk⟩ :=
    counted_at_slot_start_of_release hv hC hs ho hm hL (by linarith)
  have hEq : L.slot = a.slot := by
    by_contra hn
    have hlt : ((a.slot : Time) + 1) ≤ L.slot := by
      exact_mod_cast (show a.slot + 1 ≤ L.slot by omega)
    have hgap := mul_le_mul_of_nonneg_left hlt (show 0 ≤ 4 * r.1.ΔAC by linarith)
    rw [mul_add, mul_one] at hgap
    linarith
  refine ⟨L, i + 1, hij, hL, hEq.le, T, hT, hTr, Or.inr ?_, O, hO, hOr, hTO⟩
  have hk' : evtTime r k ≤ 4 * r.1.ΔAC * a.slot := by rw [hk, hstart, hEq]
  exact deadline_cast_carrier hv hnc hnet hq ha hvh hjz hj hg hr hlo hhi hP hFP hTO hO
    (hOr.symm ▸ hLines L (i + 1) hij hL) hc (hcL.trans hEq) hk' (hOr.symm ▸ hcO)

/-- Deadline row provenance from run-wide attestation sourcing. -/
theorem deadline_tick_row_carrier (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hvh : r.2.point.HonestAt v (evtTime r j)) (hjz : evtTime r j ≤ z)
    (he : r.2.events[j]? = some (.tick v (4 * r.1.ΔAC * a.slot + r.1.ΔAC)))
    (hg : g ≤ 4 * r.1.ΔAC * a.slot)
    {st : Store (params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (params (Reads.atCut r v j))).genesisPayload)
    (hlo : (Reads.atCut r v j).node.fg.tree ⊆ st.tree)
    (hhi : st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree)
    {P Y : Beacon (Fintype.card V)} (hP : P ∈ st.tree) (hY : Y ∈ st.tree)
    (hFP : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F P)
    {Q : Lock → Nat → Prop} (hC : CountedBefore r Q) {H : Nat} (hA : AttSourcedByLock r Q H)
    (hLines : ∀ L n, n ≤ j → Q L n → RootsComparable r L.target.root P.root)
    {att : Goldilocks.FG.Att (Fintype.card V)} (hatt : att ∈ Y.fgPayload)
    (hh : r.2.point.HonestAt (r.2.key att.val) r.2.horizon) (hH : H < att.h) :
    ∃ L n, n ≤ j ∧ Q L n ∧ L.slot ≤ a.slot ∧
      ∃ E ∈ HeldBlocks r, E.root = att.T ∧
        (L.slot < a.slot ∨ st.Anc E P ∨ ∃ W ∈ st.tree, W.slot = a.slot ∧ st.Anc E W ∧ st.Anc P W) ∧
        ∃ O ∈ HeldBlocks r, O.root = L.target.root ∧ Goldilocks.Anc (HeldBlocks r) E O :=
  deadline_tick_row_carrier_by hv hnc hnet hq ha hvh hjz he hg hr hlo hhi hP hY hFP hC
    hA.byTime hLines hatt hh hH

private theorem guard_step (T : Time) (s : Nat)
    (hslot : ∀ L : Local ep (Model.pubOf r.1), (params L).slot T = s)
    (ok : Wire.Object (Fintype.card V) → Prop) :
    NodeStepOn ok (fun τ => τ = T)
      (fun L : Local ep (Model.pubOf r.1) => (s : Int) ≤ L.node.ac.voted) := by
  have acStep (L : Local ep (Model.pubOf r.1)) (nd : Goldilocks.NodeState (epbsAC (params L)))
      (c : (epbsAC (params L)).Call) (hc : c ≠ .restart) (h : (s : Int) ≤ nd.ac.voted) :
      (s : Int) ≤ (Goldilocks.Node.acCall L.key nd T c).1.ac.voted := by
    change (s : Int) ≤ ((epbsAC (params L)).step L.key nd.ac _ T c).1.voted
    rcases Compat.step_voted (sp := params L) nd.ac (Goldilocks.Node.frame nd) T L.key c hc
      with he | he <;> rw [he]
    · exact h
    · rw [hslot L]
  refine ⟨fun L U _ _ h _ he => ?_, fun L U _ _ h _ _ hac => ?_,
    fun L m _ _ h ht _ => ?_, fun L B _ _ h ht _ => ?_, fun _ _ _ _ h _ => h,
    fun L t _ _ h ht => ?_⟩
  · rw [he]; exact h
  · obtain ⟨_, _, _, _, _, ha⟩ := hac
    rw [ha]; exact h
  · rw [ht]; exact acStep L L.node (.message m) nofun h
  · rw [ht]
    rcases Compat.onBlock_ac L.key L.node T B with he | ⟨fg, he⟩
    · rw [he]; exact h
    · rw [he]; exact acStep L {L.node with fg := fg} (.block B) nofun h
  · rw [ht]; exact acStep L L.node .tick nofun h

/-- At its deadline an honest, joined HEAD cast is on the tick, not on a later delivery. -/
theorem deadline_cast_is_tick (hv : (epbsSystem ep V).Valid r)
    {g : Time} (hHealthy : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal
      (epbsContract ep) g r) {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {a : HeadVote (Fintype.card V)}
    (ha : q.emittedHead = some a)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    (hs : 0 < a.slot)
    (hj : evtTime r j = 4 * r.1.ΔAC * a.slot + r.1.ΔAC) :
    r.2.events[j]? = some (.tick v (4 * r.1.ΔAC * a.slot + r.1.ΔAC)) := by
  let T : Time := 4 * r.1.ΔAC * a.slot + r.1.ΔAC
  have hΔ := r.1.ΔAC_pos
  have hslot (L : Family.Local ep (Model.pubOf r.1)) : (params L).slot T = a.slot := by
    refine ProtocolBlocks.slot_of_mem _ a.slot ?_ ?_
    · change 4 * r.1.ΔAC * (a.slot : Int) ≤ T
      dsimp [T]; linarith
    · change T < 4 * r.1.ΔAC * ((a.slot + 1 : Nat) : Int)
      dsimp [T]; linarith
  obtain ⟨⟨e, he, l, hl, em, hem, hm⟩, -⟩ := mem_talliesAt hv hq ha
  obtain ⟨t, htick | ⟨o, hdel⟩⟩ := sends_iff.mp (sends_of_entry he (fun h => h.head a
    (headEntry_iff.mpr ⟨l, hl, Or.inr ⟨em, hem, hm⟩⟩)))
  · have ht : t = T := by simpa only [evtTime, Model.Run.cutTime, htick, Model.Event.time] using hj
    change r.2.events[j]? = some (.tick v T)
    rwa [ht] at htick
  have ht : t = T := by simpa only [evtTime, Model.Run.cutTime, hdel, Model.Event.time] using hj
  subst t
  have hmem := List.mem_of_getElem? hdel
  have hT := hv.in_horizon _ hmem
  have hH := hv.honest_only _ hmem
  have hA := hv.deliver_awake _ _ _ hmem
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (hv.tick_total v T hT.1 hT.2 hH hA)
  have hB : max g 0 ≤ 4 * r.1.ΔAC * ((a.slot : Int) - 1) := by
    rw [show (a.slot : Int) - 1 = ((a.slot - 1 : Nat) : Int) by omega]
    exact max_le hg (by positivity)
  obtain ⟨-, -, -, hR⟩ := Compat.castReady_iff.mp (castReady_atCut hv v (max g 0 : Time)
    (fun _ _ h => WithBot.coe_le_coe.mpr (restart_event_le_gst_of_healthy hv hHealthy
      (List.mem_of_getElem? h))) k)
  have hGuard := voted_at_deadline hv hk (hR.trans (WithBot.coe_le_coe.mpr hB))
  have keyLe {i l : Nat} {A B} (hi : r.2.events[i]? = some A) (hl : r.2.events[l]? = some B)
      (hil : i < l) : Model.Event.keyLe A B := by
    have h1 := (List.getElem?_eq_some_iff.mp hi).1
    have h2 := (List.getElem?_eq_some_iff.mp hl).1
    rw [← (List.getElem?_eq_some_iff.mp hi).2, ← (List.getElem?_eq_some_iff.mp hl).2]
    exact List.pairwise_iff_getElem.mp hv.sorted i l h1 h2 hil
  have hkj : k < j := by
    rcases lt_trichotomy k j with h | rfl | h
    · exact h
    · rw [hk] at hdel; cases hdel
    · rcases keyLe hdel hk h with h | ⟨-, h⟩
      · exact (lt_irrefl _ h).elim
      · exact (by decide : ¬ (2 : Nat) ≤ 1) h |>.elim
  have hpres : ∀ i, k + 1 ≤ i → i ≤ j → (a.slot : Int) ≤ (Reads.atCut r v i).node.ac.voted := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hki hij
      by_cases heq : i = k
      · subst i; exact hGuard.ge
      have hki' : k < i := by omega
      refine Family.nodeStepOn_succ_exact r hv (guard_step T a.slot hslot _) v i ?_ ?_
        (ih (by omega) (by omega))
      · intro ev hev _
        exact le_antisymm ((keyLe hev hdel (by omega)).elim le_of_lt (fun h => h.1.le))
          ((keyLe hk hev hki').elim le_of_lt (fun h => h.1.le))
      · intro w hw
        have hwt : w = T := le_antisymm ((keyLe hw hdel (by omega)).elim le_of_lt (fun h => h.1.le))
          ((keyLe hk hw hki').elim le_of_lt (fun h => h.1.le))
        rcases keyLe hk hw hki' with h | ⟨-, h⟩
        · exact (not_lt_of_ge hwt.le) h
        · exact (by decide : ¬ (1 : Nat) ≤ 0) h
  obtain ⟨A, hCast, hlo, hhi, -⟩ := walkInput_of_head_cast_fresh r hv hq ha
  obtain ⟨-, -, hsl, -, -, -, -, -, -, -, -, -, -, -, -, -, hne, -, -⟩ := hCast
  rw [← hsl] at hhi hne
  exact (hne (le_antisymm hhi ((hpres j (by omega) le_rfl).trans hlo))).elim

/-- **The counted slot-start HEAD is on its signer's tick.** At the same time no delivery
can precede the attest tick, and a restart cannot emit a HEAD. -/
theorem head_at_slot_start_before_attest_tick (hv : (epbsSystem ep V).Valid r)
    {c : HeadVote (Fintype.card V)} {k i : Nat} {w : V} (hc : EmittedAt r c k)
    (ht : evtTime r k = 4 * r.1.ΔAC * c.slot) (hki : k ≤ i)
    (hi : r.2.events[i]? = some (.tick w (4 * r.1.ΔAC * c.slot))) :
    r.2.events[k]? = some (.tick (r.2.key c.signer) (4 * r.1.ΔAC * c.slot)) := by
  obtain ⟨q, hq, hqc, -⟩ := emittedAt_iff.mp hc
  obtain ⟨⟨e, he, l, hl, em, hem, hm⟩, -⟩ := mem_talliesAt hv hq hqc
  have hS := sends_of_entry he fun hs =>
    hs.head c (headEntry_iff.mpr ⟨l, hl, Or.inr ⟨em, hem, hm⟩⟩)
  obtain ⟨t, hTick | ⟨o, hDel⟩⟩ := sends_iff.mp hS
  · have ht' : t = 4 * r.1.ΔAC * c.slot := by
      simpa only [evtTime, Model.Run.cutTime, hTick, Model.Event.time] using ht
    rwa [ht'] at hTick
  have ht' : t = 4 * r.1.ΔAC * c.slot := by
    simpa only [evtTime, Model.Run.cutTime, hDel, Model.Event.time] using ht
  subst t
  have hk : k < i := by
    refine lt_of_le_of_ne hki ?_
    rintro rfl
    rw [hi] at hDel
    cases hDel
  have hkl := (List.getElem?_eq_some_iff.mp hDel).1
  have hil := (List.getElem?_eq_some_iff.mp hi).1
  have horder := List.pairwise_iff_getElem.mp hv.sorted k i hkl hil hk
  rw [(List.getElem?_eq_some_iff.mp hDel).2, (List.getElem?_eq_some_iff.mp hi).2] at horder
  rcases horder with h | ⟨-, h⟩
  · exact (lt_irrefl _ h).elim
  · exact ((by decide : ¬ (2 : Nat) ≤ 1) h).elim

/-- **Cast row sources.** Earlier sources need no same-slot carrier. At the deadline the
counted head's target relays in time; at an early cast the receiver already has the proposal
targeted by the slot-start counted ballot, using honest-proposal uniqueness. -/
theorem cast_rows_of_slot_start_proposal_by (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    (hOwn : ∀ {k s : Nat} {w : V}, 0 < s →
      r.2.events[k]? = some (.tick w (4 * r.1.ΔAC * s)) →
      ∀ {D : Beacon (Fintype.card V)}, D ∈ (Reads.atCut r w (k + 1)).node.fg.tree →
      D.slot = s → Proposed ep r k D ∧ D.proposer = r.2.ownKey w)
    {Q : Lock → Nat → Prop}
    (hCH : ∀ L n, Q L n → ∃ c k, k < n ∧ EmittedAt r c k ∧ c.slot = L.slot ∧
      BallotAbove r L.target.root c ∧ r.2.point.HonestAt (r.2.key c.signer) r.2.horizon)
    {H : Nat} (hA : AttSourcedByLockBy r Q H z)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hvh : r.2.point.HonestAt v q.time) (hjz : evtTime r j ≤ z) (hs : 0 < a.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    {st : Store (params (Reads.atCut r v (j + 1))).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (params (Reads.atCut r v (j + 1)))).genesisPayload)
    (hf : q.frame = eraseFrame st.toFrame)
    (hlo : (Reads.atCut r v j).node.fg.tree ⊆ st.tree)
    (hhi : st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree)
    {P : Beacon (Fintype.card V)} (hP : P ∈ st.tree) (hFP : st.Anc st.F P)
    (hLines : ∀ L n, n ≤ j → Q L n → RootsComparable r L.target.root P.root) :
    ∀ Y ∈ st.tree, ∀ att ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key att.val) r.2.horizon → H < att.h →
      ∃ L n, n ≤ j ∧ Q L n ∧ L.slot ≤ a.slot ∧
        (L.slot < a.slot ∨ ∃ T ∈ st.tree, T.root = att.T ∧ (st.Anc T P ∨
          ∃ W ∈ st.tree, W.slot = a.slot ∧ st.Anc T W ∧ st.Anc P W)) ∧
        ∃ T ∈ HeldBlocks r, T.root = att.T ∧
          ∃ O ∈ HeldBlocks r, O.root = L.target.root ∧ Goldilocks.Anc (HeldBlocks r) T O := by
  intro Y hY att hatt hh hhH
  obtain ⟨⟨-, hj, -⟩, htime, -, hdl⟩ := head_cast_sends hv hq ha
  have hvj : r.2.point.HonestAt v (evtTime r j) := htime.symm ▸ hvh
  have hAnc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F P :=
    Goldilocks.Anc.mono (store_subset_honestBlocks hv hj hvj)
      ((cast_pre_finalized_anc hv hq ha (st := st) hr hf hhi).trans (hFP.mono hhi))
  have local_row {E : Beacon (Fintype.card V)} (hEr : E.root = att.T)
      (h : st.Anc E P ∨ ∃ W ∈ st.tree, W.slot = a.slot ∧ st.Anc E W ∧ st.Anc P W) :
      ∃ T ∈ st.tree, T.root = att.T ∧ (st.Anc T P ∨
        ∃ W ∈ st.tree, W.slot = a.slot ∧ st.Anc T W ∧ st.Anc P W) := by
    have mem {W : Beacon (Fintype.card V)} (hW : W ∈ st.tree) (hEW : st.Anc E W) :
        E ∈ st.tree := by
      by_cases he : E = W
      · exact he.symm ▸ hW
      · exact (hEW.mem he).1
    have hE : E ∈ st.tree := by
      rcases h with hEP | ⟨W, hW, -, hEW, -⟩
      · exact mem hP hEP
      · exact mem hW hEW
    exact ⟨E, hE, hEr, h⟩
  rcases hdl.lt_or_eq with hEarly | hdl
  · obtain ⟨L, i, hij, hL, hcase, T, hT, hTr, O, hO, hOr, hTO⟩ :=
      early_cast_row_source_by hv hj hEarly (hhi hY) hatt hh hCH
        (fun i w t o hij hs ho => attSourcedByLockBy_iff.mp hA i w t o hs ho
          ((cutTime_le hv (by omega : i + 1 ≤ j + 1) hj).trans hjz)) hhH
    refine ⟨L, i + 1, by omega, hL, ?_, ?_, T, hT, hTr, O, hO, hOr, hTO⟩
    · exact hcase.elim Nat.le_of_lt (fun h => h.1.le)
    rcases hcase with hlt | ⟨-, htick, c, k, hk, hc, hcs, hcO, hct, hcH⟩
    · exact Or.inl hlt
    refine Or.inr (local_row hTr ?_)
    have hTick := head_at_slot_start_before_attest_tick hv hc (hcs.symm ▸ hct) hk (hcs.symm ▸ htick)
    have hcoh := heldBlocks_coherent hv hnc
    obtain ⟨p, hp, hpc, -⟩ := emittedAt_iff.mp hc
    have hΔ := r.1.ΔAC_pos
    obtain ⟨B, hB, hBr, hBs⟩ := early_cast_target_slot hv hp hpc (by
      rw [← (head_cast_sends hv hp hpc).2.1, hcs, hct]; linarith)
    obtain ⟨S, hSf, hS, -, -, -, -, -⟩ := castFrame_facts hv hp hpc
    rw [hSf] at hB
    obtain ⟨W, hW, rfl⟩ := hB
    have hWh := hS hW.1
    have hHeld : W ∈ HeldBlocks r := mem_heldBlocks.mpr ⟨_, _, hWh⟩
    obtain ⟨hPr, hWp⟩ := hOwn (hcs.symm ▸ hs) hTick hWh hBs
    obtain ⟨R, hR, hRr, W', hW', hWr', hRW⟩ := ballotAbove_iff.mp hcO
    have hRO : R = O := hcoh.1 (honestBlocks_subset_held hR) hO (hRr.trans hOr.symm)
    have hWW : W' = W := hcoh.1 (honestBlocks_subset_held hW') hHeld (hWr'.trans hBr.symm)
    have hWH : r.2.point.HonestAt (r.2.key W.proposer) q.time := by
      rw [hWp, show r.2.key (r.2.ownKey (r.2.key c.signer)) = r.2.key c.signer from
        r.2.key.apply_symm_apply _]
      exact fun h => hcH (r.2.point.faultyAt_mono (htime ▸ hjz.trans hD.2.2.2.2.2) h)
    exact early_cast_carrier_of_proposed hv hnc hq ha (htime.symm ▸ hEarly) hs hr hf hhi hP hTO hO
      (hOr.symm ▸ hLines L (i + 1) (by omega) hL)
      (hRO ▸ hWW ▸ Goldilocks.Anc.mono honestBlocks_subset_held hRW) hHeld (hBs.trans hcs) hPr hWH
  · have he := deadline_cast_is_tick hv hD.2.2.1 hq ha hg hs hdl
    have hC : CountedBefore r Q := countedBefore_iff.mpr fun L n hL => by
      obtain ⟨c, k, hk, hc, hcs, hAbove, -⟩ := hCH L n hL
      exact ⟨c, k, hk, hc, hcs, hAbove⟩
    have hΔ := r.1.ΔAC_pos
    have hg' : g ≤ 4 * r.1.ΔAC * a.slot := hg.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le a.slot 1) (by positivity))
    obtain ⟨L, n, hn, hL, hLs, T, hT, hTr, hcase, O, hO, hOr, hTO⟩ :=
      deadline_tick_row_carrier_by hv hnc hD.2.2.2.1.1 hq ha hvj hjz he hg' hr hlo hhi hP hY hAnc
        hC hA hLines hatt hh hhH
    exact ⟨L, n, hn, hL, hLs, hcase.imp id (local_row hTr), T, hT, hTr, O, hO, hOr, hTO⟩

/-- Cast row sources from run-wide attestation sourcing. -/
theorem cast_rows_of_slot_start_proposal (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    (hOwn : ∀ {k s : Nat} {w : V}, 0 < s →
      r.2.events[k]? = some (.tick w (4 * r.1.ΔAC * s)) →
      ∀ {D : Beacon (Fintype.card V)}, D ∈ (Reads.atCut r w (k + 1)).node.fg.tree →
      D.slot = s → Proposed ep r k D ∧ D.proposer = r.2.ownKey w)
    {Q : Lock → Nat → Prop}
    (hCH : ∀ L n, Q L n → ∃ c k, k < n ∧ EmittedAt r c k ∧ c.slot = L.slot ∧
      BallotAbove r L.target.root c ∧ r.2.point.HonestAt (r.2.key c.signer) r.2.horizon)
    {H : Nat} (hA : AttSourcedByLock r Q H)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hvh : r.2.point.HonestAt v q.time) (hjz : evtTime r j ≤ z) (hs : 0 < a.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    {st : Store (params (Reads.atCut r v (j + 1))).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (params (Reads.atCut r v (j + 1)))).genesisPayload)
    (hf : q.frame = eraseFrame st.toFrame)
    (hlo : (Reads.atCut r v j).node.fg.tree ⊆ st.tree)
    (hhi : st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree)
    {P : Beacon (Fintype.card V)} (hP : P ∈ st.tree) (hFP : st.Anc st.F P)
    (hLines : ∀ L n, n ≤ j → Q L n → RootsComparable r L.target.root P.root) :
    ∀ Y ∈ st.tree, ∀ att ∈ Y.fgPayload,
      r.2.point.HonestAt (r.2.key att.val) r.2.horizon → H < att.h →
      ∃ L n, n ≤ j ∧ Q L n ∧ L.slot ≤ a.slot ∧
        (L.slot < a.slot ∨ ∃ T ∈ st.tree, T.root = att.T ∧ (st.Anc T P ∨
          ∃ W ∈ st.tree, W.slot = a.slot ∧ st.Anc T W ∧ st.Anc P W)) ∧
        ∃ T ∈ HeldBlocks r, T.root = att.T ∧
          ∃ O ∈ HeldBlocks r, O.root = L.target.root ∧ Goldilocks.Anc (HeldBlocks r) T O :=
  cast_rows_of_slot_start_proposal_by hv hnc hD hOwn hCH hA.byTime
    hq ha hvh hjz hs hg hr hf hlo hhi hP hFP hLines

/-- **The frozen line input to the joint carry.** The row family supplies the same-slot
carriers; rows from earlier slots instead get their carriers by relay. -/
theorem castWalkDomain_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} : CastWalkDomain r g z := by
  apply castWalkDomain_iff.mpr
  intro aR u hD a j ha hjz hg q hq hqa hqh A hA st hr hf hlo hhi
    P _ hP hFP _ hEarly hHigh hRows _
  obtain ⟨l, hl, hEarly⟩ := hEarly
  obtain ⟨Q, hC, hRows, hLines⟩ := hRows
  have htime := (head_cast_sends hv hq hqa).2.1
  have hHon : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := htime.symm ▸ hqh
  have hFpre := cast_pre_finalized_anc hv hq hqa (st := st) hr hf hhi
  have hStore := store_subset_honestBlocks hv (emittedAt_lt_length hv ha) hHon
  have hFP' : (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.Anc st.F P := hFP.mono hhi
  have hAnc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P :=
    Goldilocks.Anc.mono hStore (hFpre.trans hFP')
  obtain ⟨-, hKeep, hEnv, hObs⟩ := castState_keeps hA
  exact cast_walk_domain_of_rows hv hnc hD.2.2.2.1.1 hq hqa hHon hjz hg hr hf hlo hhi
    hP hFP hAnc hl hEarly
    (cast_high_of_highAt hv hnc (j := j) hr hhi hP hHigh)
    (cast_fg_honest_quorum hD _ _) hC hRows hLines hKeep hEnv hObs

end Consensus.EpbsGoldilocks

end
