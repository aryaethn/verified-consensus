module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusReadinessRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusDrained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSources
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SlotStartOwn
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum

/-! # The recorded walk domain on a confirmation's line

A frozen viable witness at a cast for a candidate of any height, given a high frozen descendant
of the candidate: when every high left entry is below the candidate, the high descendant is
viable by height or by the justified entry; otherwise the left-entry premise supplies the
witness. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {sp : Goldilocks.AC.ACParams}

/-- **Frozen cast-domain witness from a high descendant.** As `castWalkDomain`, without a
height bound on the candidate `P`: a frozen descendant `T` above height `H` replaces it. Every
high left entry must lie below `P` or below a frozen descendant of it. -/
theorem castWalkDomain_supported {st : Store sp.toParams (Header sp.n)} {acp₀ : Header sp.n}
    (hr : st.Reachable acp₀) {S : Set (Beacon sp.n)} {P T : Beacon sp.n}
    (hP : P ∈ st.tree) (hFP : st.Anc st.F P) (hPS : eraseBlock P ∈ S)
    (hT : T ∈ st.tree) (hPT : st.Anc P T) (hTS : eraseBlock T ∈ S)
    {H : Nat} (hTh : H + 1 ≤ (st.σ T.root).h) {good : Beacon sp.n → Prop}
    (hGood : good P) (hGoodT : good T)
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
  have hPTh := Healing.h_le_of_store_anc hr hPT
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
    by_cases hlow : st.hmax ≤ H + 1
    · exact pack T hT hTS hGoodT hPT (viable T (by omega))
    obtain ⟨E, hE, hEX, hEh, hET⟩ :=
      Store.entry_at_height _ _ hr hX (h := st.hmax - 1) (by omega) (by omega)
    rcases hLeft E hE X hX hET (by omega) hEX (by omega) with hep | ⟨W, hw, hws, hg, hpw, hew⟩
    · have := Healing.h_le_of_store_anc hr hep
      omega
    · have := Healing.h_le_of_store_anc hr hew
      exact pack W hw hws hg hpw (viable W (by omega))
  · obtain ⟨J, hJ', hJr, hJK, hjcase⟩ := Store.J_entry_hj _ _ hr hK
    obtain rfl : J = st.J := hinj hJ' hJ (hJr.trans hKJ)
    have viable (W : Beacon sp.n) (hJW : st.Anc st.J W) : st.IsViable W := by
      have := Healing.h_le_of_store_anc hr hJW
      by_cases hw : st.hmax ≤ (st.σ W.root).h
      · exact Or.inl hw
      · exact Or.inr ⟨by omega, Or.inr hJW⟩
    by_cases hlow : st.hj ≤ H
    · exact pack T hT hTS hGoodT hPT (Or.inl (by omega))
    rcases hjcase with ⟨-, hz⟩ | ⟨hJh, hJT⟩
    · omega
    have hKh := ProtocolBlocks.hj_lt_h hr hK
    rcases hLeft st.J hJ K hK hJT (by omega) hJK (by omega) with hjp | ⟨W, hw, hws, hg, hpw, hjw⟩
    · exact pack P hP hPS hGood .refl (viable P hjp)
    · exact pack W hw hws hg hpw (viable W hjw)

/-- **The frozen line supplies the recorded walk domain, for a candidate of any height** (as
`walkDomain_of_frozen_rows`, with a high frozen descendant `T` of the candidate in place of the
candidate's height bound). -/
theorem walkDomain_of_frozen_rows_supported {st : Store sp.toParams (Header sp.n)}
    {acp₀ : Header sp.n} (hr : st.Reachable acp₀) {Hs : Set (Fin sp.n)}
    (hq : Hsᶜ.ncard < sp.toParams.fg.q)
    {P T : Beacon sp.n} (hP : P ∈ st.tree) (hFP : st.Anc st.F P) (hT : T ∈ st.tree)
    (hPT : st.Anc P T) {H : Nat} (hTh : H + 1 ≤ (st.σ T.root).h) {A : State sp.n} {t : Time} :
    let Φ := eraseFrame st.toFrame
    let s := sp.slot t
    let f := Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp s)
    let S := {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ < f ∨
      ∃ C ∈ Φ.tree, C.slot = s ∧ Φ.Anc B C}
    (∀ B ∈ st.tree, st.Anc st.F B → st.Anc B P → eraseBlock B ∈ S) → eraseBlock T ∈ S →
    (∀ Y ∈ st.tree, ∀ att ∈ Y.fgPayload, att.val ∈ Hs → H < att.h →
      ∀ E ∈ st.tree, E.root = att.T → ¬ st.Anc E P →
        ∃ W ∈ st.tree, eraseBlock W ∈ S ∧ st.Anc P W ∧ st.Anc E W) →
    (∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ ⟨(eraseBlock P).root, .pending⟩ →
      ReadyPayload B A.holds A.sampled id ∧ A.targetStamp ⟨B.root, .full⟩ < f ∧
      AC.freshFullReady sp A Φ s ⟨B.root, .full⟩) →
    ∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x →
        Extends Φ x ⟨(eraseBlock P).root, .pending⟩ → d x := by
  intro Φ s f S hLine hTS hRow hFull
  obtain ⟨W, -, hWS, -, hPW, hWv⟩ :=
    castWalkDomain_supported hr hP hFP (hLine P hP hFP .refl) hT hPT hTS hTh
      (good := fun _ => True) trivial trivial (by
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

/-- **The recorded domain at an honest HEAD cast, for a candidate of any height**
(`cast_walk_domain_of_rows` with a high descendant `T` of the candidate, held early by an honest
node, in place of the candidate's height bound). -/
theorem cast_walk_domain_of_rows_supported (hv : (epbsSystem ep V).Valid r)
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
    {T : Beacon (Fintype.card V)} (hT : T ∈ st.tree) (hPT : st.Anc P T)
    (hFTpre : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F T)
    {lT : Nat} (hlT : lT < a.slot)
    (hTx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      T ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * lT + r.1.ΔAC)
    {H : Nat} (hTh : H + 1 ≤ (st.σ T.root).h) {Hs : Set (Fin (Fintype.card V))}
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
  obtain ⟨kT, hkTj, hTk, hkTt⟩ :=
    line_stored_before_cast_freeze hv hnet hvh hjz hq ha hg hlT hTx hFTpre
  have hkTf := hkTt.trans_eq hfreeze.symm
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
  refine walkDomain_of_frozen_rows_supported hr hquorum hP hFP hT hPT hTh ?_ ?_ ?_ hfull
  · intro B hB hFB hBP
    have hBk := anc_stored hv v (show k ≤ j + 1 by omega) hPk (hBP.mono hhi)
    exact ⟨⟨B, ⟨hB, hFB⟩, rfl⟩, Or.inl (cast_pending_stamp_of_early_cut hv hjl hkj hBk hkf hKeep)⟩
  · exact ⟨⟨T, ⟨hT, hFP.trans hPT⟩, rfl⟩,
      Or.inl (cast_pending_stamp_of_early_cut hv hjl hkTj hTk hkTf hKeep)⟩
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

/-- A node refining below another, read at an honest block of its root, gives an honest block of
the other's root above it. -/
private theorem anc_of_runExtends_cw (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r)
    {x y : Node} (hxr : X.root = x.root) (h : RunExtends r x y) :
    ∃ Y ∈ HonestBlocks r, Y.root = y.root ∧ Goldilocks.Anc (HonestBlocks r) X Y := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp h
  have hxe : x = ⟨X.root, x.status⟩ := by
    cases x; simp only [Node.mk.injEq, and_true]; exact hxr.symm
  rw [hxe] at hE
  exact anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hX hE

/-- A confirmation pseudo-lock's event, after the base `b`, is by `ts(l.slot) + 6Δ`. -/
theorem confLock_base_lt (hv : (epbsSystem ep V).Valid r) {z b : Time} {P : Node → Nat → Prop}
    {l : Lock} {n : Nat} (hl : ConfLock r b z P l n) :
    b < 4 * r.1.ΔAC * l.slot + 6 * r.1.ΔAC := by
  obtain ⟨v, e, p, -, hx, hbe, -⟩ := confLock_iff.mp hl
  obtain ⟨hi, q, hq, hqm, hc⟩ := hx.read hv
  have T := tallyRead_timing hv hi hq
  rw [hqm] at T
  rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
  · linarith [(T.1 hk).1]
  · linarith [(T.2 hk).2, r.1.ΔAC_pos]

/-- A confirmation pseudo-lock after `b ≥ 4Δ·u` is of a slot at least `u - 1`. -/
theorem confLock_slot_ge_drain (hv : (epbsSystem ep V).Valid r) {z b : Time} {u : Nat}
    (hbu : 4 * r.1.ΔAC * u ≤ b) {P : Node → Nat → Prop} {l : Lock} {n : Nat}
    (hl : ConfLock r b z P l n) : u ≤ l.slot + 1 := by
  have hΔ := r.1.ΔAC_pos
  have hle := confLock_base_lt hv hl
  have hlt : (4 * r.1.ΔAC) * (u : Int) < (4 * r.1.ΔAC) * ((l.slot + 2 : Nat) : Int) := by
    push_cast; linarith
  have hu : (u : Int) < ((l.slot + 2 : Nat) : Int) := lt_of_mul_lt_mul_left hlt (by positivity)
  omega

/-- A confirmation pseudo-lock after `b ≥ max g 0 + 10Δ` is of a slot starting after `g`. -/
theorem confLock_gst_le (hv : (epbsSystem ep V).Valid r) {g z b : Time}
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) {P : Node → Nat → Prop} {l : Lock} {n : Nat}
    (hl : ConfLock r b z P l n) : g ≤ 4 * r.1.ΔAC * l.slot := by
  have := confLock_base_lt hv hl
  linarith [le_max_left g 0, r.1.ΔAC_pos]

set_option backward.isDefEq.respectTransparency false in
/-- **The walk domain on a confirmation's pending line, from earlier ballots** (P2 for the lock
carry). For a confirmation pseudo-lock `l` after the base and an honest HEAD `a` of a later slot
cast by `z`, given that every earlier honest ballot of a later slot than `l` is above `l`'s beacon,
every node of the cast frame between `⟨F, PENDING⟩` and `⟨l.target.root, PENDING⟩` is in the
recorded walk domain. The frozen witness is the target `T` of the output's honest supporter of
its slot, above the reset height by the drain's seed, unless a high left entry needs its row's
source; the reset-family lock sources are comparable with the output by the confirmation's slot
(`confirmation_resetSource_comparable`) or, for later slots, through their counted ballot and the
earlier-ballot premise. -/
theorem confLineDomain_confLock_of_prior (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b)
    {l : Lock} {n : Nat} (hl : ConfLock r b z (fun _ _ => True) l n)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hlt : l.slot < a.slot)
    (hprior : ∀ c j', j' < j → EmittedAt r c j' → l.slot < c.slot →
      BallotAbove r l.target.root c)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) {aq : Node} {dq : Node → Prop}
    (hqd : q.walkDomain = some (aq, dq)) {x : Node}
    (hFx : Extends q.frame ⟨q.frame.F.root, .pending⟩ x)
    (hxl : Extends q.frame x ⟨l.target.root, .pending⟩) : dq x := by
  classical
  have hΔ := r.1.ΔAC_pos
  set v := r.2.key a.signer with hv_def
  have hcoh := heldBlocks_coherent hv hnc
  have hinjH : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hjl := emittedAt_lt_length hv ha
  obtain ⟨p0, hp0, hpe, hph⟩ := emittedAt_iff.mp ha
  have htime := (head_cast_sends hv hq hqa).2.1
  have hvh : r.2.point.HonestAt v (evtTime r j) := by rwa [(head_cast_sends hv hp0 hpe).2.1]
  have hqh : r.2.point.HonestAt v q.time := htime ▸ hvh
  have hjz' : evtTime r j ≤ z := hjz
  obtain ⟨st, hr, -, hf, hlo, hhi, -⟩ := Family.castStore_of_cast hq hqa
  obtain ⟨A, hA⟩ := castState_of_tally hv hq hqa
  obtain ⟨-, hKeep, hEnv, hObs⟩ := castState_keeps hA
  obtain ⟨-, -, -, -, -, -, hWI, -⟩ := castState_iff.mp hA
  have hStore := store_subset_honestBlocks hv hjl hvh
  have hHon : st.tree ⊆ HonestBlocks r := fun _ h => hStore (hhi h)
  have hheldS : ∀ B ∈ st.tree, B ∈ HeldBlocks r := fun _ h => mem_heldBlocks.mpr ⟨v, j + 1, hhi h⟩
  -- the output's block in the cast frame
  obtain ⟨-, -, -, -, -, hRootq, hFq, -⟩ := castFrame_facts hv hq hqa
  obtain ⟨B, hB, hBr, -⟩ := anc_of_extends hRootq hFq (hFx.trans hxl)
  obtain ⟨P, ⟨hP, hFP⟩, hPB⟩ := hf ▸ hB
  have hPr : P.root = l.target.root := (congrArg (fun X : Beacon _ => X.root) hPB).trans hBr
  have hFpre : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F P :=
    Goldilocks.Anc.mono hStore ((cast_pre_finalized_anc hv hq hqa (st := st) hr hf hhi).trans
      (hFP.mono hhi))
  -- the output's honest supporter and its target `T`
  obtain ⟨v₀, e, p, rfl, hxe, hbe, hez, hon, -⟩ := confLock_iff.mp hl
  obtain ⟨c, jc, -, hc, hcs, hjce, hxc⟩ := confirmation_honestSupporter hv hD hb hxe hbe hez hon
  obtain ⟨pc, hpc, hpce, hpch⟩ := emittedAt_iff.mp hc
  set w := r.2.key c.signer
  have hwh : r.2.point.HonestAt w (r.2.cutTime (jc + 1)) := by
    change r.2.point.HonestAt _ (evtTime r jc)
    rw [(head_cast_sends hv hpc hpce).2.1]
    exact hpch
  have hjcl := emittedAt_lt_length hv hc
  obtain ⟨T, hTw, hTr⟩ := emitted_target_held hv hpc hpce
  have hTH : T ∈ HonestBlocks r := store_subset_honestBlocks hv hjcl hwh hTw
  obtain ⟨Y, hY, hYr, hPY⟩ := anc_of_runExtends_cw hv hnc (hHon hP) hPr hxc
  obtain rfl : Y = T := hinjH hY hTH (hYr.trans hTr.symm)
  have hPw : P ∈ (Reads.atCut r w (jc + 1)).node.fg.tree := by
    by_cases h : P = Y
    · exact h ▸ hTw
    · exact ((store_anc_of_held_anc hcoh (hPY.mono honestBlocks_subset_held) hTw).mem h).1
  have hcut := (emittedAt_time hv hc).2
  rw [hcs] at hcut
  have hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      P ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l.slot + r.1.ΔAC :=
    ⟨w, jc + 1, hjcl, hwh, hPw, hcut⟩
  have hTx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      Y ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l.slot + r.1.ΔAC :=
    ⟨w, jc + 1, hjcl, hwh, hTw, hcut⟩
  -- the family facts
  have hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := (confLock_gst_le hv hb hl).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show l.slot ≤ a.slot - 1 by omega))
      (by positivity))
  have hnet := hD.2.2.2.1.1
  have hFY := hFpre.trans hPY
  obtain ⟨kT, hkTj, hTk, -⟩ := line_stored_before_cast_freeze hv hnet hvh hjz' hq hqa hg hlt hTx hFY
  have hTst : Y ∈ st.tree := hlo (fg_blocks_mono hv v hkTj hTk)
  have hPTst : st.Anc P Y := storeAnc_of_held_anc hcoh hr hheldS (hPY.mono honestBlocks_subset_held)
    hTst
  have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g _ (by positivity))
  have hK := jointCarryStep_of_rowSources hv hnc (g := g)
    (fun _ _ _ hD' _ => castRowSources_of_drained hv hnc hD')
  obtain ⟨ls, ns, hls, hns, hnsz, hlsa, -⟩ := highSeed_of_drained_held hv hnc hD hF3
  have hsu := confLock_slot_ge_drain hv hbu hl
  have hdr := hD.2.2.2.2.1
  unfold drainTime at hdr
  have hH := hHigh_of_seed hv hnc hD hF3 hK hls hns hnsz hc (hjce.trans hez) (by omega) hTH
    hTr.symm hTw
  have hTh := cast_high_of_highAt hv hnc (j := j) (H := resetHeight r g) hr hhi hTst
    (highAt_iff.mpr ⟨w, jc + 1, hjcl, hwh, Y, hTw, rfl, by omega⟩)
  -- the rows' lock sources are comparable with the output
  have hgσ : g ≤ 4 * r.1.ΔAC * ((g / (4 * r.1.ΔAC)).toNat + 2 : Nat) :=
    (g_lt_slot_start g _ (by positivity)).le.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ _) (by positivity))
  have hF2 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ
  have hlines : ∀ L m, m ≤ j →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) L m →
      RootsComparable r L.target.root P.root := by
    intro l' n' hn' hl'
    have hRS := HighLock.resetSource hl' (by omega)
      ((cutTime_le hv (show n' ≤ j + 1 by omega) hjl).trans hjz)
    have hRS' := resetSources_iff.mp hRS
    obtain ⟨⟨R', hR', hR'r⟩, c', jc', hjc', hc', hcs', hlc', -⟩ :=
      boundedHighSource_counted hv hnc hD hF2 hRS'.1 hRS'.2.1 hRS'.2.2
    rw [hPr]
    by_cases hsl : l'.slot ≤ l.slot
    · exact rootsComparable_of_nodesComparable hv hnc ⟨R', hR', hR'r⟩ ⟨P, hHon hP, hPr⟩
        (confirmation_resetSource_comparable hv hnc hD hAdm hb hxe hbe hez hon hRS hsl)
    · obtain ⟨Z, hZ, hZr, hRZ⟩ := anc_of_runExtends_cw hv hnc hR' hR'r hlc'
      exact rootsComparable_of_common_ballot hcoh
        (ballotAbove_iff.mpr ⟨R', hR', hR'r, Z, hZ, hZr, hRZ⟩)
        (hprior c' jc' (by omega) hc' (by omega))
  have hA := attSourcedByLock_high hv hnc (resetCut_le_horizon hD)
    (highSourceFloor_of hv hnc hD hF3)
  have hrows := cast_rows_of_slot_start_proposal hv hnc hD (slotStart_block_own hv)
    (countedHonest_iff.mp (countedHonest_high hv hF3)) hA hq hqa hqh hjz' (by omega) hg hr hf
    hlo hhi hP hFP hlines
  have hW : (AC.walk (params (Reads.atCut r v j)) A q.frame q.time false).1.tallies.head?.bind
      Tally.walkDomain = some (aq, dq) := by
    rw [hWI]
    simp only [List.head?_cons, Option.bind_some]
    exact hqd
  exact cast_walk_domain_of_rows_supported hv hnc hnet hq hqa hvh hjz' hg hr hf hlo hhi hP hFP
    hFpre hlt hx hTst hPTst hFY hlt hTx hTh (cast_fg_honest_quorum hD _ _)
    (countedBefore_high hv hF3) hrows hlines hKeep hEnv hObs aq dq hW x hFx
    (show Extends q.frame x ⟨(eraseBlock P).root, .pending⟩ from hPr ▸ hxl)

/-- The first child binding a refined source is shared by every descendant through a strict
intermediate beacon. This lets a row's source determine the binding even when its carrier is
not the source itself. -/
private theorem binding_child_on_entry_cw {n : Nat} {Φ : Frame n}
    (hinj : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    (hcoh : Goldilocks.Coherent Φ.tree) {P E O : Beacon n}
    (hP : P ∈ Φ.tree) (hO : O ∈ Φ.tree)
    (hPE : Φ.Anc P E) (hne : P ≠ E) (hEO : Φ.Anc E O)
    {status : Status} (hst : status ≠ .pending) {target : Node} (hroot : target.root = O.root)
    (hext : Extends Φ ⟨P.root, status⟩ target) :
    ∃ C ∈ Φ.tree, ChildBinds P C status ∧ Φ.Anc C E := by
  rcases hext.cases_head with he | ⟨x, ⟨B, hB, hBr, hl | ⟨hxp, C, hC, hCr, hb⟩⟩, htail⟩
  · have hPO : P = O := hinj hP hO ((congrArg Node.root he).trans hroot)
    exact (hne (Goldilocks.Anc.antisymm hcoh hPE (hPO ▸ hEO))).elim
  · exact (hst hl.1).elim
  · have hBP : B = P := hinj hB hP hBr
    subst B
    have hx : x = ⟨C.root, .pending⟩ := by
      cases x
      exact (Node.mk.injEq ..).mpr ⟨hCr.symm, hxp⟩
    obtain ⟨O', hO', hOr, hCO⟩ := anc_of_extends hinj hC (hx ▸ htail)
    obtain rfl : O' = O := hinj hO' hO (hOr.trans hroot)
    rcases Goldilocks.Anc.total hcoh hCO hEO with hCE | hEC
    · exact ⟨C, hC, hb, hCE⟩
    · rcases hEC.cases_tail with he | ⟨D, hED, hDC⟩
      · exact ⟨C, hC, hb, he ▸ .refl⟩
      · have hDP := hinj hDC.1 hP (Option.some.inj (hDC.2.2.symm.trans hb.1))
        exact (hne (Goldilocks.Anc.antisymm hcoh hPE (hDP ▸ hED))).elim

private theorem counted_held_early_cw (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} (hC : CountedBefore r Q)
    {L : Lock} {n : Nat} (hL : Q L n) {P : Beacon (Fintype.card V)}
    (hP : P ∈ HeldBlocks r) (hPr : P.root = L.target.root) :
    ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      P ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * L.slot + r.1.ΔAC := by
  obtain ⟨a, i, -, ha, hs, hab⟩ := countedBefore_iff.mp hC L n hL
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hab
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  obtain ⟨U, hU, hUr⟩ := emitted_target_held hv hq hqa
  have hcoh := heldBlocks_coherent hv hnc
  have hRP : R = P := hcoh.1 (honestBlocks_subset_held hR) hP (hRr.trans hPr.symm)
  have hTU : T = U := hcoh.1 (honestBlocks_subset_held hT) (mem_heldBlocks.mpr ⟨_, _, hU⟩)
    (hTr.trans hUr.symm)
  subst R T
  refine ⟨r.2.key a.signer, i + 1, emittedAt_lt_length hv ha, ?_, ?_, hs ▸ (emittedAt_time hv ha).2⟩
  · change r.2.point.HonestAt _ (evtTime r i)
    rwa [(head_cast_sends hv hq hqa).2.1]
  · by_cases h : P = U
    · exact h ▸ hU
    · exact ((store_anc_of_held_anc hcoh (hRT.mono honestBlocks_subset_held) hU).mem h).1


set_option backward.isDefEq.respectTransparency false in
/-- **The recorded domain at a carried FULL or EMPTY confirmation output** (P2 for the status
carry, `StatusDomainInput` for the confirmation pseudo-locks in a drained run). Given that every
honest ballot of a later slot than a pseudo-lock, emitted by `z`, is above its beacon (`hBA`), and
the status carry of the earlier ballots (`StatusPrior`), the output `⟨P, st⟩` is in the recorded
walk domain of every later honest cast holding `P`: the frozen witness is the output's honest
supporter's target (high by the drain seed), above `P`'s child binding `st`, unless a high left
entry needs its row's reset-lock source, which then lies above that child too. -/
theorem statusDomainInput_confLock (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b)
    (hBA : ∀ L n, ConfLock r b z (fun _ _ => True) L n → ∀ c j', EmittedAt r c j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c) :
    StatusDomainInput r (ConfLock r b z fun _ _ => True) z := by
  classical
  apply statusDomainInput_iff.mpr
  intro L n hL hst c j hc hjz hlt hab hprior q hq hqe hBf a d hd
  let v := r.2.key c.signer
  let sp := params (Reads.atCut r v j)
  have hΔ := r.1.ΔAC_pos
  have hjl := emittedAt_lt_length hv hc
  have ht := (head_cast_sends hv hq hqe).2.1
  obtain ⟨p0, hp0, hpe, hph⟩ := emittedAt_iff.mp hc
  have hvh : r.2.point.HonestAt v (evtTime r j) := by rwa [(head_cast_sends hv hp0 hpe).2.1]
  have hqh := ht ▸ hvh
  have hjz' : evtTime r j ≤ z := hjz
  obtain ⟨st, hr, _, hfr, hlo, hhi, -⟩ := Family.castStore_of_cast hq hqe
  obtain ⟨A, ⟨-, hKeep, hEnv, hObs⟩, -, -, -, -, -, hWI, -, -, -, -, -, -⟩ :=
    walkInput_of_head_cast_lower r hv hq hqe
  obtain ⟨B, hB, hBr⟩ := hBf
  obtain ⟨P, ⟨hP, hFP⟩, hPB⟩ := hfr ▸ hB
  have hPr : P.root = L.target.root := (congrArg (fun X : Beacon _ => X.root) hPB).trans hBr
  have htarget : L.target = ⟨B.root, L.target.status⟩ := by
    cases h : L.target
    rw [h] at hBr
    exact (Node.mk.injEq ..).mpr ⟨hBr.symm, rfl⟩
  have hcoh := heldBlocks_coherent hv hnc
  have hinjH : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hHon : st.tree ⊆ HonestBlocks r := fun _ h => store_subset_honestBlocks hv hjl hvh (hhi h)
  have hHeld : ∀ B ∈ st.tree, B ∈ HeldBlocks r := fun _ h => honestBlocks_subset_held (hHon h)
  have hFpre := (cast_pre_finalized_anc hv hq hqe (st := st) hr hfr hhi).trans (hFP.mono hhi)
  have hFpreH := Goldilocks.Anc.mono (store_subset_honestBlocks hv hjl hvh) hFpre
  have hg : g ≤ 4 * r.1.ΔAC * (c.slot - 1 : Nat) := (confLock_gst_le hv hb hL).trans (by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact_mod_cast (show L.slot ≤ c.slot - 1 by omega))
  have hlocal (X : Beacon (Fintype.card V)) (hX : X ∈ st.tree) :
      ∀ {D}, Goldilocks.Anc (HonestBlocks r) D X → st.Anc D X :=
    fun h => storeAnc_of_held_anc hcoh hr hHeld (h.mono honestBlocks_subset_held) hX
  obtain ⟨hs, hf, -⟩ := cast_times hv hq hqe (by omega)
  let freezeTime := freeze sp (sp.slot q.time)
  let Φ := eraseFrame st.toFrame
  let S := {X ∈ Φ.tree | A.targetStamp ⟨X.root, .pending⟩ < ETime.of freezeTime ∨
    ∃ Y ∈ Φ.tree, Y.slot = sp.slot q.time ∧ Φ.Anc X Y}
  have frozen_old {W : Beacon (Fintype.card V)} {i : Nat}
      (hWi : W ∈ (Reads.atCut r v i).node.fg.tree) (hi : i ≤ j) (hit : r.2.cutTime i < freezeTime)
      (hFW : st.Anc st.F W) (hW : W ∈ st.tree) : eraseBlock W ∈ S :=
    ⟨⟨W, ⟨hW, hFW⟩, rfl⟩, Or.inl (cast_pending_stamp_of_early_cut hv hjl hi hWi hit hKeep)⟩
  have frozen_new {W X : Beacon (Fintype.card V)} (hW : W ∈ st.tree) (hWs : W.slot = c.slot)
      (hX : X ∈ st.tree) (hFX : st.Anc st.F X) (hXW : st.Anc X W) : eraseBlock X ∈ S :=
    ⟨⟨X, ⟨hX, hFX⟩, rfl⟩, Or.inr ⟨eraseBlock W, ⟨W, ⟨hW, hFX.trans hXW⟩, rfl⟩,
      hWs.trans hs.symm, anc_erase (Goldilocks.Anc.restrict hFX hXW)⟩⟩
  have relay {W : Beacon (Fintype.card V)} {m : Nat} (hm : m < c.slot)
      (hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
        W ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * m + r.1.ΔAC)
      (hFW : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F W) :
      ∃ i ≤ j, W ∈ (Reads.atCut r v i).node.fg.tree ∧ r.2.cutTime i < freezeTime := by
    rw [show freezeTime = _ from hf]
    exact line_stored_before_cast_freeze hv hD.2.2.2.1.1 hvh hjz' hq hqe hg hm hx hFW
  -- the output's honest supporter and its target `Y`
  obtain ⟨v₀, e, p, rfl, hxe, hbe, hez, hon, -⟩ := confLock_iff.mp hL
  obtain ⟨c₀, jc, -, hc₀, hcs, hjce, hxc⟩ := confirmation_honestSupporter hv hD hb hxe hbe hez hon
  obtain ⟨pc, hpc, hpce, hpch⟩ := emittedAt_iff.mp hc₀
  set w := r.2.key c₀.signer
  have hwh : r.2.point.HonestAt w (r.2.cutTime (jc + 1)) := by
    change r.2.point.HonestAt _ (evtTime r jc)
    rw [(head_cast_sends hv hpc hpce).2.1]
    exact hpch
  have hjcl := emittedAt_lt_length hv hc₀
  obtain ⟨Y, hYw, hYr⟩ := emitted_target_held hv hpc hpce
  have hYH : Y ∈ HonestBlocks r := store_subset_honestBlocks hv hjcl hwh hYw
  have hxc' : RunExtends r ⟨P.root, L.target.status⟩ ⟨Y.root, c₀.target.status⟩ := by
    rw [hPr, hYr]
    have h1 : (⟨L.target.root, L.target.status⟩ : Node) = L.target := rfl
    have h2 : (⟨c₀.target.root, c₀.target.status⟩ : Node) = c₀.target := rfl
    rw [h1, h2]; exact hxc
  obtain ⟨Y', hY', hY'r, hPY⟩ := anc_of_runExtends_cw hv hnc (hHon hP) rfl hxc'
  obtain rfl : Y' = Y := hinjH hY' hYH hY'r
  have hcut := (emittedAt_time hv hc₀).2
  rw [hcs] at hcut
  have hYx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      Y' ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * L.slot + r.1.ΔAC :=
    ⟨w, jc + 1, hjcl, hwh, hYw, hcut⟩
  have hPw : P ∈ (Reads.atCut r w (jc + 1)).node.fg.tree := by
    by_cases h : P = Y'
    · exact h ▸ hYw
    · exact ((store_anc_of_held_anc hcoh (hPY.mono honestBlocks_subset_held) hYw).mem h).1
  obtain ⟨kY, hkYj, hYk, hkYt⟩ := relay hlt hYx (hFpreH.trans hPY)
  obtain ⟨k, hkj, hPk, hkt⟩ := relay hlt ⟨w, jc + 1, hjcl, hwh, hPw, hcut⟩ hFpreH
  have hYst : Y' ∈ st.tree := hlo (fg_blocks_mono hv v hkYj hYk)
  have hPYst := hlocal Y' hYst hPY
  have hPS := frozen_old hPk hkj hkt hFP hP
  have hYS := frozen_old hYk hkYj hkYt (hFP.trans hPYst) hYst
  let good := fun W => W = P ∨ ∃ C ∈ st.tree,
    st.Anc st.F C ∧ ChildBinds P C L.target.status ∧ st.Anc C W ∧ eraseBlock C ∈ S
  -- the supporter's target is good
  have hgoodY : good Y' := by
    by_cases hPYe : P = Y'
    · exact Or.inl hPYe.symm
    obtain ⟨F0, -, hext⟩ := runExtends_iff.mp hxc'
    obtain ⟨C, hCH, hBind, hCY⟩ := binding_child_on_entry_cw (Φ := ⟨HonestBlocks r, F0, ∅⟩)
      hinjH (hcoh.mono honestBlocks_subset_held) (hHon hP) hYH hPY hPYe .refl hst rfl hext
    have hCYs := hlocal Y' hYst hCY
    have hC : C ∈ st.tree :=
      if he : C = Y' then he ▸ hYst else (Goldilocks.Anc.mem hCYs he).1
    have hFC := hFP.tail ⟨hP, hC, hBind.1⟩
    have hCk := anc_stored hv v (show kY ≤ j + 1 by omega) hYk (hCYs.mono hhi)
    exact Or.inr ⟨C, hC, hFC, hBind, hCYs, frozen_old hCk hkYj hkYt hFC hC⟩
  -- the drain seed makes the supporter's target high
  have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g _ (by positivity))
  have hK := jointCarryStep_of_rowSources hv hnc (g := g)
    (fun _ _ _ hD' _ => castRowSources_of_drained hv hnc hD')
  obtain ⟨ls, ns, hls, hns, hnsz, hlsa, -⟩ := highSeed_of_drained_held hv hnc hD hF3
  have hsu := confLock_slot_ge_drain hv hbu hL
  have hdr := hD.2.2.2.2.1
  unfold drainTime at hdr
  have hH := hHigh_of_seed hv hnc hD hF3 hK hls hns hnsz hc₀ (hjce.trans hez) (by omega) hYH
    hYr.symm hYw
  have hYh := cast_high_of_highAt hv hnc (j := j) (H := resetHeight r g) hr hhi hYst
    (highAt_iff.mpr ⟨w, jc + 1, hjcl, hwh, Y', hYw, rfl, by omega⟩)
  -- the reset-family lock sources are comparable with the output
  have hgσ : g ≤ 4 * r.1.ΔAC * ((g / (4 * r.1.ΔAC)).toNat + 2 : Nat) :=
    (g_lt_slot_start g _ (by positivity)).le.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ _) (by positivity))
  have hF2 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ
  have hcmp : ∀ K m, m ≤ j →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) K m →
      NodesComparable r K.target L.target := by
    intro l' n' hn' hl'
    have hRS := HighLock.resetSource hl' (by omega)
      ((cutTime_le hv (show n' ≤ j + 1 by omega) hjl).trans hjz)
    have hRS' := resetSources_iff.mp hRS
    obtain ⟨-, c', jc', hjc', hc', hcs', hlc', -⟩ :=
      boundedHighSource_counted hv hnc hD hF2 hRS'.1 hRS'.2.1 hRS'.2.2
    by_cases hsl : l'.slot ≤ L.slot
    · exact confirmation_resetSource_comparable hv hnc hD hAdm hb hxe hbe hez hon hRS hsl
    · have hjc'z : r.2.cutTime (jc' + 1) ≤ z :=
        (cutTime_le hv (show jc' + 1 ≤ j + 1 by omega) hjl).trans hjz
      exact nodesComparable_of_common hv hnc hlc'
        (statusPrior_iff.mp hprior L _ hL hst c' jc' (by omega) hc' hjc'z (by omega)
          (hBA L _ hL c' jc' hc' hjc'z (by omega)))
  have hroot : ∀ K m, m ≤ j →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) K m →
      RootsComparable r K.target.root P.root := by
    intro K m hm hK
    obtain ⟨R', hR', hR'r⟩ := (boundedHighSource_counted hv hnc hD hF2
      (resetSources_iff.mp (HighLock.resetSource hK (by omega)
        ((cutTime_le hv (show m ≤ j + 1 by omega) hjl).trans hjz))).1
      (by omega) ((cutTime_le hv (show m ≤ j + 1 by omega) hjl).trans hjz)).1
    rw [hPr]
    exact rootsComparable_of_nodesComparable hv hnc ⟨R', hR', hR'r⟩ ⟨P, hHon hP, hPr⟩
      (hcmp K m hm hK)
  have hA := attSourcedByLock_high hv hnc (resetCut_le_horizon hD)
    (highSourceFloor_of hv hnc hD hF3)
  have hRows := cast_rows_of_slot_start_proposal hv hnc hD (slotStart_block_own hv)
    (countedHonest_iff.mp (countedHonest_high hv hF3)) hA hq hqe hqh hjz' (by omega) hg hr hfr
    hlo hhi hP hFP hroot
  obtain ⟨W, _, hWS, hgW, hPW, hWv⟩ := castWalkDomain_supported hr hP hFP hPS hYst hPYst hYS
    hYh (good := good) (Or.inl rfl) hgoodY (by
      intro E hE Z hZ hET hEh hEZ hh
      by_cases hEP : st.Anc E P
      · exact Or.inl hEP
      right
      obtain ⟨U, hU, att, hatt, hHonest, hHeight, hEntry⟩ :=
        cast_left_entry_row hr (cast_fg_honest_quorum hD v (j + 1)) hZ hET (by omega) hEZ hh
      obtain ⟨K, m, hmj, hK, -, hcase, E', hE', hEr', O, hO, hOr, hEO⟩ :=
        hRows U hU att hatt hHonest (by omega)
      have hEE' : E' = E := hcoh.1 hE' (hHeld E hE) (hEr'.trans hEntry)
      subst E'
      obtain ⟨O', hO', hOr'⟩ := (boundedHighSource_counted hv hnc hD hF2
        (resetSources_iff.mp (HighLock.resetSource hK (by omega)
          ((cutTime_le hv (show m ≤ j + 1 by omega) hjl).trans hjz))).1
        (by omega) ((cutTime_le hv (show m ≤ j + 1 by omega) hjl).trans hjz)).1
      have hOO' : O' = O := hcoh.1 (honestBlocks_subset_held hO') hO (hOr'.trans hOr.symm)
      subst O'
      have hEO' : Goldilocks.Anc (HonestBlocks r) E O := by
        obtain ⟨w', i, t, hi, ht0, htime, hwh', hOi⟩ := hO'
        exact (store_anc_of_held_anc hcoh hEO hOi).mono
          (fun X hX => ⟨w', i, t, hi, ht0, htime, hwh', hX⟩)
      have hExt : RunExtends r L.target K.target := by
        rcases nodesComparable_iff.mp (hcmp K m hmj hK) with he | he
        · exfalso
          obtain ⟨F, -, he⟩ := runExtends_iff.mp he
          obtain ⟨P', hP', hPr', hOP⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩)
            (hcoh.1.mono honestBlocks_subset_held) hO'
            (show Extends _ ⟨O.root, K.target.status⟩ L.target by
              cases h : K.target
              rw [h] at hOr
              simpa only [h, hOr] using he)
          have hPP' : P' = P :=
            hcoh.1 (honestBlocks_subset_held hP') (hHeld P hP) (hPr'.trans hPr.symm)
          exact hEP (hlocal P hP (hEO'.trans (hPP' ▸ hOP)))
        · exact he
      obtain ⟨F, -, hExt⟩ := runExtends_iff.mp hExt
      obtain ⟨O', hO'', hOr', hPO⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩)
        (hcoh.1.mono honestBlocks_subset_held) (hHon hP)
        (show Extends _ ⟨P.root, L.target.status⟩ K.target by
          rw [hPr, ← hBr, ← htarget]; exact hExt)
      have hOO' : O' = O := hcoh.1 (honestBlocks_subset_held hO'') hO (hOr'.trans hOr.symm)
      subst O'
      have hPE : Goldilocks.Anc (HonestBlocks r) P E := by
        rcases Goldilocks.Anc.total (hcoh.mono honestBlocks_subset_held) hPO hEO' with he | he
        · exact he
        · exact (hEP (hlocal P hP he)).elim
      have hPne : P ≠ E := fun he => hEP (he ▸ .refl)
      obtain ⟨C, hCH, hBind, hCE⟩ := binding_child_on_entry_cw (Φ := ⟨HonestBlocks r, F, ∅⟩)
        (hcoh.1.mono honestBlocks_subset_held) (hcoh.mono honestBlocks_subset_held)
        (hHon hP) hO' hPE hPne hEO' hst hOr.symm (by rw [hPr, ← hBr, ← htarget]; exact hExt)
      have hCEs := hlocal E hE hCE
      have hC : C ∈ st.tree := if he : C = E then he ▸ hE else (Goldilocks.Anc.mem hCEs he).1
      have hFC := hFP.tail ⟨hP, hC, hBind.1⟩
      rcases hcase with hKs | ⟨T, hT, hTr, hcase⟩
      · obtain ⟨i, hij, hOi, hit⟩ := relay hKs
          (counted_held_early_cw hv hnc (countedBefore_high hv hF3) hK hO hOr)
          (hFpreH.trans hPO)
        have hOs := hlo (fg_blocks_mono hv v hij hOi)
        have hPOs := hlocal O hOs hPO
        have hCOs := hlocal O hOs (hCE.trans hEO')
        have hCi := anc_stored hv v (show i ≤ j + 1 by omega) hOi (hCOs.mono hhi)
        exact ⟨O, hOs, frozen_old hOi hij hit (hFP.trans hPOs) hOs,
          Or.inr ⟨C, hC, hFC, hBind, hCOs, frozen_old hCi hij hit hFC hC⟩, hPOs, hlocal O hOs hEO'⟩
      · have hTE : T = E := hcoh.1 (hHeld T hT) (hHeld E hE) (hTr.trans hEntry)
        subst T
        rcases hcase with he | ⟨W, hW, hWs, hEW, hPW⟩
        · exact (hEP he).elim
        · have hCW := hCEs.trans hEW
          exact ⟨W, hW, frozen_new hW hWs hW (hFP.trans hPW) .refl,
            Or.inr ⟨C, hC, hFC, hBind, hCW, frozen_new hW hWs hC hFC hCW⟩, hPW, hEW⟩)
  have viable {X : Beacon (Fintype.card V)} (hXS : eraseBlock X ∈ S)
      (hFX : st.Anc st.F X) (hXW : st.Anc X W) : eraseBlock X ∈ Φ.viableTree S :=
    ⟨hXS, anc_erase (Goldilocks.Anc.restrict (show st.Anc st.F st.F from .refl) hFX),
      eraseBlock W, hWS, hWv, anc_erase (Goldilocks.Anc.restrict hFX hXW)⟩
  have hPV := viable hPS hFP hPW
  have hBind : eraseBlock P ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree S,
      ChildBinds (eraseBlock P) C L.target.status := by
    rcases hgW with he | ⟨C, _, hFC, hBind, hCW, hCS⟩
    · exact Or.inl (he ▸ hWv)
    · exact Or.inr ⟨eraseBlock C, viable hCS hFC hCW, hBind⟩
  obtain ⟨b', hb', hbt⟩ := block_entry_of_early_cut hv hjl hkj hPk
  have hbA : (B, b') ∈ A.blocks := by
    rw [← hPB]
    rcases hKeep _ hbt with h | h
    · exact h
    · rwa [blocks_erased hv v j _ hbt] at h
  obtain ⟨hFull, hFresh⟩ := status_checks_at_cast hv hnc hD hAdm
    (refinedCountedBefore_confLock hv hnc hD hb) (fun l n hl => confLock_gst_le hv hb hl) hL hst
    hc hjz hlt hq hqe hB hBr A hEnv hObs ⟨b', hb'.trans_lt hkt, hbA⟩
  have hPV' : B ∈ q.frame.viableTree {X ∈ q.frame.tree |
      A.targetStamp ⟨X.root, .pending⟩ < ETime.of freezeTime ∨
        ∃ Y ∈ q.frame.tree, Y.slot = sp.slot q.time ∧ q.frame.Anc X Y} := by
    rw [hfr, ← hPB]; exact hPV
  rw [htarget]
  refine AC.walkDomain_of_status hPV' ?_ hFull hFresh a d ?_
  · rw [hfr, ← hPB]; exact hBind
  · rw [hWI]; exact hd

/-- **`ConfWalkDomainPending` for the confirmation pseudo-locks in a drained run**
(`confLineDomain_confLock_of_prior`, ignoring the lines clause). -/
theorem confWalkDomainPending_confLock (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b) :
    ConfWalkDomainPending r z (ConfLock r b z fun _ _ => True) := by
  refine confWalkDomainPending_iff.mpr ?_
  intro _ _ hl _ _ _ _ _ ha hjz hlt _ hprior _ hq hqa _ _ hqd _ hFx hxl
  exact confLineDomain_confLock_of_prior hv hnc hD hAdm hb hbu hl ha hjz hlt hprior hq hqa hqd
    hFx hxl

end Consensus.EpbsGoldilocks

end
