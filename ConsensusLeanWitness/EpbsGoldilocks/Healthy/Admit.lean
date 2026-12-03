module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Item

@[expose] public section

/-! # Healthy kit: admitting a block on top of the held chain

`admitN`: the symbolic state after a new item whose beacon extends the tip of the held chain.
`AdmitC` is a decidable condition under which the spec's ingest is `admitN`
(`ingest_admit`) and the new frame data are consistent (`Sym.Ok.admitN`). It includes the spec's
own admission checks, the extension of the tip, and three checks on the computed store (its
finalized tip and justified block are held, and the viable roots are listed). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- The tip of the held chain. -/
noncomputable def Sym.tip (S : Sym) : Blk := S.cc.getLast?.getD G

/-- The store after inserting `B` with chain state `σ`, the finality update, and `B`'s
attestations. -/
noncomputable def newFG (st : StoreH) (cc : List Blk) (B : Blk) (σ : FG.ChainState spH.n) :
    StoreH :=
  (updFinC (insertS st B σ) (cc ++ [B]) σ).addAtts B.fgPayload

/-- The position of the finalized tip in a chain. -/
def finIdx (st : StoreH) (cc : List Blk) : Nat := cc.findIdx fun X => X.root == st.F.root

/-- The viable roots of a list of blocks. -/
noncomputable def viableRoots (st : StoreH) (l : List Blk) : List Nat :=
  (l.filter fun X => decide (viableC st X)).map (·.root)

/-- The beacon of item `i` signed by `k`, with the slot hash. -/
noncomputable abbrev beaconN (i : Wire.Item N) (k : Fin N) : Blk := i.beacon 0 i.slot k

/-- The parent chain state transition of a new item. -/
noncomputable def transN (S : Sym) (i : Wire.Item N) (k : Fin N) : Option (FG.ChainState spH.n) :=
  spH.toParams.fg.stateTransition (S.fg.σ S.tip.root) (beaconN i k).fgView

/-- The admitted state. -/
noncomputable def admitN (S : Sym) (o : Obj) (i : Wire.Item N) (k : Fin N) (s : Nat)
    (σ : FG.ChainState spH.n) : Sym :=
  let B := beaconN i k
  let st := newFG S.fg S.cc B σ
  let cc := S.cc ++ [B]
  let fi := finIdx st cc
  { blockS S o i s i.slot k st ((cc.drop fi).map eraseBlock) (viableRoots st (cc.drop fi))
      (eraseBlock st.F) with
    cc := cc
    fi := fi }

/-- Membership of a block, with its decidability fixed at `Blk`. -/
noncomputable def blkIn (X : Blk) (l : List Blk) : Prop := X ∈ l

noncomputable instance (X : Blk) (l : List Blk) : Decidable (blkIn X l) :=
  inferInstanceAs (Decidable (X ∈ l))

/-- A block at a position, with its decidability fixed at `Blk`. -/
noncomputable def blkAt (l : List Blk) (i : Nat) (X : Blk) : Prop := l[i]? = some X

noncomputable instance (l : List Blk) (i : Nat) (X : Blk) : Decidable (blkAt l i X) :=
  inferInstanceAs (Decidable (l[i]? = some X))

/-- The admission condition, decidably. -/
def AdmitC (S : Sym) (o : Obj) (i : Wire.Item N) (k : Fin N) (s : Nat)
    (σ : FG.ChainState spH.n) : Prop :=
  let B := beaconN i k
  let st := newFG S.fg S.cc B σ
  let cc := S.cc ++ [B]
  let fi := finIdx st cc
  (S.fg.blocks B.root).isNone ∧ i.slot = s ∧ i.header.bid.slot = s ∧
    S.cc.getLast? = some S.tip ∧ B.parent = some S.tip.root ∧ S.tip.slot < B.slot ∧
    (i.header.parentPayload = none ∨ i.header.parentPayload = some S.tip.acPayload.bid.digest) ∧
    (∀ X ∈ S.cc.take 1, X.parent ≠ some B.root) ∧
    (∀ a ∈ i.atts, a.WellFormed ∧
      anyPart (fun x => decide (x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a))) o = true) ∧
    (i.header.bid.builder = k ∨ backedO o (.bid i.header.bid) = true) ∧
    ¬ spH.toParams.slotOf S.time < B.slot ∧
    ¬ (i.header.parentPayload = some S.tip.acPayload.bid.digest ∧ ¬ readyC S.ac S.tip) ∧
    (∀ X ∈ cc.drop fi, viableC st X ↔ X.root ∈ viableRoots st (cc.drop fi))

noncomputable instance (S : Sym) (o : Obj) (i : Wire.Item N) (k : Fin N) (s : Nat)
    (σ : FG.ChainState spH.n) : Decidable (AdmitC S o i k s σ) := by
  unfold AdmitC; dsimp only
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals first
    | infer_instance
    | exact instDecidableBlkAt _ _ _
    | exact instDecidableBlkIn _ _

/-! ## The chain grows -/

theorem chain_snoc {cc : List Blk} (hc : Chain cc) {P B : Blk} (hP : cc.getLast? = some P)
    (hpar : B.parent = some P.root) (hs : P.slot < B.slot)
    (hpp : B.acPayload.parentPayload = none ∨
      B.acPayload.parentPayload = some P.acPayload.bid.digest)
    (hnew : ∀ X ∈ cc, X.root ≠ B.root) (hfirst : ∀ X ∈ cc.take 1, X.parent ≠ some B.root) :
    Chain (cc ++ [B]) where
  nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hc.nodup, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    obtain ⟨X, hX, rfl⟩ := List.mem_map.1 ha
    exact hnew X hX
  link i h := by
    simp only [List.length_append, List.length_singleton] at h
    have hne : cc ≠ [] := by rintro rfl; cases hP
    rcases Nat.lt_or_ge (i + 1) cc.length with hi | hi
    · rw [List.getElem_append_left hi, List.getElem_append_left (by omega)]
      exact hc.link i hi
    · have hi' : i + 1 = cc.length := by omega
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      simp only [hi', Nat.sub_self, List.getElem_cons_zero]
      have hlast : cc[i] = P := by
        rw [List.getLast?_eq_some_getLast hne] at hP
        rw [← Option.some.inj hP, List.getLast_eq_getElem]
        congr 1; omega
      rw [hlast]
      exact ⟨hpar, hs, hpp⟩
  first h X hX := by
    have hne : cc ≠ [] := by rintro rfl; cases hP
    have h0 : 0 < cc.length := List.length_pos_iff.2 hne
    rw [List.getElem_append_left h0]
    rw [List.mem_append, List.mem_singleton] at hX
    rcases hX with hX | rfl
    · exact hc.first h0 X hX
    · apply hfirst
      obtain ⟨Y, tl, rfl⟩ := List.exists_cons_of_ne_nil hne
      simp

/-! ## The store keeps its blocks -/

theorem updFinC_blocks (st : StoreH) (cc : List Blk) (σ : FG.ChainState spH.n) :
    (updFinC st cc σ).blocks = st.blocks := by
  unfold updFinC
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> rfl

theorem onAttestation_blocks (st : StoreH) (a : FG.Att N) :
    (st.onAttestation a).blocks = st.blocks := by
  unfold Store.onAttestation; split <;> rfl

theorem addAtts_blocks (st : StoreH) (l : List (FG.Att N)) : (st.addAtts l).blocks = st.blocks := by
  unfold Store.addAtts
  induction l generalizing st with
  | nil => rfl
  | cons a l ih => exact (ih _).trans (onAttestation_blocks st a)

theorem newFG_blocks (st : StoreH) (cc : List Blk) (B : Blk) (σ : FG.ChainState spH.n) :
    (newFG st cc B σ).blocks = (insertS st B σ).blocks := by
  exact (addAtts_blocks _ _).trans (updFinC_blocks _ _ _)

theorem insertS_self (st : StoreH) (B : Blk) (σ : FG.ChainState spH.n) :
    (insertS st B σ).blocks B.root = some B := by
  simp only [insertS, Function.update_self]
  rfl

theorem updFinC_F (st : StoreH) (cc : List Blk) (σ : FG.ChainState spH.n) (P : Blk → Prop)
    (h0 : P st.F) (h1 : ∀ r X, st.blocks r = some X → P X) : P (updFinC st cc σ).F := by
  unfold updFinC
  dsimp only
  split
  · rename_i X hX
    split
    · exact h1 _ _ (by rw [← hX]; split <;> [split <;> rfl; rfl])
    · split <;> [split <;> exact h0; exact h0]
  · split <;> [split <;> exact h0; exact h0]

theorem updFinC_J (st : StoreH) (cc : List Blk) (σ : FG.ChainState spH.n) (P : Blk → Prop)
    (h0 : P st.J) (h1 : ∀ r X, st.blocks r = some X → P X) : P (updFinC st cc σ).J := by
  unfold updFinC
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> first
    | exact h0 | (apply h1; assumption) | skip

theorem addAtts_F (st : StoreH) (l : List (FG.Att N)) : (st.addAtts l).F = st.F ∧
    (st.addAtts l).J = st.J := by
  unfold Store.addAtts
  induction l generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (st.onAttestation a)
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> (unfold Store.onAttestation; split <;> rfl)

theorem newFG_mem_F {st : StoreH} {cc : List Blk} (h : StoreChain st cc) {B : Blk}
    (hn : st.blocks B.root = none) (σ : FG.ChainState spH.n) (hF : st.F ∈ cc) :
    (newFG st cc B σ).F ∈ cc ++ [B] := by
  unfold newFG
  erw [(addAtts_F _ _).1]
  exact updFinC_F _ _ σ (· ∈ cc ++ [B]) (List.mem_append_left _ hF)
    (fun r X hX => (((h.insert hn σ) r X).1 hX).1)

theorem newFG_mem_J {st : StoreH} {cc : List Blk} (h : StoreChain st cc) {B : Blk}
    (hn : st.blocks B.root = none) (σ : FG.ChainState spH.n) (hJ : st.J ∈ cc) :
    (newFG st cc B σ).J ∈ cc ++ [B] := by
  unfold newFG
  erw [(addAtts_F _ _).2]
  exact updFinC_J _ _ σ (· ∈ cc ++ [B]) (List.mem_append_left _ hJ)
    (fun r X hX => (((h.insert hn σ) r X).1 hX).1)

theorem finIdx_get {st : StoreH} {cc : List Blk} (hc : Chain cc) (hF : st.F ∈ cc) :
    cc[finIdx st cc]? = some st.F := by
  unfold finIdx
  have hlt : cc.findIdx (fun X => X.root == st.F.root) < cc.length :=
    List.findIdx_lt_length_of_exists ⟨st.F, hF, by simp⟩
  rw [List.getElem?_eq_getElem hlt]
  have hp := List.findIdx_getElem (w := hlt)
  exact congrArg some (hc.eq_of_root (List.getElem_mem _) hF (by simpa using hp))

/-! ## Admission -/

section
variable {S : Sym} {o : Obj} {i : Wire.Item N} {k : Fin N} {s : Nat} {σ : FG.ChainState spH.n}

theorem AdmitC.tip_mem (h : AdmitC S o i k s σ) : S.tip ∈ S.cc :=
  List.mem_of_getLast? h.2.2.2.1

theorem AdmitC.fresh (hS : S.Ok) (h : AdmitC S o i k s σ) :
    ∀ X ∈ S.cc, X.root ≠ (beaconN i k).root := by
  intro X hX hr
  have hb := (hS.store X.root X).2 ⟨hX, rfl⟩
  have hn := h.1
  rw [← hr, hb] at hn
  cases hn

theorem AdmitC.none (h : AdmitC S o i k s σ) : S.fg.blocks (beaconN i k).root = none :=
  Option.isNone_iff_eq_none.1 h.1

theorem AdmitC.chain (hS : S.Ok) (h : AdmitC S o i k s σ) : Chain (S.cc ++ [beaconN i k]) :=
  chain_snoc hS.chain h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 (h.fresh hS)
    h.2.2.2.2.2.2.2.1

theorem AdmitC.frameOk (hS : S.Ok) (h : AdmitC S o i k s σ) : (admitN S o i k s σ).Ok := by
  have hc := h.chain hS
  have hn := h.none
  have hst := (hS.store.insert hn σ).mk' (newFG_blocks S.fg S.cc (beaconN i k) σ)
  have hFm : (newFG S.fg S.cc (beaconN i k) σ).F ∈ S.cc ++ [beaconN i k] :=
    newFG_mem_F hS.store hn σ (FrameOk.hF hS)
  have hJm : (newFG S.fg S.cc (beaconN i k) σ).J ∈ S.cc ++ [beaconN i k] :=
    newFG_mem_J hS.store hn σ hS.hJ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hv⟩ := h
  exact {
    chain := hc
    store := hst
    fidx := finIdx_get hc hFm
    hJ := hJm
    cmap := rfl
    Fmap := rfl
    viable := hv }

theorem AdmitC.onBlock (hS : S.Ok) (h : AdmitC S o i k s σ) (hσ : transN S i k = some σ) :
    S.fg.onBlock (beaconN i k) = some (newFG S.fg S.cc (beaconN i k) σ) :=
  onBlock_chain hS.store (h.chain hS) (FrameOk.hF hS) hS.hJ h.tip_mem h.2.2.2.2.1 h.none hσ

theorem AdmitC.notMissing (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) (hm : o.msg = .item i)
    (h : AdmitC S o i k s σ) : ¬ Family.missingDependency (S.loc rc) o := by
  have hpar : Wire.parentRoot 0 i.parent = S.tip.root := Option.some.inj h.2.2.2.2.1
  have htip : S.fg.blocks S.tip.root = some S.tip := (hS.store _ _).2 ⟨h.tip_mem, rfl⟩
  rintro ⟨i', hi', hmis⟩
  rw [hm] at hi'; cases hi'
  split at hmis
  · rename_i heq
    change S.fg.blocks (Wire.parentRoot 0 i.parent) = Option.none at heq
    rw [hpar, htip] at heq; cases heq
  · rename_i P heq
    change S.fg.blocks (Wire.parentRoot 0 i.parent) = some P at heq
    rw [hpar, htip] at heq; cases heq
    exact h.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hmis.1, fun hr => hmis.2 ((ready_iff _ _).2 hr)⟩

/-- The spec's admission condition of an item, under `AdmitC`. -/
theorem AdmitC.cond (hS : S.Ok) (h : AdmitC S o i k s σ) :
    (S.fg.blocks (i.beacon 0 i.slot k).root).isNone ∧ i.slot = s ∧
      i.header.bid.slot = s ∧
      (∃ P, S.fg.blocks (Wire.parentRoot 0 i.parent) = some P ∧
        (i.header.parentPayload = Option.none ∨
          i.header.parentPayload = some P.acPayload.bid.digest)) ∧
      (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts, x.auth = .signed a.val .fg ∧
        x.msg = .data (.fg a)) ∧
      (i.header.bid.builder = k ∨ Family.backed o.parts (.bid i.header.bid)) := by
  have hpar : Wire.parentRoot 0 i.parent = S.tip.root := Option.some.inj h.2.2.2.2.1
  have htip : S.fg.blocks S.tip.root = some S.tip := (hS.store _ _).2 ⟨h.tip_mem, rfl⟩
  exact ⟨h.1, h.2.1, h.2.2.1, ⟨S.tip, hpar ▸ htip, h.2.2.2.2.2.2.1⟩,
    fun a ha => ⟨(h.2.2.2.2.2.2.2.2.1 a ha).1, by
      simpa only [decide_eq_true_eq] using (anyPart_iff _ o).1 (h.2.2.2.2.2.2.2.2.1 a ha).2⟩,
    h.2.2.2.2.2.2.2.2.2.1.imp_right fun hb => (backed_iff _ _).2 ((backedO_iff _ _).1 hb)⟩

/-- The admitted block is not in a future slot, under `AdmitC`. -/
theorem AdmitC.slot (h : AdmitC S o i k s σ) :
    ¬ spH.toParams.slotOf S.time < (beaconN i k).slot :=
  h.2.2.2.2.2.2.2.2.2.2.1

open Classical in
theorem ingest_admit (hS : S.Ok) (rc : List (Family.ReleaseCheck N))
    (ds : List (Wire.Item N × Nat)) (hn : o ∉ S.seen) (hf : ¬ futC S o) (hm : o.msg = .item i)
    (ha : o.auth = .signed k (.proposer s))
    (hd : ∀ [BEq (Wire.Item N)] [LawfulBEq (Wire.Item N)], ds.lookup i = some i.slot)
    (h : AdmitC S o i k s σ) (hσ : transN S i k = some σ) :
    Family.ingest (S.loc rc) o ds = (admitN S o i k s σ).loc rc := by
  have hok := h.frameOk hS
  have hblk : (newFG S.fg S.cc (beaconN i k) σ).blocks (beaconN i k).root = some (beaconN i k) :=
    (congrFun (newFG_blocks _ _ _ _) _).trans (insertS_self _ _ _)
  exact ingest_item hS rc ds hn hf hm ha (h.notMissing hS rc hm) hd (h.cond hS) h.slot
    (h.onBlock hS hσ) (FrameOk.rooted hok) (FrameOk.eframe hok) hblk

end

end Consensus.EpbsGoldilocks.Healthy

end
