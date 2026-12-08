module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

@[expose] public section

/-! # G5(a) through FG import: the run

Three validators, `Δ = 1`. Validator `0` is honest, asleep until `16`, and is the only C1 seat of
every slot; validators `1` and `2` are faulty from time `0` and form an FG supermajority
(`q = 2`). The faulty proposer `1` builds `B` (slot 1, self-built, digest `7`), signs its envelope,
and builds `C` (slot 2, binding `B` FULL), `D` and `E` (slots 3 and 4), which carry the faulty
FG attestations that justify and then finalize `C`. One unsigned delivery at `16` carries
everything, including an unsigned sample of `B`'s payload, which honest nodes ignore. This file
holds the parameters, the FG stores after each block, the AC facts before the node rejoins, and
the run with its validity; `G5Rejection.Counterexample` evaluates the node and states the
counterexample. -/

namespace Consensus.EpbsGoldilocks.G5Rejection

open Goldilocks Model

def ep3 : EpbsParams where
  k := 2
  two_le_k := le_rfl
  fgSlots := 2
  two_le_fgSlots := le_rfl
  timeout := 6
  genesisRoot := 0
  headSeats := 1
  ptcSeats := 1
  headSeats_pos := one_pos
  ptcSeats_pos := one_pos

abbrev V3 := Fin 3

/-- Validator `0` sleeps until `16`; the faulty validators are always awake. -/
def env3 : Env V3 := ⟨1, one_pos, 1, one_pos, fun v t => v ≠ 0 || decide (16 ≤ t)⟩

noncomputable abbrev F3 := epbsFamily ep3
noncomputable abbrev P3 := protoOf F3 env3
abbrev pub3 : Model.Public := Model.pubOf env3
abbrev N := pub3.n

def k0 : Fin N := ⟨0, by decide⟩
def k1 : Fin N := ⟨1, by decide⟩
def k2 : Fin N := ⟨2, by decide⟩

def noDecl {α : Type} : Declaration N α := ⟨∅, ∅⟩

def att (v : Fin N) (h T : Nat) (fin : Option (Nat × Nat)) : FG.Att N := ⟨v, h, T, false, fin⟩

def attsC : List (FG.Att N) := [att k1 1 0 none, att k2 1 0 none]
def attsD : List (FG.Att N) := [att k1 2 3 (some (1, 0)), att k2 2 3 (some (1, 0))]
def attsE : List (FG.Att N) := [att k1 3 4 (some (2, 3)), att k2 3 4 (some (2, 3))]

def hdr (s parentPayload digest : Nat) : Header N :=
  ⟨if parentPayload = 0 then none else some parentPayload, ⟨s, k1, digest, 1⟩, noDecl, []⟩

/-- `B` is self-built with digest `7`; `C` binds its FULL status; `D` and `E` bind EMPTY. -/
def itB : Wire.Item N := ⟨none, 1, 0, [], hdr 1 0 7⟩
def itC : Wire.Item N := ⟨some 1, 2, 0, attsC, hdr 2 7 8⟩
def itD : Wire.Item N := ⟨some 2, 3, 0, attsD, hdr 3 0 9⟩
def itE : Wire.Item N := ⟨some 3, 4, 0, attsE, hdr 4 0 10⟩

noncomputable def enc : Wire.Item N → Nat :=
  (Countable.exists_injective_nat (Wire.Item N)).choose

theorem enc_injective : Function.Injective enc :=
  (Countable.exists_injective_nat (Wire.Item N)).choose_spec

open Classical in
/-- An injective hash giving the four items the raw digests `1, …, 4`. -/
noncomputable def hash3 (i : Wire.Item N) : Nat :=
  if i = itB then 1 else if i = itC then 2 else if i = itD then 3 else if i = itE then 4
  else 5 + enc i

theorem hash3_injective : Function.Injective hash3 := by
  intro i j h
  unfold hash3 at h
  split_ifs at h <;> first
    | (subst_vars; rfl)
    | omega
    | exact enc_injective (by omega)

/-! ## Blocks and FG chain states -/

noncomputable abbrev sp3 : Goldilocks.AC.ACParams := clock ep3 pub3 (by decide)
noncomputable abbrev ac3 : NodeAC sp3.toParams := epbsAC sp3
abbrev Blk := NodeBlock sp3.toParams (Header sp3.n)

noncomputable abbrev bG : Blk := sp3.toParams.genesisBlock ac3.genesisPayload
def bB : Blk := ⟨2, some 0, 1, k1, 0, [], hdr 1 0 7⟩
def bC : Blk := ⟨3, some 2, 2, k1, 0, attsC, hdr 2 7 8⟩
def bD : Blk := ⟨4, some 3, 3, k1, 0, attsD, hdr 3 0 9⟩
def bE : Blk := ⟨5, some 4, 4, k1, 0, attsE, hdr 4 0 10⟩

def gp : FG.FGParams := ⟨3, by decide, 6, 0⟩

theorem gp_eq : sp3.toParams.fg = gp := rfl
abbrev σ0 : FG.ChainState N := FG.ChainState.init gp

noncomputable def σB := (gp.stateTransition σ0 bB.fgView).getD σ0
noncomputable def σC := (gp.stateTransition σB bC.fgView).getD σ0
noncomputable def σD := (gp.stateTransition σC bD.fgView).getD σ0
noncomputable def σE := (gp.stateTransition σD bE.fgView).getD σ0

theorem tB : gp.stateTransition σ0 bB.fgView = some σB := by
  unfold σB; cases h : gp.stateTransition σ0 bB.fgView
  · exact absurd h (by decide +kernel)
  · rfl
theorem tC : gp.stateTransition σB bC.fgView = some σC := by
  unfold σC; cases h : gp.stateTransition σB bC.fgView
  · exact absurd h (by decide +kernel)
  · rfl
theorem tD : gp.stateTransition σC bD.fgView = some σD := by
  unfold σD; cases h : gp.stateTransition σC bD.fgView
  · exact absurd h (by decide +kernel)
  · rfl
theorem tE : gp.stateTransition σD bE.fgView = some σE := by
  unfold σE; cases h : gp.stateTransition σD bE.fgView
  · exact absurd h (by decide +kernel)
  · rfl

@[simp] theorem σE_h : σE.h = 4 := by decide +kernel
@[simp] theorem σE_J : σE.J = 4 := by decide +kernel
@[simp] theorem σE_hj : σE.hj = 3 := by decide +kernel
@[simp] theorem σE_F : σE.F = 3 := by decide +kernel
@[simp] theorem σD_h : σD.h = 3 := by decide +kernel
@[simp] theorem σD_J : σD.J = 3 := by decide +kernel
@[simp] theorem σD_hj : σD.hj = 2 := by decide +kernel
@[simp] theorem σD_F : σD.F = 0 := by decide +kernel
@[simp] theorem σC_h : σC.h = 2 := by decide +kernel
@[simp] theorem σC_J : σC.J = 0 := by decide +kernel
@[simp] theorem σC_hj : σC.hj = 1 := by decide +kernel
@[simp] theorem σC_F : σC.F = 0 := by decide +kernel
@[simp] theorem σB_h : σB.h = 1 := by decide +kernel
@[simp] theorem σB_J : σB.J = 0 := by decide +kernel
@[simp] theorem σB_hj : σB.hj = 0 := by decide +kernel
@[simp] theorem σB_F : σB.F = 0 := by decide +kernel

/-! ## FG stores -/

abbrev St := Store sp3.toParams (Header sp3.n)

noncomputable abbrev st0 : St := Store.init ac3.genesisPayload

@[simp] theorem bG_root : bG.root = 0 := rfl
@[simp] theorem bB_root : bB.root = 2 := rfl
@[simp] theorem bC_root : bC.root = 3 := rfl
@[simp] theorem bD_root : bD.root = 4 := rfl
@[simp] theorem bE_root : bE.root = 5 := rfl

theorem genesisRoot3 : sp3.toParams.genesisRoot = 0 := rfl

@[simp] theorem st0_F : st0.F = bG := rfl
@[simp] theorem st0_J : st0.J = bG := rfl
@[simp] theorem st0_hj : st0.hj = 0 := rfl
@[simp] theorem st0_hmax : st0.hmax = 1 := rfl

theorem st0_blocks (r : Nat) : st0.blocks r = if r = 0 then some bG else none := rfl

noncomputable def st1 : St :=
  { st0 with
    blocks := Function.update st0.blocks 2 (some bB)
    «σ» := Function.update st0.σ 2 σB }
noncomputable def st2 : St :=
  { st1 with
    blocks := Function.update st1.blocks 3 (some bC)
    «σ» := Function.update st1.σ 3 σC
    hmax := 2, J := bG, hj := 1 }
noncomputable def st3 : St :=
  { st2 with
    blocks := Function.update st2.blocks 4 (some bD)
    «σ» := Function.update st2.σ 4 σD
    hmax := 3, J := bC, hj := 2 }
noncomputable def st4 : St :=
  { st3 with
    blocks := Function.update st3.blocks 5 (some bE)
    «σ» := Function.update st3.σ 5 σE
    hmax := 4, J := bD, hj := 3, F := bC }

/-- The store after `k` of the four blocks, with any attestation pool. -/
noncomputable def stk : Nat → St
  | 0 => st0 | 1 => st1 | 2 => st2 | 3 => st3 | _ => st4

def StoreIs (k : Nat) (st : St) : Prop := ∃ as, st = {stk k with atts := as}

theorem storeIs_onAttestation {k : Nat} {st : St} (h : StoreIs k st) {a : FG.Att sp3.n} :
    StoreIs k (st.onAttestation a) := by
  obtain ⟨as, rfl⟩ := h
  unfold Store.onAttestation; split
  · exact ⟨as, rfl⟩
  · exact ⟨_, rfl⟩

theorem storeIs_addAtts {k : Nat} {st : St} (h : StoreIs k st) (l : List (FG.Att sp3.n)) :
    StoreIs k (st.addAtts l) := by
  induction l generalizing st with
  | nil => exact h
  | cons a l ih => exact ih (storeIs_onAttestation h)

theorem blocks_eq_k (k : Nat) (hk : k ≤ 4) (r : Nat) : (stk k).blocks r =
    if r = 5 ∧ 4 ≤ k then some bE else if r = 4 ∧ 3 ≤ k then some bD
    else if r = 3 ∧ 2 ≤ k then some bC else if r = 2 ∧ 1 ≤ k then some bB
    else if r = 0 then some bG else none := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
  · simp only [stk, st4, st3, st2, st1, st0_blocks, Function.update]
    by_cases h5 : r = 5 <;> by_cases h4 : r = 4 <;> by_cases h3 : r = 3 <;>
      by_cases h2 : r = 2 <;> subst_vars <;> simp_all

theorem mem_tree {k : Nat} {as : List (FG.Att sp3.n)} {X : Blk} :
    X ∈ ({stk k with atts := as} : St).tree ↔ (stk k).blocks X.root = some X := Iff.rfl

theorem anc_tail {S : Set Blk} {X Y Z : Blk} (h : Goldilocks.Anc S X Y) (hY : Y ∈ S) (hZ : Z ∈ S)
    (hp : Z.parent = some Y.root) : Goldilocks.Anc S X Z := h.tail ⟨hY, hZ, hp⟩

theorem onBlock_some {st : St} {b : Blk} {pr : Nat} {σ' : FG.ChainState sp3.n}
    (hp : b.parent = some pr) (hnew : st.blocks b.root = none) (hpar : st.blocks pr ≠ none)
    (hanc : Goldilocks.Anc (insert b st.tree) st.F b)
    (ht : gp.stateTransition (st.σ pr) b.fgView = some σ') :
    st.onBlock b = some ((Store.updateFinality { st with
      blocks := Function.update st.blocks b.root (some b)
      «σ» := Function.update st.σ b.root σ'} σ').addAtts b.fgPayload) := by
  classical
  unfold Store.onBlock
  rw [hp]
  dsimp only
  have hc : ¬ ((st.blocks b.root).isSome ∨ (st.blocks pr).isNone ∨
      ¬ Goldilocks.Anc (insert b st.tree) st.F b) := by
    simp only [hnew, Option.isSome_none, Option.isNone_iff_eq_none, hpar]
    simp only [Bool.false_eq_true, false_or, not_not]
    exact hanc
  rw [ite_eq_right hc]
  have ht' : sp3.toParams.fg.stateTransition (st.σ pr) b.fgView = some σ' := ht
  erw [ht']

theorem σ0_get : (stk 0).σ 0 = σ0 := rfl

theorem blk_ne {X Y : Blk} (h : X.root ≠ Y.root) : X ≠ Y := fun e => h (e ▸ rfl)

theorem onBlock_B (as : List (FG.Att sp3.n)) :
    ∃ st', ({ st0 with atts := as } : St).onBlock bB = some st' ∧ StoreIs 1 st' := by
  have hG : bG ∈ ({ st0 with atts := as } : St).tree := rfl
  rw [onBlock_some (pr := 0) (σ' := σB) rfl rfl (by simp [st0_blocks])
    (anc_tail Relation.ReflTransGen.refl (Set.mem_insert_of_mem _ hG) (Set.mem_insert _ _) rfl) tB]
  refine ⟨_, rfl, storeIs_addAtts ⟨as, ?_⟩ _⟩
  classical
  unfold Store.updateFinality
  simp [Store.LexLt, st0_blocks, Function.update_of_ne, st1, stk]

@[simp] theorem anc_self {st : St} {X : Blk} : st.Anc X X := Relation.ReflTransGen.refl

theorem anc_G_B {S : Set Blk} (h0 : bG ∈ S) (h2 : bB ∈ S) : Goldilocks.Anc S bG bB :=
  Relation.ReflTransGen.single ⟨h0, h2, rfl⟩

theorem anc_G_C {S : Set Blk} (h0 : bG ∈ S) (h2 : bB ∈ S) (h3 : bC ∈ S) :
    Goldilocks.Anc S bG bC := (anc_G_B h0 h2).tail ⟨h2, h3, rfl⟩

theorem anc_G_D {S : Set Blk} (h0 : bG ∈ S) (h2 : bB ∈ S) (h3 : bC ∈ S) (h4 : bD ∈ S) :
    Goldilocks.Anc S bG bD := (anc_G_C h0 h2 h3).tail ⟨h3, h4, rfl⟩

theorem anc_G_E {S : Set Blk} (h0 : bG ∈ S) (h2 : bB ∈ S) (h3 : bC ∈ S) (h4 : bD ∈ S)
    (h5 : bE ∈ S) : Goldilocks.Anc S bG bE := (anc_G_D h0 h2 h3 h4).tail ⟨h4, h5, rfl⟩

theorem anc_C_D {S : Set Blk} (h3 : bC ∈ S) (h4 : bD ∈ S) : Goldilocks.Anc S bC bD :=
  Relation.ReflTransGen.single ⟨h3, h4, rfl⟩

theorem anc_C_E {S : Set Blk} (h3 : bC ∈ S) (h4 : bD ∈ S) (h5 : bE ∈ S) :
    Goldilocks.Anc S bC bE := (anc_C_D h3 h4).tail ⟨h4, h5, rfl⟩

theorem sanc_G_C {st : St} (h0 : st.blocks 0 = some bG) (h2 : st.blocks 2 = some bB)
    (h3 : st.blocks 3 = some bC) : st.Anc bG bC := anc_G_C h0 h2 h3

theorem sanc_G_D {st : St} (h0 : st.blocks 0 = some bG) (h2 : st.blocks 2 = some bB)
    (h3 : st.blocks 3 = some bC) (h4 : st.blocks 4 = some bD) : st.Anc bG bD :=
  anc_G_D h0 h2 h3 h4

theorem sanc_C_D {st : St} (h3 : st.blocks 3 = some bC) (h4 : st.blocks 4 = some bD) :
    st.Anc bC bD := anc_C_D h3 h4

theorem hvd_C {st : St} (h3 : st.blocks 3 = some bC) (h4 : st.blocks 4 = some bD)
    (h5 : st.blocks 5 = some bE) (hσ : st.σ 5 = σE) (hm : st.hmax ≤ 4) :
    st.HasViableDescendant bC :=
  ⟨bE, h5, anc_C_E h3 h4 h5, Or.inl (by rw [show bE.root = 5 from rfl, hσ, σE_h]; exact hm)⟩

@[simp] theorem bG_ne_bC : bG ≠ bC := blk_ne (by simp)

theorem onBlock_C (as : List (FG.Att sp3.n)) :
    ∃ st', ({ st1 with atts := as } : St).onBlock bC = some st' ∧ StoreIs 2 st' := by
  classical
  have h0 : ({ st1 with atts := as } : St).blocks 0 = some bG := by simp [st1, st0_blocks]
  have h2 : ({ st1 with atts := as } : St).blocks 2 = some bB := by simp [st1]
  rw [onBlock_some (pr := 2) (σ' := σC) rfl (by simp [st1, st0_blocks]) (by rw [h2]; simp)
    (anc_G_C (Set.mem_insert_of_mem _ h0) (Set.mem_insert_of_mem _ h2)
      (Set.mem_insert _ _)) (by simp only [st1]; exact tC)]
  refine ⟨_, rfl, storeIs_addAtts ⟨as, ?_⟩ _⟩
  unfold Store.updateFinality
  simp [Store.LexLt, st0_blocks, Function.update_of_ne, st1, st2, stk]

theorem onBlock_D (as : List (FG.Att sp3.n)) :
    ∃ st', ({ st2 with atts := as } : St).onBlock bD = some st' ∧ StoreIs 3 st' := by
  classical
  have h0 : ({ st2 with atts := as } : St).blocks 0 = some bG := by simp [st2, st1, st0_blocks]
  have h2 : ({ st2 with atts := as } : St).blocks 2 = some bB := by simp [st2, st1]
  have h3 : ({ st2 with atts := as } : St).blocks 3 = some bC := by simp [st2]
  rw [onBlock_some (pr := 3) (σ' := σD) rfl (by simp [st2, st1, st0_blocks]) (by rw [h3]; simp)
    (anc_G_D (Set.mem_insert_of_mem _ h0) (Set.mem_insert_of_mem _ h2)
      (Set.mem_insert_of_mem _ h3) (Set.mem_insert _ _)) (by simp only [st2]; exact tD)]
  refine ⟨_, rfl, storeIs_addAtts ⟨as, ?_⟩ _⟩
  unfold Store.updateFinality
  simp [Store.LexLt, st0_blocks, Function.update_of_ne, st1, st2, st3, stk, sanc_G_C]

theorem onBlock_E (as : List (FG.Att sp3.n)) :
    ∃ st', ({ st3 with atts := as } : St).onBlock bE = some st' ∧ StoreIs 4 st' := by
  classical
  have h0 : ({ st3 with atts := as } : St).blocks 0 = some bG := by simp [st3, st2, st1, st0_blocks]
  have h2 : ({ st3 with atts := as } : St).blocks 2 = some bB := by simp [st3, st2, st1]
  have h3 : ({ st3 with atts := as } : St).blocks 3 = some bC := by simp [st3, st2]
  have h4 : ({ st3 with atts := as } : St).blocks 4 = some bD := by simp [st3]
  rw [onBlock_some (pr := 4) (σ' := σE) rfl (by simp [st3, st2, st1, st0_blocks])
    (by rw [h4]; simp)
    (anc_G_E (Set.mem_insert_of_mem _ h0) (Set.mem_insert_of_mem _ h2)
      (Set.mem_insert_of_mem _ h3) (Set.mem_insert_of_mem _ h4) (Set.mem_insert _ _))
    (by simp only [st3]; exact tE)]
  refine ⟨_, rfl, storeIs_addAtts ⟨as, ?_⟩ _⟩
  unfold Store.updateFinality
  simp [Store.LexLt, st0_blocks, Function.update_of_ne, st1, st2, st3, st4, stk, sanc_G_D,
    sanc_G_C, sanc_C_D]
  refine hvd_C ?_ ?_ ?_ ?_ ?_ <;> rfl

/-! ## The AC before it rejoins -/

section Idle

variable {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

theorem optimistic_idle (h : ¬ AC.joined sp A t) : AC.optimistic sp A Φ t = A := by
  classical
  unfold AC.optimistic Confirmation.optimisticSelect
  simp [h]

theorem tryHead_idle (h : ¬ AC.joined sp A t) (self : Fin sp.n) :
    AC.tryHead sp A Φ t self = (A, []) := by
  classical
  unfold AC.tryHead
  simp [h]

theorem tick_idle' (h : ¬ AC.joined sp A t) (self : Fin sp.n) :
    AC.tick sp A Φ t self = (A, []) := by
  classical
  unfold AC.tick
  simp [h]

theorem joined_erase : AC.joined sp (eraseState A) t ↔ AC.joined sp A t := Iff.rfl

theorem onMessage_idle (h : ¬ AC.joined sp A t) (self : Fin sp.n) (Φ : Frame sp.n)
    (m : Message sp.n) :
    (epbsAC sp).onMessage self A Φ t m = (AC.receive sp (eraseState A) t m, []) := by
  have hr : ¬ AC.joined sp (AC.receive sp (eraseState A) t m) t := by
    cases m <;> simp only [AC.receive] <;> (try split_ifs) <;> exact h
  change AC.tryHead sp (AC.optimistic sp (AC.receive sp (eraseState A) t m) (eraseFrame Φ) t)
    (eraseFrame Φ) t self = _
  rw [optimistic_idle hr, tryHead_idle hr]
  rfl

open Classical in
theorem onBlock_idle (h : ¬ AC.joined sp A t) (self : Fin sp.n) (Φ : Frame sp.n)
    (B : Beacon sp.n) :
    (epbsAC sp).onBlock self A Φ t B =
      (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
        else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}, []) := by
  have hr : ¬ AC.joined sp (if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
      C.root = (eraseBlock B).root then eraseState A
      else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}) t := by
    split_ifs <;> exact h
  change AC.tryHead sp (AC.optimistic sp _ (eraseFrame Φ) t) (eraseFrame Φ) t self = _
  rw [optimistic_idle hr, tryHead_idle hr]
  rfl

theorem onTick_idle (h : ¬ AC.joined sp A t) (self : Fin sp.n) (Φ : Frame sp.n) :
    (epbsAC sp).onTick self A Φ t = (eraseState A, []) := by
  change AC.tick sp (eraseState A) (eraseFrame Φ) t self = _
  rw [tick_idle' (A := eraseState A) h self]
  rfl

open Classical in
theorem toFG_idle (h : ¬ AC.joined sp A t) (Φ : Frame sp.n) :
    (epbsAC sp).toFG A Φ t = (eraseState A, none) := by
  change (eraseState A, if AC.joined sp (eraseState A) t then _ else none) = _
  split
  · exact absurd ‹_› h
  · rfl

end Idle

theorem slot16 : sp3.slot 16 = 4 := by decide

theorem notJoined {A : State sp3.n} (h : A.restartTime = ((16 : Time) : WithBot Time)) :
    ¬ AC.joined sp3 A 16 := by
  unfold AC.joined
  rw [h, slot16, WithBot.coe_le_coe]
  simp only [Goldilocks.AC.ACParams.ts, clock]
  change ¬ (16 : Int) ≤ 4 * 1 * ((4 : Nat) - 1 : Int)
  decide

/-! ## The objects and the run -/

abbrev Obj := Wire.Object N

def attObj (a : FG.Att N) : Obj := .mk (.signed a.val .fg) (.data (.fg a)) []

def envP : Envelope N := ⟨k1, 1, 2, 7⟩

def oB : Obj := .mk (.signed k1 (.proposer 1)) (.item itB) []
def oP : Obj := .mk (.signed k1 .builder) (.data (.ac (.envelope envP))) []
def oC : Obj := .mk (.signed k1 (.proposer 2)) (.item itC) (attsC.map attObj)
def oD : Obj := .mk (.signed k1 (.proposer 3)) (.item itD) (attsD.map attObj)
def oE : Obj := .mk (.signed k1 (.proposer 4)) (.item itE) (attsE.map attObj)

/-- An unsigned sample of `B`'s payload, injected by the adversary; never authentic. -/
def oS : Obj := .mk .none (.data (.ac (.observation ⟨1, 2, 7⟩))) []

/-- One unsigned delivery carrying everything; its parts are processed `B`, `P`, the sample, `C`,
`D`, `E`. -/
def wObj : Obj := .mk .none (.data .forwarded) [oE, oD, oC, oS, oP, oB]

theorem wObj_parts : wObj.parts = [wObj, oE, attObj (att k1 3 4 (some (2, 3))),
    attObj (att k2 3 4 (some (2, 3))), oD, attObj (att k1 2 3 (some (1, 0))),
    attObj (att k2 2 3 (some (1, 0))), oC, attObj (att k1 1 0 none), attObj (att k2 1 0 none),
    oS, oP, oB] := rfl

noncomputable def ds3 : List (Wire.Item N × Nat) := digests (P := P3) hash3 wObj

def sel3 : Role → Finset (Fin N)
  | .c1 _ | .ptc _ => {k0}
  | .proposer _ => {k1}
  | _ => Finset.univ

/-- The delivery at the protocol's object type. -/
noncomputable abbrev wP : P3.Object := wObj

noncomputable def evs : List (Event V3 P3.Object) :=
  [.restart 0 16, .tick 0 16, .deliver 0 wP 16]

noncomputable def run3 : Run F3 env3 where
  faultyAt _ := {1, 2}
  faultyAt_mono _ _ _ := le_rfl
  horizon := 16
  events := evs
  key := Equiv.refl _
  sel := sel3
  submit _ _ := []
  relay _ _ := []
  hash := hash3
  issue q := q.2.2.elim
  verify _ _ := false

noncomputable abbrev R3 : (epbsSystem ep3 V3).Run := ⟨env3, run3⟩

theorem mem_evs {e : Event V3 P3.Object} :
    e ∈ run3.events ↔ e = .restart 0 16 ∨ e = .tick 0 16 ∨ e = .deliver 0 wP 16 := by
  simp [run3, evs]

theorem faulty3 (t : Time) : run3.faultyAt t = {1, 2} := rfl

theorem honest_eq_zero : ∀ {v : V3}, v ∉ ({1, 2} : Finset V3) → v = 0 := by decide

theorem awake0 (t : Time) : env3.awake 0 t = decide (16 ≤ t) := by simp [env3]

/-- Every signed part of the delivery is signed by the faulty key `1` or `2`. -/
theorem wObj_signed {o : Obj} (ho : o ∈ wObj.parts) {k : Fin N} {r : Role}
    (hk : o.auth = .signed k r) : (k = k1 ∨ k = k2) ∧ k ∈ sel3 r := by
  rw [wObj_parts] at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [wObj, oB, oC, oD, oE, oP, oS, attObj, att, Obj.auth, Model.Auth.signed.injEq,
      reduceCtorEq] at hk <;>
    obtain ⟨rfl, rfl⟩ := hk <;> simp [sel3]

theorem run3_valid : run3.ExecutionValid where
  horizon_nonneg := by decide
  sorted := by simp [run3, evs, Event.keyLe, Event.time, Event.phase]
  nodup := by simp [run3, evs]
  in_horizon e he := by
    rcases mem_evs.1 he with rfl | rfl | rfl <;> simp [Event.time, run3]
  honest_only e he := by
    rcases mem_evs.1 he with rfl | rfl | rfl <;> simp [Event.node, faulty3]
  tick_total v t h0 h16 hv ha := by
    have hv0 : v = 0 := honest_eq_zero hv
    subst hv0
    rw [awake0] at ha
    have : t = 16 := by
      have a : (16 : Int) ≤ t := of_decide_eq_true ha
      have b : (t : Int) ≤ (16 : Int) := h16
      exact le_antisymm b a
    subst this; exact mem_evs.2 (Or.inr (Or.inl rfl))
  tick_awake v t h := by
    rcases mem_evs.1 h with h | h | h <;> cases h; rw [awake0]; decide
  deliver_awake v o t h := by
    rcases mem_evs.1 h with h | h | h <;> cases h; rw [awake0]; decide
  restart_at_wake v t h := by
    rcases mem_evs.1 h with h | h | h <;> cases h
    refine ⟨by decide, ?_, ?_⟩ <;> rw [awake0] <;> decide
  wake_restart v t h0 h16 hv hw := by
    have hv0 : v = 0 := honest_eq_zero hv
    subst hv0
    obtain ⟨h1, h2⟩ := hw
    rw [awake0] at h1 h2
    have : t = 16 := by
      have a : (16 : Int) ≤ t := of_decide_eq_true h1
      have b : ¬ (16 : Int) ≤ t - 1 := of_decide_eq_false h2
      have c : (t : Int) ≤ (16 : Int) := h16
      exact le_antisymm c a
    subst this; exact mem_evs.2 (Or.inl rfl)
  unforgeable i w o t h o' ho' u hu hhon := by
    have he := List.mem_of_getElem? h
    rcases mem_evs.1 he with h | h | h <;> cases h
    unfold Run.signerOf at hu
    cases ha : o'.auth with
    | none => simp [Obj.signer?, ha] at hu
    | signed k r =>
      simp only [Obj.signer?, ha, Option.map_some, Option.some.injEq] at hu
      subst hu
      rcases (wObj_signed ho' ha).1 with rfl | rfl <;> simp [run3] at hhon <;>
        exact absurd hhon (by decide)
  selValid r := by
    change (selection ep3 3 r).Admits (sel3 r)
    cases r <;> rfl
  credentials := ⟨⟨fun q => q.2.2.elim, fun _ _ d => d.elim⟩, fun i w o t h o' ho' k r hk _ => by
    have he := List.mem_of_getElem? h
    rcases mem_evs.1 he with h | h | h <;> cases h
    exact (wObj_signed ho' hk).2⟩

theorem run3_noExcuse : ¬ (epbsSystem ep3 V3).Excuse R3 := by
  rintro ⟨x, y, hxy, -, -, h⟩
  exact hxy (hash3_injective h)

end Consensus.EpbsGoldilocks.G5Rejection
