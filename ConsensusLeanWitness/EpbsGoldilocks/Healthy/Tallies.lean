module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Out

@[expose] public section

/-! # Healthy kit: tally frames

Every AC call of the kit takes the node's chain frame `chainFrame c F hr` and records its tallies
with that frame (`Grows`). The node's frame chain `c` is a suffix of its erased held chain `E`,
which only grows at the end, so every tally a node ever holds has a chain frame whose chain is an
infix of the node's current `E` (`FrS`). The availability oracles quantify over the blocks of a
tally frame; with `FrS` they range over the node's held chain. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model
open Goldilocks.AC (ACParams)

variable {n : Nat}

/-- Every tally of `U` has a frame of a tally of `A`, or the frame `Φ`. -/
def Grows (A U : State n) (Φ : Frame n) : Prop :=
  ∀ q ∈ U.tallies, (∃ q' ∈ A.tallies, q.frame = q'.frame) ∨ q.frame = Φ

theorem Grows.of_eq {A U : State n} {Φ : Frame n} (h : U.tallies = A.tallies) : Grows A U Φ :=
  fun q hq => Or.inl ⟨q, h ▸ hq, rfl⟩

theorem Grows.rfl' {A : State n} {Φ : Frame n} : Grows A A Φ := Grows.of_eq rfl

theorem Grows.trans {A U W : State n} {Φ : Frame n} (h1 : Grows A U Φ) (h2 : Grows U W Φ) :
    Grows A W Φ := by
  intro q hq
  rcases h2 q hq with ⟨q', hq', e⟩ | e
  · rcases h1 q' hq' with ⟨q'', hq'', e'⟩ | e'
    · exact Or.inl ⟨q'', hq'', e.trans e'⟩
    · exact Or.inr (e.trans e')
  · exact Or.inr e

theorem Grows.cons {A U W : State n} {Φ : Frame n} (h : Grows A U Φ) {q : Tally n}
    (hW : W.tallies = q :: U.tallies) (hq : q.frame = Φ) : Grows A W Φ := by
  intro x hx
  rw [hW, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact Or.inr hq
  · exact h x hx

theorem Grows.frames {A U W : State n} {Φ : Frame n} (h : Grows A U Φ)
    (hW : W.tallies.map Tally.frame = U.tallies.map Tally.frame) : Grows A W Φ := by
  intro x hx
  have : x.frame ∈ U.tallies.map Tally.frame := hW ▸ List.mem_map_of_mem hx
  obtain ⟨q, hq, e⟩ := List.mem_map.1 this
  rw [← e]; exact h q hq

theorem frames_modifyHead (l : List (Tally n)) (f : Tally n → Tally n)
    (hf : ∀ q, (f q).frame = q.frame) : (l.modifyHead f).map Tally.frame = l.map Tally.frame := by
  cases l <;> simp [hf]

variable {sp : ACParams} {c : List (Beacon sp.n)} {F : Beacon sp.n} {hr : List Nat}

theorem receiveC_tallies (A : State sp.n) (t : Time) (m : Message sp.n) :
    (receiveC sp A t m).tallies = A.tallies := by
  cases m <;> simp only [receiveC] <;> (try split) <;> rfl

theorem recordC_tallies (A : State sp.n) (x : Node) : (recordC sp A c x).tallies = A.tallies := by
  unfold recordC; split <;> rfl

theorem grows_optimistic (A : State sp.n) (t : Time) :
    Grows A (optimisticC sp A c F hr t) (chainFrame c F hr) := by
  have h0 : Grows A (if AC.joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ then
      {A with tallies := ⟨.optimistic, chainFrame c F hr, t, sp.slot t,
        headViewC A c (sp.slot t) ⊤, none, none, none⟩ :: A.tallies} else A)
      (chainFrame c F hr) := by
    split
    · exact Grows.rfl'.cons rfl rfl
    · exact Grows.rfl'
  unfold optimisticC
  dsimp only
  split
  · exact h0
  · exact h0.trans (Grows.of_eq (recordC_tallies _ _))

theorem grows_walk (A : State sp.n) (t : Time) (p a : Bool) :
    Grows A (walkC sp A c F hr t p a).1 (chainFrame c F hr) := by
  intro q hq
  simp only [walkC, List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact Or.inr rfl
  · exact Or.inl ⟨q, hq, rfl⟩

theorem grows_regular (A : State sp.n) (t : Time) (s : Nat) :
    Grows A (regularC sp A c F hr t s) (chainFrame c F hr) := by
  unfold regularC
  dsimp only
  split
  · exact Grows.rfl'.cons rfl rfl
  · intro q hq
    dsimp only at hq
    rw [apply_ite State.tallies, recordC_tallies, ite_self] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Or.inr rfl
    · exact Or.inl ⟨q, hq, rfl⟩

theorem grows_tryHead (A : State sp.n) (t : Time) (self : Fin sp.n) :
    Grows A (tryHeadC sp A c F hr t self).1 (chainFrame c F hr) := by
  unfold tryHeadC
  dsimp only
  split
  · exact Grows.rfl'
  · have hw := grows_walk (c := c) (F := F) (hr := hr) A t false false
    generalize walkC sp A c F hr t false = w at hw ⊢
    obtain ⟨U, H, d⟩ := w
    dsimp only at hw ⊢
    split
    · exact Grows.rfl'
    · have hv : Grows A {U with voted := sp.slot t} (chainFrame c F hr) :=
        hw.trans (Grows.of_eq rfl)
      split
      · exact hv
      · refine Grows.trans ?_ (grows_optimistic _ t)
        refine Grows.trans ?_ (Grows.of_eq (receiveC_tallies _ t _))
        exact hv.frames (frames_modifyHead _ _ fun _ => rfl)

theorem grows_tick (A : State sp.n) (t : Time) (self : Fin sp.n) :
    Grows A (tickC sp A c F hr t self).1 (chainFrame c F hr) := by
  unfold tickC
  dsimp only
  split
  · exact Grows.rfl'
  split
  · exact grows_tryHead A t self
  split
  · have hU : Grows A (if sp.slot t = 0 then A else regularC sp A c F hr t (sp.slot t - 1))
        (chainFrame c F hr) := by
      split
      · exact Grows.rfl'
      · exact grows_regular A t _
    generalize (if sp.slot t = 0 then A else regularC sp A c F hr t (sp.slot t - 1)) = U at hU ⊢
    split
    · have hw := grows_walk (c := c) (F := F) (hr := hr) U t false true
      generalize walkC sp U c F hr t false true = w at hw ⊢
      obtain ⟨scratch, H, d⟩ := w
      dsimp only at hw ⊢
      refine hU.trans (Grows.trans ?_ (Grows.of_eq (receiveC_tallies _ t _)))
      intro q hq
      rcases hw q hq with ⟨q', hq', e⟩ | e
      · exact Or.inl ⟨q', hq', e⟩
      · exact Or.inr e
    · exact hU
  · exact Grows.rfl'

theorem grows_proposal (A : State sp.n) (t : Time) :
    Grows A (proposalC sp A c F hr t).1 (chainFrame c F hr) := by
  unfold proposalC
  dsimp only
  split
  · exact Grows.rfl'
  · have hw := grows_walk (c := c) (F := F) (hr := hr) A t true false
    generalize walkC sp A c F hr t true false = w at hw ⊢
    obtain ⟨scratch, H, d⟩ := w
    exact hw

/-! ## Nodes -/

/-- The node's held chain, erased. -/
noncomputable def Sym.E (S : Sym) : List Blk := S.cc.map eraseBlock

/-- Every tally of `A` has the chain frame of an infix of `E`. -/
def TallyFr (E : List Blk) (A : State spH.n) : Prop :=
  ∀ q ∈ A.tallies, ∃ c F hr, q.frame = chainFrame c F hr ∧ c <:+: E

/-- Every tally of the node has the chain frame of an infix of its held chain. -/
def FrS (S : Sym) : Prop := TallyFr S.E S.ac

theorem TallyFr.grow {E : List Blk} {A U : State spH.n} {c : List Blk} {F : Blk} {hr : List Nat}
    (h : TallyFr E A) (hg : Grows A U (chainFrame c F hr)) (hc : c <:+: E) : TallyFr E U := by
  intro q hq
  rcases hg q hq with ⟨q', hq', e⟩ | e
  · obtain ⟨c', F', hr', e', hc'⟩ := h q' hq'
    exact ⟨c', F', hr', e.trans e', hc'⟩
  · exact ⟨c, F, hr, e, hc⟩

theorem TallyFr.mono {E E' : List Blk} {A : State spH.n} (h : TallyFr E A) (hE : E <:+: E') :
    TallyFr E' A := fun q hq => by
  obtain ⟨c, F, hr, e, hc⟩ := h q hq
  exact ⟨c, F, hr, e, hc.trans hE⟩

theorem Sym.Ok.c_infix {S : Sym} (h : S.Ok) : S.c <:+: S.E := by
  rw [FrameOk.cmap h, Sym.E, List.map_drop]
  exact (List.drop_suffix _ _).isInfix

theorem FrS.see {S : Sym} (h : FrS S) (o : Obj) : FrS (seeS S o) := h

theorem FrS.fgAtt {S : Sym} (h : FrS S) (o : Obj) (a : FG.Att N) : FrS (fgAttS S o a) := h

theorem FrS.clock {S : Sym} (h : FrS S) (t : Time) : FrS (clockS S t) := h

theorem FrS.release {S : Sym} (h : FrS S) : FrS (releaseS S) := by
  unfold releaseS; split
  · exact h
  · exact h

/-- The message path of the AC: receive, optimism, then a HEAD attempt. -/
theorem grows_msg (A : State spH.n) (c : List Blk) (F : Blk) (hr : List Nat) (t : Time)
    (m : Message spH.n) (k : Fin spH.n) :
    Grows A (tryHeadC spH (optimisticC spH (receiveC spH (eraseState A) t m) c F hr t) c F hr t k).1
      (chainFrame c F hr) := by
  have h1 : Grows A (receiveC spH (eraseState A) t m) (chainFrame c F hr) :=
    Grows.of_eq (receiveC_tallies (eraseState A) t m)
  exact (h1.trans (grows_optimistic (receiveC spH (eraseState A) t m) t)).trans
    (grows_tryHead _ t k)

theorem FrS.acMsg {S : Sym} (h : FrS S) (hS : S.Ok) (o : Obj) (m : Message N) :
    FrS (acMsgS S o m) :=
  TallyFr.grow (A := S.ac) h (grows_msg _ _ _ _ _ _ _) hS.c_infix

theorem FrS.obs {S : Sym} (h : FrS S) (hS : S.Ok) (p : SampleObs) : FrS (obsS S p) :=
  TallyFr.grow (A := S.ac) h (grows_msg _ _ _ _ _ _ _) hS.c_infix

theorem grows_acBlock (S : Sym) (A : State spH.n) (B : Blk) (c : List Blk) (F : Blk)
    (hr : List Nat) : Grows A (acBlock S A B c F hr).1 (chainFrame c F hr) := by
  unfold acBlock
  dsimp only
  generalize hU : (if ∃ e ∈ (eraseState A).blocks, e.1.root = (eraseBlock B).root then eraseState A
    else {eraseState A with blocks := (eraseBlock B, S.time) :: (eraseState A).blocks}) = U
  have h1 : Grows A U (chainFrame c F hr) := by
    apply Grows.of_eq; rw [← hU]; split <;> rfl
  exact (h1.trans (grows_optimistic U S.time)).trans (grows_tryHead _ S.time S.key)

theorem FrS.admitS {S : Sym} (h : FrS S) (hS : S.Ok) {o : Obj} {i : Wire.Item N} {k : Fin N}
    {s : Nat} {σ : FG.ChainState spH.n} (ha : AdmitC S o i k s σ) :
    FrS (admitN S o i k s σ) := by
  have hE : S.E <:+: (admitN S o i k s σ).E := by
    change S.cc.map eraseBlock <:+: (S.cc ++ [beaconN i k]).map eraseBlock
    rw [List.map_append]
    exact (List.prefix_append _ _).isInfix
  have hT : Grows S.ac (S1C S o i s i.slot k).ac (chainFrame (admitN S o i k s σ).c
      (admitN S o i k s σ).F (admitN S o i k s σ).hr) := Grows.of_eq rfl
  exact TallyFr.grow (h.mono hE) (hT.trans (grows_acBlock _ _ _ _ _ _))
    (AdmitC.frameOk hS ha).c_infix

theorem FrS.ingestN {S : Sym} (h : FrS S) (hS : S.Ok) (o : Obj) : FrS (ingestN S o) := by
  unfold Healthy.ingestN
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · split
    · exact h.acMsg hS o _
    · exact h.see o
  · split
    · exact h.fgAtt o _
    · exact h.see o
  · exact h.see o
  · split
    · split
      · split
        · rename_i ha; exact h.admitS hS ha
        · exact h
      · exact h
    · exact h

theorem FrS.recordOwnN {S : Sym} (h : FrS S) (hS : S.Ok) (o : Obj) : FrS (recordOwnN S o).1 := by
  unfold Healthy.recordOwnN
  dsimp only
  have h : FrS (noteProposalsS S [o]) := h
  have hS : (noteProposalsS S [o]).Ok := hS
  have h1 := (h.ingestN hS o).release
  split
  · split
    · exact h1.obs (hS.ingestN o).release _
    · exact h1
  · exact h1

mutual
theorem FrS.pf (p : Sym × RC) (h : FrS p.1) (hS : p.1.Ok) :
    ∀ o : Obj, FrS (Healthy.pf p o).1 ∧ (Healthy.pf p o).1.Ok
  | .mk a m cs => by
    unfold Healthy.pf
    split
    · exact ⟨h, hS⟩
    · obtain ⟨h1, h2⟩ := FrS.pfL p h hS cs
      exact ⟨(h1.ingestN h2 _).release, (h2.ingestN _).release⟩

theorem FrS.pfL (p : Sym × RC) (h : FrS p.1) (hS : p.1.Ok) :
    ∀ cs : List Obj, FrS (Healthy.pfL p cs).1 ∧ (Healthy.pfL p cs).1.Ok
  | [] => ⟨h, hS⟩
  | c :: cs => by
    obtain ⟨h1, h2⟩ := FrS.pfL p h hS cs
    exact FrS.pf (Healthy.pfL p cs) h1 h2 c
end

end Consensus.EpbsGoldilocks.Healthy

end
