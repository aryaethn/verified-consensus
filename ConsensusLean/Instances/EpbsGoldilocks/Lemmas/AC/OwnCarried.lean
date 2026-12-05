module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnEmit
import ConsensusLean.Lemmas.Model.Objects

/-! # Carried AC messages along the node's own steps

Every queued candidate carries objects of the node's `seen` list; every AC message a queued
forward carries is in `seen`, or is the node's own emission whose outbox candidate is queued
before it, for a slot it may vote in and not after its clock (`CQ`). -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public}

/-- An AC message object. -/
def IsAC (x : Object p.n) : Prop := ∃ m, x.msg = .data (.ac m)

theorem isAC_iff {x : Object p.n} : IsAC x ↔ ∃ m, x.msg = .data (.ac m) := Iff.rfl

/-- An own ballot the node may cast, not after its clock's slot. -/
def Rec (sH sP : Nat → Prop) (L : Local ep p) (m : Message p.n) : Prop :=
  (∃ a, m = .head a ∧ sH a.slot ∧ a.slot ≤ (params L).slot L.time) ∨
    (∃ b, m = .ptc b ∧ sP b.slot ∧ b.slot ≤ (params L).slot L.time)

theorem rec_iff {sH sP : Nat → Prop} {L : Local ep p} {m : Message p.n} : Rec sH sP L m ↔
    (∃ a, m = .head a ∧ sH a.slot ∧ a.slot ≤ (params L).slot L.time) ∨
      (∃ b, m = .ptc b ∧ sP b.slot ∧ b.slot ≤ (params L).slot L.time) := Iff.rfl

/-- `x` is the node's own emission whose candidate is in `D`. -/
def Pend (k : Fin p.n) (sH sP : Nat → Prop) (L : Local ep p) (D : List (Candidate p.n))
    (x : Object p.n) : Prop :=
  ∃ m cs, x = .mk (.signed k (msgRole m)) (.data (.ac m)) cs ∧ (.data (.ac m), cs) ∈ D ∧
    Rec sH sP L m

theorem pend_iff {k : Fin p.n} {sH sP : Nat → Prop} {L : Local ep p} {D : List (Candidate p.n)}
    {x : Object p.n} : Pend k sH sP L D x ↔ ∃ m cs,
      x = .mk (.signed k (msgRole m)) (.data (.ac m)) cs ∧ (.data (.ac m), cs) ∈ D ∧
        Rec sH sP L m := Iff.rfl

private theorem slot_mono' (L : Local ep p) {t u : Time} (h : t ≤ u) :
    (params L).slot t ≤ (params L).slot u := by
  change (params L).toParams.slotOf t ≤ (params L).toParams.slotOf u
  unfold Goldilocks.Params.slotOf
  exact Nat.findGreatest_mono (fun _ hs => hs.trans h) (Int.toNat_le_toNat h)

theorem Rec.mono {sH sP : Nat → Prop} {L U : Local ep p} {m : Message p.n}
    (h : Rec sH sP L m) (ht : L.time ≤ U.time) : Rec sH sP U m := by
  rcases h with ⟨a, h1, h2, h3⟩ | ⟨b, h1, h2, h3⟩
  · exact Or.inl ⟨a, h1, h2, h3.trans (slot_mono' L ht)⟩
  · exact Or.inr ⟨b, h1, h2, h3.trans (slot_mono' L ht)⟩

theorem Pend.mono {k : Fin p.n} {sH sP : Nat → Prop} {L U : Local ep p}
    {D D' : List (Candidate p.n)} {x : Object p.n} (h : Pend k sH sP L D x) (hD : D ⊆ D')
    (ht : L.time ≤ U.time) : Pend k sH sP U D' x :=
  let ⟨m, cs, h1, h2, h3⟩ := h; ⟨m, cs, h1, hD h2, h3.mono ht⟩

theorem not_future_mono {L U : Local ep p} {o : Object p.n} (h : ¬ futureSlot L o)
    (ht : L.time ≤ U.time) : ¬ futureSlot U o := by
  have hs := slot_mono' L ht
  intro hf
  apply h
  unfold futureSlot at hf ⊢
  rcases hf with ⟨v, h1, h2⟩ | ⟨v, h1, h2⟩ | ⟨i, h1, h2⟩
  · exact Or.inl ⟨v, h1, lt_of_le_of_lt hs h2⟩
  · exact Or.inr (Or.inl ⟨v, h1, lt_of_le_of_lt hs h2⟩)
  · exact Or.inr (Or.inr ⟨i, h1, lt_of_le_of_lt hs h2⟩)

/-- Objects saying `msg` are not of a future slot at `L`'s clock. -/
def MsgNow (L : Local ep p) (msg : Model.Msg (Item p.n) (Body p.n)) : Prop :=
  ∀ au cs, ¬ futureSlot L (.mk au msg cs)

theorem msgNow_iff {L : Local ep p} {msg : Model.Msg (Item p.n) (Body p.n)} :
    MsgNow L msg ↔ ∀ au cs, ¬ futureSlot L (.mk au msg cs) := Iff.rfl

theorem MsgNow.mono {L U : Local ep p} {msg : Model.Msg (Item p.n) (Body p.n)}
    (h : MsgNow L msg) (ht : L.time ≤ U.time) : MsgNow U msg := fun au cs =>
  not_future_mono (h au cs) ht

/-- **The carried-objects invariant**, with in-flight candidates `C` and forwards `F`. -/
structure CQ (k : Fin p.n) (sH sP : Nat → Prop) (C : List (Candidate p.n))
    (F : List (Forward p.n)) (L : Local ep p) : Prop where
  key : L.key = k
  mayH : ∀ s, L.node.ac.mayHead s = true → sH s
  mayP : ∀ s, L.node.ac.mayPtc s = true → sP s
  out : ∀ c ∈ C ++ L.outbox, ∀ x ∈ c.2, x ∈ L.seen
  relay : ∀ x ∈ L.relay, x ∈ L.seen
  wrap : ∀ e ∈ L.wrappers, ¬ IsAC e.2
  fly : ∀ f ∈ F, ∀ x ∈ f.2.2, IsAC x → x ∈ L.seen ∨ Pend k sH sP L C x
  fwd : ∀ f ∈ L.forwards, ∀ x ∈ f.2.2, IsAC x → x ∈ L.seen ∨ Pend k sH sP L (C ++ L.outbox) x
  fut : ∀ o ∈ L.seen, ¬ futureSlot L o
  now : ∀ c ∈ C ++ L.outbox, MsgNow L c.1

variable {k : Fin p.n} {sH sP : Nat → Prop} {C : List (Candidate p.n)}
  {F : List (Forward p.n)}

/-- **The general step**: the key and permissions kept, the clock and the lists grown, new
entries satisfying the invariant. -/
theorem CQ.step {L U : Local ep p} (h : CQ k sH sP C F L) (hk : U.key = L.key)
    (hm : SameMay L.node.ac U.node.ac) (hs : L.seen ⊆ U.seen) (ht : L.time ≤ U.time)
    (ho : L.outbox ⊆ U.outbox) (ho' : ∀ c ∈ U.outbox, c ∈ L.outbox ∨ ∀ x ∈ c.2, x ∈ U.seen)
    (hr : ∀ x ∈ U.relay, x ∈ L.relay ∨ x ∈ U.seen)
    (hw : ∀ e ∈ U.wrappers, e ∈ L.wrappers ∨ ¬ IsAC e.2)
    (hf : ∀ f ∈ U.forwards, f ∈ L.forwards ∨
      ∀ x ∈ f.2.2, IsAC x → x ∈ U.seen ∨ Pend k sH sP U (C ++ U.outbox) x)
    (hfut : ∀ o ∈ U.seen, o ∈ L.seen ∨ ¬ futureSlot U o)
    (hnow : ∀ c ∈ U.outbox, c ∈ L.outbox ∨ MsgNow U c.1) :
    CQ k sH sP C F U where
  key := hk.trans h.key
  mayH s hs' := h.mayH s (by rw [← (sameMay_iff.mp hm).1]; exact hs')
  mayP s hs' := h.mayP s (by rw [← (sameMay_iff.mp hm).2]; exact hs')
  out c hc x hx := by
    rcases List.mem_append.mp hc with hc | hc
    · exact hs (h.out c (List.mem_append_left _ hc) x hx)
    · rcases ho' c hc with hc | hc
      · exact hs (h.out c (List.mem_append_right _ hc) x hx)
      · exact hc x hx
  relay x hx := (hr x hx).elim (fun h' => hs (h.relay x h')) id
  wrap e he := (hw e he).elim (h.wrap e) id
  fly f hf' x hx ha := (h.fly f hf' x hx ha).imp (fun h' => hs h')
    fun h' => h'.mono (fun _ h => h) ht
  fwd f hf' x hx ha := by
    rcases hf f hf' with hf' | hf'
    · exact (h.fwd f hf' x hx ha).imp (fun h' => hs h')
        fun h' => h'.mono (fun y hy => (List.mem_append.mp hy).elim
          (List.mem_append_left _) (fun h => List.mem_append_right _ (ho h))) ht
    · exact hf' x hx ha
  fut o ho := (hfut o ho).elim (fun h' => not_future_mono (h.fut o h') ht) id
  now c hc := by
    rcases List.mem_append.mp hc with hc | hc
    · exact (h.now c (List.mem_append_left _ hc)).mono ht
    · rcases hnow c hc with hc | hc
      · exact (h.now c (List.mem_append_right _ hc)).mono ht
      · exact hc

theorem CQ.same {L U : Local ep p} (h : CQ k sH sP C F L) (hk : U.key = L.key)
    (hm : SameMay L.node.ac U.node.ac) (hs : U.seen = L.seen) (ht : U.time = L.time)
    (ho : U.outbox = L.outbox) (hr : U.relay = L.relay) (hw : U.wrappers = L.wrappers)
    (hf : U.forwards = L.forwards) : CQ k sH sP C F U :=
  h.step hk hm (hs ▸ fun _ h => h) ht.ge (ho ▸ fun _ h => h)
    (fun _ hc => Or.inl (ho ▸ hc)) (fun _ hx => Or.inl (hr ▸ hx))
    (fun _ he => Or.inl (hw ▸ he)) (fun _ hf' => Or.inl (hf ▸ hf'))
    (fun _ ho => Or.inl (hs ▸ ho)) (fun _ hc => Or.inl (ho ▸ hc))

/-- The emissions of a node call: the permissions kept, only own ballots of the clock's slot
that they allow. -/
def EmitOK {sp : Goldilocks.AC.ACParams} (A : State sp.n) (t : Time)
    (r : Goldilocks.NodeState (epbsAC sp) × List (Goldilocks.Cut (epbsAC sp))) : Prop :=
  SameMay A r.1.ac ∧ ∀ l, Goldilocks.Cut.ac l ∈ r.2 → ∀ e ∈ l.emits,
    (∃ a, e.msg = .head a ∧ a.slot = sp.slot t ∧ A.mayHead a.slot = true) ∨
    (∃ b, e.msg = .ptc b ∧ b.slot = sp.slot t ∧ A.mayPtc b.slot = true)

theorem emitOK_iff {sp : Goldilocks.AC.ACParams} {A : State sp.n} {t : Time}
    {r : Goldilocks.NodeState (epbsAC sp) × List (Goldilocks.Cut (epbsAC sp))} :
    EmitOK A t r ↔ SameMay A r.1.ac ∧ ∀ l, Goldilocks.Cut.ac l ∈ r.2 → ∀ e ∈ l.emits,
      (∃ a, e.msg = .head a ∧ a.slot = sp.slot t ∧ A.mayHead a.slot = true) ∨
      (∃ b, e.msg = .ptc b ∧ b.slot = sp.slot t ∧ A.mayPtc b.slot = true) := Iff.rfl

theorem emitOK_acCall {sp : Goldilocks.AC.ACParams} (self : Fin sp.n)
    (nd : Goldilocks.NodeState (epbsAC sp)) (t : Time) (c : (epbsAC sp).Call)
    (hc : c ≠ .restart) :
    EmitOK nd.ac t ((Goldilocks.Node.acCall self nd t c).1,
      [(Goldilocks.Node.acCall self nd t c).2]) := by
  obtain ⟨h1, h2⟩ := step_emits nd.ac (Goldilocks.Node.frame nd) t self c hc
  refine emitOK_iff.mpr ⟨h1, fun l hl e he => ?_⟩
  have hx := List.mem_singleton.mp hl
  change Goldilocks.Cut.ac l = Goldilocks.Cut.ac ⟨c, Goldilocks.Node.frame nd,
    ((epbsAC sp).step self nd.ac (Goldilocks.Node.frame nd) t c).2⟩ at hx
  injection hx with hx
  subst hx
  exact h2 e he

theorem emitOK_onMessage {sp : Goldilocks.AC.ACParams} (self : Fin sp.n)
    (nd : Goldilocks.NodeState (epbsAC sp)) (t : Time) (m : Message sp.n) :
    EmitOK nd.ac t (Goldilocks.Node.onMessage self nd t m) :=
  emitOK_acCall self nd t (.message m) (by intro h; cases h)

theorem emitOK_onBlock {sp : Goldilocks.AC.ACParams} (self : Fin sp.n)
    (nd : Goldilocks.NodeState (epbsAC sp)) (t : Time) (B : Beacon sp.n) :
    EmitOK nd.ac t (Goldilocks.Node.onBlock self nd t B) := by
  unfold Goldilocks.Node.onBlock
  split
  · exact emitOK_iff.mpr ⟨SameMay.refl _, fun l hl => by cases hl⟩
  split
  · refine emitOK_iff.mpr ⟨SameMay.refl _, fun l hl => ?_⟩
    rcases List.mem_singleton.mp hl
  · rename_i fg' _
    obtain ⟨h1, h2⟩ := emitOK_iff.mp (emitOK_acCall self {nd with fg := fg'} t (.block B)
      (by intro h; cases h))
    refine emitOK_iff.mpr ⟨h1, fun l hl e he => ?_⟩
    rcases List.mem_cons.mp hl with hl | hl
    · cases hl
    · exact h2 l hl e he

private theorem lookup_mem'' {α β : Type} [BEq α] :
    ∀ (l : List (α × β)) (a : α) (b : β), l.lookup a = some b → ∃ k, (k, b) ∈ l
  | [], _, _, h => by cases h
  | (k, v) :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨k, List.mem_cons_self⟩
    · obtain ⟨k', hk⟩ := lookup_mem'' l a b h
      exact ⟨k', List.mem_cons_of_mem _ hk⟩

private def QPair (L : Local ep p) (W : List (Nat × Object p.n) × List (Forward p.n)) : Prop :=
  (∀ e ∈ W.1, e ∈ L.wrappers ∨ ¬ IsAC e.2) ∧
    ∀ f ∈ W.2, f ∈ L.forwards ∨ ∀ x ∈ f.2.2, IsAC x → x ∈ L.seen

private theorem qpair_foldl {L : Local ep p} (hw : ∀ e ∈ L.wrappers, ¬ IsAC e.2) {o : Object p.n}
    (ho : o ∈ L.seen) (l : List (Beacon p.n)) {W : List (Nat × Object p.n) × List (Forward p.n)}
    (h : QPair L W) : QPair L (l.foldl (queueAccepted L o) W) := by
  classical
  induction l generalizing W with
  | nil => exact h
  | cons B l ih =>
    refine ih ?_
    obtain ⟨h1, h2⟩ := h
    have wrapNon : ∀ e ∈ W.1, ¬ IsAC e.2 := fun e he => (h1 e he).elim (hw e) id
    unfold queueAccepted
    dsimp only
    split
    · exact ⟨h1, h2⟩
    · rename_i q hq
      refine ⟨fun e he => ?_, fun f hf => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact Or.inr fun ⟨m, hm⟩ => by cases hm
        · exact h1 e he
      · rcases List.mem_append.mp hf with hf | hf
        · exact h2 f hf
        · obtain rfl := List.mem_singleton.mp hf
          refine Or.inr fun x hx hxa => ?_
          rcases List.mem_append.mp hx with hx | hx
          · exfalso
            split at hq
            · cases hq
            · split at hq
              · cases hq; cases hx
              · obtain ⟨w, hw', rfl⟩ := Option.map_eq_some_iff.mp hq
                obtain ⟨y, hy⟩ := lookup_mem'' _ _ _ hw'
                obtain rfl := List.mem_singleton.mp hx
                exact wrapNon _ hy hxa
          · rw [List.mem_singleton.mp hx]; exact ho

/-- **A publication** of a node call at its clock keeps the invariant. -/
theorem CQ.publish {L : Local ep p} (h : CQ k sH sP C F L) (origin : Option (Object p.n))
    (ho : ∀ o, origin = some o → o ∈ L.seen)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hE : EmitOK L.node.ac L.time r) : CQ k sH sP C F (Family.publish L origin r) := by
  classical
  obtain ⟨hm, hem⟩ := emitOK_iff.mp hE
  -- an emission is an own ballot the node may cast, at its clock
  have hrec : ∀ l, Goldilocks.Cut.ac l ∈ r.2 → ∀ e ∈ l.emits, Rec sH sP L e.msg ∧
      MsgNow L (.data (.ac e.msg)) := by
    intro l hl e he
    rcases hem l hl e he with ⟨a, h1, h2, h3⟩ | ⟨b, h1, h2, h3⟩
    · refine ⟨Or.inl ⟨a, h1, h.mayH _ h3, h2.le⟩, fun au cs hf => ?_⟩
      unfold futureSlot at hf
      rcases hf with ⟨v, hv, hlt⟩ | ⟨v, hv, -⟩ | ⟨i, hi, -⟩
      · change Model.Msg.data (Body.ac e.msg) = _ at hv
        rw [h1] at hv; cases hv; rw [h2] at hlt; exact lt_irrefl _ hlt
      · change Model.Msg.data (Body.ac e.msg) = _ at hv; rw [h1] at hv; cases hv
      · cases hi
    · refine ⟨Or.inr ⟨b, h1, h.mayP _ h3, h2.le⟩, fun au cs hf => ?_⟩
      unfold futureSlot at hf
      rcases hf with ⟨v, hv, -⟩ | ⟨v, hv, hlt⟩ | ⟨i, hi, -⟩
      · change Model.Msg.data (Body.ac e.msg) = _ at hv; rw [h1] at hv; cases hv
      · change Model.Msg.data (Body.ac e.msg) = _ at hv
        rw [h1] at hv; cases hv; rw [h2] at hlt; exact lt_irrefl _ hlt
      · cases hi
  -- the new outbox candidates: the emissions, carrying the signed part of `seen`
  have hout : ∀ c ∈ (Family.publish L origin r).outbox, c ∈ L.outbox ∨
      ∃ l, Goldilocks.Cut.ac l ∈ r.2 ∧ ∃ e ∈ l.emits,
        c = (.data (.ac e.msg), L.seen.filter fun o => o.auth ≠ .none) := by
    intro c hc
    change c ∈ L.outbox ++ _ at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl hc
    · obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc
      rcases x with _ | l
      · cases hcx
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcx
        exact Or.inr ⟨l, hx, e, he, rfl⟩
  have hQ : QPair L (origin.elim (L.wrappers, L.forwards) fun o =>
      (r.2.filterMap fun c => match c with
        | .fg (.block B true) => some B
        | _ => none).foldl (queueAccepted L o) (L.wrappers, L.forwards)) := by
    cases origin with
    | none => exact ⟨fun e he => Or.inl he, fun f hf => Or.inl hf⟩
    | some o =>
      exact qpair_foldl h.wrap (ho o rfl) _ ⟨fun e he => Or.inl he, fun f hf => Or.inl hf⟩
  refine h.step rfl hm (fun _ h => h) le_rfl (fun c hc => List.mem_append_left _ hc)
    (fun c hc => (hout c hc).imp_right fun ⟨l, hl, e, he, hce⟩ x hx => by
      rw [hce] at hx; exact (List.mem_filter.mp hx).1)
    (fun x hx => Or.inl hx) hQ.1 (fun f hf => ?_) (fun o ho => Or.inl ho)
    (fun c hc => (hout c hc).imp_right fun ⟨l, hl, e, he, hce⟩ => hce ▸ (hrec l hl e he).2)
  change f ∈ _ ++ _ at hf
  rcases List.mem_append.mp hf with hf | hf
  · exact (hQ.2 f hf).imp_right fun h' x hx ha => Or.inl (h' x hx ha)
  · refine Or.inr fun x hx ha => ?_
    obtain ⟨m, -, hmf⟩ := List.mem_filterMap.mp hf
    obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp hmf
    obtain rfl := List.mem_singleton.mp hx
    dsimp only at ho'
    split at ho'
    · rename_i hown
      cases ho'
      obtain ⟨c, hc, hmc⟩ := List.mem_flatMap.mp hown
      rcases c with _ | l
      · cases hmc
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmc
        refine Or.inr ⟨e.msg, L.seen.filter fun o => o.auth ≠ .none, ?_, ?_,
          (hrec l hc e he).1⟩
        · rw [h.key]
        · refine List.mem_append_right _ ?_
          change _ ∈ L.outbox ++ _
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨.ac l, hc, ?_⟩)
          exact List.mem_map.mpr ⟨e, he, rfl⟩
    · exact Or.inl (ho _ ho')

end Consensus.EpbsGoldilocks.Family

end
