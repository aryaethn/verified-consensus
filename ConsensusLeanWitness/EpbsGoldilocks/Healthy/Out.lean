module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Prune

@[expose] public section

/-! # Healthy kit: what a node sends is seen

`OutOk`: every candidate in a node's outbox carries only objects the node has seen, and so does
its relay. Every handler keeps it, so the engine's release guard (everything carried is in the
closure of what was delivered or released) never needs deciding object by object. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- Outbox candidates and the relay carry only seen objects. -/
def OutOk (S : Sym) : Prop :=
  (∀ c ∈ S.outbox, ∀ y ∈ c.2, y ∈ S.seen) ∧ ∀ y ∈ S.relay, y ∈ S.seen

theorem signedOf_sub (l : List Obj) : ∀ y ∈ signedOf l, y ∈ l :=
  fun _ h => List.mem_of_mem_filter h

theorem emitC_sub (l : List Obj) (es : List (AC.Em spH)) : ∀ c ∈ emitC l es, ∀ y ∈ c.2, y ∈ l := by
  intro c hc y hy
  unfold emitC at hc
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hc
  exact signedOf_sub l y hy

theorem OutOk.of {S T : Sym} (h : OutOk S) (hs : ∀ y ∈ S.seen, y ∈ T.seen)
    (ho : ∀ c ∈ T.outbox, c ∈ S.outbox ∨ ∀ y ∈ c.2, y ∈ T.seen)
    (hr : ∀ y ∈ T.relay, y ∈ S.relay ∨ y ∈ T.seen) : OutOk T := by
  refine ⟨fun c hc y hy => ?_, fun y hy => ?_⟩
  · rcases ho c hc with hc | hc
    · exact hs y (h.1 c hc y hy)
    · exact hc y hy
  · rcases hr y hy with hy | hy
    · exact hs y (h.2 y hy)
    · exact hy

theorem outbox_emit {S T : Sym} {e : List Obj} {es : List (AC.Em spH)}
    (ho : T.outbox = S.outbox ++ emitC e es) (he : ∀ y ∈ e, y ∈ T.seen) :
    ∀ c ∈ T.outbox, c ∈ S.outbox ∨ ∀ y ∈ c.2, y ∈ T.seen := by
  intro c hc
  rw [ho, List.mem_append] at hc
  rcases hc with hc | hc
  · exact Or.inl hc
  · exact Or.inr fun y hy => he y (emitC_sub e es c hc y hy)

theorem OutOk.see {S : Sym} (h : OutOk S) (o : Obj) : OutOk (seeS S o) :=
  h.of (fun _ hy => List.mem_cons_of_mem _ hy) (fun _ hc => Or.inl hc) (fun _ hy => Or.inl hy)

/-- Relaying a seen object keeps `OutOk`. -/
theorem OutOk.relay {S : Sym} (h : OutOk S) {o : Obj} (ho : o ∈ S.seen) : OutOk (relayS S o) := by
  refine h.of (fun y hy => hy) (fun c hc => Or.inl hc) (fun y hy => ?_)
  rcases List.mem_cons.1 hy with rfl | hy
  · exact Or.inr ho
  · exact Or.inl hy

theorem OutOk.seeRelay {S : Sym} (h : OutOk S) (o : Obj) : OutOk (relayS (seeS S o) o) :=
  (h.see o).relay List.mem_cons_self

theorem OutOk.acMsg {S : Sym} (h : OutOk S) (o : Obj) (m : Message N) : OutOk (acMsgS S o m) := by
  have h1 : OutOk {seeS S o with relay := if isObs m then S.relay else o :: S.relay} := by
    cases isObs m
    · exact h.seeRelay o
    · exact h.see o
  exact h1.of (fun y hy => hy) (outbox_emit rfl fun y hy => hy) (fun y hy => Or.inl hy)

theorem OutOk.fgAtt {S : Sym} (h : OutOk S) (o : Obj) (a : FG.Att N) : OutOk (fgAttS S o a) :=
  h.seeRelay o

theorem OutOk.admitS {S : Sym} (h : OutOk S) (o : Obj) (i : Wire.Item N) (k : Fin N) (s : Nat)
    (σ : FG.ChainState spH.n) : OutOk (admitN S o i k s σ) := by
  have h1 : OutOk (S1C S o i s i.slot k) := h.see o
  refine h1.of (fun y hy => hy) (outbox_emit rfl fun y hy => hy) (fun y hy => ?_)
  rcases List.mem_cons.1 hy with rfl | hy
  · exact Or.inr List.mem_cons_self
  · exact Or.inl hy

theorem OutOk.ingestN {S : Sym} (h : OutOk S) (o : Obj) : OutOk (ingestN S o) := by
  unfold Healthy.ingestN
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · split
    · exact h.acMsg o _
    · exact h.see o
  · split
    · exact h.fgAtt o _
    · exact h.see o
  · exact h.see o
  · split
    · split
      · split
        · exact h.admitS o _ _ _ _
        · exact h
      · exact h
    · exact h

theorem OutOk.releaseS {S : Sym} (h : OutOk S) : OutOk (Healthy.releaseS S) := by
  unfold Healthy.releaseS
  split
  · exact h
  · refine h.of (fun y hy => hy) (fun c hc => ?_) (fun y hy => Or.inl hy)
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · exact Or.inl hc
    · rw [List.mem_singleton] at hc
      subst hc
      exact Or.inr (signedOf_sub _)

theorem OutOk.obs {S : Sym} (h : OutOk S) (p : SampleObs) : OutOk (obsS S p) :=
  h.of (fun _ hy => hy) (outbox_emit rfl fun _ hy => hy) (fun _ hy => Or.inl hy)

theorem OutOk.recordOwnN {S : Sym} (h : OutOk S) (o : Obj) : OutOk (recordOwnN S o).1 := by
  unfold Healthy.recordOwnN
  dsimp only
  have h : OutOk (noteProposalsS S [o]) := h
  have h1 := (h.ingestN o).releaseS
  split
  · split
    · exact h1.obs _
    · exact h1
  · exact h1

mutual
theorem OutOk.pf (p : Sym × RC) (h : OutOk p.1) : ∀ o : Obj, OutOk (Healthy.pf p o).1
  | .mk a m cs => by
    unfold Healthy.pf
    split
    · exact h
    · exact ((OutOk.pfL p h cs).ingestN _).releaseS

theorem OutOk.pfL (p : Sym × RC) (h : OutOk p.1) : ∀ cs : List Obj, OutOk (Healthy.pfL p cs).1
  | [] => h
  | c :: cs => OutOk.pf (Healthy.pfL p cs) (OutOk.pfL p h cs) c
end

end Consensus.EpbsGoldilocks.Healthy

end
