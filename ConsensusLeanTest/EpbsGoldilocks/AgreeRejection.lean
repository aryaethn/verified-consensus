module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

@[expose] public section

namespace Consensus.EpbsGoldilocks.Test

/-- Equal HEAD and PTC declarations (one YES out of one), and even the same binding
envelope, do not suffice for deadline split agreement. Only the voter has sampled it.
This is a local fork-choice control, not a purported Healthy run. -/
theorem one_way_ready_splits (sp : Goldilocks.AC.ACParams) (B : Beacon sp.n) :
    let Φ : Frame sp.n := ⟨{B}, B, {B}⟩
    let k := B.acPayload.bid.builder
    let e : Envelope sp.n := ⟨k,B.slot,B.root,B.acPayload.bid.digest⟩
    let P : State sp.n := { latestConfirmed := ⟨B.root,.pending⟩, proposerKey := k, envelopes := [(e,0)] }
    let Y := {P with observations := [(payloadId B,0)]}
    let yes : PtcVote sp.n := ⟨k,B.slot,⟨B.root,B.acPayload.bid.digest,true⟩⟩
    let ptc : PtcDeclaration sp.n := ⟨{yes},{yes}⟩
    let pick := fun (A : State sp.n) => chooseStatus Φ ⟨B.root,.pending⟩ (B.slot+1) B
      ⟨∅,∅⟩ ptc (AC.domain sp A Φ Φ.tree) A.holds id
    FullHeld P.holds id B ∧ ¬ ReadyPayload B P.holds P.sampled id ∧
      ReadyPayload B Y.holds Y.sampled id ∧ directMajority B ptc ∧ pick P = .empty ∧ pick Y = .full := by
  classical
  intro Φ k e P Y yes ptc pick
  have binds : e.Binds B id := ⟨rfl,rfl,rfl,rfl⟩
  have held : FullHeld P.holds id B := ⟨e, ⟨0, by simp [P]⟩, binds⟩
  have noSample : ¬ ReadyPayload B P.holds P.sampled id := by simp [ReadyPayload, State.sampled, P]
  have ready : ReadyPayload B Y.holds Y.sampled id :=
    ⟨e, ⟨0, by simp [Y,P]⟩, binds, ⟨0, by simp [Y,e,payloadId]⟩⟩
  have maj : directMajority B ptc := by
    simp [directMajority, Declaration.participants, Declaration.score, ptc, yes,
      Finset.filter_singleton]
  have viable : B ∈ Φ.viableTree Φ.tree := ⟨by simp [Φ], .refl, B, by simp [Φ], by simp [Φ], .refl⟩
  have full (A : State sp.n) : AC.domain sp A Φ Φ.tree ⟨B.root,.full⟩ ↔ ReadyPayload B A.holds A.sampled id := by
    constructor
    · rintro ⟨C,hC,_,hor⟩; obtain rfl : C = B := Set.mem_singleton_iff.mp hC.1
      exact (hor.resolve_left (by simp)).1 rfl
    · intro h; exact ⟨B,viable,rfl,Or.inr ⟨fun _ => h,Or.inl (by simp [Φ])⟩⟩
  have empty (A : State sp.n) : AC.domain sp A Φ Φ.tree ⟨B.root,.empty⟩ :=
    ⟨B,viable,rfl,Or.inr ⟨by simp,Or.inl (by simp [Φ])⟩⟩
  exact ⟨held,noSample,ready,maj, by simp [pick, chooseStatus, full, empty, noSample],
    by simp [pick, chooseStatus, full, ready, show FullHeld Y.holds id B from held, maj,
      Declaration.score]⟩

end Consensus.EpbsGoldilocks.Test

end
