module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

@[expose] public section

namespace Consensus.EpbsGoldilocks.Test

/-- Seat z's unique YES at the proposer and its late non-YES pair at the voter both
count for FULL under the binding. Without the binding that same voter has no majority. -/
theorem late_pair_preserves_full :
    let yes : Sample := ⟨7,11,true⟩
    let no : Sample := ⟨7,11,false⟩
    let other : Sample := ⟨7,12,true⟩
    let e := fun (k : Fin 6) (v : Sample) (t : Time) => ((⟨k,1,v⟩ : PtcVote 6),t)
    let honest := [e 0 yes 1,e 1 yes 1,e 2 yes 1,e 3 no 1,e 4 no 1]
    let P := ptcCount (e 5 yes 3 :: honest) 1 yes 3 true false
    let pool := e 5 no 3 :: e 5 other 4 :: honest
    let F := ptcCount pool 1 yes 3 false true
    let E := ptcCount pool 1 yes 3 false false
    P.yes = 4 ∧ F.yes = 4 ∧ F.participants.card = 6 ∧ E.yes = 3 ∧ E.participants.card = 6 := by
  decide

/-- Two frozen exact YES votes lose to their signers' late off-root YES votes under
the default rule. A wrong-digest YES is a non-YES for this split even if timely. -/
theorem off_target_yes_counts_empty :
    let yes : Sample := ⟨7,11,true⟩
    let other : Sample := ⟨8,11,true⟩
    let e := fun (k : Fin 3) (v : Sample) (t : Time) => ((⟨k,1,v⟩ : PtcVote 3),t)
    let P := [e 0 other 1,e 1 other 1,e 2 ⟨7,12,true⟩ 1]
    let V := [e 0 yes 1,e 1 yes 1,e 0 other 3,e 1 other 4,e 2 ⟨7,12,true⟩ 1]
    let p := ptcCount P 1 yes 3 true false
    let v := ptcCount V 1 yes 3 false false
    p.yes = 0 ∧ v.yes = 0 ∧ p.participants.card = 3 ∧ v.participants.card = 3 := by
  decide

/-- Equal HEAD views and PTC counts (one YES out of one), and even the same binding
envelope, do not suffice for deadline split agreement. Only the voter has sampled it.
This is a local fork-choice control, not a purported Healthy run. -/
theorem one_way_ready_splits (sp : Goldilocks.AC.ACParams) (B : Beacon sp.n) :
    let Φ : Frame sp.n := ⟨{B}, B, {B}⟩
    let k := B.acPayload.bid.builder
    let e : Envelope sp.n := ⟨k,B.slot,B.root,B.acPayload.bid.digest⟩
    let P : State sp.n := {
      latestConfirmed := ⟨B.root,.pending⟩, proposerKey := k, envelopes := [(e,0)] }
    let Y := {P with observations := [(payloadId B,0)]}
    let ptc : PtcCount sp.n := ⟨⟨B.root,B.acPayload.bid.digest,true⟩,{k},1⟩
    let pick := fun (A : State sp.n) => chooseStatus Φ ⟨B.root,.pending⟩ (B.slot+1) B
      ⟨∅,∅⟩ ptc (AC.domain sp A Φ Φ.tree) A.holds id
    FullHeld P.holds id B ∧ ¬ ReadyPayload B P.holds P.sampled id ∧
      ReadyPayload B Y.holds Y.sampled id ∧ directMajority B ptc ∧
      pick P = .empty ∧ pick Y = .full := by
  classical
  intro Φ k e P Y ptc pick
  have binds : e.Binds B id := ⟨rfl,rfl,rfl,rfl⟩
  have held : FullHeld P.holds id B := ⟨e, ⟨0, by simp [P]⟩, binds⟩
  have noSample : ¬ ReadyPayload B P.holds P.sampled id := by simp [ReadyPayload, State.sampled, P]
  have ready : ReadyPayload B Y.holds Y.sampled id :=
    ⟨e, ⟨0, by simp [Y,P]⟩, binds, ⟨0, by simp [Y,e,payloadId]⟩⟩
  have maj : directMajority B ptc := by
    simp [directMajority, PtcCount.score, ptc]
  have viable : B ∈ Φ.viableTree Φ.tree := ⟨by simp [Φ], .refl, B, by simp [Φ], by simp [Φ], .refl⟩
  have full (A : State sp.n) : AC.domain sp A Φ Φ.tree ⟨B.root,.full⟩ ↔
      ReadyPayload B A.holds A.sampled id := by
    constructor
    · rintro ⟨C,hC,_,hor⟩; obtain rfl : C = B := Set.mem_singleton_iff.mp hC.1
      exact (hor.resolve_left (by simp)).1 rfl
    · intro h; exact ⟨B,viable,rfl,Or.inr ⟨fun _ => h,Or.inl (by simp [Φ])⟩⟩
  have empty (A : State sp.n) : AC.domain sp A Φ Φ.tree ⟨B.root,.empty⟩ :=
    ⟨B,viable,rfl,Or.inr ⟨by simp,Or.inl (by simp [Φ])⟩⟩
  exact ⟨held,noSample,ready,maj, by simp [pick, chooseStatus, full, empty, noSample],
    by simp [pick, chooseStatus, full, ready, show FullHeld Y.holds id B from held, maj,
      Declaration.score]⟩

/-- A late off-path sibling is absent from the voter's frozen walk slice, not from its
frame. Compare the resulting AC domains: neither side can take FULL (no envelope), but
the proposer can stop at EMPTY while the voter has to stop at PENDING. This local control
starts at the two walk slices; it does not assert reachability of a network trace. -/
theorem off_path_empty_splits (sp : Goldilocks.AC.ACParams) (b : Beacon sp.n) :
    let G := {b with root := 0, parent := none, slot := 0}
    let B := {b with root := 1, parent := some 0, slot := 1}
    let C := {b with root := 2, parent := some 0, slot := 2}
    let Φ : Frame sp.n := ⟨{G,B,C},G,{B,C}⟩
    let A : State sp.n := {latestConfirmed := ⟨0,.pending⟩, proposerKey := b.proposer}
    let slice : Set (Beacon sp.n) := {G,C}
    let dom := AC.domain sp A Φ
    let pick := fun S => chooseStatus Φ ⟨0,.pending⟩ 2 B ⟨∅,∅⟩ ⟨⟨1,0,true⟩,∅,0⟩ (dom S) A.holds id
    ¬ ReadyPayload B A.holds A.sampled id ∧ ¬ dom Φ.tree ⟨1,.full⟩ ∧ ¬ dom slice ⟨1,.full⟩ ∧
      pick Φ.tree = .empty ∧ pick slice = .pending := by
  classical
  intro G B C Φ A slice dom pick
  have noReady (D : Beacon sp.n) : ¬ ReadyPayload D A.holds A.sampled id := by
    simp [ReadyPayload, State.holds, A]
  have noFull (S : Set (Beacon sp.n)) : ¬ dom S ⟨1,.full⟩ := by
    rintro ⟨D,_,_,h⟩; exact noReady D ((h.resolve_left (by simp)).1 rfl)
  have viable : B ∈ Φ.viableTree Φ.tree := by
    exact ⟨by simp [Φ], .single ⟨by simp [Φ], by simp [Φ], rfl⟩,
      B, by simp [Φ], by simp [Φ], .refl⟩
  have hasEmpty : dom Φ.tree ⟨1,.empty⟩ :=
    ⟨B,viable,rfl,Or.inr ⟨by simp,Or.inl (by simp [Φ])⟩⟩
  have noEmpty : ¬ dom slice ⟨1,.empty⟩ := by
    rintro ⟨D,hD,hr,_⟩
    obtain h | h : D = G ∨ D = C := by simpa [slice] using hD.1
    · rw [h] at hr; exact Nat.zero_ne_one hr
    · rw [h] at hr; exact (by decide : (2 : Nat) ≠ 1) hr
  have root : B.root = 1 := rfl
  exact ⟨noReady B,noFull _,noFull _,
    by simp [pick, chooseStatus, show B.slot = 1 from rfl, root, noFull, hasEmpty],
    by simp [pick, chooseStatus, show B.slot = 1 from rfl, root, noFull, noEmpty]⟩

end Consensus.EpbsGoldilocks.Test

end
