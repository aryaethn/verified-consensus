module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Cuts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # FG chains of the node handlers

`FGChain`: FG calls, each executing the FG on the state the earlier ones left. The FG calls of the
stock node handlers (`fgCalls`) form such chains; `NoAttest` and `AttestPublic` say which of them
sign, and when. -/

namespace Consensus.EpbsGoldilocks.FGProjection

open Goldilocks

variable {P : Goldilocks.Params} {ACP : Type}

/-- The FG calls `ℓs` of validator `v`, in order, from `s` to `s'`, each by `FGLabel.Step`. -/
inductive FGChain (v : Fin P.n) : FGState P ACP → List (FGLabel P ACP) → FGState P ACP → Prop
  | nil (s : FGState P ACP) : FGChain v s [] s
  | cons {s s₁ s' : FGState P ACP} {ℓ : FGLabel P ACP} {ℓs : List (FGLabel P ACP)} :
      FGLabel.Step v s ℓ s₁ → FGChain v s₁ ℓs s' → FGChain v s (ℓ :: ℓs) s'

namespace FGChain

variable {v : Fin P.n}

theorem append {s s₁ s₂ : FGState P ACP} {ℓs ℓs' : List (FGLabel P ACP)}
    (h : FGChain v s ℓs s₁) (h' : FGChain v s₁ ℓs' s₂) : FGChain v s (ℓs ++ ℓs') s₂ := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

theorem of_eq {s s' : FGState P ACP} (h : s = s') : FGChain v s [] s' := h ▸ .nil s

theorem of_start {s s₀ s' : FGState P ACP} {ℓs : List (FGLabel P ACP)} (hs : s = s₀)
    (h : FGChain v s ℓs s') : FGChain v s₀ ℓs s' := hs ▸ h

end FGChain

/-- The FG calls among the cuts of a node handler. -/
def fgCalls {A : NodeAC P} (cs : List (Cut A)) : List (FGLabel P A.Payload) :=
  cs.filterMap fun c => match c with
    | .fg ℓ => some ℓ
    | .ac _ => none

@[simp] theorem fgCalls_nil {A : NodeAC P} : fgCalls ([] : List (Cut A)) = [] := by rfl

@[simp] theorem fgCalls_cons_fg {A : NodeAC P} (ℓ : FGLabel P A.Payload) (cs : List (Cut A)) :
    fgCalls (.fg ℓ :: cs) = ℓ :: fgCalls cs := by rfl

@[simp] theorem fgCalls_cons_ac {A : NodeAC P} (ℓ : ACLabel A) (cs : List (Cut A)) :
    fgCalls (.ac ℓ :: cs) = fgCalls cs := by rfl

/-- The FG state of a node state. -/
abbrev fgPart {A : NodeAC P} (st : NodeState A) : FGState P A.Payload := (st.fg, st.record)

/-- The FG calls of a cut chain form an FG chain. -/
theorem fgChain_of_cutChain {A : NodeAC P} {self : Fin P.n} {t : Time} {st st' : NodeState A}
    {cs : List (Cut A)} (h : Node.CutChain self t st cs st') :
    FGChain self (fgPart st) (fgCalls cs) (fgPart st') := by
  induction h with
  | nil => exact .nil _
  | @cons st st₁ st' c cs hs _ ih =>
    cases c with
    | ac ℓ =>
      obtain ⟨-, -, hf, hr⟩ := hs
      change FGChain self (st.fg, st.record) (fgCalls cs) _
      rw [← hf, ← hr]
      exact ih
    | fg ℓ =>
      refine .cons ?_ ih
      cases ℓ with
      | block B acc =>
        cases acc with
        | true => exact Or.inl ⟨rfl, hs.2.1, hs.2.2.2⟩
        | false => obtain ⟨hn, rfl⟩ := hs; exact Or.inr ⟨rfl, hn, rfl⟩
      | attestation a =>
        obtain ⟨hf, -, hr⟩ := hs
        change (st₁.fg, st₁.record) = (st.fg.onAttestation a, st.record)
        rw [hf, hr]
      | attest C signed =>
        cases signed with
        | none =>
          obtain ⟨hn, rfl⟩ := hs
          refine ⟨rfl, ?_⟩
          dsimp only [fgPart]
          rw [hn]; exact ⟨rfl, rfl⟩
        | some a =>
          obtain ⟨hs', hf, -⟩ := hs
          refine ⟨hf, ?_⟩
          dsimp only [fgPart]
          rw [hs']; exact ⟨rfl, rfl⟩

section Chains

variable {P : Goldilocks.Params} {A : NodeAC P}

private def dg0 : Digest (List (FG.Att P.n)) A.Payload := fun _ _ _ _ _ => 0

theorem onBlock_fgChain (self : Fin P.n) (st : NodeState A) (t : Time) (B : A.Blk) :
    FGChain self (fgPart st) (fgCalls (Node.onBlock self st t B).2)
      (fgPart (Node.onBlock self st t B).1) :=
  fgChain_of_cutChain (Compose.exec_is_cut_chain (fun _ => self) dg0 self st t (.block B))

theorem onMessage_fgChain (self : Fin P.n) (st : NodeState A) (t : Time) (m : A.Msg) :
    FGChain self (fgPart st) (fgCalls (Node.onMessage self st t m).2)
      (fgPart (Node.onMessage self st t m).1) :=
  fgChain_of_cutChain (Compose.exec_is_cut_chain (fun _ => self) dg0 self st t (.message m))

theorem onAttestation_fgChain (self : Fin P.n) (st : NodeState A) (t : Time) (a : FG.Att P.n) :
    FGChain self (fgPart st) (fgCalls (Node.onAttestation st a).2)
      (fgPart (Node.onAttestation st a).1) :=
  fgChain_of_cutChain (Compose.exec_is_cut_chain (fun _ => self) dg0 self st t (.attestation a))

end Chains

/-! ## Which calls sign -/

/-- No call of `ℓs` is an `attest` call. -/
def NoAttest (ℓs : List (FGLabel P ACP)) : Prop := ∀ src signed, FGLabel.attest src signed ∉ ℓs

/-- Every `attest` call of `ℓs` is at a public time `t`. -/
def AttestPublic (t : Time) (ℓs : List (FGLabel P ACP)) : Prop :=
  ∀ src signed, FGLabel.attest src signed ∈ ℓs → P.IsPublic t

theorem attestPublic_iff {t : Time} {ℓs : List (FGLabel P ACP)} :
    AttestPublic t ℓs ↔ ∀ src signed, FGLabel.attest src signed ∈ ℓs → P.IsPublic t := Iff.rfl

theorem noAttest_iff {ℓs : List (FGLabel P ACP)} :
    NoAttest ℓs ↔ ∀ src signed, FGLabel.attest src signed ∉ ℓs := Iff.rfl

theorem AttestPublic.of_mem {t : Time} {ℓs : List (FGLabel P ACP)} (h : AttestPublic t ℓs)
    {src : NodeBlock P ACP} {signed : Option (FG.Att P.n)} (hm : FGLabel.attest src signed ∈ ℓs) :
    P.IsPublic t := h src signed hm

theorem NoAttest.nil : NoAttest ([] : List (FGLabel P ACP)) := fun _ _ h => by cases h

theorem NoAttest.append {ℓs ℓs' : List (FGLabel P ACP)} (h : NoAttest ℓs) (h' : NoAttest ℓs') :
    NoAttest (ℓs ++ ℓs') := fun src signed hm =>
  (List.mem_append.mp hm).elim (h src signed) (h' src signed)

theorem NoAttest.attestPublic {ℓs : List (FGLabel P ACP)} (h : NoAttest ℓs) (t : Time) :
    AttestPublic t ℓs := fun src signed hm => absurd hm (h src signed)

theorem NoAttest.ite {c : Prop} [Decidable c] {ℓs ℓs' : List (FGLabel P ACP)} (h : NoAttest ℓs)
    (h' : NoAttest ℓs') : NoAttest (if c then ℓs else ℓs') := by
  split
  · exact h
  · exact h'

theorem AttestPublic.append {t : Time} {ℓs ℓs' : List (FGLabel P ACP)} (h : AttestPublic t ℓs)
    (h' : AttestPublic t ℓs') : AttestPublic t (ℓs ++ ℓs') := fun src signed hm =>
  (List.mem_append.mp hm).elim (h src signed) (h' src signed)

section Handlers

variable {P : Goldilocks.Params} {A : NodeAC P}

theorem noAttest_onBlock (self : Fin P.n) (st : NodeState A) (t : Time) (B : A.Blk) :
    NoAttest (fgCalls (Node.onBlock self st t B).2) := by
  intro src signed h
  unfold Node.onBlock at h
  split at h
  · simp [fgCalls] at h
  · split at h <;> simp [fgCalls, Node.acCall] at h

theorem noAttest_onMessage (self : Fin P.n) (st : NodeState A) (t : Time) (m : A.Msg) :
    NoAttest (fgCalls (Node.onMessage self st t m).2) := by
  intro src signed h
  simp [Node.onMessage, Node.acCall, fgCalls] at h

theorem noAttest_onAttestation (st : NodeState A) (a : FG.Att P.n) :
    NoAttest (fgCalls (Node.onAttestation st a).2) := by
  intro src signed h
  simp [Node.onAttestation, fgCalls] at h

end Handlers

section HandlerCalls

variable {P : Goldilocks.Params} {Ac : NodeAC P}

theorem processed_onBlock (self : Fin P.n) (st : NodeState Ac) (t : Time) (B : Ac.Blk) :
    ∀ ℓ ∈ fgCalls (Node.onBlock self st t B).2, ∀ a ∈ ℓ.processed, a ∈ B.fgPayload := by
  intro ℓ hℓ a ha
  unfold Node.onBlock at hℓ
  split at hℓ
  · simp at hℓ
  · split at hℓ
    · simp only [fgCalls_cons_fg, fgCalls_nil, List.mem_singleton] at hℓ
      subst hℓ; cases ha
    · simp only [Node.acCall, fgCalls_cons_fg, fgCalls_cons_ac, fgCalls_nil,
        List.mem_singleton] at hℓ
      subst hℓ; exact ha

theorem processed_onMessage (self : Fin P.n) (st : NodeState Ac) (t : Time) (m : Ac.Msg) :
    fgCalls (Node.onMessage self st t m).2 = [] := by
  simp [Node.onMessage, Node.acCall]

theorem processed_onAttestation (st : NodeState Ac) (a : FG.Att P.n) :
    fgCalls (Node.onAttestation st a).2 = [.attestation a] := by
  simp [Node.onAttestation]

theorem Store.attest_val {ACP : Type} {st : Store P ACP} {Λ Λ' : FG.Record} {v : Fin P.n}
    {src : NodeBlock P ACP} {a : FG.Att P.n} (h : st.attest Λ v src = some (a, Λ')) :
    a.val = v := by
  unfold Store.attest FG.Record.createAtt at h
  split at h
  · cases h
  · cases h; rfl

end HandlerCalls

section HandlerBlocks

variable {P : Goldilocks.Params} {Ac : NodeAC P}

theorem mem_of_mem_ite_nil {α : Type} {c : Prop} [Decidable c] {l : List α} {x : α}
    (h : x ∈ (if c then l else [])) : x ∈ l := by
  split at h
  · exact h
  · cases h

theorem cond_of_mem_ite_nil {α : Type} {c : Prop} [Decidable c] {l : List α} {x : α}
    (h : x ∈ (if c then l else [])) : c := by
  split at h
  · assumption
  · cases h

theorem mem_fgCalls_block {self : Fin P.n}
    {st : NodeState Ac} {t : Time} {B : Ac.Blk} {ℓ : FGLabel P Ac.Payload}
    (h : ℓ ∈ fgCalls (Node.onBlock self st t B).2) : ∃ acc, ℓ = .block B acc := by
  unfold Node.onBlock at h
  split at h
  · simp at h
  · split at h
    · simp only [fgCalls_cons_fg, fgCalls_nil, List.mem_singleton] at h; exact ⟨_, h⟩
    · simp only [Node.acCall, fgCalls_cons_fg, fgCalls_cons_ac, fgCalls_nil,
        List.mem_singleton] at h
      exact ⟨_, h⟩

theorem fgCalls_onBlock_length (self : Fin P.n) (st : NodeState Ac) (t : Time) (B : Ac.Blk) :
    (fgCalls (Node.onBlock self st t B).2).length ≤ 1 := by
  match h : fgCalls (Node.onBlock self st t B).2 with
  | [] => simp
  | [_] => simp
  | a :: b :: l =>
    exfalso
    unfold Node.onBlock at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · simp [Node.acCall] at h

end HandlerBlocks

end Consensus.EpbsGoldilocks.FGProjection

end
