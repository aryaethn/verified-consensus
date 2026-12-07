module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Projection

public section

namespace Consensus.Goldilocks.Dynasty.Node

variable {P : Params} {A : NodeAC P} {R : Registry P.n}

/-- Native cut execution. Accepted blocks execute the dynasty store, not the
stock quorum handler. AC cuts use their actual observed frame. -/
noncomputable def cutPost (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) : Cut A → NodeState A R
  | .ac ℓ => { st with ac := (A.step self st.ac ℓ.frame t ℓ.call).1 }
  | .fg (.block B true) => { st with fg := (st.fg.onBlock encode B).getD st.fg }
  | .fg (.block _ false) => st
  | .fg (.attestation a) =>
      { st with fg := { st.fg with toStore := st.fg.toStore.onAttestation a } }
  | .fg (.attest _ none) => st
  | .fg (.attest C (some _)) =>
      { st with record := ((st.fg.toStore.attest st.record self C).map Prod.snd).getD st.record }

/-- Successive full dynasty states, retaining registry bookkeeping at every cut. -/
noncomputable def cutPosts (encode : A.Payload → Nat) (self : Fin P.n) (t : Time) :
    List (Cut A) → NodeState A R → List (NodeState A R)
  | [], _ => []
  | c :: cs, st =>
      cutPost encode self t st c :: cutPosts encode self t cs (cutPost encode self t st c)

theorem cutPosts_nil (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) : cutPosts encode self t [] st = [] := by rfl

theorem cutPosts_cons (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (c : Cut A) (cs : List (Cut A)) (st : NodeState A R) :
    cutPosts encode self t (c :: cs) st =
      cutPost encode self t st c :: cutPosts encode self t cs (cutPost encode self t st c) := by
  rfl

theorem cutPosts_length (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (cs : List (Cut A)) (st : NodeState A R) :
    (cutPosts encode self t cs st).length = cs.length := by
  induction cs generalizing st with
  | nil => rfl
  | cons c cs ih => simp only [cutPosts_cons, List.length_cons, ih]

/-- An indexed native micro-cut is the fold of exactly the preceding cuts. -/
theorem cutPosts_getElem (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (cs : List (Cut A)) (st : NodeState A R) (k : Nat)
    (hk : k < (cutPosts encode self t cs st).length) :
    (cutPosts encode self t cs st)[k] =
      (cs.take (k + 1)).foldl (cutPost encode self t) st := by
  induction cs generalizing st k with
  | nil => simp only [cutPosts_nil, List.length_nil] at hk; omega
  | cons c cs ih =>
    rw [List.getElem_of_eq (cutPosts_cons encode self t c cs st) hk]
    cases k with
    | zero => simp
    | succ k =>
      rw [cutPosts_cons, List.length_cons] at hk
      rw [List.getElem_cons_succ, ih _ _ (by omega), List.take_succ_cons, List.foldl_cons]

theorem cutPost_ac (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (ℓ : ACLabel A) :
    cutPost encode self t st (.ac ℓ) =
      { st with ac := (A.step self st.ac ℓ.frame t ℓ.call).1 } := by rfl

/-- AC micro-cuts commute with the stock state projection unconditionally. -/
theorem cutPost_ac_project (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (ℓ : ACLabel A) :
    Simulation.project (cutPost encode self t st (.ac ℓ)) =
      { Simulation.project st with ac := (A.step self st.ac ℓ.frame t ℓ.call).1 } := by
  simp only [Simulation.project_eq, cutPost]

/-- Registry-sensitive FG processing cannot change the AC history. -/
theorem cutPost_fg_ac (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (ℓ : FGLabel P A.Payload) :
    (cutPost encode self t st (.fg ℓ)).ac = st.ac := by
  cases ℓ with
  | block B accepted => cases accepted <;> rfl
  | attestation a => rfl
  | attest C signed => cases signed <;> rfl

theorem cutPost_fg_store (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (l : FGLabel P A.Payload) :
    (cutPost encode self t st (.fg l)).fg = match l with
      | .block b true => (st.fg.onBlock encode b).getD st.fg
      | .attestation a => { st.fg with toStore := st.fg.toStore.onAttestation a }
      | _ => st.fg := by
  cases l with
  | block b accepted => cases accepted <;> rfl
  | attestation a => rfl
  | attest c signed => cases signed <;> rfl

theorem cutPost_acCall (encode : A.Payload → Nat) (self : Fin P.n)
    (st : NodeState A R) (t : Time) (c : A.Call) :
    cutPost encode self t st (acCall self st t c).2 = (acCall self st t c).1 := by
  rfl

theorem cutPost_block_true (encode : A.Payload → Nat) (self : Fin P.n)
    (st : NodeState A R) (t : Time) (B : A.Blk) :
    cutPost encode self t st (.fg (.block B true)) =
      { st with fg := (st.fg.onBlock encode B).getD st.fg } := by rfl

theorem cutPost_block_false (encode : A.Payload → Nat) (self : Fin P.n)
    (st : NodeState A R) (t : Time) (B : A.Blk) :
    cutPost encode self t st (.fg (.block B false)) = st := by rfl

theorem cutPost_attestation (encode : A.Payload → Nat) (self : Fin P.n)
    (st : NodeState A R) (t : Time) (a : FG.Att P.n) :
    cutPost encode self t st (.fg (.attestation a)) = (onAttestation st a).1 := by rfl

theorem cutPost_attest_none (encode : A.Payload → Nat) (self : Fin P.n)
    (st : NodeState A R) (t : Time) (C : A.Blk) :
    cutPost encode self t st (.fg (.attest C none)) = st := by rfl

theorem cutPost_attest_some (encode : A.Payload → Nat) (self : Fin P.n)
    (st : NodeState A R) (t : Time) (C : A.Blk) (a : FG.Att P.n) :
    cutPost encode self t st (.fg (.attest C (some a))) =
      { st with record := ((st.fg.toStore.attest st.record self C).map Prod.snd).getD st.record } :=
  by rfl

/-- Native block cuts replay the exact post-admission frame before the AC call. -/
theorem foldl_cutPost_onBlock (encode : A.Payload → Nat) (self : Fin P.n)
    (st : NodeState A R) (t : Time) (B : A.Blk) :
    (onBlock encode self st t B).2.foldl (cutPost encode self t) st =
      (onBlock encode self st t B).1 := by
  classical
  unfold onBlock
  split
  · rfl
  · split
    · rfl
    · rename_i fg' he
      simp only [List.foldl_cons, List.foldl_nil, cutPost, he, Option.getD_some]
      rfl

theorem foldl_cutPost_onAttestation (encode : A.Payload → Nat)
    (self : Fin P.n) (st : NodeState A R) (t : Time) (a : FG.Att P.n) :
    (onAttestation st a).2.foldl (cutPost encode self t) st =
      (onAttestation st a).1 := by rfl

theorem foldl_cutPost_onMessage (encode : A.Payload → Nat) (self : Fin P.n)
    (st : NodeState A R) (t : Time) (m : A.Msg) :
    (onMessage self st t m).2.foldl (cutPost encode self t) st =
      (onMessage self st t m).1 := by rfl

theorem foldl_cutPost_restart (encode : A.Payload → Nat) (self : Fin P.n)
    (st : NodeState A R) (t : Time) :
    (restart self st t).2.foldl (cutPost encode self t) st =
      (restart self st t).1 := by rfl

theorem foldl_cutPost_attest (encode : A.Payload → Nat) (self : Fin P.n)
    (st : NodeState A R) (t : Time) (C : A.Blk) :
    (attest self st C).2.foldl (cutPost encode self t) st = (attest self st C).1 := by
  classical
  unfold attest
  split
  · rfl
  · rename_i a record he
    simp only [List.foldl_cons, List.foldl_nil, cutPost, he,
      Option.map_some, Option.getD_some]

theorem foldl_cutPost_onTick (encode : A.Payload → Nat) (proposer : Nat → Fin P.n)
    (dg : Digest (List (FG.Att P.n)) A.Payload) (self : Fin P.n)
    (st : NodeState A R) (t : Time) (x : Nat) (due : Bool) :
    (onTick encode proposer dg self st t x due).2.foldl (cutPost encode self t) st =
      (onTick encode proposer dg self st t x due).1 := by
  classical
  let tick := acCall self st t .tick
  let proposal : NodeState A R × List (Cut A) :=
    if 0 < P.slotOf t ∧ t = P.slotTime (P.slotOf t) ∧ proposer (P.slotOf t) = self then
      let r := A.proposal tick.1.ac tick.1.fg.toStore.toFrame t
      let next := { tick.1 with ac := r.1 }
      match r.2 with
      | none => (next, [tick.2, Cut.ac ⟨.proposal, tick.1.fg.toStore.toFrame, []⟩])
      | some (d, p) =>
        let own := onBlock encode self next t (mkBlock dg self next t x d.head p)
        (own.1, [tick.2, Cut.ac ⟨.proposal, tick.1.fg.toStore.toFrame, []⟩] ++ own.2)
    else (tick.1, [tick.2])
  have hp : proposal.2.foldl (cutPost encode self t) st = proposal.1 := by
    dsimp only [proposal]
    split
    · cases he : A.proposal tick.1.ac tick.1.fg.toStore.toFrame t with
      | mk ac prop =>
        dsimp only [tick] at he
        cases prop with
        | none =>
          simp only [List.foldl_cons, List.foldl_nil]
          change cutPost encode self t (cutPost encode self t st
            (acCall self st t .tick).2) _ = _
          rw [cutPost_acCall]
          simp only [cutPost, ACInterface.step, tick, he]
        | some dp =>
          rcases dp with ⟨d, p⟩
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
          change List.foldl _ (cutPost encode self t (cutPost encode self t st
            (acCall self st t .tick).2) _) _ = _
          rw [cutPost_acCall]
          simpa only [cutPost, ACInterface.step, tick, he] using
              foldl_cutPost_onBlock encode self { tick.1 with ac } t
                (mkBlock dg self { tick.1 with ac } t x d.head p)
    · exact cutPost_acCall encode self st t .tick
  let result := if due then
    let r := A.toFG proposal.1.ac proposal.1.fg.toStore.toFrame t
    let next := { proposal.1 with ac := r.1 }
    match r.2 with
    | none => (next, proposal.2 ++ [Cut.ac ⟨.toFG, proposal.1.fg.toStore.toFrame, []⟩])
    | some C =>
      let signed := attest self next C
      (signed.1, (proposal.2 ++ [Cut.ac ⟨.toFG, proposal.1.fg.toStore.toFrame, []⟩]) ++ signed.2)
    else proposal
  change result.2.foldl (cutPost encode self t) st = result.1
  cases due
  · exact hp
  · dsimp only [result]
    simp only [↓reduceIte]
    cases he : A.toFG proposal.1.ac proposal.1.fg.toStore.toFrame t with
    | mk ac target =>
      cases target with
      | none => simp only [List.foldl_append, hp, List.foldl_cons, List.foldl_nil,
          cutPost, ACInterface.step, he]
      | some C =>
        simp only [List.foldl_append, hp, List.foldl_cons, List.foldl_nil,
          cutPost, ACInterface.step, he]
        exact foldl_cutPost_attest encode self _ t C

/-- Every actual dynasty handler is reconstructed by its native cuts. -/
theorem foldl_cutPost_exec (encode : A.Payload → Nat) (proposer : Nat → Fin P.n)
    (dg : Digest (List (FG.Att P.n)) A.Payload) (self : Fin P.n)
    (st : NodeState A R) (t : Time) (e : Goldilocks.Node.Event A) :
    (exec encode proposer dg self st t e).2.foldl (cutPost encode self t) st =
      (exec encode proposer dg self st t e).1 := by
  cases e with
  | tick x due => exact foldl_cutPost_onTick encode proposer dg self st t x due
  | block B => exact foldl_cutPost_onBlock encode self st t B
  | message m => exact foldl_cutPost_onMessage encode self st t m
  | attestation a => exact foldl_cutPost_onAttestation encode self st t a
  | restart => exact foldl_cutPost_restart encode self st t

end Consensus.Goldilocks.Dynasty.Node

end
