module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEngine
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Engine
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Frame

public section
namespace Consensus.Goldilocks.Dynasty.Simulation

variable {P : Params} {A : NodeAC P} {R : Registry P.n}

/-- Pool writes and durable-record writes cannot move the AC frame. This
requires no stock-store reachability assumption. -/
theorem cutPost_frame_eq (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (c : Cut A)
    (hc : ∀ b, c ≠ .fg (.block b true)) :
    (Node.cutPost encode self t st c).fg.toStore.toFrame = st.fg.toStore.toFrame := by
  cases c with
  | ac l => rw [Node.cutPost_ac]
  | fg l =>
    rw [Node.cutPost_fg_store]
    cases l with
    | block b accepted =>
      cases accepted with
      | false => rfl
      | true => exact (hc b rfl).elim
    | attestation a =>
      obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq st.fg.toStore a
      change (st.fg.toStore.onAttestation a).toFrame = st.fg.toStore.toFrame
      rw [he]
      rfl
    | attest b signed => rfl

/-- Any interval without a successful block admission preserves the frame,
including intervals crossing event clocks. -/
theorem foldl_cutPost_frame_eq (encode : A.Payload → Nat) (self : Fin P.n)
    (st : NodeState A R) (cs : List (Time × Cut A))
    (hc : ∀ tc ∈ cs, ∀ b, tc.2 ≠ .fg (.block b true)) :
    (cs.foldl (fun s tc => Node.cutPost encode self tc.1 s tc.2) st).fg.toStore.toFrame =
      st.fg.toStore.toFrame := by
  induction cs generalizing st with
  | nil => rfl
  | cons tc cs ih =>
    rw [List.foldl_cons, ih _ (fun tc htc => hc tc (List.mem_cons_of_mem _ htc))]
    exact cutPost_frame_eq encode self tc.1 st tc.2 (hc tc (List.mem_cons_self))

theorem cutPost_reachable (encode : A.Payload → Nat) (acp₀ : A.Payload)
    (self : Fin P.n) (t : Time) (st : NodeState A R) (c : Cut A)
    (h : Store.Reachable encode acp₀ st.fg) :
    Store.Reachable encode acp₀ (Node.cutPost encode self t st c).fg := by
  cases c with
  | ac l => rwa [Node.cutPost_ac]
  | fg l =>
    rw [Node.cutPost_fg_store]
    cases l with
    | block b accepted =>
      cases accepted with
      | false => exact h
      | true =>
        change Store.Reachable encode acp₀ ((st.fg.onBlock encode b).getD st.fg)
        cases he : st.fg.onBlock encode b with
        | none => exact h
        | some next => exact h.tail (Or.inl ⟨b, he⟩)
    | attestation a => exact h.tail (Or.inr ⟨a, rfl⟩)
    | attest b signed => exact h

theorem foldl_cutPost_reachable (encode : A.Payload → Nat) (acp₀ : A.Payload)
    (self : Fin P.n) (st : NodeState A R) (cs : List (Time × Cut A))
    (h : Store.Reachable encode acp₀ st.fg) :
    Store.Reachable encode acp₀
      (cs.foldl (fun s tc => Node.cutPost encode self tc.1 s tc.2) st).fg := by
  induction cs generalizing st with
  | nil => exact h
  | cons tc cs ih => exact ih _ (cutPost_reachable encode acp₀ self tc.1 st tc.2 h)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Goldilocks.AsChainShape.Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (Shape.compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

theorem timedMicroState_reachable (v : V) (i k : Nat) :
    Store.Reachable AsChainShape.encodeAC
      (goldilocksNode (S.params (Model.pubOf E) hn)).genesisPayload
      (timedMicroState S epochOf rho hn v i k).fg := by
  rw [timedMicroState_eq, timedNativeState_eq]
  exact foldl_cutPost_reachable AsChainShape.encodeAC _ (rho.ownKey v)
    (stateAt S epochOf rho hn v i).node _ (engine_reachable S epochOf rho hn v i)

theorem timedMicroState_frame_ok (v : V) (i k : Nat) :
    FrameOK (timedMicroState S epochOf rho hn v i k).fg.toStore.toFrame :=
  Store.frame_ok (timedMicroState_reachable S epochOf rho hn v i k)

theorem timedMicroState_frame_eq (v : V) (i k : Nat) (t : Time)
    (c : Cut (goldilocksNode (S.params (Model.pubOf E) hn)))
    (hc : (timedCutsAt S epochOf rho hn v i)[k]? = some (t, c))
    (hb : ∀ b, c ≠ .fg (.block b true)) :
    (timedMicroState S epochOf rho hn v i (k + 1)).fg.toStore.toFrame =
      (timedMicroState S epochOf rho hn v i k).fg.toStore.toFrame := by
  rw [timedMicroState_succ S epochOf rho hn v i k hc]
  exact cutPost_frame_eq _ _ _ _ _ hb

/-- In an AC-free interval, the frame is constant unless its last cut is
an acceptance. An earlier acceptance would force an intervening AC call. -/
theorem timedMicroState_frame_flat (v : V) (i a b : Nat)
    (hab : a ≤ b) (hb : b ≤ (timedCutsAt S epochOf rho hn v i).length)
    (hno : ∀ k, a ≤ k → k < b → ∀ t l,
      (timedCutsAt S epochOf rho hn v i)[k]? ≠ some (t, .ac l)) :
    (timedMicroState S epochOf rho hn v i b).fg.toStore.toFrame =
        (timedMicroState S epochOf rho hn v i a).fg.toStore.toFrame ∨
    ∃ j t block, b = j + 1 ∧ a ≤ j ∧
      (timedCutsAt S epochOf rho hn v i)[j]? = some (t, .fg (.block block true)) ∧
      (timedMicroState S epochOf rho hn v i j).fg.toStore.toFrame =
        (timedMicroState S epochOf rho hn v i a).fg.toStore.toFrame := by
  induction b, hab using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ b hab ih =>
    rcases ih (by omega) (fun k hka hkb => hno k hka (by omega)) with he | hacc
    · have hget := List.getElem?_eq_getElem
        (show b < (timedCutsAt S epochOf rho hn v i).length by omega)
      generalize htc : (timedCutsAt S epochOf rho hn v i)[b] = tc at hget
      rcases tc with ⟨t, c⟩
      by_cases ha : ∃ block, c = .fg (.block block true)
      · obtain ⟨block, rfl⟩ := ha
        exact Or.inr ⟨b, t, block, rfl, hab, hget, he⟩
      · left
        exact (timedMicroState_frame_eq S epochOf rho hn v i b t c hget
          (fun block he => ha ⟨block, he⟩)).trans he
    · obtain ⟨j, t, block, rfl, haj, hj, _⟩ := hacc
      obtain ⟨fg, _, _, hnxt⟩ := timedMicroState_accept_next S epochOf rho hn v i j t block hj
      exact (hno (j + 1) (by omega) (by omega) t _ hnxt).elim

/-- A successful native FG acceptance changes the AC frame by the dynasty
store's frame step, independently of any stock execution simulation. -/
theorem timedMicroState_accept_frame_step (v : V) (i k : Nat)
    (t : Time) (b : (goldilocksNode (S.params (Model.pubOf E) hn)).Blk)
    (hc : (timedCutsAt S epochOf rho hn v i)[k]? = some (t, .fg (.block b true))) :
    FrameStep (timedMicroState S epochOf rho hn v i k).fg.toStore.toFrame b
      (timedMicroState S epochOf rho hn v i (k + 1)).fg.toStore.toFrame := by
  obtain ⟨fg, ha, _, _⟩ := timedMicroState_accept_next S epochOf rho hn v i k t b hc
  rw [timedMicroState_succ S epochOf rho hn v i k hc, Node.cutPost_fg_store]
  simp only [ha, Option.getD_some]
  exact Store.accept_frame_step (timedMicroState_reachable S epochOf rho hn v i k) ha

/-- The frame part of the cross-call contract inside an engine event. The
left endpoint is not allowed to split an accepted-block/AC-call pair. -/
theorem timedMicroState_call_frame (v : V) (i a k : Nat) (t : Time)
    (l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn)))
    (hc : (timedCutsAt S epochOf rho hn v i)[k]? = some (t, .ac l)) (hak : a ≤ k)
    (hno : ∀ j, a ≤ j → j < k → ∀ u l',
      (timedCutsAt S epochOf rho hn v i)[j]? ≠ some (u, .ac l'))
    (ha : ∀ j u b, j + 1 = a →
      (timedCutsAt S epochOf rho hn v i)[j]? ≠ some (u, .fg (.block b true))) :
    match l.call with
    | .block b => FrameStep (timedMicroState S epochOf rho hn v i a).fg.toStore.toFrame b l.frame ∧
        b.slot ≤ (S.params (Model.pubOf E) hn).toParams.slotOf t
    | _ => l.frame = (timedMicroState S epochOf rho hn v i a).fg.toStore.toFrame := by
  have hfr := (timedMicroState_ac_law S epochOf rho hn v i k t l hc).1
  have hlen : k < (timedCutsAt S epochOf rho hn v i).length :=
    (List.getElem?_eq_some_iff.mp hc).1
  have unique {j : Nat} {u : Time} {l' : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn))}
      (h : (timedCutsAt S epochOf rho hn v i)[j]? = some (u, .ac l'))
      (hj : j = k) : l' = l := by
    subst j
    cases Option.some.inj (h.symm.trans hc)
    rfl
  cases he : l.call with
  | block b =>
    obtain ⟨j, rfl, hj⟩ := timedMicroState_block_prev S epochOf rho hn v i k t l b hc he
    have haj : a ≤ j := by
      by_contra hn
      exact ha j t b (by omega) hj
    have hjfr : (timedMicroState S epochOf rho hn v i j).fg.toStore.toFrame =
        (timedMicroState S epochOf rho hn v i a).fg.toStore.toFrame := by
      rcases timedMicroState_frame_flat S epochOf rho hn v i a j haj (by omega)
          (fun z hz hzz => hno z hz (by omega)) with h | ⟨z, u, b', hz, _, hacc, _⟩
      · exact h
      · obtain ⟨fg, _, _, hnxt⟩ := timedMicroState_accept_next S epochOf rho hn v i z u b' hacc
        exact (hno (z + 1) (by omega) (by omega) u _ hnxt).elim
    obtain ⟨_, _, ht, _⟩ := timedMicroState_accept_next S epochOf rho hn v i j t b hj
    exact ⟨hjfr ▸ hfr ▸ timedMicroState_accept_frame_step S epochOf rho hn v i j t b hj, ht⟩
  | _ =>
    rcases timedMicroState_frame_flat S epochOf rho hn v i a k hak hlen.le hno with h |
        ⟨j, u, b, hj, _, hacc, _⟩
    · exact hfr.trans h
    · obtain ⟨fg, _, _, hnxt⟩ := timedMicroState_accept_next S epochOf rho hn v i j u b hacc
      have hl := unique hnxt hj.symm
      have hb : l.call = .block b := by rw [← hl]
      rw [he] at hb
      cases hb

end Consensus.Goldilocks.Dynasty.Simulation
end
