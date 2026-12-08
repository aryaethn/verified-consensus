module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceFrames
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRestartOrigin
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Growing
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Reach

public section

/-! # Native AC input and local-run assembly

Frame transport and timing use the actual registry-dependent dynasty history.
The local-run supplier keeps coherence and block payload validity explicit;
its projection specialization uses the time-indexed honest-tree universe.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

theorem nativeTrace_reachable (y : Fin (Fintype.card V)) (k : Nat) :
    Store.Reachable AsChainShape.encodeAC
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload
      ((nativeTrace S epochOf rho hn).state y k).fg := by
  induction k with
  | zero =>
    change Store.Reachable _ _ ((nativeTrace S epochOf rho hn).init y).fg
    rw [nativeTrace_init_eq]
    exact engine_reachable S epochOf rho hn (rho.key y) 0
  | succ k ih =>
    rw [Trace.state]
    split
    · rename_i h
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h.2
      obtain ⟨i, j, e, he, hg, hk, _⟩ := nativeTrace_origin S epochOf rho hn hc
      have ht := nativeTrace_at S epochOf rho hn he hg
      rw [hk, ht.2.2.2.2.2]
      exact timedMicroState_reachable S epochOf rho hn e.node i (j + 1)
    · exact ih

theorem nativeTrace_frame_ok (y : Fin (Fintype.card V)) (k : Nat) :
    FrameOK ((nativeTrace S epochOf rho hn).state y k).fg.toStore.toFrame :=
  Store.frame_ok (nativeTrace_reachable S epochOf rho hn y k)

theorem nativeACTrace_frame_ok {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S epochOf rho hn).CallAt y k l) : FrameOK l.frame := by
  have hcn := (nativeACTrace_callAt S epochOf rho hn y k l).mp hc
  obtain ⟨i, j, e, he, hg, _, _⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  rw [(timedMicroState_ac_law S epochOf rho hn e.node i j _ l hg).1]
  exact timedMicroState_frame_ok S epochOf rho hn e.node i j

theorem nativeACTrace_frame_in {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {U : Set (goldilocksNode (S.params (pubOf E) hn)).Blk}
    (hc : (nativeACTrace S epochOf rho hn).CallAt y k l)
    (hu : ((nativeTrace S epochOf rho hn).state y k).fg.toStore.tree ⊆ U) :
    (goldilocksNode (S.params (pubOf E) hn)).FrameIn U l.frame := by
  refine ⟨nativeACTrace_frame_ok S epochOf rho hn hc, ?_⟩
  have hcn := (nativeACTrace_callAt S epochOf rho hn y k l).mp hc
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  have hfr := (timedMicroState_ac_law S epochOf rho hn e.node i j _ l hg).1
  have hs : (nativeTrace S epochOf rho hn).state y k =
      timedMicroState S epochOf rho hn e.node i j := by
    rw [← hcn.1, hnode, hk]
    exact nativeTrace_state_at S epochOf rho hn he (List.getElem?_eq_some_iff.mp hg).1.le
  rw [hfr]
  intro b hb
  apply hu
  rw [hs]
  exact hb.1

theorem nativeACTrace_callOK_between {y : Fin (Fintype.card V)} {j k : Nat}
    {prev l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {U : Set (goldilocksNode (S.params (pubOf E) hn)).Blk}
    (hp : (nativeACTrace S epochOf rho hn).CallAt y j prev)
    (hc : (nativeACTrace S epochOf rho hn).CallAt y k l) (hjk : j < k)
    (hno : (nativeACTrace S epochOf rho hn).NoCallBetween y (j + 1) k)
    (hu : ((nativeTrace S epochOf rho hn).state y k).fg.toStore.tree ⊆ U)
    (hv : ∀ b, l.call = .block b → (goldilocksNode (S.params (pubOf E) hn)).validPayload b) :
    (goldilocksNode (S.params (pubOf E) hn)).CallOK U prev.frame
      ((nativeACTrace S epochOf rho hn).time k) l.call l.frame := by
  refine ⟨nativeACTrace_frame_in S epochOf rho hn hc hu, ?_⟩
  have hf := nativeTrace_frame_between S epochOf rho hn y j k prev l
    ((nativeACTrace_callAt S epochOf rho hn y j prev).mp hp)
    ((nativeACTrace_callAt S epochOf rho hn y k l).mp hc) hjk hno
  rw [nativeACTrace_time_eq]
  cases he : l.call with
  | block b => rw [he] at hf; exact ⟨hf.1, hv b he, hf.2⟩
  | message m => rw [he] at hf; exact ⟨hf, trivial⟩
  | _ => simpa only [he] using hf

theorem nativeTrace_init_fg (y : Fin (Fintype.card V)) :
    ((nativeTrace S epochOf rho hn).init y).fg.toStore =
      Goldilocks.Store.init (goldilocksNode (S.params (pubOf E) hn)).genesisPayload := by
  rw [nativeTrace_init_eq]
  rfl

theorem nativeTrace_initial_frame (y : Fin (Fintype.card V)) :
    (goldilocksNode (S.params (pubOf E) hn)).InitialFrame
      ((nativeTrace S epochOf rho hn).init y).fg.toStore.toFrame := by
  rw [nativeTrace_init_fg]
  exact Compose.init_initialFrame (a := (goldilocksNode (S.params (pubOf E) hn)).initial)

theorem nativeACTrace_frame_law
    (H : Time → Set (Fin (Fintype.card V)))
    (U : Set (goldilocksNode (S.params (pubOf E) hn)).Blk)
    (hu0 : ∀ y k, y ∈ H ((nativeACTrace S epochOf rho hn).time k) →
      ((nativeTrace S epochOf rho hn).init y).fg.toStore.tree ⊆ U)
    (hu : ∀ y k, y ∈ H ((nativeACTrace S epochOf rho hn).time k) →
      ((nativeTrace S epochOf rho hn).state y k).fg.toStore.tree ⊆ U)
    (hv : ∀ y k l, y ∈ H ((nativeACTrace S epochOf rho hn).time k) →
      (nativeACTrace S epochOf rho hn).CallAt y k l →
      ∀ b, l.call = .block b → (goldilocksNode (S.params (pubOf E) hn)).validPayload b)
    (y : Fin (Fintype.card V)) (k : Nat)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hy : y ∈ H ((nativeACTrace S epochOf rho hn).time k))
    (hc : (nativeACTrace S epochOf rho hn).CallAt y k l) :
    ((nativeACTrace S epochOf rho hn).NoCallBetween y 0 k ∧
      ∃ f, (goldilocksNode (S.params (pubOf E) hn)).InitialFrame f ∧
        (goldilocksNode (S.params (pubOf E) hn)).FrameIn U f ∧
        (goldilocksNode (S.params (pubOf E) hn)).CallOK U f
          ((nativeACTrace S epochOf rho hn).time k) l.call l.frame) ∨
    (∃ j prev, j < k ∧ (nativeACTrace S epochOf rho hn).CallAt y j prev ∧
      (nativeACTrace S epochOf rho hn).NoCallBetween y (j + 1) k ∧
      (goldilocksNode (S.params (pubOf E) hn)).CallOK U prev.frame
        ((nativeACTrace S epochOf rho hn).time k) l.call l.frame) := by
  rcases (nativeACTrace S epochOf rho hn).noCall_or_lastCall y k with hno | ⟨j, hj, prev, hp, hno⟩
  · refine Or.inl ⟨hno, _, nativeTrace_initial_frame S epochOf rho hn y, ?_, ?_⟩
    · exact ⟨nativeTrace_frame_ok S epochOf rho hn y 0, fun _ hb => hu0 y k hy hb.1⟩
    · refine ⟨nativeACTrace_frame_in S epochOf rho hn hc (hu y k hy), ?_⟩
      have hf := nativeTrace_frame_first S epochOf rho hn y k l
        ((nativeACTrace_callAt S epochOf rho hn y k l).mp hc) hno
      rw [nativeACTrace_time_eq]
      cases he : l.call with
      | block b => rw [he] at hf; exact ⟨hf.1, hv y k l hy hc b he, hf.2⟩
      | message m => rw [he] at hf; exact ⟨hf, trivial⟩
      | _ => simpa only [he] using hf
  · exact Or.inr ⟨j, prev, hj, hp, hno,
      nativeACTrace_callOK_between S epochOf rho hn hp hc hj hno (hu y k hy) (hv y k l hy hc)⟩

theorem nativeTrace_tree_in_honestBlocksAt (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (ht : tr.time = (nativeTrace S epochOf rho hn).time)
    (hs : ∀ y k, (tr.state y k).fg = ((nativeTrace S epochOf rho hn).state y k).fg.toStore)
    (H : Time → Set (Fin (Fintype.card V)))
    (y : Fin (Fintype.card V)) (k : Nat)
    (hy : y ∈ H ((nativeTrace S epochOf rho hn).time k)) :
    ((nativeTrace S epochOf rho hn).state y k).fg.toStore.tree ⊆ tr.HonestBlocksAt H := by
  intro b hb
  exact ⟨y, k, (nativeTrace S epochOf rho hn).time k,
    nativeTrace_time_nonneg S epochOf rho hn hv k,
    fun j hj => ht ▸ nativeTrace_time_mono S epochOf rho hn hv hj.le,
    hy, hs y k ▸ hb⟩

theorem nativeACTrace_localRun (he : rho.ExecutionValid)
    (H : Time → Set (Fin (Fintype.card V)))
    (U : Set (goldilocksNode (S.params (pubOf E) hn)).Blk)
    (ha : Antitone H) (hco : Coherent U)
    (hh : ∀ y t, y ∈ H t → rho.key y ∉ rho.faultyAt t)
    (hu0 : ∀ y k, y ∈ H ((nativeACTrace S epochOf rho hn).time k) →
      ((nativeTrace S epochOf rho hn).init y).fg.toStore.tree ⊆ U)
    (hu : ∀ y k, y ∈ H ((nativeACTrace S epochOf rho hn).time k) →
      ((nativeTrace S epochOf rho hn).state y k).fg.toStore.tree ⊆ U)
    (hv : ∀ y k l, y ∈ H ((nativeACTrace S epochOf rho hn).time k) →
      (nativeACTrace S epochOf rho hn).CallAt y k l →
      ∀ b, l.call = .block b → (goldilocksNode (S.params (pubOf E) hn)).validPayload b) :
    Growing.ACLocalRun (goldilocksNode (S.params (pubOf E) hn)) H U
      (nativeACTrace S epochOf rho hn) (nativeACTrace S epochOf rho hn).init where
  antitone := ha
  coherent := hco
  init := fun _ _ => rfl
  exec := fun _ _ hl _ => nativeACTrace_exec S epochOf rho hn hl
  frameLaw := nativeACTrace_frame_law S epochOf rho hn H U hu0 hu hv
  time_nonneg := fun k => by
    rw [nativeACTrace_time_eq]
    exact nativeTrace_time_nonneg S epochOf rho hn he k
  time_mono := fun i j hij => by
    rw [nativeACTrace_time_eq, nativeACTrace_time_eq]
    exact nativeTrace_time_mono S epochOf rho hn he hij
  awake_of_call := fun y k l _ hc => by
    rw [nativeACTrace_awake_iff, nativeACTrace_time_eq]
    exact nativeTrace_awake_of_call S epochOf rho hn he
      ((nativeACTrace_callAt S epochOf rho hn y k l).mp hc)
  restart_of_sleep := fun y _ _ _ hy hc hu ht hs hp =>
    nativeACTrace_restart_of_sleep S epochOf rho hn he (hh y _ hy) hc hu ht hs hp
  restart_at_wake := fun y _ _ hy hu ht hs hw =>
    nativeACTrace_restart_at_wake S epochOf rho hn he (hh y _ hy) hu ht hs hw
  sleep_of_restart := fun _ _ _ _ hc hr =>
    nativeACTrace_sleep_of_restart S epochOf rho hn he ⟨_, hc, hr⟩

theorem nativeACTrace_localRun_honestBlocksAt (he : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (ht : tr.time = (nativeTrace S epochOf rho hn).time)
    (hs : ∀ y k, (tr.state y k).fg = ((nativeTrace S epochOf rho hn).state y k).fg.toStore)
    (H : Time → Set (Fin (Fintype.card V)))
    (ha : Antitone H) (hco : Coherent (tr.HonestBlocksAt H))
    (hh : ∀ y t, y ∈ H t → rho.key y ∉ rho.faultyAt t)
    (hv : ∀ y k l, y ∈ H ((nativeACTrace S epochOf rho hn).time k) →
      (nativeACTrace S epochOf rho hn).CallAt y k l →
      ∀ b, l.call = .block b → (goldilocksNode (S.params (pubOf E) hn)).validPayload b) :
    Growing.ACLocalRun (goldilocksNode (S.params (pubOf E) hn)) H (tr.HonestBlocksAt H)
      (nativeACTrace S epochOf rho hn) (nativeACTrace S epochOf rho hn).init := by
  apply nativeACTrace_localRun S epochOf rho hn he H _ ha hco hh
  · intro y k hy b hb
    refine ⟨y, 0, 0, le_rfl, ?_, ?_, ?_⟩
    · intro j hj; omega
    · exact ha (by
        rw [nativeACTrace_time_eq]; exact nativeTrace_time_nonneg S epochOf rho hn he k) hy
    · rw [hs]; exact hb
  · intro y k hy
    rw [nativeACTrace_time_eq] at hy
    exact nativeTrace_tree_in_honestBlocksAt S epochOf rho hn he tr ht hs H y k hy
  · exact hv

end Consensus.Goldilocks.Dynasty.Simulation
