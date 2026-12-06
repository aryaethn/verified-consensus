module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedReaderCarrier
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierEngineDecode
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Network
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationDecode

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Valid receipt scheduling writes the delivery time before processing it. -/
theorem receipt_source_clock (hv : rho.ExecutionValid) {v : V} {i : Nat} {u t : Time}
    {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o u)) (ht : t ≤ u) :
    t ≤ (stateAt S P rho hn v i).envelope.now := by
  rw [now_eq_lastClock, lastClock_of_deliver S P rho hv v he]
  exact ht

/-- A completed receipt traversal precedes every later engine observation. -/
theorem delivery_visit_before_reader {v : V} {i r j : Nat} {u : Time}
    {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o u))
    (hir : i < r) (hrj : nativeCutMap S P rho hn r ≤ j) :
    nativeCutMap S P rho hn i +
      (visitCuts (stateAt S P rho hn v i).envelope.voteIO
        (Model.digests rho.hash o) (stateAt S P rho hn v i) o).length ≤ j := by
  apply le_trans (b := nativeCutMap S P rho hn (i + 1))
  · rw [nativeCutMap_succ, nativeEventAddresses_length S P rho hn he]
    simp only [Model.Event.node]
    rw [timedCutsAt_deliver S P rho hn v i u o he, List.length_map, List.length_append]
    omega
  · exact (nativeCutMap_mono S P rho hn (Nat.succ_le_of_lt hir)).trans hrj

/-- A positive-slot held native block cannot be the distinguished genesis. -/
theorem held_positive_nonGenesis (v : V) (i : Nat)
    {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ (stateAt S P rho hn v i).fg.tree) (hs : 0 < B.slot) :
    B.root ≠ (S.params (pubOf E) hn).genesisRoot := by
  intro hg
  have he := held_genesis_eq S P rho hn v i hb hg
  have hz : B.slot = 0 := congrArg (fun b => b.slot) he
  omega

/-- A pending native wrapper has its actual recursive decoder and a stamp no
later than its source clock. This is native inventory, not stock admission. -/
theorem pending_carrier_decodes (hv : rho.ExecutionValid) (v : V) (i : Nat)
    {o : Wire (Fintype.card V) S.vote}
    (ho : o ∈ pendingWrappers (stateAt S P rho hn v i).envelope) :
    ∃ t p B, decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
        some (rho.ownKey v, t, p, B) ∧
      t ≤ (stateAt S P rho hn v i).envelope.now := by
  obtain ⟨t, p, B, hd, ht⟩ := (stateAt_wrappersDecoded S P rho hn hv v i).pending o ho
  rw [self_eq_ownKey] at hd
  exact ⟨t, p, B, hd, ht⟩

/-- Every recursively decoded child of an actual source carrier is held by
that very source. Digest transport keeps the child's root, not just its wire. -/
theorem carrier_decoded_child_held (hv : rho.ExecutionValid) (v : V) (i : Nat)
    {o q : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S P rho hn v i).fg.tree o)
    (hq : Model.Obj.Contains o q)
    {x : Fin (Fintype.card V)} {t : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (pubOf E) hn)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) q =
      some (x, t, p, B)) : B ∈ (stateAt S P rho hn v i).fg.tree := by
  have hblock : Model.Obj.Contains q (blockObj (S.params (pubOf E) hn) B) := by
    rw [forwardObj_of_decodeForward _ _ _ _ _ _ hd]
    exact Model.Obj.Contains.step
      (List.mem_append_right _ (List.mem_singleton_self _)) (.refl _)
  rw [carrierBlocks_iff] at ho
  have hc := ho (blockObj _ B) (hq.trans hblock) (headerOf _ B) rfl
  obtain ⟨C, hC, hpC, he⟩ := hc
  have hdc := held_block_decodes S P rho hn hv v i hC (by
    intro hg
    exact hpC (held_genesis_eq S P rho hn v i hC hg ▸ rfl))
  have hcontains : Model.Obj.Contains o (blockObj (S.params (pubOf E) hn) C) :=
    he ▸ hq.trans hblock
  have hroots : rootOf (Model.digests rho.hash o) (headerOf (S.params (pubOf E) hn) C) =
      rootOf (Model.digests rho.hash (blockObj _ C)) (headerOf _ C) := by
    exact (find?_map_pair rho.hash _ _ (List.mem_filterMap.mpr
      ⟨_, hcontains, rfl⟩)).trans
      (find?_map_pair rho.hash _ _ (List.mem_filterMap.mpr
        ⟨_, Model.Obj.Contains.refl _, rfl⟩)).symm
  have hdc' := decodeBlock_transport hdc hroots
  have hdb := (decodeForward_child hd).1
  rw [he, hdc'] at hdb
  cases hdb
  exact hC

/-- Source-held extraction is witnessed by the actual engine store, not an
arbitrary reachable store assumed separately for every decoded child. -/
theorem carrier_source_stores (hv : rho.ExecutionValid) (v : V) (i : Nat)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S P rho hn v i).fg.tree o)
    {U : Set (Blk (S.params (pubOf E) hn))}
    (hU : (stateAt S P rho hn v i).fg.tree ⊆ U) :
    ∀ q tq pq C, Model.Obj.Contains o q →
      decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) q =
        some (rho.ownKey v, tq, pq, C) →
      ∃ src : Store (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))
          (policyRegistry (P (Fintype.card V))),
        Store.Reachable AsChainShape.encodeAC
          (goldilocksNode (S.params (pubOf E) hn)).genesisPayload src ∧
        src.tree ⊆ U ∧ C ∈ src.tree := by
  intro q tq pq C hq hd
  exact ⟨_, engine_reachable S P rho hn v i, hU,
    carrier_decoded_child_held S P rho hn hv v i ho hq hd⟩

/-- Service holdings before an observation have an actual earlier engine
source. They can be the reader's own release, so a delivery-only conclusion
would incorrectly discard the self-publication branch. -/
theorem held_source_before_reader (hv : rho.ExecutionValid) {v : V} {r : Nat}
    {e : Model.Event V (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object}
    (he : rho.events[r]? = some e) {o : Wire (Fintype.card V) S.vote} {d : Time}
    (hh : rho.log.Held rho.point v o d) (hd : d < e.time) :
    ∃ i < r, ∃ u ≤ d,
      (rho.SendsAt v i u ∧ o ∈ rho.releasesAt i) ∨
        rho.events[i]? = some (.deliver v o u) := by
  obtain ⟨u, hud, hs, _⟩ := hh
  have hut := hud.trans_lt hd
  have before : ∀ {i : Nat} {f}, rho.events[i]? = some f → f.time = u → i < r := by
    intro i f hi htime
    rcases lt_trichotomy i r with h | rfl | h
    · exact h
    · rw [he] at hi
      cases hi
      exact (lt_irrefl _ (htime ▸ hut)).elim
    · have horder := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv he hi h
      have hle := horder.elim le_of_lt (fun h => h.1.le)
      rw [htime] at hle
      exact (not_lt_of_ge hle hut).elim
  rcases hs with ⟨i, hi, ho⟩ | ⟨i, hi⟩
  · have hir : i < r := by
      rcases hi with hi | ⟨o, hi⟩
      · exact before hi rfl
      · exact before hi rfl
    exact ⟨i, hir, u, hud, Or.inl ⟨hi, ho⟩⟩
  · exact ⟨i, before hi rfl, u, hud, Or.inr hi⟩

/-- A real pending source carrier, delivered before the reader, discharges
the cache-adoption provenance argument. Child source stores, non-genesis,
visit placement and receipt-clock bounds are derived, not additional inputs. -/
theorem pending_carrier_reader_accepts (hv : rho.ExecutionValid)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {i r j : Nat} {u t : Time}
    {o : Wire (Fintype.card V) S.vote}
    (ho : o ∈ pendingWrappers (stateAt S P rho hn v a).envelope)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot)
    (he : rho.events[i]? = some (.deliver (rho.key y) o u))
    (hai : a ≤ i) (hir : i < r) (hrj : nativeCutMap S P rho hn r ≤ j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S P rho hn v a).fg.tree ⊆ U)
    (hreader : ((nativeTrace S P rho hn).state y j).fg.tree ⊆ U) :
    Goldilocks.Anc U ((nativeTrace S P rho hn).state y j).fg.F B →
      ∃ k < j, (nativeTrace S P rho hn).CallAt y k (.fg (.block B true)) := by
  have hcarrier := (stateAt_wrappersHeld S P rho hn v a).pending o ho
  have hb := carrier_decoded_child_held S P rho hn hv v a hcarrier (.refl _) hd
  obtain ⟨t', p', B', hd', ht'⟩ := pending_carrier_decodes S P rho hn hv v a ho
  have htt : t = t' := congrArg (fun z => z.2.1) (Option.some.inj (hd.symm.trans hd'))
  have htu : t ≤ u := by
    have hclock := (now_mono S P rho hn hv v hai).trans (now_le_event S P rho hn hv v he)
    exact (htt.symm ▸ ht').trans hclock
  exact delivered_parent_first_reader_accepts S P rho hn he hU B (rho.ownKey v) t p hd
    (receipt_source_clock S P rho hn hv he htu)
    (held_positive_nonGenesis S P rho hn v a hb hs)
    (delivery_visit_before_reader S P rho hn he hir hrj) hreader
    (carrier_source_stores S P rho hn hv v a hcarrier hsrc)

end Consensus.Goldilocks.Dynasty.Simulation

end
