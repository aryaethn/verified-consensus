module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedReaderCarrier
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierEngineDecode
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Network
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationDecode
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Valid receipt scheduling writes the delivery time before processing it. -/
theorem receipt_source_clock (hv : rho.ExecutionValid) {v : V} {i : Nat} {u t : Time}
    {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o u)) (ht : t ≤ u) :
    t ≤ (stateAt S epochOf rho hn v i).envelope.now := by
  rw [now_eq_lastClock, lastClock_of_deliver S epochOf rho hv v he]
  exact ht

/-- A completed receipt traversal precedes every later engine observation. -/
theorem delivery_visit_before_reader {v : V} {i r j : Nat} {u : Time}
    {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o u))
    (hir : i < r) (hrj : nativeCutMap S epochOf rho hn r ≤ j) :
    nativeCutMap S epochOf rho hn i +
      (visitCuts (stateAt S epochOf rho hn v i).envelope.voteIO
        (Model.digests rho.hash o) (stateAt S epochOf rho hn v i) o).length ≤ j := by
  apply le_trans (b := nativeCutMap S epochOf rho hn (i + 1))
  · rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he]
    simp only [Model.Event.node]
    rw [timedCutsAt_deliver S epochOf rho hn v i u o he, List.length_map, List.length_append]
    omega
  · exact (nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt hir)).trans hrj

/-- A positive-slot held native block cannot be the distinguished genesis. -/
theorem held_positive_nonGenesis (v : V) (i : Nat)
    {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ (stateAt S epochOf rho hn v i).fg.tree) (hs : 0 < B.slot) :
    B.root ≠ (S.params (pubOf E) hn).genesisRoot := by
  intro hg
  have he := held_genesis_eq S epochOf rho hn v i hb hg
  have hz : B.slot = 0 := congrArg (fun b => b.slot) he
  omega

/-- A pending native wrapper has its actual recursive decoder and a stamp no
later than its source clock. This is native inventory, not stock admission. -/
theorem pending_carrier_decodes (hv : rho.ExecutionValid) (v : V) (i : Nat)
    {o : Wire (Fintype.card V) S.vote}
    (ho : o ∈ pendingWrappers (stateAt S epochOf rho hn v i).envelope) :
    ∃ t p B, decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
        some (rho.ownKey v, t, p, B) ∧
      t ≤ (stateAt S epochOf rho hn v i).envelope.now := by
  obtain ⟨t, p, B, hd, ht⟩ := (stateAt_wrappersDecoded S epochOf rho hn hv v i).pending o ho
  rw [self_eq_ownKey] at hd
  exact ⟨t, p, B, hd, ht⟩

/-- Every recursively decoded child of an actual source carrier is held by
that very source. Digest transport keeps the child's root, not just its wire. -/
theorem carrier_decoded_child_held (hv : rho.ExecutionValid) (v : V) (i : Nat)
    {o q : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v i).fg.tree o)
    (hq : Model.Obj.Contains o q)
    {x : Fin (Fintype.card V)} {t : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (pubOf E) hn)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) q =
      some (x, t, p, B)) : B ∈ (stateAt S epochOf rho hn v i).fg.tree := by
  have hblock : Model.Obj.Contains q (blockObj (S.params (pubOf E) hn) B) := by
    rw [forwardObj_of_decodeForward _ _ _ _ _ _ hd]
    exact Model.Obj.Contains.step
      (List.mem_append_right _ (List.mem_singleton_self _)) (.refl _)
  rw [carrierBlocks_iff] at ho
  have hc := ho (blockObj _ B) (hq.trans hblock) (headerOf _ B) rfl
  obtain ⟨C, hC, hpC, he⟩ := hc
  have hdc := held_block_decodes S epochOf rho hn hv v i hC (by
    intro hg
    exact hpC (held_genesis_eq S epochOf rho hn v i hC hg ▸ rfl))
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
    (ho : CarrierBlocks (stateAt S epochOf rho hn v i).fg.tree o)
    {U : Set (Blk (S.params (pubOf E) hn))}
    (hU : (stateAt S epochOf rho hn v i).fg.tree ⊆ U) :
    ∀ q tq pq C, Model.Obj.Contains o q →
      decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) q =
        some (rho.ownKey v, tq, pq, C) →
      ∃ src : Store (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))
          (canonicalRegistry (Fintype.card V) epochOf),
        Store.Reachable AsChainShape.encodeAC
          (goldilocksNode (S.params (pubOf E) hn)).genesisPayload src ∧
        src.tree ⊆ U ∧ C ∈ src.tree := by
  intro q tq pq C hq hd
  exact ⟨_, engine_reachable S epochOf rho hn v i, hU,
    carrier_decoded_child_held S epochOf rho hn hv v i ho hq hd⟩

/-- Service holdings before an observation have an actual earlier engine
source. They can be the reader's own release, so a delivery-only conclusion
would incorrectly discard the self-publication branch. -/
theorem held_source_before_reader (hv : rho.ExecutionValid) {v : V} {r : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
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
    (ho : o ∈ pendingWrappers (stateAt S epochOf rho hn v a).envelope)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot)
    (he : rho.events[i]? = some (.deliver (rho.key y) o u))
    (hai : a ≤ i) (hir : i < r) (hrj : nativeCutMap S epochOf rho hn r ≤ j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v a).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U) :
    Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B →
      ∃ k < j, (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true)) := by
  have hcarrier := (stateAt_wrappersHeld S epochOf rho hn v a).pending o ho
  have hb := carrier_decoded_child_held S epochOf rho hn hv v a hcarrier (.refl _) hd
  obtain ⟨t', p', B', hd', ht'⟩ := pending_carrier_decodes S epochOf rho hn hv v a ho
  have htt : t = t' := congrArg (fun z => z.2.1) (Option.some.inj (hd.symm.trans hd'))
  have htu : t ≤ u := by
    have hclock := (now_mono S epochOf rho hn hv v hai).trans (now_le_event S epochOf rho hn hv
        v he)
    exact (htt.symm ▸ ht').trans hclock
  exact delivered_parent_first_reader_accepts S epochOf rho hn he hU B (rho.ownKey v) t p hd
    (receipt_source_clock S epochOf rho hn hv he htu)
    (held_positive_nonGenesis S epochOf rho hn v a hb hs)
    (delivery_visit_before_reader S epochOf rho hn he hir hrj) hreader
    (carrier_source_stores S epochOf rho hn hv v a hcarrier hsrc)

/-- A non-genesis held block has an actual durable carrier decoding to that
same block, including its root. Coverage alone would not identify the child. -/
theorem held_stored_carrier (hv : rho.ExecutionValid) (v : V) (a : Nat)
    {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ (stateAt S epochOf rho hn v a).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    ∃ o t p, (stateAt S epochOf rho hn v a).envelope.wrappers B.root = some o ∧
      decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
        some (rho.ownKey v, t, p, B) ∧
      t ≤ (stateAt S epochOf rho hn v a).envelope.now ∧
      CarrierBlocks (stateAt S epochOf rho hn v a).fg.tree o := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp
    ((wrappersCover_iff _).mp (stateAt_wrappersCover S epochOf rho hn v a)
      B.root hg (by rw [hb]; rfl))
  obtain ⟨t, p, C, hd, hroot, ht⟩ :=
    (stateAt_wrappersDecoded S epochOf rho hn hv v a).stored B.root o ho
  rw [self_eq_ownKey] at hd
  have hcarrier := (stateAt_wrappersHeld S epochOf rho hn v a).stored B.root o ho
  have hc := carrier_decoded_child_held S epochOf rho hn hv v a hcarrier (.refl _) hd
  have he : C = B := (Store.tree_coherent (engine_reachable S epochOf rho hn v a)).2.1.1
    hc hb hroot
  subst C
  exact ⟨o, t, p, ho, hd, ht, hcarrier⟩

/-- A reader releasing a signed carrier is its signer. This keeps the
self-service branch separate from network delivery. -/
theorem released_carrier_signer {v : V} {i : Nat} {u : Time}
    {o : Wire (Fintype.card V) S.vote}
    (hs : rho.SendsAt v i u) (ho : o ∈ rho.releasesAt i)
    {x : Fin (Fintype.card V)} {t : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (pubOf E) hn)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B)) : x = rho.ownKey v := by
  have ha : o.signer? = none ∨ o.signer? = some (rho.ownKey v) := by
    rcases hs with he | ⟨q, he⟩
    · rw [Model.Run.releasesAt, he] at ho
      exact rho.tick_signer _ _ _ ho
    · rw [Model.Run.releasesAt, he] at ho
      exact rho.deliver_signer _ _ _ _ ho
  rw [decodeForward_signer hd] at ha
  exact Option.some.inj (ha.resolve_left (by simp))

/-- Service of a source-held carrier supplies reader acceptance, whether
service is the reader's own publication or an actual earlier receipt. -/
theorem carrier_service_reader_accepts (hv : rho.ExecutionValid)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {r j : Nat} {d t : Time}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[r]? = some e)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v a).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot)
    (hh : rho.log.Held rho.point (rho.key y) o d) (hde : d < e.time)
    (ha : ∀ (i : Nat) (u : Time),
      rho.events[i]? = some (.deliver (rho.key y) o u) → t ≤ u)
    (har : a ≤ r) (hrj : nativeCutMap S epochOf rho hn r ≤ j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v a).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U) :
    Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B →
      ∃ k < j, (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true)) := by
  obtain ⟨i, hir, u, _, hservice⟩ := held_source_before_reader S epochOf rho hv he hh hde
  rcases hservice with ⟨hsend, hrelease⟩ | hdelivery
  · intro _
    have hkey := released_carrier_signer S epochOf rho hn hsend hrelease hd
    have hvy : v = rho.key y := by
      apply rho.key.symm.injective
      exact hkey
    have hb := carrier_decoded_child_held S epochOf rho hn hv v a ho (.refl _) hd
    apply nativeTrace_held_origin S epochOf rho hn y j ?_
      (held_positive_nonGenesis S epochOf rho hn v a hb hs)
    apply nativeTrace_tree_mono S epochOf rho hn y
      ((nativeCutMap_mono S epochOf rho hn har).trans hrj)
    rw [nativeTrace_state_boundary, ← hvy]
    exact hb
  · have hb := carrier_decoded_child_held S epochOf rho hn hv v a ho (.refl _) hd
    exact delivered_parent_first_reader_accepts S epochOf rho hn hdelivery hU B
      (rho.ownKey v) t p hd
      (receipt_source_clock S epochOf rho hn hv hdelivery (ha i u hdelivery))
      (held_positive_nonGenesis S epochOf rho hn v a hb hs)
      (delivery_visit_before_reader S epochOf rho hn hdelivery hir hrj) hreader
      (carrier_source_stores S epochOf rho hn hv v a ho hsrc)

/-- Normal network service supplies the service premise of native reader
acceptance. The carrier-origin and receipt-clock obligations remain internal
publication facts, rather than consequences of network holding alone. -/
theorem carrier_ready_reader_accepts (hv : rho.ExecutionValid)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {r j : Nat} {t τ c : Time}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[r]? = some e)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v a).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot)
    (hrel : rho.releases v o τ) (hhonest : rho.point.HonestAt v τ)
    (hdelay : E.ΔAC ≤ c + 1) (hτ : τ ≤ e.time - E.ΔAC)
    (htime : max 0 g + E.ΔAC ≤ e.time) (hr : rho.point.Ready c (rho.key y) e.time)
    (ha : ∀ (i : Nat) (u : Time),
      rho.events[i]? = some (.deliver (rho.key y) o u) → t ≤ u)
    (har : a ≤ r) (hrj : nativeCutMap S epochOf rho hn r ≤ j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v a).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U) :
    Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B →
      ∃ k < j, (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true)) := by
  have hrow : ¬ rho.log.fgAtt o := by
    rw [forwardObj_of_decodeForward _ _ _ _ _ _ hd]
    change ¬ isFGAtt (forwardObj (S.params (pubOf E) hn) (rho.ownKey v) t p B)
    simp only [forwardObj, isFGAtt, IsAttObj, not_false_eq_true]
  have hh := publication_held_ready S epochOf rho hnet hrel hhonest hrow
    (hv.in_horizon _ (List.mem_of_getElem? he)).2 hdelay hτ htime hr
  exact carrier_service_reader_accepts S epochOf rho hn hv v a he ho hd hs hh
    (by linarith) ha har hrj hU hsrc hreader

/-- Observation-time honesty supplies the exact universe used by cache
adoption. Neither source nor reader needs honesty at a fabricated cut time. -/
theorem carrier_service_honest_reader_accepts (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {r j : Nat} {d t T : Time}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[r]? = some e)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v a).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot)
    (hh : rho.log.Held rho.point (rho.key y) o d) (hde : d < e.time)
    (ha : ∀ (i : Nat) (u : Time),
      rho.events[i]? = some (.deliver (rho.key y) o u) → t ≤ u)
    (har : a ≤ r) (hrj : nativeCutMap S epochOf rho hn r ≤ j)
    (hT : 0 ≤ T)
    (hsrcTime : ∀ q < nativeCutMap S epochOf rho hn a,
      (projectedTrace S epochOf rho hn).time q ≤ T)
    (hreaderTime : ∀ q < j, (projectedTrace S epochOf rho hn).time q ≤ T)
    (hsrcHonest : v ∉ rho.faultyAt T) (hreaderHonest : rho.key y ∉ rho.faultyAt T) :
    Goldilocks.Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun u => {x | rho.key x ∉ rho.faultyAt u}))
      ((nativeTrace S epochOf rho hn).state y j).fg.F B →
      ∃ k < j, (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true)) := by
  apply carrier_service_reader_accepts S epochOf rho hn hv v a he ho hd hs hh hde ha har hrj
    (projectedTrace_honest_blocks_coherent S epochOf rho hn hv hcol)
  · intro C hC
    refine ⟨rho.ownKey v, nativeCutMap S epochOf rho hn a, T, hT, hsrcTime, ?_, ?_⟩
    · change rho.key (rho.key.symm v) ∉ rho.faultyAt T
      rwa [Equiv.apply_symm_apply]
    · rw [projectedTrace_state, project_eq, nativeTrace_state_boundary]
      change C ∈ (stateAt S epochOf rho hn (rho.key (rho.key.symm v)) a).fg.tree
      rwa [Equiv.apply_symm_apply]
  · intro C hC
    refine ⟨y, j, T, hT, hreaderTime, hreaderHonest, ?_⟩
    rw [projectedTrace_state, project_eq]
    exact hC

end Consensus.Goldilocks.Dynasty.Simulation

end
