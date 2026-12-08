module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReaderCarrierFacts

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Later finalized ancestry authenticates the completed receipt traversal.
Fresh and already-held blocks both yield actual AC acceptance before the deadline. -/
theorem delivered_parent_first_reader_accepts_before (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i r j : Nat} {u D : Time}
    {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver (rho.key y) o u))
    (hir : i < r) (hrj : nativeCutMap S epochOf rho hn r ≤ j) (huD : u < D)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (B : Blk (S.params (pubOf E) hn)) (x : Fin (Fintype.card V)) (t : Time)
    (p : Option (Wire (Fintype.card V) S.vote))
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B))
    (ht : t ≤ (stateAt S epochOf rho hn (rho.key y) i).envelope.now)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hsource : ∀ q tq pq C, Model.Obj.Contains o q →
      decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) q =
        some (x, tq, pq, C) →
      ∃ src : Store (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))
          (canonicalRegistry (Fintype.card V) epochOf),
        Store.Reachable AsChainShape.encodeAC
          (goldilocksNode (S.params (pubOf E) hn)).genesisPayload src ∧
        src.tree ⊆ U ∧ C ∈ src.tree)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  let st := stateAt S epochOf rho hn (rho.key y) i
  let post := NodeAsChainShape.visit
    (wireCodec (S.params (pubOf E) hn) S.vote st.envelope.voteIO)
    (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true))
    (Model.digests rho.hash o) st o
  let q := nativeCutMap S epochOf rho hn i +
    (visitCuts st.envelope.voteIO (Model.digests rho.hash o) st o).length
  have hq : q ≤ j := delivery_visit_before_reader S epochOf rho hn he hir hrj
  have heq : (nativeTrace S epochOf rho hn).state y q = post.node := by
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using
      nativeTrace_delivery_visit S epochOf rho hn he
  have hsub : ((nativeTrace S epochOf rho hn).state y q).fg.tree ⊆ U :=
    (nativeTrace_tree_mono S epochOf rho hn y hq).trans hreader
  have hanc : Goldilocks.Anc U post.fg.F B := by
    have h := (nativeTrace_finalized_anc S epochOf rho hn y hq).mono hreader
    rw [heq] at h
    exact h.trans hFB
  have hclock : st.envelope.now < D :=
    (now_le_event S epochOf rho hn hv (rho.key y) he).trans_lt huD
  by_cases hb : B ∈ st.fg.tree
  · obtain ⟨k, hk, ha, ht⟩ := held_nativeACTrace_before S epochOf rho hn hv he huD B hg hb
    refine ⟨k, hk.trans_le ((nativeCutMap_mono S epochOf rho hn hir.le).trans hrj), ?_, ht⟩
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using ha
  · have hheld := delivered_parent_first_reader_held S epochOf rho hn he hU B x t p hd ht
      (j := q) le_rfl hsub hsource (by rwa [heq])
    have hpost : B ∈ post.fg.tree := by
      change B ∈ post.node.fg.tree
      rwa [← heq]
    have hcuts := List.mem_iff_getElem?.mp
      ((visit_mem_origin st st.envelope.voteIO
        (Model.digests rho.hash o) o B hpost).resolve_left hb)
    obtain ⟨k, hk, ha, ht⟩ := delivered_carrier_accepts_before S epochOf rho hn he B hcuts hir
        hclock
    refine ⟨k, hk.trans_le hrj, ?_, ht⟩
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using ha

/-- Holding service splits once into receipt traversal and self-publication.
The source boundary supplies its own prior-acceptance witness separately. -/
theorem carrier_service_reader_accepts_before_of_own (hv : rho.ExecutionValid)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {r j : Nat} {d t D : Time}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[r]? = some e)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v a).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot)
    (hh : rho.log.Held rho.point (rho.key y) o d)
    (hdD : d < D) (hDe : D ≤ e.time)
    (ha : ∀ (i : Nat) (u : Time),
      rho.events[i]? = some (.deliver (rho.key y) o u) → t ≤ u)
    (hrj : nativeCutMap S epochOf rho hn r ≤ j)
    (hown : v = rho.key y → ∃ k < j,
      (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
        (nativeACTrace S epochOf rho hn).time k < D)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v a).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  obtain ⟨i, hir, u, hud, hservice⟩ := held_source_before_reader S epochOf rho hv he hh
    (hdD.trans_le hDe)
  have hb := carrier_decoded_child_held S epochOf rho hn hv v a ho (.refl _) hd
  have hg := held_positive_nonGenesis S epochOf rho hn v a hb hs
  rcases hservice with ⟨hsend, hrelease⟩ | hdelivery
  · have hkey := released_carrier_signer S epochOf rho hn hsend hrelease hd
    exact hown (rho.key.symm.injective hkey)
  · exact delivered_parent_first_reader_accepts_before S epochOf rho hn hv hdelivery hir hrj
      (hud.trans_lt hdD) hU B (rho.ownKey v) t p hd
      (receipt_source_clock S epochOf rho hn hv hdelivery (ha i u hdelivery)) hg hreader
      (carrier_source_stores S epochOf rho hn hv v a ho hsrc) hFB

/-- Network holding yields deadline-bounded native acceptance, including the
self-publication branch whose source boundary must also precede the deadline. -/
theorem carrier_service_reader_accepts_before (hv : rho.ExecutionValid)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {r j : Nat} {d t D : Time}
    {e ea : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[r]? = some e) (hea : rho.events[a]? = some ea)
    (hsourceTime : ea.time < D)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v a).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot)
    (hh : rho.log.Held rho.point (rho.key y) o d)
    (hdD : d < D) (hDe : D ≤ e.time)
    (ha : ∀ (i : Nat) (u : Time),
      rho.events[i]? = some (.deliver (rho.key y) o u) → t ≤ u)
    (har : a ≤ r) (hrj : nativeCutMap S epochOf rho hn r ≤ j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v a).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  apply carrier_service_reader_accepts_before_of_own S epochOf rho hn hv v a he ho hd hs
    hh hdD hDe ha hrj _ hU hsrc hreader hFB
  intro hvy
  have hb := carrier_decoded_child_held S epochOf rho hn hv v a ho (.refl _) hd
  have hg := held_positive_nonGenesis S epochOf rho hn v a hb hs
  obtain ⟨k, hk, hac, ht⟩ := held_nativeACTrace_before S epochOf rho hn hv hea hsourceTime B hg hb
  refine ⟨k, hk.trans_le ((nativeCutMap_mono S epochOf rho hn har).trans hrj), ?_, ht⟩
  simpa only [hvy, Model.Run.ownKey, rho.key.symm_apply_apply] using hac

/-- Carrier service reaches an actual native AC call. Its enclosing event and
cut-map bound are recovered from that call, including calls inside duty prefixes. -/
theorem carrier_service_before_call (hv : rho.ExecutionValid)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {j : Nat} {d t D : Time}
    {ea : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (hea : rho.events[a]? = some ea) (hsourceTime : ea.time < D)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v a).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot) (hh : rho.log.Held rho.point (rho.key y) o d) (hdD : d < D)
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcall : (nativeACTrace S epochOf rho hn).CallAt y j l)
    (hread : D ≤ (nativeACTrace S epochOf rho hn).time j)
    (ha : ∀ (i : Nat) (u : Time),
      rho.events[i]? = some (.deliver (rho.key y) o u) → t ≤ u)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v a).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  have hc := (nativeACTrace_callAt S epochOf rho hn _ _ _).mp hcall
  obtain ⟨r, q, e, he, hj, ht, _, _⟩ := nativeTrace_time_event S epochOf rho hn hv hc.2
  have hDe : D ≤ e.time := by
    rwa [nativeACTrace_time_eq, ht] at hread
  have har : a ≤ r := by
    by_contra hnle
    have horder := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt
      rho hv he hea (Nat.lt_of_not_ge hnle)
    have hle : e.time ≤ ea.time :=
      horder.elim le_of_lt (fun h => h.1.le)
    exact (not_lt_of_ge (hDe.trans hle) hsourceTime).elim
  exact carrier_service_reader_accepts_before S epochOf rho hn hv v a he hea hsourceTime
    ho hd hs hh hdD hDe ha har (hj ▸ Nat.le_add_right _ _) hU hsrc hreader hFB

/-- A real publication and readiness at the catch deadline supply native
acceptance strictly before it. The source carrier facts are reusable across readers. -/
theorem published_carrier_ready_before_call (hv : rho.ExecutionValid)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {j : Nat} {t τ D c : Time}
    {ea : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (hea : rho.events[a]? = some ea) (hsourceTime : ea.time < D)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v a).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot) (hrel : rho.releases v o τ)
    (hhonest : rho.point.HonestAt v τ)
    (hhor : D ≤ rho.horizon) (hdelay : E.ΔAC ≤ c + 1)
    (hτ : τ ≤ D - E.ΔAC) (hstart : max 0 g + E.ΔAC ≤ D)
    (hready : rho.point.Ready c (rho.key y) D)
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcall : (nativeACTrace S epochOf rho hn).CallAt y j l)
    (hread : D ≤ (nativeACTrace S epochOf rho hn).time j)
    (ha : ∀ (i : Nat) (u : Time),
      rho.events[i]? = some (.deliver (rho.key y) o u) → t ≤ u)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v a).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  have hrow : ¬ rho.log.fgAtt o := by
    rw [forwardObj_of_decodeForward _ _ _ _ _ _ hd]
    change ¬ isFGAtt (forwardObj (S.params (pubOf E) hn) (rho.ownKey v) t p B)
    simp only [forwardObj, isFGAtt, IsAttObj, not_false_eq_true]
  have hh := publication_held_ready S epochOf rho hnet hrel hhonest hrow hhor
    hdelay hτ hstart hready
  have hh' : rho.log.Held rho.point (rho.key y) o (D - 1) := hh
  exact carrier_service_before_call S epochOf rho hn hv v a hea hsourceTime ho hd hs hh'
    (sub_lt_self D zero_lt_one) hcall hread ha hU hsrc hreader hFB

end Consensus.Goldilocks.Dynasty.Simulation
