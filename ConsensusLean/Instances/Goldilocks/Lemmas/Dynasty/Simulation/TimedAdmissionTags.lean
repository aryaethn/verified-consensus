module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedGroups

public section

/-! # Admission tags of whole native delivery events

The first admission labels the entire event, including recursively visited
receipts and admissions performed by its trailing held-attestation flush.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams}

/-- Only incoming block, message and attestation admissions tag deliveries. -/
def admissionTag : Cut (goldilocksNode sp) → Option (Goldilocks.Node.Event (goldilocksNode sp))
  | .fg (.block B _) => some (.block B)
  | .fg (.attestation a) => some (.attestation a)
  | .ac l => match l.call with
      | .message m => some (.message m)
      | _ => none
  | _ => none

theorem admissionTag_eq (c : Cut (goldilocksNode sp)) : admissionTag c =
    match c with
    | .fg (.block B _) => some (.block B)
    | .fg (.attestation a) => some (.attestation a)
    | .ac l => match l.call with
        | .message m => some (.message m)
        | _ => none
    | _ => none := by rfl

/-- The first admission in actual cut order tags the whole delivery. -/
def deliveryTag (cs : List (Cut (goldilocksNode sp))) :
    Option (Goldilocks.Node.Event (goldilocksNode sp)) :=
  (cs.filterMap admissionTag).head?

theorem deliveryTag_eq (cs : List (Cut (goldilocksNode sp))) : deliveryTag cs =
    (cs.filterMap admissionTag).head? := by rfl

theorem deliveryTag_source (cs : List (Cut (goldilocksNode sp)))
    (e : Goldilocks.Node.Event (goldilocksNode sp)) (he : deliveryTag cs = some e) :
    ∃ c ∈ cs, admissionTag c = some e := by
  rw [deliveryTag_eq] at he
  exact List.mem_filterMap.mp (List.mem_of_head? he)

theorem deliveryTag_flush (a : FG.Att sp.n) :
    deliveryTag (sp := sp) [.fg (.attestation a)] = some (.attestation a) := by rfl

theorem deliveryTag_nil : deliveryTag (sp := sp) [] = none := by rfl

theorem deliveryTag_append_of_none (cs ds : List (Cut (goldilocksNode sp)))
    (h : deliveryTag cs = none) : deliveryTag (cs ++ ds) = deliveryTag ds := by
  rw [deliveryTag_eq] at h ⊢
  have hn : cs.filterMap admissionTag = [] := List.head?_eq_none_iff.mp h
  rw [List.filterMap_append, hn, List.nil_append, deliveryTag_eq]

end Consensus.Goldilocks.Dynasty.Simulation
end
