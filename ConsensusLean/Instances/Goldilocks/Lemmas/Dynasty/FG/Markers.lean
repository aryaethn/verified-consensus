module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.State

public section

/-! # Marker prefixes of a committed log -/

namespace Consensus.Goldilocks.Dynasty

private theorem markerPrefixes_append (L : Valset.CommittedLog) (e : Valset.Entry) :
    markerPrefixes (L ++ [e]) = markerPrefixes L ++
      (match e with | .handoff _ _ => [L ++ [e]] | _ => []) := by
  unfold markerPrefixes
  simp only [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  have he : (List.range L.length).filterMap (fun n =>
      match ((L ++ [e])[n]? : Option Valset.Entry) with
      | some (Valset.Entry.handoff _ _) => some ((L ++ [e]).take (n + 1))
      | _ => none) =
    (List.range L.length).filterMap (fun n =>
      match (L[n]? : Option Valset.Entry) with
      | some (Valset.Entry.handoff _ _) => some (L.take (n + 1))
      | _ => none) := by
    apply List.filterMap_congr
    intro n hn
    have hn' := List.mem_range.mp hn
    rw [List.getElem?_append_left hn']
    rw [List.take_append_of_le_length (by omega)]
  apply congrArg₂ List.append he
  cases e <;> simp

theorem markerPrefixes_length (L : Valset.CommittedLog) :
    (markerPrefixes L).length = markers L := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L e ih =>
    rw [markerPrefixes_append]
    cases e <;> simp [markers, List.filter_append, ih]

end Consensus.Goldilocks.Dynasty

end
