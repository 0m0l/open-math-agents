import Mathlib

/-!
Source: https://mathoverflow.net/questions/254406
Credit: @Kay0k1

Fixed stable domain, constant maps to a compact target. The constant-map locus is compact in the uniform metric model (bounded continuous maps). No varying domains or bubbling.
-/

namespace OMA.S_mo_254406

theorem main :
  ∀ (X Y : Type) [TopologicalSpace X] [MetricSpace Y] [CompactSpace Y],
    IsCompact (Set.range (fun y : Y => BoundedContinuousFunction.const X y)) := by
  sorry

end OMA.S_mo_254406
