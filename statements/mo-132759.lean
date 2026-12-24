import Mathlib

/-!
Source: https://mathoverflow.net/questions/132759
Credit: @Kay0k1

For any product homeomorphism with Euclidean ambient space, the zero slice is closed and hence complete in the restricted ambient metric. No asymptotic classification or intrinsic distance claim.
-/

namespace OMA.S_mo_132759

theorem main :
  ∀ (W : Type) [TopologicalSpace W] (e : (ℝ × W) ≃ₜ EuclideanSpace ℝ (Fin 4)),
    IsClosed (Set.range (fun w => e (0,w))) ∧ IsComplete (Set.range (fun w => e (0,w))) := by
  sorry

end OMA.S_mo_132759
