import Mathlib

/-!
Source: https://mathoverflow.net/questions/477749
Credit: @Kay0k1

Additive group on the affine line by fractional transformations. Inversion conjugates the rational action to regular translations on the affine line on the common domain. No general regularization theorem.
-/

namespace OMA.S_mo_477749

theorem main : ∀ {K : Type} [Field K] (x s t : K) (hx : x ≠ 0)
    (ht : 1 + t*x ≠ 0) (hst : 1 + (s+t)*x ≠ 0),
    (x / (1 + t*x))⁻¹ = x⁻¹ + t ∧
    (x / (1 + t*x)) / (1 + s*(x / (1 + t*x))) = x / (1 + (s+t)*x) := by
  sorry

end OMA.S_mo_477749
