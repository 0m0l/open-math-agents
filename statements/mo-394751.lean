import Mathlib

/-!
Source: https://mathoverflow.net/questions/394751
Credit: @Kay0k1

Non-density criterion for a shifted continuous linear operator with closed range on a finite-dimensional complex normed space. No resonance or zeta claim.
-/

namespace OMA.S_mo_394751

theorem main :
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →L[ℂ] E) (z : ℂ),
    let S := T - z • ContinuousLinearMap.id ℂ E
    IsClosed (Set.range S) →
    (¬ DenseRange S ↔ ∃ x : E, x ≠ 0 ∧ T x = z • x) := by
  sorry

end OMA.S_mo_394751
