import Mathlib

/-!
Source: https://mathoverflow.net/questions/291637
Credit: @Kay0k1

Degreewise strictness criterion for tautological restriction: if source dimension exceeds target plus the dimension available for multiples of lambda, a kernel class outside those multiples exists. No moduli dimension computation.
-/

namespace OMA.S_mo_291637

theorem main :
  ∀ (A B C : Type) [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
    [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
    [AddCommGroup C] [Module ℚ C] [FiniteDimensional ℚ C]
    (r : A →ₗ[ℚ] B) (m : C →ₗ[ℚ] A),
    Module.finrank ℚ B + Module.finrank ℚ C < Module.finrank ℚ A →
    ∃ x, r x = 0 ∧ x ∉ LinearMap.range m := by
  sorry

end OMA.S_mo_291637
