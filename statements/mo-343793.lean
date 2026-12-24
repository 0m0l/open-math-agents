import Mathlib

/-!
Source: https://mathoverflow.net/questions/343793
Credit: @Kay0k1

Coefficientwise Whitehead bound from the exact segment H_{i+1}(previous) to H_{i+1}(layer) to H_i(cover). Finite-dimensional homology over any field; no asymptotic estimate for layer ranks.
-/

namespace OMA.S_mo_343793

theorem main :
  ∀ (K A B C : Type) [Field K] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module K A] [Module K B] [Module K C] [FiniteDimensional K A]
    [FiniteDimensional K B] [FiniteDimensional K C]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C), LinearMap.range f = LinearMap.ker g →
    Module.finrank K B - Module.finrank K A ≤ Module.finrank K C := by
  sorry

end OMA.S_mo_343793
