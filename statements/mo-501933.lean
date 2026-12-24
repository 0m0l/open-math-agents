import Mathlib

/-!
Source: https://mathoverflow.net/questions/501933
Credit: @Kay0k1

Discrete rational vector groups, assuming the degree-zero comparison with free rational chains. Bijectivity on free chains forces bijectivity of the original map. No motivic comparison or higher homotopy.
-/

namespace OMA.S_mo_501933

theorem main :
  ∀ (M N : Type) (f : M → N) (T : (M →₀ ℚ) →ₗ[ℚ] (N →₀ ℚ)),
    (∀ x, T (Finsupp.single x 1) = Finsupp.single (f x) 1) →
    (∀ v y, (∀ x, f x ≠ y) → T v y = 0) →
    Function.Bijective T → Function.Bijective f := by
  sorry

end OMA.S_mo_501933
