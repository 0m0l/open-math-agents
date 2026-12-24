import Mathlib

/-!
Source: https://mathoverflow.net/questions/118130
Credit: @Kay0k1

Odd-dimensional obstruction in the Euler-form model: skew curvature matrices of odd order have zero determinant over the reals. A squared Euler density given by this determinant cannot realize a function vanishing at one point but nonzero elsewhere (Euler characteristic zero). No manifold construction.
-/

namespace OMA.S_mo_118130

theorem main :
  ∀ (n : ℕ), Odd n → ∀ (X : Type) (f : X → ℝ),
    (∃ x, f x = 0) → (∃ y, f y ≠ 0) →
    ¬ ∃ A : X → Matrix (Fin n) (Fin n) ℝ,
      ∀ x, (A x).transpose = -A x ∧ f x ^ 2 = (A x).det := by
  sorry

end OMA.S_mo_118130
