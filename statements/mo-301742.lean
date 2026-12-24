import Mathlib

/-!
Source: https://mathoverflow.net/questions/301742
Credit: @Kay0k1

Local-to-global estimate for a bounded scalar Hessian component in a fixed frame. A uniform chart radius and local modulus imply a global modulus with explicit constant. Use the distance raised to the Holder exponent as d. Does not establish chart comparison or PDE regularity.
-/

namespace OMA.S_mo_301742

theorem main :
  ∀ (X : Type) (d : X → X → ℝ) (H : X → ℝ) (r M C : ℝ),
    0 < r → 0 ≤ M → (∀ x y, 0 ≤ d x y) → (∀ x, |H x| ≤ M) →
    (∀ x y, d x y < r → |H x - H y| ≤ C * d x y) →
    ∀ x y, |H x - H y| ≤ max C (2*M/r) * d x y := by
  sorry

end OMA.S_mo_301742
