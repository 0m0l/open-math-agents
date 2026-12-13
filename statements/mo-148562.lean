import Mathlib

/-!
# Opposite signs of distinct radial trigonometric polynomials

Source: https://mathoverflow.net/questions/148562

The first question asks whether two distinct polynomials of the displayed
form have opposite signs at some common positive radius and real angle.
The answer is yes. Both sums have the same number of higher terms, the
exponents are strictly increasing above the common frequency, the
coefficients are nonnegative, and both last coefficients are positive.
The common sine term has no radial factor.

The proof uses the leading radial degrees and the intermediate value theorem.
A comment suggests Fejér factorization, but no answer is visible on the
page. The separate inverse problem about infinite series is left open here.
-/

namespace OMA.S_mo_148562

open scoped BigOperators

/-- Evaluation of the radial trigonometric polynomial in the question. -/
noncomputable def trig {l : ℕ} (n₀ : ℕ) (n : Fin (l + 1) → ℕ)
    (a : Fin (l + 1) → ℝ) (r θ : ℝ) : ℝ :=
  Real.sin ((n₀ : ℝ) * θ) + ∑ j, a j * r ^ (n j) * Real.sin ((n j : ℝ) * θ)

theorem main :
    ∀ (l n₀ : ℕ) (n m : Fin (l + 1) → ℕ) (a b : Fin (l + 1) → ℝ),
      1 ≤ n₀ → StrictMono n → StrictMono m →
      (∀ j, n₀ < n j) → (∀ j, n₀ < m j) →
      (∀ j, 0 ≤ a j) → (∀ j, 0 ≤ b j) →
      0 < a (Fin.last l) → 0 < b (Fin.last l) →
      (∃ r > 0, ∃ θ, trig n₀ n a r θ ≠ trig n₀ m b r θ) →
      ∃ r > 0, ∃ θ, trig n₀ n a r θ * trig n₀ m b r θ < 0 := by
  sorry

end OMA.S_mo_148562
