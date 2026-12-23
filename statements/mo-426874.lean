import Mathlib

/-!
# No exponential bound for the short-range diagonal integral
Source: https://mathoverflow.net/questions/426874

The question seeks a bound c^n δ^(kn) for the displayed integral, allowing
a factor ε^(-a). The answer is negative for constants independent of n.
Even at the admissible parameters ε = 1/8, δ = b = 1/2, the integral
outgrows every exponential in n with any fixed finite prefactor.
The integration set is the unit cube with the distinct-neighbor
condition from the question. The nonnegative Lebesgue integrand takes
one factor for each ordered pair of distinct indices. The page has no answer.
-/

namespace OMA.S_mo_426874

open MeasureTheory
open scoped NNReal ENNReal

def neighborRegion (n : ℕ) (δ : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
       ∀ i, ∃ j, j ≠ i ∧ |x i - x j| < δ}

noncomputable def integrand (n : ℕ) (ε δ b : ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
    (δ / min (max ε |x i - x j|) δ) ^ b)

noncomputable def diagonalIntegral (n : ℕ) (ε δ b : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in neighborRegion n δ, integrand n ε δ b x ∂volume

theorem main :
    ∀ c K : ℝ≥0, ∃ n : ℕ, 2 ≤ n ∧
      ENNReal.ofReal ((K : ℝ) * (c : ℝ) ^ n) <
        diagonalIntegral n (1 / 8) (1 / 2) (1 / 2) := by
  sorry

end OMA.S_mo_426874
