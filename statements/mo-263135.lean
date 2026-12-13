import Mathlib

/-!
# Mahler's theorem for certain refinements of binary forms

Source: https://mathoverflow.net/questions/263135

The question asks for an analogue of Mahler's finite-area and lattice-counting
theorem after replacing the second variable of a nonzero-discriminant binary
form by its kth power. We state a negative answer by exhibiting an infinite-area
region already in degree three. We exclude the zero locus from the region, so
the obstruction is independent of whether zeros are counted.

The four integers are the coefficients of x³, x²y, xy² and y³, in that order.
-/

namespace OMA.S_mo_263135

def cubicDiscriminant (a b c d : ℤ) : ℤ :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 +
    18 * a * b * c * d

def cubic (a b c d : ℤ) (x y : ℝ) : ℝ :=
  (a : ℝ) * x ^ 3 + (b : ℝ) * x ^ 2 * y + (c : ℝ) * x * y ^ 2 + (d : ℝ) * y ^ 3

theorem main :
    ∃ (a b c d : ℤ) (k : ℕ), cubicDiscriminant a b c d ≠ 0 ∧ 2 ≤ k ∧
      (MeasureTheory.volume {p : ℝ × ℝ |
        0 < |cubic a b c d p.1 (p.2 ^ k)| ∧ |cubic a b c d p.1 (p.2 ^ k)| ≤ 1}) = ⊤ := by
  sorry

end OMA.S_mo_263135
