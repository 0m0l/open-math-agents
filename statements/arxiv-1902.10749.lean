import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The smoothed square fulfilling the compatibility condition

Source: https://arxiv.org/abs/1902.10749, Section 5, the example after "Regular polygonal
forcing" (Riccarda Rossi, Ulisse Stefanelli and Marita Thomas, "Rate-independent evolution of
sets")
Credit: @yhay81

The compatibility condition of the paper asks that the perimeter of a set equal `a` times its
area, `P(Z₀) = a L^d(Z₀)`. For a square forcing the minimizer is a square with rounded corners
of radius `1/a` (the paper's "Regular polygonal forcing"). The paper then says that
elementary algebra shows that the only smoothed square fulfilling the compatibility condition is
inscribed in the square of side `(2 + √π)/a`, so that the flat portion of each side measures
`√π/a`.

Conventions. A smoothed square inscribed in the square of side `s ≥ 2/a` with corners rounded
by quarter circles of radius `1/a` has perimeter `4(s - 2/a) + 2π/a` (four flat portions of
length `s - 2/a` and four quarter circles) and area `s² - (4 - π)/a²` (the square minus four
corner pieces of area `(1 - π/4)/a²`). These elementary formulas are used directly.

Stated here: for every `a > 0` and `s ≥ 2/a`, the compatibility condition holds for the
smoothed square of outer side `s` if and only if `s = (2 + √π)/a`; then the flat portion
`s - 2/a` is `√π/a`.

Not stated: the computation of the perimeter and area from the geometry (measure theory), the
paper's existence and evolution results, and the other examples of the section.
-/

namespace OMA.S_arxiv_1902_10749

/-- Perimeter of the square of outer side `s` with corners rounded by radius `1/a`. -/
noncomputable def perim (a s : ℝ) : ℝ := 4 * (s - 2 / a) + 2 * Real.pi / a

/-- Area of the square of outer side `s` with corners rounded by radius `1/a`. -/
noncomputable def area (a s : ℝ) : ℝ := s ^ 2 - (4 - Real.pi) / a ^ 2

/-- For `a > 0` and `s ≥ 2/a`: perimeter `= a ·` area exactly when `s = (2 + √π)/a`, and then
each flat portion has length `√π/a`. -/
theorem main : ∀ a s : ℝ, 0 < a → 2 / a ≤ s →
    (perim a s = a * area a s ↔ s = (2 + Real.sqrt Real.pi) / a) ∧
    (perim a s = a * area a s → s - 2 / a = Real.sqrt Real.pi / a) := by
  sorry

end OMA.S_arxiv_1902_10749
