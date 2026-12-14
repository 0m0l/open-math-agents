import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# An exponential sum estimate on small intervals

Guo, https://mathoverflow.net/questions/278904
The source asks for the sharp bound as N tends to infinity. We express the
answer as two-sided comparability with constants allowed to depend on p and r.
-/

open scoped BigOperators

namespace OMA.S_mo_278904

noncomputable def weylSum (N : ℕ) (x y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, Complex.exp
    (Complex.I * (((n : ℝ) * x + (n : ℝ) ^ 2 * y : ℝ) : ℂ))

noncomputable def moment (p r : ℝ) (N : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi),
    ∫ y in (0 : ℝ)..((N : ℝ) ^ (r - 2)), ‖weylSum N x y‖ ^ p

noncomputable def scale (p r : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ (p - 3) + (N : ℝ) ^ (p / 2 + r - 2)

theorem main : ∀ r p : ℝ, 1 < r → r < 2 → 4 < p → p ≤ 6 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * scale p r N ≤ moment p r N ∧ moment p r N ≤ C * scale p r N := by
  sorry

end OMA.S_mo_278904
