import Mathlib

/-!
# Root polylogarithm dominance

Source: https://mathoverflow.net/questions/218158 (Daniel Parry, 2015; CC BY-SA).
Credit: @AnkeE347

We use the principal complex power for the root. The positive real axis is
the domain for the boundary parameter: the defining series at 1 has order
s + 1 and converges there for s > 0. The decimal in the source identifies
the crossing approximately; the defining equality specifies it exactly.
-/

namespace OMA.S_mo_218158

/-- The defining power series, starting with the term indexed by 1. -/
noncomputable def polylogSeries (a : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ (n + 1) / ((((n : ℝ) + 1) ^ a : ℝ) : ℂ)

/-- The real part of the principal root, divided by k. -/
noncomputable def rootValue (k : ℕ) (z : ℂ) (s : ℝ) : ℝ :=
  ((polylogSeries (s + 1) (z ^ k)) ^ ((1 / (s + 1) : ℝ) : ℂ)).re / (k : ℝ)

noncomputable def omega : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

theorem main :
    ∀ c : ℝ, 0 < c →
      rootValue 1 omega c = rootValue 3 1 c →
      (∀ t : ℝ, 0 < t → rootValue 1 omega t = rootValue 3 1 t → t = c) →
      ∀ s r : ℝ, c < s → 0 < r → r < 1 →
        rootValue 1 ((r : ℂ) * omega) s > rootValue 3 ((r : ℂ) * omega) s := by
  sorry

end OMA.S_mo_218158
