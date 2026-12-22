import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace OMA.S_mo_445289

open Filter

-- The twisted Mertens sum M(n, chi) = sum_{1 <= j <= n} mu(j) * chi(j).
noncomputable def M {q : ℕ} (n : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ j ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius j : ℂ) * χ j

-- The weighted alternating sum f(x, chi) = sum_{1 <= n <= x} (-1)^(n-1) * conj(chi(n)) * M(n, chi) / n.
noncomputable def f {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    ((-1 : ℂ) ^ (n - 1) * starRingEnd ℂ (χ n) * M n χ) / (n : ℂ)

-- For every primitive Dirichlet character chi of modulus q >= 1 and every eps > 0,
-- f(x, chi) = Omega(x^(1/2 - eps)) as x -> infinity.
theorem main :
    ∀ (q : ℕ), 0 < q →
    ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ (ε : ℝ), 0 < ε →
    ∃ c : ℝ, 0 < c ∧
      ∃ᶠ x : ℝ in atTop, c * x ^ ((1 : ℝ) / 2 - ε) ≤ ‖f x χ‖ := by
  sorry

end OMA.S_mo_445289
