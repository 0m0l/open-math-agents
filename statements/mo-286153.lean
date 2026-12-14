import Mathlib

/-!
# Classification for the complex-vector-space derivative tails

Source: https://mathoverflow.net/questions/286153/some-quasi-differential-equations

This is the complex-scalar variant of the second question. The span of the
derivatives from order n onward is independent of n exactly for the
exponential polynomials with no zero frequency. The right side is a finite
complex linear combination of functions z ↦ z^k exp(a z) with a ≠ 0.
-/

namespace OMA.S_mo_286153

noncomputable def derivativeTail (f : ℂ → ℂ) (n : ℕ) : Submodule ℂ (ℂ → ℂ) :=
  Submodule.span ℂ (Set.range (fun k : ℕ => iteratedDeriv (n + k) f))

noncomputable def nonzeroFrequencyPolynomials : Submodule ℂ (ℂ → ℂ) :=
  Submodule.span ℂ
    {g | ∃ (a : ℂ) (_ : a ≠ 0) (k : ℕ), g = fun z => z ^ k * Complex.exp (a * z)}

theorem main : ∀ f : ℂ → ℂ, Differentiable ℂ f →
    ((∀ n : ℕ, derivativeTail f n = derivativeTail f 0) ↔
      f ∈ nonzeroFrequencyPolynomials) := by
  sorry

end OMA.S_mo_286153
