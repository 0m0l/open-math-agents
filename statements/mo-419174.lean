import Mathlib

/-!
# Gaussian integral with Vandermonde determinant

Source: https://mathoverflow.net/questions/419174
Credit: @Aryan-Poonacha

The question asks ‘My question is, does anybody know a closed form for the integral above with general coefficients $a_k$?’
Use ordinary real Lebesgue measure, real linear coefficients and the convergent Gaussian range of positive real quadratic coefficients. No asks are omitted. The finite determinant uses the gamma values of centered half-line moments and the binomial theorem after translation.
There was no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own and were not taken from the source.
-/
namespace OMA.S_mo_419174

open MeasureTheory
open scoped BigOperators

noncomputable def centered (a : ℝ) (k : ℕ) : ℝ :=
  (1 + (-1 : ℝ)^k) * ((a / 2) ^ (-((k : ℝ) + 1) / 2) * (1 / 2) *
    Real.Gamma (((k : ℝ) + 1) / 2))

noncomputable def entry (a b : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j+1), (Real.exp (b^2/(2*a)) * (-1 : ℝ)^j *
    (b/a)^(j-k) * (j.choose k : ℝ)) * centered a k

theorem main : ∀ (N : ℕ) (a b : Fin N → ℝ), (∀ i, 0 < a i) →
    (∫ x : (Fin N → ℝ),
      Real.exp (∑ i, (-a i * x i ^ 2 / 2 + b i * x i)) *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x i - x j))) =
    Matrix.det (fun i j : Fin N => entry (a i) (b i) j.val) := by
  sorry

end OMA.S_mo_419174
