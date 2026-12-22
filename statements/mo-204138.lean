import Mathlib

/-!
# Smallest degree of approximating polynomial
Source: https://mathoverflow.net/questions/204138

This answers both degree questions, for the original interval map and its
converse. The forward condition is an exact Chebyshev threshold on the degree,
and the reverse condition gives the least degree as 1 or 2 depending on ε.

The cube consists of real vectors with each coordinate equal to zero or one.
The two given sets partition it. The premise and conclusion give the image
conditions pointwise through Mathlib's multivariate and univariate evaluations.
In the forward direction the input values on the second set must be nonconstant.
A uniform bound must work for every such polynomial and partition.
The posted answer suggests Chebyshev tools but gives neither degree estimate.
-/

namespace OMA.S_mo_204138

/-- The real Boolean cube. -/
def cube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i = 0 ∨ x i = 1}

/-- Right endpoint of the interval with left endpoint 1. -/
noncomputable def endpoint (e : ℝ) : ℝ := ((1 + e) / (3 * e - 1)) ^ 2

/-- A degree bound for the interval transformation, preserving the zero values. -/
def degreeSuffices (nonconstant : Bool) (a b c r : ℝ) (d : ℕ) : Prop :=
  ∀ (n : ℕ) (S₀ S₁ : Set (Fin n → ℝ)),
    S₀ ∪ S₁ = cube n → Disjoint S₀ S₁ →
    ∀ f : MvPolynomial (Fin n) ℝ,
      (∀ x ∈ S₀, MvPolynomial.eval x f = 0) →
      (∀ x ∈ S₁, MvPolynomial.eval x f ∈ Set.Icc a b) →
      (nonconstant = true → ∃ x ∈ S₁, ∃ y ∈ S₁, MvPolynomial.eval x f ≠ MvPolynomial.eval y f) →
      ∃ h : Polynomial ℝ, h.natDegree ≤ d ∧
        (∀ x ∈ S₀, h.eval (MvPolynomial.eval x f) = 0) ∧
        (∀ x ∈ S₁, h.eval (MvPolynomial.eval x f) ∈ Set.Icc c r)

theorem main :
    ∀ e : ℝ, (1 / 2 : ℝ) ≤ e → e < 1 →
      (∀ d : ℕ, degreeSuffices true (1 - e) (1 + e) 1 (endpoint e) d ↔
        endpoint e + 1 ≤ (endpoint e - 1) *
          (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (1 / e)) ∧
      IsLeast {d : ℕ | degreeSuffices false 1 (endpoint e) (1 - e) (1 + e) d}
        (if (3 / 5 : ℝ) ≤ e then 1 else 2) := by
  sorry

end OMA.S_mo_204138
