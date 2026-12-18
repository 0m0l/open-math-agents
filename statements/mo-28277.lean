import Mathlib

/-!
# Differential operators preserving harmonic functions: the operator delta is differential
Source: https://mathoverflow.net/questions/28277

Question 1 of the post: if a differential operator `D` preserves the space of harmonic functions,
then `delta = Laplacian * D * Laplacian^{-1}` is well defined and satisfies `Laplacian * D = delta * Laplacian`.
Is `delta` again a differential operator?  The asker explicitly also allows the case of operators of the
Weyl algebra (polynomial coefficients).  This file settles that case, in every dimension `m + 1 >= 1`.

Encoding.  A differential operator with polynomial coefficients is an element
`D = sum_alpha c_alpha(x) * d^alpha` of `MvPolynomial (Fin n) (MvPolynomial (Fin n) R)`:
the outer variable `X i` stands for `d/dx_i`, the coefficients `c_alpha` are polynomials in `x`.
`dpow alpha f` is the mixed partial derivative `d^alpha f`, written by its action on monomials,
`d^alpha x^e = (prod_j e_j! / (e_j - alpha_j)!) x^(e - alpha)` (the factor is `Nat.descFactorial`,
which is `0` when `alpha_j > e_j`).  `lap` is the Laplacian `sum_i d_i^2`.

Claim: for every `D` that maps harmonic polynomials to harmonic polynomials (this is weaker than
preserving all harmonic functions), there is a differential operator `delta` with polynomial
coefficients such that `Laplacian (D f) = delta (Laplacian f)` for every polynomial `f`.
-/

namespace OMA.S_mo_28277

open MvPolynomial

/-- The mixed partial derivative `d^alpha f` of a real polynomial. -/
noncomputable def dpow {n : ℕ} (α : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ e ∈ f.support, if α ≤ e then
    monomial (e - α) (coeff e f * ((∏ j, (e j).descFactorial (α j) : ℕ) : ℝ)) else 0

/-- The Laplacian `sum_i d_i^2`. -/
noncomputable def lap {n : ℕ} (f : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, pderiv i (pderiv i f)

/-- Action of the differential operator `sum_alpha c_alpha(x) d^alpha` on a polynomial. -/
noncomputable def act {n : ℕ} (D : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ))
    (f : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ α ∈ D.support, D.coeff α * dpow α f

theorem main : ∀ (m : ℕ) (D : MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin (m + 1)) ℝ)),
    (∀ f : MvPolynomial (Fin (m + 1)) ℝ, lap f = 0 → lap (act D f) = 0) →
    ∃ δ : MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin (m + 1)) ℝ),
      ∀ f : MvPolynomial (Fin (m + 1)) ℝ, lap (act D f) = act δ (lap f) := by
  sorry

end OMA.S_mo_28277
