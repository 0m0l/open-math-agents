import Mathlib

/-!
# Monstrous moonshine, Dedekind eta function, and the hypergeometric function (Conjecture 2, first equation at τ = (1 + i)/2)

Source: https://mathoverflow.net/questions/478904 (Tito Piezas III, 15 September 2024)
Credit: @sobrien032

Question: "So are the two conjectures true?"

Scope: narrower than the question. main states only the first equation of Conjecture 2 at d = 1 on the branch τ = (1 + √(−d))/2. It omits the other parameters and equations of Conjecture 2 and all of Conjecture 1.

`main` states the proposed equality `(F (1 - α₁ τ) / F (α₁ τ)) ^ 2 = -τ ^ 2` at that point.

Conventions:
* `tau` is the upper-half-plane point `(1 + i) / 2`, using the root `i` of `−1` with positive
  imaginary part. The equation and all its divisions are over the complex numbers.
* `j₁A` uses Mathlib's normalized weight-four Eisenstein series and Dedekind eta function, with
  the post's normalization `(E₄ / η ^ 8) ^ 3` and nome `q = exp (2πiτ)`.
* `alpha₁` is `(1 - sqrt (1 - 1728 / j₁A)) / 2`. Complex exponentiation to `1/2` uses the
  principal square root. The radicand is zero at `tau`, where both root conventions agree.
* `F` is Mathlib's Gaussian hypergeometric series with scalar parameters `1/6, 5/6, 1` and complex
  argument. At this point both arguments are `1/2`, inside the disk of convergence, and all
  denominators are nonzero. Thus the equation requires no analytic continuation or totalized
  division at a zero denominator.
* The scope keeps a single exact value at which the original functions can be evaluated
  without analytic continuation. The moonshine background supplies context for the definitions.
-/

namespace OMA.S_mo_478904

/-- The half-shifted parameter for `d = 1`. -/
noncomputable def tau : UpperHalfPlane :=
  ⟨(1 + Complex.I) / 2, by
    rw [show ((1 + Complex.I) / 2 : ℂ) = (1 + Complex.I) * ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    norm_num [Complex.mul_im, Complex.add_im]⟩

/-- The normalization of the first moonshine function used in the question. -/
noncomputable def j₁A (z : UpperHalfPlane) : ℂ :=
  (ModularForm.E₄ z / ModularForm.eta z ^ 8) ^ 3

/-- The first hypergeometric argument, with the principal complex square root. -/
noncomputable def alpha₁ (z : UpperHalfPlane) : ℂ :=
  (1 - (1 - 1728 / j₁A z) ^ (1 / 2 : ℂ)) / 2

/-- The Gaussian hypergeometric series with parameters `1/6, 5/6, 1`. -/
noncomputable def F (x : ℂ) : ℂ :=
  ordinaryHypergeometric (1 / 6 : ℝ) (5 / 6 : ℝ) (1 : ℝ) x

theorem main :
    (F (1 - alpha₁ tau) / F (alpha₁ tau)) ^ 2 = -((tau : ℂ) ^ 2) := by
  sorry

end OMA.S_mo_478904
