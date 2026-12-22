import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic

/-!
# A form in the null-cone of the 6-dimensional `sl₂`-module that is no eigenvector

Source: https://mathoverflow.net/questions/427994, question body (the question has no
answer). The asker considers a representation of `sl₂` on binary forms and the null-cone
(vectors that are sums of eigenvectors of some `h` with positive eigenvalues), and gives the
example of the quintic `f = x⁵ + x³y²` in the 6-dimensional irreducible representation: `f`
lies in the null-cone, yet `g · f = λ f` for `g ∈ sl₂` forces `g = 0`.
Credit: @yhay81

Conventions. Binary forms are elements of `MvPolynomial (Fin 2) ℂ` with `x = X 0` and
`y = X 1`. The matrix `g = [[a, b], [c, -a]]` of `sl₂(ℂ)` acts by the derivation
`a (x ∂ₓ - y ∂ᵧ) + b (x ∂ᵧ) + c (y ∂ₓ)`, i.e. `H = x ∂ₓ - y ∂ᵧ`, `E = x ∂ᵧ`, `F = y ∂ₓ`;
the quintics form the 6-dimensional irreducible representation.

Stated here: (i) `f` is the sum of the `H`-eigenvectors `x⁵` and `x³y²` with the positive
eigenvalues `5` and `1`, so `f` is in the null-cone; (ii) if `g · f = λ f` then `g = 0`.

Not stated: the general question (for which representations the null-cone consists of
eigenvectors).
-/

namespace OMA.S_mo_427994

open MvPolynomial

/-- The action of `g = [[a, b], [c, -a]] ∈ sl₂(ℂ)` on binary forms. -/
noncomputable def act (a b c : ℂ) (p : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  a • (X 0 * pderiv 0 p - X 1 * pderiv 1 p) + b • (X 0 * pderiv 1 p) + c • (X 1 * pderiv 0 p)

/-- The quintic `f = x⁵ + x³y²`. -/
noncomputable def f : MvPolynomial (Fin 2) ℂ := X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2

/-- `f` is in the null-cone (a sum of `H`-eigenvectors with positive eigenvalues `5` and `1`),
yet no nonzero `g ∈ sl₂` has `f` as an eigenvector. -/
theorem main :
    (f = X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 ∧
      act 1 0 0 (X 0 ^ 5) = (5 : ℂ) • X 0 ^ 5 ∧
      act 1 0 0 (X 0 ^ 3 * X 1 ^ 2) = (1 : ℂ) • (X 0 ^ 3 * X 1 ^ 2)) ∧
    ∀ a b c l : ℂ, act a b c f = l • f → a = 0 ∧ b = 0 ∧ c = 0 := by
  sorry

end OMA.S_mo_427994
