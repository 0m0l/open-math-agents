import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.ZMod.Defs

/-!
# Serre's quartic `x³y + y³z + z³x = 0` in characteristic 3

Source: https://mathoverflow.net/questions/69806, question body (the question has no answer).
Recalling Serre's example, the asker takes `X : x³y + y³z + z³x = 0` over `𝔽₃`, calls it a
smooth quartic in `ℙ²`, and says that Frobenius acts trivially on `H¹(X, 𝒪_X)`, i.e. the
Hasse–Witt matrix is identically zero.
Credit: @yhay81

Conventions. `x, y, z` are `X 0, X 1, X 2` in `MvPolynomial (Fin 3) K`. Smoothness of the
projective curve over a field `K` of characteristic `3` (for instance an algebraic closure of
`𝔽₃`) means: no nonzero `v ∈ K³` is a common zero of `F` and its three partial derivatives.
For the Hasse–Witt matrix we use the standard description for a smooth plane curve `F = 0` of
degree `d` over `𝔽_p` (Manin; Stöhr–Voloch): its entries are the coefficients of the monomials
`x^{p u - w}` in `F^{p-1}`, for `u, w` running over the exponent vectors with positive entries
and sum `d`. Here `p = 3`, `d = 4`, and `u, w ∈ {(2,1,1), (1,2,1), (1,1,2)}`; `mono a b c` is
the exponent vector of `x^a y^b z^c`.

Stated here: (1) the curve is smooth over every field of characteristic `3`; (2) the nine
coefficients of `x^{3u-w}` in `F²` over `𝔽₃ = ZMod 3` all vanish, i.e. the Hasse–Witt matrix
is zero.

Not stated: the identification of the Hasse–Witt matrix with these coefficients (taken from
the literature), Serre's rank-two bundle, and the question's asks about ample vector bundles.
-/

namespace OMA.S_mo_69806

open MvPolynomial

/-- `F = x³y + y³z + z³x`. -/
noncomputable def F (K : Type*) [CommRing K] : MvPolynomial (Fin 3) K :=
  X 0 ^ 3 * X 1 + X 1 ^ 3 * X 2 + X 2 ^ 3 * X 0

/-- The exponent vector of `x^a y^b z^c`. -/
noncomputable def mono (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

/-- The exponent vectors with positive entries and sum `4`. -/
def interior : List (ℕ × ℕ × ℕ) := [(2, 1, 1), (1, 2, 1), (1, 1, 2)]

/-- `F = 0` is smooth over every field of characteristic `3`, and its Hasse–Witt matrix over
`𝔽₃` (the coefficients of `x^{3u-w}` in `F²`) is zero. -/
theorem main :
    (∀ (K : Type*) [Field K] [CharP K 3] (v : Fin 3 → K), v ≠ 0 →
      ¬ (eval v (F K) = 0 ∧ ∀ i, eval v (pderiv i (F K)) = 0)) ∧
    ∀ u ∈ interior, ∀ w ∈ interior,
      coeff (mono (3 * u.1 - w.1) (3 * u.2.1 - w.2.1) (3 * u.2.2 - w.2.2)) (F (ZMod 3) ^ 2) = 0 := by
  sorry

end OMA.S_mo_69806
