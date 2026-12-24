import Mathlib

/-!
# Characteristic polynomials of trace-deformed GOE matrices

Source: https://mathoverflow.net/questions/84687

The question defines the deformed Gaussian ensemble `S(m, x)` on real symmetric
`m × m` matrices `A` by the density
`dP(A) = Z_{m,x}⁻¹ exp(-½ tr(A²) - x (tr A)²) ∏_{i ≤ j} da_{ij}`
for `x ≥ 0` (the case `x = 0` being the Gaussian orthogonal ensemble), and
relates
`F_m(x, y) = E_{S(m,0)}[|det(yI + A)| exp(-x (tr A)²)]`
to `E_{S(m,x)}[|det(yI + A)|]` via the ratio `Z_{m,x} / Z_{m,0}`.

Conventions:
* We integrate over the upper-triangular coordinates
  `UpperIdx m = {p : Fin m × Fin m // p.1 ≤ p.2}` with product Lebesgue measure
  `volume`, mapping a coordinate vector `a` to the symmetric matrix
  `toSymm a` with `(i, j)`-entry `a ⟨(i, j), _⟩` if `i ≤ j` and `a ⟨(j, i), _⟩`
  otherwise.
* Using the explicit density `exp(-½ tr(A²) - x (tr A)²)`, the diagonal entries
  are independent `N(0, 1)` and the strict upper-triangular entries are
  independent `N(0, 1/2)` at `x = 0` (the prose of the post writes
  `E(a_{ii}²) = 2 E(a_{ij}²) = 2`, a factor-of-2 variance convention relative
  to its density formula). Under the explicit density formula,
  `Z_{m,0} = (2π)^(m/2) π^(m(m-1)/4)` and `Z_{m,x} / Z_{m,0} = (1 + 2mx)^(-1/2)`.
* The open-ended asymptotic question as `m → ∞` is not formalized; `main`
  states the exact normalization formula, ratio, and change-of-measure identity
  asserted in the post.
-/

open MeasureTheory
open scoped BigOperators Matrix

namespace OMA.S_mo_84687

/-- Index type for upper-triangular entries of an `m × m` symmetric matrix. -/
abbrev UpperIdx (m : ℕ) := {p : Fin m × Fin m // p.1 ≤ p.2}

/-- Reconstruct a symmetric `m × m` real matrix from its upper-triangular entries. -/
def toSymm {m : ℕ} (a : UpperIdx m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j =>
    if h : i ≤ j then a ⟨(i, j), h⟩
    else a ⟨(j, i), le_of_not_ge h⟩

/-- Unnormalized weight `exp(-½ tr(A²) - x (tr A)²)` for `S(m, x)`. -/
noncomputable def weight {m : ℕ} (x : ℝ) (a : UpperIdx m → ℝ) : ℝ :=
  let A := toSymm a
  Real.exp (-(1 / 2 : ℝ) * Matrix.trace (A * A) - x * (Matrix.trace A) ^ 2)

/-- Normalizing partition function `Z_{m,x}`. -/
noncomputable def Z (m : ℕ) (x : ℝ) : ℝ :=
  ∫ a : UpperIdx m → ℝ, weight x a

/-- `F_m(x, y) = E_{S(m,0)}[|det(yI + A)| exp(-x (tr A)²)]`. -/
noncomputable def Fm (m : ℕ) (x y : ℝ) : ℝ :=
  (Z m 0)⁻¹ *
    ∫ a : UpperIdx m → ℝ,
      |Matrix.det (y • (1 : Matrix (Fin m) (Fin m) ℝ) + toSymm a)| *
        Real.exp (-x * (Matrix.trace (toSymm a)) ^ 2) * weight 0 a

/-- Expectation `E_{S(m,x)}[|det(yI + A)|]`. -/
noncomputable def expDet (m : ℕ) (x y : ℝ) : ℝ :=
  (Z m x)⁻¹ *
    ∫ a : UpperIdx m → ℝ,
      |Matrix.det (y • (1 : Matrix (Fin m) (Fin m) ℝ) + toSymm a)| * weight x a

theorem main :
    ∀ (m : ℕ) (x y : ℝ), 0 ≤ x →
      0 < Z m x ∧
      Z m 0 = Real.rpow (2 * Real.pi) ((m : ℝ) / 2) *
        Real.rpow Real.pi ((m * (m - 1) : ℕ) / 4 : ℝ) ∧
      Z m x / Z m 0 = (Real.sqrt (1 + 2 * (m : ℝ) * x))⁻¹ ∧
      Fm m x y = (Z m x / Z m 0) * expDet m x y := by
  sorry

end OMA.S_mo_84687
