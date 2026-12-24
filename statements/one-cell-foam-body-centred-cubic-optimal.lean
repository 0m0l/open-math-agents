import Mathlib

/-!
# Does the body-centred cubic lattice give the one-cell foam of least area?

Sources: Cesaroni and Novaga; Hales; https://arxiv.org/abs/2609.02384
Problem page: https://lefttosolve.com/chemistry/p/one-cell-foam-body-centred-cubic-optimal
Credit: @nlhoahiep

A lattice in `ℝ³` is `G = g ℤ³` with `g` invertible. A fundamental domain of `G` is a measurable set `D` whose
translates `D + v`, `v ∈ G`, cover `ℝ³` up to measure zero and overlap only in measure zero. `Per(D)` is its perimeter
as a set of finite perimeter (`+∞` if it has none), and `p(G)` the infimum of `Per(D)` over fundamental domains `D`.
Let `G_bcc = {λ (a, b, c) : a, b, c all even or all odd}`, `λ = 4^(-1/3)`. Question: is `p(G) ≥ p(G_bcc)` for every
lattice `G` with `|det g| = 1`?

Formalisation: fundamental domains are `IsAddFundamentalDomain` for Lebesgue measure. The perimeter is De Giorgi's.
`G_bcc` is spanned by `λ (1,1,1)`, `λ (1,1,-1)`, `λ (1,-1,1)`: these lie in it and the determinant of the three integer
vectors is `-4`, the covolume of `{a, b, c all even or all odd}`, so they generate it.
-/

namespace OMA.S_one_cell_foam_body_centred_cubic_optimal

open MeasureTheory
open scoped ENNReal

/-- `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The lattice `g ℤ³`, `g` having columns `b 0, b 1, b 2`. -/
def lattice (b : Fin 3 → E3) : Submodule ℤ E3 :=
  Submodule.span ℤ (Set.range b)

/-- `det g`. -/
noncomputable def det (b : Fin 3 → E3) : ℝ :=
  (Matrix.of fun i j : Fin 3 => b j i).det

/-- The divergence of a vector field. -/
noncomputable def divergence (φ : E3 → E3) (x : E3) : ℝ :=
  ∑ k, (fderiv ℝ φ x (EuclideanSpace.single k 1)) k

/-- The perimeter of `D` (De Giorgi): the supremum of `∫_D div φ` over compactly supported `C¹` vector fields with
`|φ| ≤ 1`; it is `∞` when `D` has no finite perimeter. -/
noncomputable def perimeter (D : Set E3) : ℝ≥0∞ :=
  ⨆ (φ : E3 → E3) (_ : ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, ‖φ x‖ ≤ 1),
    ENNReal.ofReal (∫ x in D, divergence φ x)

/-- `p(G)`: the least perimeter of a fundamental domain. -/
noncomputable def leastArea (b : Fin 3 → E3) : ℝ≥0∞ :=
  ⨅ (D : Set E3) (_ : IsAddFundamentalDomain (lattice b) D volume), perimeter D

/-- `λ = 4^(-1/3)`. -/
noncomputable def scale : ℝ := (4 : ℝ) ^ (-(1 / 3 : ℝ))

/-- The basis `λ (1,1,1)`, `λ (1,1,-1)`, `λ (1,-1,1)` of `G_bcc`. -/
noncomputable def bcc : Fin 3 → E3 :=
  ![!₂[scale, scale, scale], !₂[scale, scale, -scale], !₂[scale, -scale, scale]]

/-- Among unimodular lattices, bcc has the least-area fundamental domains. -/
theorem main : ∀ b : Fin 3 → E3, |det b| = 1 → leastArea bcc ≤ leastArea b := by
  sorry

end OMA.S_one_cell_foam_body_centred_cubic_optimal
