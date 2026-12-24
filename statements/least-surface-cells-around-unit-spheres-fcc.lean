import Mathlib

/-!
# Is the face-centred cubic lattice best for least-area cells around touching unit spheres?

Source: Cesaroni and Novaga (2024)
Problem page: https://lefttosolve.com/chemistry/p/least-surface-cells-around-unit-spheres-fcc
Credit: @nlhoahiep

A lattice in `ℝ³` is `G = g ℤ³` with `g` invertible. A fundamental domain of `G` is a measurable set `D` whose
translates `D + v`, `v ∈ G`, cover `ℝ³` up to measure zero and overlap only in measure zero. `Per(D)` is its perimeter
as a set of finite perimeter (`+∞` if it has none). Let `𝒢` be the lattices whose shortest nonzero vector has length
exactly 2. For `G ∈ 𝒢` let `q(G)` be the infimum of `Per(D)` over fundamental domains `D` of `G` containing a ball of
radius 1 up to measure zero, and `G_fcc = {√2 (a, b, c) : a + b + c even}`. Question: is `q(G) ≥ q(G_fcc)` for every
`G ∈ 𝒢`?

Formalisation: fundamental domains are `IsAddFundamentalDomain` for Lebesgue measure (null-measurable sets, almost
everywhere covering, almost everywhere disjoint translates). The perimeter is De Giorgi's. `G_fcc` is spanned by
`√2 (1,1,0)`, `√2 (1,0,1)`, `√2 (0,1,1)`, which generate the vectors `√2 (a, b, c)` with `a + b + c` even.
-/

namespace OMA.S_least_surface_cells_around_unit_spheres_fcc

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

/-- `q(G)`: the least perimeter of a fundamental domain containing a unit ball up to measure zero. -/
noncomputable def leastArea (b : Fin 3 → E3) : ℝ≥0∞ :=
  ⨅ (D : Set E3) (_ : IsAddFundamentalDomain (lattice b) D volume ∧
      ∃ c : E3, volume (Metric.ball c 1 \ D) = 0), perimeter D

/-- The basis `√2 (1,1,0)`, `√2 (1,0,1)`, `√2 (0,1,1)` of `G_fcc`. -/
noncomputable def fcc : Fin 3 → E3 :=
  ![!₂[Real.sqrt 2, Real.sqrt 2, 0], !₂[Real.sqrt 2, 0, Real.sqrt 2], !₂[0, Real.sqrt 2, Real.sqrt 2]]

/-- Among lattices with shortest vector 2, fcc has the least-area cells containing a unit ball. -/
theorem main : ∀ b : Fin 3 → E3, det b ≠ 0 →
    (∀ v ∈ lattice b, v ≠ 0 → 2 ≤ ‖v‖) → (∃ v ∈ lattice b, ‖v‖ = 2) →
    leastArea fcc ≤ leastArea b := by
  sorry

end OMA.S_least_surface_cells_around_unit_spheres_fcc
