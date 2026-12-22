import Mathlib

/-!
# Cassels' algorithm and the divided cell algorithm

Source: https://mathoverflow.net/questions/23252

Clarkson's Algorithm 5.1 advances a pair of integers for the error
`Q * α - P - β`. Its continued fractions depend on `α`, and its
inhomogeneous updates also use `β`. Delone's algorithm advances a
fundamental lattice parallelogram with one vertex in each quadrant of two
affine axes. Its successor step uses the second affine form, even when
the first error form is fixed.

The theorem exhibits this difference on a common integer lattice. The
initial square is strictly divided for two distinct choices of the other
axis. Formula (10) gives different strictly divided successors for these
choices. One successor vertex has positive denominator and strictly
larger Cassels error than a point of smaller positive denominator.

References:
* V. Clarkson, *Approximation of Linear Forms by Lattice Points*,
  Algorithm 5.1, lines 2–16, https://staff.itee.uq.edu.au/vaughan/Publications/thesis.pdf
* R. Bumby and M. Flahive, *The divided cell algorithm and the inhomogeneous
  Lagrange and Markoff spectra*, Sections 5–7, https://arxiv.org/abs/0710.0677
-/

namespace OMA.S_mo_23252

noncomputable section

/-- Integer coordinates in the order `(Q, P)`. -/
abbrev LatticePoint := ℤ × ℤ

structure Cell where
  base : LatticePoint
  right : LatticePoint
  up : LatticePoint

def translate (p v : LatticePoint) : LatticePoint := (p.1 + v.1, p.2 + v.2)

def Cell.hasVertex (cell : Cell) (p : LatticePoint) : Prop :=
  p = cell.base ∨ p = translate cell.base cell.right ∨
    p = translate cell.base cell.up ∨ p = translate (translate cell.base cell.right) cell.up

/-- A unimodular parallelogram whose ordered vertices are strictly in the four quadrants. -/
def IsDivided (ξ η : LatticePoint → ℝ) (cell : Cell) : Prop :=
  let sw := cell.base
  let se := translate sw cell.right
  let nw := translate sw cell.up
  let ne := translate se cell.up
  |cell.right.1 * cell.up.2 - cell.right.2 * cell.up.1| = 1 ∧
    ξ sw < 0 ∧ η sw < 0 ∧ 0 < ξ se ∧ η se < 0 ∧
    ξ nw < 0 ∧ 0 < η nw ∧ 0 < ξ ne ∧ 0 < η ne

def initialCell : Cell := ⟨(1, 0), (1, 0), (0, 1)⟩

def horizontalCoordinate (b : ℝ) (p : LatticePoint) : ℝ :=
  (p.1 : ℝ) + b * (p.2 : ℝ) - 3 / 2

def verticalCoordinate (α β : ℝ) (p : LatticePoint) : ℝ :=
  (p.2 : ℝ) - α * (p.1 : ℝ) + β

/-- The `b₀ > 0` step of formula (10) on `initialCell`. Its left and right
sides meet `ξ = 0` between consecutive lattice points at heights `h` and
`h + 1`, and `-k` and `1 - k`, respectively, for strict crossings. -/
def dividedSuccessor (b : ℝ) : Cell :=
  let h := ⌊(1 / 2 : ℝ) / b⌋
  let k := h + 1
  ⟨(2, -k), (0, 1), (-1, h + k)⟩

/-- The initial pair produced by the first loop iteration of Algorithm 5.1. -/
def casselsFirst (α β : ℝ) : LatticePoint := (1, ⌊α - β⌋)

/-- The pair produced by the next iteration when the first iteration has
nonzero homogeneous and inhomogeneous remainders. At this step `Q₀ = q₀ = 1`,
so Algorithm 5.1 takes its floor-update branch. -/
def casselsSecond (α β : ℝ) : LatticePoint :=
  let p := ⌊α⌋
  let P := (casselsFirst α β).2
  let η := α - (p : ℝ)
  let ζ := α - (P : ℝ) - β
  let b := ⌊(1 - ζ) / η⌋
  (1 + b, P + 1 + b * p)

def approximationError (α β : ℝ) (p : LatticePoint) : ℝ :=
  |verticalCoordinate α β p|

/-- The algorithms have different successor data on a common nondegenerate
input. The same Cassels data yield the same updates, while the divided cell
step distinguishes two choices of the other axis. -/
theorem main :
    let α := Real.sqrt 2 - 1
    let β : ℝ := 1 / 8
    let b₁ := Real.sqrt 2 / 5
    let b₂ := Real.sqrt 2 / 8
    let η := verticalCoordinate α β
    let point : LatticePoint := (2, -1)
    0 < α ∧ α < 1 ∧ 0 < β ∧ β < α ∧ 0 < b₁ ∧ 0 < b₂ ∧
      IsDivided (horizontalCoordinate b₁) η initialCell ∧
      IsDivided (horizontalCoordinate b₂) η initialCell ∧
      IsDivided (horizontalCoordinate b₁) η (dividedSuccessor b₁) ∧
      IsDivided (horizontalCoordinate b₂) η (dividedSuccessor b₂) ∧
      (dividedSuccessor b₁).hasVertex point ∧
      ¬ (dividedSuccessor b₂).hasVertex point ∧
      casselsFirst α β = (1, 0) ∧ casselsSecond α β = (2, 1) ∧
      approximationError α β (casselsFirst α β) < approximationError α β point := by
  sorry

end

end OMA.S_mo_23252
