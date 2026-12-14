import Mathlib

open Polynomial
open scoped BigOperators

namespace OMA.S_mo_71813

noncomputable section

/-- Cubic coefficients in ascending order in the local coordinate s in [-1,1]. -/
abbrev CubicBasis := Fin 2 → Fin 4 → Fin 4 → ℚ

/-- The order is the interior value, followed by the three physical derivatives. -/
def hermite : CubicBasis :=
  ![![![(1 / 2), (3 / 4), 0, (-1 / 4)],
  ![(1 / 16), (-1 / 16), (-1 / 16), (1 / 16)],
  ![(-1 / 16), (-1 / 16), (1 / 16), (1 / 16)],
  ![0, 0, 0, 0]],
  ![![(1 / 2), (-3 / 4), 0, (1 / 4)],
  ![0, 0, 0, 0],
  ![(1 / 16), (-1 / 16), (-1 / 16), (1 / 16)],
  ![(-1 / 16), (-1 / 16), (1 / 16), (1 / 16)]]]

/-- The four interior cubic B-splines for knots 0,0,0,0,1/2,1/2,1,1,1,1. -/
def bspline : CubicBasis :=
  ![![![(3 / 8), (-3 / 8), (-3 / 8), (3 / 8)],
  ![(7 / 16), (9 / 16), (-3 / 16), (-5 / 16)],
  ![(1 / 16), (3 / 16), (3 / 16), (1 / 16)],
  ![0, 0, 0, 0]],
  ![![0, 0, 0, 0],
  ![(1 / 16), (-3 / 16), (3 / 16), (-1 / 16)],
  ![(7 / 16), (-9 / 16), (-3 / 16), (5 / 16)],
  ![(3 / 8), (3 / 8), (-3 / 8), (-3 / 8)]]]

def cubic (c : Fin 4 → ℚ) : ℝ[X] :=
  C (c 0 : ℝ) + C (c 1 : ℝ) * X + C (c 2 : ℝ) * X ^ 2 + C (c 3 : ℝ) * X ^ 3

def localDiffusion (s : ℝ) : ℝ := 1 + 100 * s ^ 6

/-- Physical diffusion on the mesh with nodes 0, 1/2, 1. -/
def diffusion (x : ℝ) : ℝ :=
  if x < 1 / 2 then localDiffusion (4 * x - 1) else localDiffusion (4 * x - 3)

/-- Stiffness for b = 0, after the affine change of variable on each element.
The derivative in the physical coordinate is four times the local derivative. -/
def stiffness (basis : CubicBasis) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ∑ e : Fin 2, ∫ s in (-1 : ℝ)..1,
    4 * (localDiffusion s * (cubic (basis e i)).derivative.eval s *
      (cubic (basis e j)).derivative.eval s)

def rowSum (A : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) : ℝ :=
  ∑ j : Fin 4, |A i j|

def normInf (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  max (rowSum A 0) (max (rowSum A 1) (max (rowSum A 2) (rowSum A 3)))

def conditionInf (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  normInf A * normInf A⁻¹

/-- The reported conditioning order reverses on this mesh and positive diffusion. -/
theorem main :
    (∀ x : ℝ, 1 ≤ diffusion x) ∧
    (stiffness hermite).det ≠ 0 ∧ (stiffness bspline).det ≠ 0 ∧
    conditionInf (stiffness hermite) < conditionInf (stiffness bspline) := by
  sorry

end

end OMA.S_mo_71813
