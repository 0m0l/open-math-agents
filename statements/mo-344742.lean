import Mathlib

/-!
# Explicit immersions of low-dimensional real projective spaces

Source: https://mathoverflow.net/questions/344742/immersions-of-low-dimensional-projective-spaces

The question asks for an explicit immersion of real projective 3-space into Euclidean 4-space
and an explicit immersion of real projective 4-space into low-dimensional Euclidean space.
We give specific polynomial formulas on the unit-sphere double covers. The second target is
Euclidean 8-space, since the question does not specify a target dimension for that part.

Real projective n-space is the unit sphere in ℝ^(n+1) modulo the antipodal identification.
The quotient projection is a local diffeomorphism. We use the equivalent covering-space
criterion: a smooth even map on the ambient space induces an immersion on the quotient if
its differential has zero kernel on the tangent hyperplane at every point of the unit sphere.
-/

namespace OMA.S_mo_344742

open scoped ContDiff

abbrev E (d : ℕ) := Fin d → ℝ

def dot {d : ℕ} (x y : E d) : ℝ := ∑ i, x i * y i

def IsCoverImmersion {n m : ℕ} (f : E (n + 1) → E m) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ x, f (-x) = f x) ∧
    ∀ x v, dot x x = 1 → dot x v = 0 →
      deriv (fun t : ℝ => f (x + t • v)) 0 = 0 → v = 0

/-- The first column of the rotation associated to the unit quaternion q. -/
def firstColumn (q : E 4) : E 3 :=
  ![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2,
    2 * (q 1 * q 2 + q 0 * q 3), 2 * (q 1 * q 3 - q 0 * q 2)]

/-- The second column of the rotation associated to the unit quaternion q. -/
def secondColumn (q : E 4) : E 3 :=
  ![2 * (q 1 * q 2 - q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2,
    2 * (q 2 * q 3 + q 0 * q 1)]

/-- For the Whitney sphere W(p) = (p₀,p₁,p₂p₀,p₂p₁), move in the normal direction
obtained by applying the complex structure to dW(p)v. Here p and v are the rotation columns. -/
noncomputable def immersion3 (q : E 4) : E 4 :=
  let p := firstColumn q
  let v := secondColumn q
  ![p 0 - (p 2 * v 0 + p 0 * v 2) / 100,
    p 1 - (p 2 * v 1 + p 1 * v 2) / 100,
    p 2 * p 0 + v 0 / 100, p 2 * p 1 + v 1 / 100]

/-- Identify ℝ⁵ with ℝ × ℂ × ℂ. Square the polynomial t + zX + wX²
and retain its four nonconstant complex coefficients in real coordinates. -/
def immersion4 (x : E 5) : E 8 :=
  let t := x 0
  let a := x 1
  let b := x 2
  let c := x 3
  let d := x 4
  ![2 * t * a, 2 * t * b, a ^ 2 - b ^ 2 + 2 * t * c, 2 * a * b + 2 * t * d,
    2 * (a * c - b * d), 2 * (a * d + b * c), c ^ 2 - d ^ 2, 2 * c * d]

theorem main : IsCoverImmersion (n := 3) immersion3 ∧ IsCoverImmersion (n := 4) immersion4 := by
  sorry

end OMA.S_mo_344742
