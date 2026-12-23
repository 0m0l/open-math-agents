import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Information retained by sums of Steiner circumellipse equations

Source: https://mathoverflow.net/questions/514424/interpreting-sums-of-steiner-ellipses

This answers the explicit question about what can be recovered from the sum.
Each equation has a positive-definite quadratic part and value −1 at its centroid.
Both directions of equality of aggregate data are established. A regular hexagon
certifies nonuniqueness even when the vertices are known: two distinct Delaunay
triangulations have the same normalized sum and the same enclosing level ellipse.
The empty circumdisk convention allows sample points on its boundary.
-/

namespace MO514424
open scoped BigOperators

abbrev P := ℝ × ℝ

noncomputable def orient (a b c : P) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

noncomputable def bary (t : Fin 3 → P) (p : P) : Fin 3 → ℝ :=
  ![orient (t 1) (t 2) p / orient (t 0) (t 1) (t 2),
    orient (t 2) (t 0) p / orient (t 0) (t 1) (t 2),
    orient (t 0) (t 1) p / orient (t 0) (t 1) (t 2)]

noncomputable def steiner (t : Fin 3 → P) (p : P) : ℝ :=
  (3 / 2) * ((bary t p 0)^2 + (bary t p 1)^2 + (bary t p 2)^2 - 1)

noncomputable def centroid (t : Fin 3 → P) : P :=
  (((t 0).1 + (t 1).1 + (t 2).1) / 3, ((t 0).2 + (t 1).2 + (t 2).2) / 3)

/-- Symmetric quadratic polynomials centered at the origin. -/
noncomputable def quad (a b c : ℝ) (v : P) : ℝ :=
  a * v.1^2 + b * v.1*v.2 + c * v.2^2

/-- An implicit equation with minimum value −1 normalized at the prescribed center,
presenting an ellipse by positive definiteness of its quadratic part. -/
def CenteredEllipseEquation (o : P) (f : P → ℝ) : Prop :=
  ∃ a b c, (∀ v : P, v ≠ (0, 0) → 0 < quad a b c v) ∧
    ∀ p : P, f p = quad a b c (p.1 - o.1, p.2 - o.2) - 1

/-- Six scalar quantities giving the sum's aggregate quadratic form, linear part,
and the value at the origin. The mixed term and the linear terms use a factor of two. -/
structure Moments where
  xx : ℝ
  xy : ℝ
  yy : ℝ
  x : ℝ
  y : ℝ
  constant : ℝ

def Moments.eval (m : Moments) (p : P) : ℝ :=
  m.xx * p.1 ^ 2 + 2 * m.xy * p.1 * p.2 + m.yy * p.2 ^ 2 +
    2 * m.x * p.1 + 2 * m.y * p.2 + m.constant

/-- Three coefficients of a barycentric coordinate function. -/
noncomputable def intercept (t : Fin 3 → P) (i : Fin 3) : ℝ :=
  bary t (0, 0) i

noncomputable def gradientX (t : Fin 3 → P) (i : Fin 3) : ℝ :=
  bary t (1, 0) i - intercept t i

noncomputable def gradientY (t : Fin 3 → P) (i : Fin 3) : ℝ :=
  bary t (0, 1) i - intercept t i

/-- The moment data computed directly from all the triangle vertices. -/
noncomputable def moments {ι : Type*} (faces : Finset ι) (tris : ι → Fin 3 → P) : Moments where
  xx := ∑ j ∈ faces, ∑ i : Fin 3, gradientX (tris j) i ^ 2
  xy := ∑ j ∈ faces, ∑ i : Fin 3, gradientX (tris j) i * gradientY (tris j) i
  yy := ∑ j ∈ faces, ∑ i : Fin 3, gradientY (tris j) i ^ 2
  x := ∑ j ∈ faces, ∑ i : Fin 3, gradientX (tris j) i * intercept (tris j) i
  y := ∑ j ∈ faces, ∑ i : Fin 3, gradientY (tris j) i * intercept (tris j) i
  constant := ∑ j ∈ faces, ((∑ i : Fin 3, intercept (tris j) i ^ 2) - 1)

/-- Addition of the normalized defining equations, retaining their scale. -/
noncomputable def sumSteiner {ι : Type*} (faces : Finset ι) (tris : ι → Fin 3 → P)
    (p : P) : ℝ :=
  ∑ j ∈ faces, steiner (tris j) p

end MO514424

namespace MO514424Hex
open Set

abbrev Point := ℝ × ℝ

/-- A planar triangulation of its exact vertex set with empty open circumdisks. -/
structure IsDelaunay (ps : Set Point) (ts : Fin 4 → Fin 3 → Point) : Prop where
  vertices_eq : (⋃ i, range (ts i)) = ps
  cover : (⋃ i, convexHull ℝ (range (ts i))) = convexHull ℝ ps
  commonFace : ∀ i j, i ≠ j → convexHull ℝ (range (ts i)) ∩ convexHull ℝ (range (ts j)) =
    convexHull ℝ (range (ts i) ∩ range (ts j))
  noncollinear : ∀ i, ((ts i 1).1 - (ts i 0).1) * ((ts i 2).2 - (ts i 0).2) -
    ((ts i 1).2 - (ts i 0).2) * ((ts i 2).1 - (ts i 0).1) ≠ 0
  emptyDisk : ∀ i, ∃ (c : Point) (r : ℝ), 0 < r ∧
    (∀ j, ((ts i j).1 - c.1)^2 + ((ts i j).2 - c.2)^2 = r^2) ∧
    (∀ p ∈ ps, r^2 ≤ (p.1 - c.1)^2 + (p.2 - c.2)^2)

end MO514424Hex

namespace OMA.S_mo_514424

open MO514424 MO514424Hex
open Set

theorem main :
    (∀ (T : Fin 3 → P), orient (T 0) (T 1) (T 2) ≠ 0 →
      CenteredEllipseEquation (centroid T) (steiner T) ∧
      (∀ i, steiner T (T i) = 0) ∧
      (∀ f, CenteredEllipseEquation (centroid T) f → (∀ i, f (T i) = 0) →
        f = steiner T)) ∧
    (∀ (m n : ℕ) (T : Fin m → Fin 3 → P) (U : Fin n → Fin 3 → P),
      (∀ p, sumSteiner Finset.univ T p = sumSteiner Finset.univ U p) ↔
        moments Finset.univ T = moments Finset.univ U) ∧
    (∃ (vs : Fin 6 → P) (T U : Fin 4 → Fin 3 → P),
      Function.Injective vs ∧ IsDelaunay (range vs) T ∧ IsDelaunay (range vs) U ∧
      range (fun i => range (T i)) ≠ range (fun i => range (U i)) ∧
      (∀ p, sumSteiner Finset.univ T p = 16 * (p.1 ^ 2 + p.2 ^ 2) + 8 ∧
        sumSteiner Finset.univ T p = sumSteiner Finset.univ U p) ∧
      (∀ r : ℝ, (∀ i, sumSteiner Finset.univ T (vs i) ≤ r) ↔ 24 ≤ r)) := by
  sorry

end OMA.S_mo_514424
