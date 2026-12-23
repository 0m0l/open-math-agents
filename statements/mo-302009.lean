import Mathlib

/-!
# Local isoclines of quadratic planar vector fields

Source: https://mathoverflow.net/questions/302009

On the complement of the curve (yP-xQ=0), use the orthonormal frame
(((x^2+y^2)/(yP-xQ))X, W), where (X=(P,Q)) is quadratic and (W) is a
smooth nowhere-zero radial field. A local isocline through a point is a
geodesic segment through that point that meets the orbit foliation
transversely at a fixed angle. The conclusions are that some such foliation
has a local isocline through every point, that this is not true for every
choice of field and metric, and that one can choose a radial field giving
failure at every point. In fact the two examples use the same quadratic
field. The domain is required to be nonempty for both examples.

Quadratic components have degree exactly two and vanish at the origin, as
in the linked definition in https://mathoverflow.net/questions/277495.
-/

namespace OMA.S_mo_302009

abbrev Plane := ℝ × ℝ

/-- A quadratic polynomial in two variables with zero constant term. -/
structure Quadratic where
  x : ℝ
  y : ℝ
  xx : ℝ
  xy : ℝ
  yy : ℝ
  degree_two : xx ≠ 0 ∨ xy ≠ 0 ∨ yy ≠ 0

def Quadratic.eval (p : Quadratic) (z : Plane) : ℝ :=
  p.x * z.1 + p.y * z.2 + p.xx * z.1 ^ 2 + p.xy * z.1 * z.2 + p.yy * z.2 ^ 2

def denominator (p q : Quadratic) (z : Plane) : ℝ :=
  z.2 * p.eval z - z.1 * q.eval z

def domain (p q : Quadratic) : Set Plane := {z | denominator p q z ≠ 0}

noncomputable def leafField (p q : Quadratic) (z : Plane) : Plane :=
  ((z.1 ^ 2 + z.2 ^ 2) / denominator p q z) • (p.eval z, q.eval z)

def radialField (w : Plane → ℝ) (z : Plane) : Plane := w z • z

def admissible (p q : Quadratic) (w : Plane → ℝ) : Prop :=
  ContDiffOn ℝ ⊤ w (domain p q) ∧ ∀ z ∈ domain p q, w z ≠ 0

def determinant (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

noncomputable def bracket (E W : Plane → Plane) (z : Plane) : Plane :=
  deriv (fun t : ℝ => W (z + t • E z)) 0 - deriv (fun t : ℝ => E (z + t • W z)) 0

/--
The reduced geodesic equation in an orthonormal frame (E,W).
If ([E,W]=pE+qW), the Koszul formula gives
`∇_T T = (ap+bq)(bE-aW)` for constant frame components (T=aE+bW).
Transversality gives `b ≠ 0`. For an affinely parametrized geodesic the speed
is constant, so constant angle with the leaf direction (E) is equivalent
locally to constant frame components. This also holds for an unoriented angle,
by continuity on an interval and transversality.
-/
noncomputable def connection (E W : Plane → Plane) (z : Plane) (a b : ℝ) : ℝ :=
  (a * determinant (bracket E W z) (W z) + b * determinant (E z) (bracket E W z)) /
    determinant (E z) (W z)

def IsoclineThrough (p q : Quadratic) (w : Plane → ℝ) (z : Plane) : Prop :=
  ∃ (ε : ℝ) (γ : ℝ → Plane) (a b : ℝ),
    0 < ε ∧ γ 0 = z ∧ b ≠ 0 ∧
      ∀ t ∈ Set.Ioo (-ε) ε,
        γ t ∈ domain p q ∧
        HasDerivAt γ (a • leafField p q (γ t) + b • radialField w (γ t)) t ∧
        connection (leafField p q) (radialField w) (γ t) a b = 0

theorem main :
    ∃ p q : Quadratic, (domain p q).Nonempty ∧
      (∃ w : Plane → ℝ, admissible p q w ∧ ∀ z ∈ domain p q, IsoclineThrough p q w z) ∧
      (∃ w : Plane → ℝ, admissible p q w ∧ ∀ z ∈ domain p q, ¬ IsoclineThrough p q w z) := by
  sorry

end OMA.S_mo_302009
