import Mathlib

namespace OMA.S_mo_293892

open scoped ContDiff RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- An embedded smooth surface is locally the zero set of a regular
smooth real-valued function. -/
def SmoothSurface (S : Set Space) : Prop :=
  ∀ x ∈ S, ∃ (U : Set Space) (f : Space → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
    fderiv ℝ f x ≠ 0 ∧ ∀ y ∈ U, y ∈ S ↔ f y = 0

/-- Reflection across the affine hyperplane through a with normal v.
When restricted to a two-dimensional section plane containing a and
parallel to v, this is reflection in a line in that section plane. -/
noncomputable def reflect (a v x : Space) : Space :=
  x - (2 * ⟪x - a, v⟫ / ⟪v, v⟫) • v

def HasSectionSymmetry (S : Set Space) : Prop :=
  ∀ (p n : Space), n ≠ 0 →
    ∃ a v : Space, ⟪a - p, n⟫ = 0 ∧ v ≠ 0 ∧ ⟪v, n⟫ = 0 ∧
      ∀ x : Space, ⟪x - p, n⟫ = 0 → (x ∈ S ↔ reflect a v x ∈ S)

/-- A connected quadric may be a single sheet of a quadratic zero set. -/
def IsQuadric (S : Set Space) : Prop :=
  ∃ (q : MvPolynomial (Fin 3) ℝ) (a : Space), q.totalDegree = 2 ∧
    let zeroSet := {x : Space | MvPolynomial.eval (fun i => x i) q = 0}
    a ∈ zeroSet ∧ S = connectedComponentIn zeroSet a

/-- Membership is constant on each circle around the axis through a
in direction v, since height and distance to a determine its radius. -/
def IsSurfaceOfRevolution (S : Set Space) : Prop :=
  ∃ a v : Space, v ≠ 0 ∧
    ∀ x y : Space, ⟪x - a, v⟫ = ⟪y - a, v⟫ →
      ‖x - a‖ = ‖y - a‖ → (x ∈ S ↔ y ∈ S)

/-- The closed, smooth, connected surface formulation of the axially symmetric
sections conjecture from https://mathoverflow.net/questions/293892. -/
theorem main : ∀ S : Set Space, IsClosed S → IsConnected S → SmoothSurface S →
    HasSectionSymmetry S → IsQuadric S ∨ IsSurfaceOfRevolution S := by
  sorry

end OMA.S_mo_293892
