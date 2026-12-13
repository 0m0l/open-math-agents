import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cut on hypersurfaces and angular defects

Source: https://mathoverflow.net/questions/310934
Credit: @yuanli19960805

As for a spherical triangle, choose the side of each central hyperplane
that bounds the desired region. Use the pairwise angles of the inward unit
normals, i.e. supplements of the interior dihedral angles. Taking the acute
angle of unoriented planes would lose the information about the chosen sides.

For n cuts on S^(n−1), including the five cuts on S⁴ in the question, the
formula is n times a Euclidean unit-ball integral. Its indicator tests n
explicit linear inequalities whose coefficients are the positive square
root of the cosine matrix. It requires no independence or general position.
For any finite number of cuts the angle data still determine the volume.

For the higher-dimensional Descartes theorem we take a convex polytope,
specified by the finite nonempty set of vertices of its convex hull. Its
exterior angular defect at v is the area on the unit sphere of directions
in which v is a support point. A linear functional attains its maximum on
a convex hull at a generating point. Thus the definition uses only the
vertices, and the result also allows redundant points in the finite set.
-/

namespace OMA.S_mo_310934

open MeasureTheory Metric Set
open scoped InnerProductSpace MatrixOrder ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Sky (n : ℕ) := ↥(sphere (0 : Space n) 1)

variable {n m : ℕ}

noncomputable def area (n : ℕ) : Measure (Sky n) :=
  (volume : Measure (Space n)).toSphere

noncomputable def angles (u : Fin m → Space n) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => Real.arccos ⟪u i, u j⟫_ℝ

def cut (u : Fin m → Space n) : Set (Sky n) :=
  {x | ∀ i, 0 ≤ ⟪u i, (x : Space n)⟫_ℝ}

noncomputable def formula (θ : Matrix (Fin n) (Fin n) ℝ) : ℝ≥0∞ :=
  let A := CFC.sqrt (θ.map Real.cos)
  n * volume {x : Space n | ‖x‖ < 1 ∧ ∀ i, 0 ≤ ∑ j, A j i * x j}

noncomputable def defect (V : Finset (Space n)) (v : Space n) : ℝ≥0∞ :=
  area n {x | ∀ w ∈ V, ⟪w, (x : Space n)⟫_ℝ ≤ ⟪v, (x : Space n)⟫_ℝ}

theorem main :
    (∀ n : ℕ, 0 < n → ∀ u : Fin n → Space n, (∀ i, ‖u i‖ = 1) →
      area n (cut u) = formula (angles u)) ∧
    (∀ n m : ℕ, 0 < n → ∀ u v : Fin m → Space n,
      (∀ i, ‖u i‖ = 1) → (∀ i, ‖v i‖ = 1) → angles u = angles v →
      area n (cut u) = area n (cut v)) ∧
    (∀ n : ℕ, 0 < n → ∀ V : Finset (Space n), V.Nonempty →
      ∑ v ∈ V, defect V v = area n univ) := by
  sorry

end OMA.S_mo_310934
