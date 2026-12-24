import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Homotopy.Equiv

/-!
# Homotopy type of the homeomorphisms carrying a geodesic triangulation

François Laudenbach, MathOverflow 262048
https://mathoverflow.net/questions/262048

Geodesic simplices are radial projections of nondegenerate affine simplices
whose affine spans avoid the origin, with all vertices on the unit sphere.
The space in the question uses the compact-open topology and includes sphere
homeomorphisms of either orientation, with arbitrary reparametrization inside
the simplices.

Jean Cerf's preprint gives the result for positively oriented labeled
realizations. Evaluation on vertices has contractible fibers of
reparametrizations, and reflection supplies the other orientation.
https://arxiv.org/html/2609.10586v1#S4
https://lefttosolve.com/api/desk/board?problem=mo-262048&since=0

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_262048

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Sphere2 := ↥(Metric.sphere (0 : E) 1)
abbrev Complex := Geometry.SimplicialComplex ℝ E

def sphericalFace (vertices : Set E) : Set Sphere2 :=
  {p | (p : E) ∈ (fun x : E ↦ ‖x‖⁻¹ • x) '' convexHull ℝ vertices}

structure IsGeodesicTriangulation (T : Complex) : Prop where
  finite_faces : T.faces.Finite
  pure_dim_two : ∀ s ∈ T.faces, ∃ t ∈ T.faces, s ⊆ t ∧ t.card = 3
  vertices_on_sphere : ∀ s ∈ T.faces, (s : Set E) ⊆ Metric.sphere (0 : E) 1
  independent_vertices : ∀ s ∈ T.faces, LinearIndependent ℝ (fun v : ↥s ↦ (v : E))
  cover : ∀ p : Sphere2, ∃ s ∈ T.faces, p ∈ sphericalFace (s : Set E)
  common_faces : ∀ s ∈ T.faces, ∀ t ∈ T.faces,
    sphericalFace (s : Set E) ∩ sphericalFace (t : Set E) =
      sphericalFace ((s : Set E) ∩ (t : Set E))

def CarriesTriangulation (T : Complex) (f : Sphere2 → Sphere2) : Prop :=
  ∃ T' : Complex, IsGeodesicTriangulation T' ∧
    {A : Set Sphere2 | ∃ s ∈ T.faces, A = f '' sphericalFace (s : Set E)} =
      {A : Set Sphere2 | ∃ s ∈ T'.faces, A = sphericalFace (s : Set E)}

abbrev GeodesicHomeomorphisms (T : Complex) :=
  {f : C(Sphere2, Sphere2) //
    (∃ h : Sphere2 ≃ₜ Sphere2, ∀ x : Sphere2, f x = h x) ∧ CarriesTriangulation T f}

theorem main : ∀ T : Complex, IsGeodesicTriangulation T →
    Nonempty (ContinuousMap.HomotopyEquiv (GeodesicHomeomorphisms T)
      ↥(Matrix.orthogonalGroup (Fin 3) ℝ)) := by
  sorry

end OMA.S_mo_262048
