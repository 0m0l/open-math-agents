import Mathlib

/-!
Source: https://mathoverflow.net/questions/352243

The question asks what the piecewise linear approximation of a singular filling
means and whether the original union of singular simplex images is triangulable.
The vertex interpolation described in the first answer gives the following
quantitative statement. Choose the mesh bound on the compact domain before
choosing a triangulation. On any finite mesh of simplices in that domain with
this mesh bound, extend the vertex values affinely in barycentric coordinates.
Shared faces use the same vertex values. The approximating image is the union
of the convex hulls of the images of the vertices of each simplex. The
straight-line deformation is continuous, stays in the open target set, and
fixes points where the map already equals its affine interpolant.

The underlying singular image need not be a finite polyhedron. This can already
fail for the image of one singular 1-simplex that fills an oriented two-point
0-manifold in the open radius-two neighborhood of its endpoints in the real
plane with the sup norm. The signed boundary of this simplex is its final
endpoint minus its initial endpoint. This addresses the approximation and image
questions rather than the full systolic inequality.
-/

namespace OMA.S_mo_352243

open Set

/-- The simplex spanned by the coordinate vertices indexed by `s`. -/
def simplexOn {m : ℕ} (s : Finset (Fin m)) : Set (Fin m → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin m) ∧ ∀ i ∉ s, x i = 0}

/-- The affine interpolation of vertex data, in barycentric coordinates. -/
noncomputable def interpolate {m : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    (v : Fin m → E) (x : Fin m → ℝ) : E :=
  ∑ i : Fin m, x i • v i

/-- The straight-line deformation from the original map to the interpolant. -/
noncomputable def deform {m d : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    (f : (Fin d → ℝ) → E) (v : Fin m → (Fin d → ℝ)) (p : ℝ × (Fin m → ℝ)) : E :=
  (1 - p.1) • f (interpolate v p.2) + p.1 • interpolate (f ∘ v) p.2

/-- Finite triangulability with the subspace topology. -/
def IsFinitePolyhedron (S : Set (ℝ × ℝ)) : Prop :=
  ∃ (m : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)),
    K.faces.Finite ∧ Nonempty (S ≃ₜ K.space)

theorem main :
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {d : ℕ} (D : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → E)
      (U : Set E) (ε : ℝ), IsCompact D → IsOpen U → 0 < ε →
      ContinuousOn f D → MapsTo f D U →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ {m : ℕ} (v : Fin m → (Fin d → ℝ)) (F : Finset (Finset (Fin m))),
        let S := ⋃ s ∈ F, simplexOn s
        MapsTo (interpolate v) S D →
        (∀ s ∈ F, ∀ x ∈ simplexOn s, ∀ i ∈ s, dist (v i) (interpolate v x) < δ) →
        Continuous (interpolate (f ∘ v)) ∧
        (interpolate (f ∘ v) '' S =
          ⋃ s ∈ F, convexHull ℝ ((f ∘ v) '' (s : Set (Fin m)))) ∧
        ContinuousOn (deform f v) (Icc (0 : ℝ) 1 ×ˢ S) ∧
        (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ S,
          dist (deform f v p) (f (interpolate v p.2)) < ε ∧ deform f v p ∈ U) ∧
        (∀ x, f (interpolate v x) = interpolate (f ∘ v) x →
          ∀ t : ℝ, deform f v (t, x) = f (interpolate v x))) ∧
    (∃ σ : C(unitInterval, ℝ × ℝ),
      σ 0 ≠ σ 1 ∧
      range σ ⊆ Metric.ball (σ 0) 2 ∪ Metric.ball (σ 1) 2 ∧
      ¬ IsFinitePolyhedron (range σ)) := by
  sorry

end OMA.S_mo_352243
