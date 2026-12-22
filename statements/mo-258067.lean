import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Algorithm for Finding the Center of an Optimal Stereographic Projection

Source: https://mathoverflow.net/questions/258067
Credit: @yhay81

The question considers stereographic projection of points on a unit sphere `S` from a center `v ∈ S`
onto the antipodal tangent hyperplane `(ℝ ∙ v)ᗮ` in order to take the convex hull of the projected
points in Euclidean space. We formalize the foundational topological property that in any real
inner product space `E`, for any unit vector `v` (`‖v‖ = 1`), stereographic projection from `v`
induces a homeomorphism from the punctured unit sphere `{x : Metric.sphere (0 : E) 1 // x.1 ≠ v}`
onto the orthogonal complement `(ℝ ∙ v)ᗮ`, sending the antipodal point `-v` to `0`.
-/

namespace OMA.S_mo_258067

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (v : E) (hv : ‖v‖ = 1),
      ∃ e : {x : Metric.sphere (0 : E) 1 // x.1 ≠ v} ≃ₜ (Submodule.span ℝ {v})ᗮ,
        (∀ x : {x : Metric.sphere (0 : E) 1 // x.1 ≠ v}, e x = stereographic hv x.1) ∧
        (∀ x : {x : Metric.sphere (0 : E) 1 // x.1 ≠ v}, x.1.1 = -v → e x = 0) := by
  sorry

end OMA.S_mo_258067
