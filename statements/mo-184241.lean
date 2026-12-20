import Mathlib

/-!
# A covering map is continuous and open

Source: https://mathoverflow.net/questions/184241

Credit: @vince-gonzalez

The post asks whether a complete Riemannian manifold that is locally isometric to a product near
every point has a universal covering that is globally isometric to a product.

Formalized here are the two properties of the covering map in that question which any argument
about transporting local structure upstairs relies on: a covering map is continuous, and it is an
open map. Continuity carries structure down from the covering, openness carries local structure on
the base up to it, and the question is whether a local product decomposition survives that transport.

NOT captured: Riemannian metrics and isometries, completeness, the local product decomposition
`U ≅ X × Y`, the universal covering and its simple connectedness, the de Rham decomposition, and
the global splitting the post asks about.
-/

namespace OMA.S_mo_184241

theorem main : ∀ (E X : Type) [TopologicalSpace E] [TopologicalSpace X] (f : E → X),
    IsCoveringMap f → Continuous f ∧ IsOpenMap f := by
  sorry

end OMA.S_mo_184241
