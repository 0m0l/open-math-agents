import Mathlib

/-!
# Uniform simplex fillings in the lifted path metric

Source: https://mathoverflow.net/questions/299309/filling-points-to-a-simplex-in-models-for-eg

The post specifies the vertices of the simplex and asks for a bound independent
of its dimension. The paths used below have length within any prescribed
positive error of the distance, by the definition of a path metric. Path length
is the metric variation on the unit interval. These are the metric hypotheses on
the lifted path metric of EG. The convex simplex is the domain of a continuous
filling map, as in the post's induction by filling loops and spheres. The image
lies within distance S + 1 of the first specified vertex, so also has diameter
at most 2(S + 1).
-/

open Set
open scoped BigOperators

namespace OMA.S_mo_299309

theorem main : ∀ (X : Type) [MetricSpace X],
    (∀ (x y : X) (ε : ℝ), 0 < ε →
      ∃ γ : Path x y, eVariationOn (fun t : unitInterval => γ t) Set.univ ≤
        ENNReal.ofReal (dist x y + ε)) →
    ∀ S : ℝ, 0 < S → ∃ R : ℝ, 0 < R ∧ ∀ (n : ℕ)
      (v : Fin (n + 1) → X), (∀ i j, dist (v i) (v j) ≤ S) →
      ∃ F : C(↥(stdSimplex ℝ (Fin (n + 1))), X),
        (∀ i, F ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩ = v i) ∧
        ∀ x, dist (F x) (v 0) ≤ R := by
  sorry

end OMA.S_mo_299309
