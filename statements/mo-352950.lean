import Mathlib

/-!
# Approximate extension of self-homeomorphisms of the unknot complement

Source: https://mathoverflow.net/questions/352950
Credit: Sudharsan Rajendiran

Let S¹ ⊂ ℝ³ be the unit circle (in the plane x₃ = 0, centred at the origin) and let
h : ℝ³ ∖ S¹ → ℝ³ ∖ S¹ be a homeomorphism. In general h does not extend to S¹. The asker asks
whether it extends approximately: given ε > 0, is there a homeomorphism ĥ : ℝ³ → ℝ³ with
ĥ(x) = h(x) for all x with d(x, S¹) > ε? The asker sketches a strategy for proving that the
answer is yes (via a torus analogue of Brown's generalized Schoenflies theorem); we state the
positive answer.

Formalization conventions:
* ℝ³ is EuclideanSpace ℝ (Fin 3) and S¹ = {x | x₀² + x₁² = 1, x₂ = 0}.
* h is a homeomorphism of the subtype of points not on S¹; d(x, S¹) is Metric.infDist.
-/

namespace OMA.S_mo_352950

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit circle in the plane x₂ = 0. -/
def circle : Set E3 :=
  {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0}

theorem main :
    ∀ h : {x : E3 // x ∉ circle} ≃ₜ {x : E3 // x ∉ circle}, ∀ ε : ℝ, 0 < ε →
      ∃ hh : E3 ≃ₜ E3, ∀ x : {x : E3 // x ∉ circle},
        ε < Metric.infDist (x : E3) circle → hh x = (h x : E3) := by
  sorry

end OMA.S_mo_352950
