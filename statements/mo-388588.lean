import Mathlib

/-!
# A space-filling curve in a solid hemisphere

FlashDD asks for a Hilbert-style space-filling curve in a hemisphere, using
a three-dimensional cube-filling curve as the model.
https://mathoverflow.net/questions/388588

The existence question is expressed as a continuous parametrization whose
image is the entire closed upper half of the Euclidean unit ball.
-/

namespace OMA.S_mo_388588

theorem main :
    ∃ f : unitInterval → EuclideanSpace ℝ (Fin 3),
      Continuous f ∧ Set.range f = {x | ‖x‖ ≤ 1 ∧ 0 ≤ x 0} := by
  sorry

end OMA.S_mo_388588
