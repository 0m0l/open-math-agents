import Mathlib

/-!
# The continuous dual of a normed space is a Banach space

Source: https://mathoverflow.net/questions/132441
Credit: @vince-gonzalez

The post asks whether the dual of the Bergman space `A¹(Ω)`, known to be the Bloch space when `Ω`
is the unit disk, has a similar description for domains that are not simply connected.

Formalized here are the two facts that hold of that dual whatever `Ω` is: the continuous dual of a
normed space is complete, and every functional in it obeys the operator norm bound
`‖f x‖ ≤ ‖f‖ * ‖x‖`. Together they are what make "the dual of `A¹(Ω)`" a Banach space with a
concrete norm, which is the object the post wants identified.

NOT captured: holomorphy, the `L¹` norm, the Bergman space itself, the Bloch and little Bloch
spaces, the duality pairing between them, and whether the disk identification extends to other
domains.
-/

namespace OMA.S_mo_132441

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    CompleteSpace (E →L[ℝ] ℝ) ∧ ∀ (f : E →L[ℝ] ℝ) (x : E), ‖f x‖ ≤ ‖f‖ * ‖x‖ := by
  sorry

end OMA.S_mo_132441
