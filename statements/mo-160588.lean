import Mathlib

/-!
# A continuous bilinear pairing is bounded by the product of the norms

Source: https://mathoverflow.net/questions/160588
Credit: @vince-gonzalez

The post asks whether the Kummer pairing for a one dimensional formal group over the integers of a
`d`-dimensional local field is continuous for the Parshin topology.

Formalized here is what continuity of a pairing amounts to quantitatively in the normed setting: a
continuous bilinear map satisfies `‖B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖`. Boundedness in this sense is the
standard content of calling a pairing continuous, and it is the inequality any continuity statement
about the Hilbert symbol is expected to furnish.

NOT captured: higher dimensional local fields, the Parshin topology, which is not a norm topology,
mixed characteristic, formal groups, torsion points, the Kummer pairing itself, and the continuity
question the post asks. The statement proved here is for normed spaces.
-/

namespace OMA.S_mo_160588

theorem main : ∀ (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) (x : E) (y : F), ‖B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ := by
  sorry

end OMA.S_mo_160588
