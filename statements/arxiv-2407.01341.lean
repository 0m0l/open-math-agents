import Mathlib

/-!
# The tangent inequality used in Case a of the rigidity proof

Source: https://arxiv.org/abs/2407.01341, proof of the main rigidity result, Step 2, Case a
(Vincenzo Amato, Dorin Bucur and Ilaria Fragalà, "The geometric size of the fundamental gap").

On the interval `I_π = (-π/2, π/2)` the authors write: using the elementary inequality
`tan(a_{k+1}) - tan(a_k) > 2 tan((a_{k+1} - a_k)/2)` for `a_{k+1} > a_k`, the boundary-term
equality cannot hold. Stated here, as printed: for all real `a < b` in `(-π/2, π/2)`,
`2 tan((b - a)/2) < tan b - tan a`, with Mathlib's `Real.tan`.

Credit: @yhay81

Not stated: the main theorems of the paper, and whether the argument of Case a survives with
the non-strict inequality (which does hold on this interval) or with the points that occur
there; only the elementary inequality as printed is stated.
-/

namespace OMA.S_arxiv_2407_01341

theorem main : ∀ a b : ℝ, -(Real.pi / 2) < a → a < b → b < Real.pi / 2 →
    2 * Real.tan ((b - a) / 2) < Real.tan b - Real.tan a := by
  sorry

end OMA.S_arxiv_2407_01341
