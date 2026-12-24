import Mathlib

/-!
# The numerical bound on the normalized second Chern character

Dongjian Wu and Nantao Zhang, *Stability Conditions on ℙ³*,
the two-sided radical bound in the proof of Lemma 3.10.
https://arxiv.org/abs/2408.00519

Here x is the ratio of the twisted second Chern character intersected with H
to the twisted first Chern character intersected with H². The paper bounds this
ratio at finite tilt slope ν by solving the quadratic inequality supplied by
Bogomolov's inequality.
-/

namespace OMA.S_arxiv_2408_00519

theorem main : ∀ α ν x : ℝ, 0 < α →
    4 * x^2 / α^2 - 4 * ν * x / α^2 - 1 ≤ 0 →
    (ν - Real.sqrt (ν^2 + α^2)) / 2 ≤ x ∧
      x ≤ (ν + Real.sqrt (ν^2 + α^2)) / 2 := by
  sorry

end OMA.S_arxiv_2408_00519
