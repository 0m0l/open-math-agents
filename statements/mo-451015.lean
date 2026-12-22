import Mathlib

/-!
# An attempt to define expected value of a Riemannian manifold valued random variable
Source: https://mathoverflow.net/questions/451015

For the round unit sphere with its standard Riemannian isometric inclusion,
any two distinct observations have an ambient average outside the image.
Thus there is no preimage to use as their proposed mean.
-/

namespace OMA.S_mo_451015

theorem main : ∀ (d : ℕ) (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+2))) 1),
    x ≠ y → ¬ ∃ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+2))) 1,
      z.val = (1/2 : ℝ) • (x.val + y.val) := by
  sorry

end OMA.S_mo_451015
