import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Defs

namespace OMA.S_arxiv_1804_01480

-- The right logarithmic derivative identity in Lemma 3.4,
-- expressed for units in a differential ring.
theorem main : ∀ {R : Type*} [Ring R] (d : R → R)
    (leibniz : ∀ a b, d (a * b) = d a * b + a * d b) (g h : Rˣ),
    d ((g * h : Rˣ) : R) * ↑((g * h)⁻¹) =
      (g : R) * (d (h : R) * ↑(h⁻¹)) * ↑(g⁻¹) + d (g : R) * ↑(g⁻¹) := by
  sorry

end OMA.S_arxiv_1804_01480
