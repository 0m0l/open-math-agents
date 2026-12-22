import Mathlib

/-!
# The Stone-Weierstrass theorem

The question asks whether one eigenspace of the Laplacian of a product manifold can be computed
without computing them all, and points out that both known computations rely on the
Stone-Weierstrass theorem. Formalized here: that theorem: on a compact space, a subalgebra of
`C(X, ℝ)` that separates points is dense.

Source: https://mathoverflow.net/questions/402566
-/

namespace OMA.S_mo_402566

theorem main : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (A : Subalgebra ℝ C(X, ℝ)),
    A.SeparatesPoints → A.topologicalClosure = ⊤ := by
  sorry

end OMA.S_mo_402566
