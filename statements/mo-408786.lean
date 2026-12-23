import Mathlib

/-!
# The sup norm on bounded continuous functions

Source: https://mathoverflow.net/questions/408786
Credit: @vince-gonzalez

The post asks what the functionals on various standard function spaces are called, listing the
continuous functions on a topological space among the four spaces it considers most important.

Formalized here is the normed structure that makes duality for that space meaningful: for bounded
continuous real-valued functions on a topological space, every value is bounded by the norm, and the
norm satisfies the triangle inequality. These are the facts that make the sup norm a norm and hence
make the dual space well defined.

NOT captured: the naming question the post asks, the spaces of smooth, holomorphic and compactly
supported functions, and the identification of any of their duals.
-/

namespace OMA.S_mo_408786

theorem main : ∀ (X : Type) [TopologicalSpace X] (f g : BoundedContinuousFunction X ℝ),
    (∀ x : X, ‖f x‖ ≤ ‖f‖) ∧ ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  sorry

end OMA.S_mo_408786
