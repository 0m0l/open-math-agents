import Mathlib
/-! # Is there a Lie II theorem for monoids?
https://mathoverflow.net/questions/204480

A countable discrete factor invisible to finite-dimensional representations can be adjoined to any Lie group satisfying Lie II. Projection and inclusion then identify representations on each space, without changing intertwiners or the germ at the identity.
-/
namespace OMA.S_mo_204480
open LinearMap
 theorem main : ∃ (D : Type) (_ : Monoid D) (_ : Countable D), (∃ d : D, ¬ IsUnit d) ∧
 ∀ (G : Type) [Group G] (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
 ∀ ρ : G × D →* Module.End ℝ V, ∀ g d, ρ (g,d) = ρ (g,1) := by sorry
end OMA.S_mo_204480
