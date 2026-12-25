import Mathlib

/-!
Source: https://mathoverflow.net/questions/338857
Credit: @Kay0k1

A group-only invariant recoverable from continuous representations: nontrivial continuous binary characters are determined by their kernels. Thus a parametrization counts distinct quadratic kernels without duplication. No historical claim about local Langlands.
-/

namespace OMA.S_mo_338857

theorem main :
  ∀ (G : Type) [Group G] [TopologicalSpace G] (f g : G → ZMod 2),
    Continuous f → Continuous g → (∀ x y, f (x*y) = f x + f y) →
    (∀ x y, g (x*y) = g x + g y) →
    (∀ x, f x = 0 ↔ g x = 0) → f = g := by
  sorry

end OMA.S_mo_338857
