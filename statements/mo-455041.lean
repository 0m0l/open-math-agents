import Mathlib

/-!
Source: https://mathoverflow.net/questions/455041
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the covering fact underlying the equivalence quoted in the post. Every compact Hausdorff space receives a surjection from an extremally disconnected compact Hausdorff space, so extremally disconnected spaces form a basis of the site. An explicit sheaf of anima on compact Hausdorff spaces that is not a hypersheaf is NOT constructed; infinity-sheaves are not formalized.
-/

namespace OMA.S_mo_455041

theorem main :
  ∀ X : CompHaus.{0}, ∃ (S : Stonean.{0}) (p : S.compHaus ⟶ X), Function.Surjective p := by
  sorry

end OMA.S_mo_455041
