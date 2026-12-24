import Mathlib

/-!
Source: https://mathoverflow.net/questions/181753
Credit: @Kay0k1

Rank-one torus character lattices on the punctured complex line: classify cyclic monodromy up to integral conjugacy. Exactly identity and inversion occur, distinguished by fixed characters. No group scheme descent or classification over the affine line.
-/

open CategoryTheory

namespace OMA.S_mo_181753

theorem main : ∀ (f : ℤ ≃+ ℤ),
    ((∀ x, f x = x) ∨ (∀ x, f x = -x)) ∧
    (∀ g : ℤ ≃+ ℤ, ¬ ∀ x : ℤ, g x = -(g x)) := by
  sorry

end OMA.S_mo_181753
