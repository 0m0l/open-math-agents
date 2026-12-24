import Mathlib

/-!
Source: https://mathoverflow.net/questions/421021
Credit: @Kay0k1

Discrete one-colour unary operads (monoids), linear trees through length two. Maps preserving the two edge faces, composition face and unit are exactly maps induced by a unique monoid homomorphism. This is a truncated full-faithfulness result, not an infinity-category equivalence.
-/

open CategoryTheory

namespace OMA.S_mo_421021

theorem main :
  ∀ (M N : Type) [Monoid M] [Monoid N] (f : M → N) (g : M × M → N × N),
    (f 1 = 1 ∧ (∀ x y, (g (x,y)).1 = f x) ∧ (∀ x y, (g (x,y)).2 = f y) ∧
      (∀ x y, f (x*y) = (g (x,y)).1 * (g (x,y)).2)) ↔
    ∃! h : M →* N, (∀ x, f x = h x) ∧ ∀ x y, g (x,y) = (h x,h y) := by
  sorry

end OMA.S_mo_421021
