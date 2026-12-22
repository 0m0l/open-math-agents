import Mathlib

/-!
# A Grothendieck category with a generator that is not Ab(X) for any Grothendieck topos X
Source: https://mathoverflow.net/questions/333955

The asker asks whether every Grothendieck category with a generator is equivalent to the category
`Ab(X)` of abelian group objects in a Grothendieck topos `X`.  The answer is no.

A Grothendieck topos is the category of sheaves of sets on a small site `(C, J)`, and the abelian
group objects in it are exactly the sheaves of abelian groups on `(C, J)`; we use the latter
description, `Sheaf J AddCommGrpCat`.  The Grothendieck category with a generator
`ModuleCat (ZMod n)` (`n ≥ 2`, e.g. vector spaces over `F_2`) is never equivalent to such a category
of sheaves of abelian groups: multiplication by `n` is zero on every object of `ModuleCat (ZMod n)`,
but a nonzero topos has the constant sheaf `Z` on which multiplication by `n` is nonzero.
-/

namespace OMA.S_mo_333955

open CategoryTheory

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (C : Type) [SmallCategory C] (J : GrothendieckTopology C),
    IsEmpty (Sheaf J AddCommGrpCat.{0} ≌ ModuleCat.{0} (ZMod n)) := by
  sorry

end OMA.S_mo_333955
