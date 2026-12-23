import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.QuasiAffine

/-!
# A sufficient condition without properness
https://mathoverflow.net/questions/390661

This answers the request for additional hypotheses giving local
quasi-projectivity. Work on an affine open of the base, writing X for its
entire inverse image. Ask only that global functions on X distinguish the
ends of each strict specialization in a *single fibre* by vanishing at the
special point but not at the general point. On curves these are just the
specializations from the generic points of components to closed points
on those components. The function may depend on both points.

This is necessary and sufficient for the trivial line bundle to be ample.
The conclusion uses the affine basis definition of ampleness: the affine
nonvanishing opens of global sections of positive tensor powers must form
a basis. For the trivial bundle these sections are precisely regular functions.
Thus checking the condition over an affine cover of S gives an f-ample
invertible sheaf, even without flatness or a dimension bound. This does
not claim that disjoint sections alone imply the condition.
-/
namespace OMA.S_mo_390661
open AlgebraicGeometry CategoryTheory TopologicalSpace

theorem main : ∀ {X S : Scheme.{0}} (f : X ⟶ S) [IsAffine S]
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f],
    (∀ x y : X, f x = f y → x ⤳ y → x ≠ y →
      ∃ r : Γ(X, ⊤), x ∈ X.basicOpen r ∧ y ∉ X.basicOpen r) ↔
    Opens.IsBasis {X.basicOpen r | (r : Γ(X, ⊤)) (_ : IsAffineOpen (X.basicOpen r))} := by
  sorry

end OMA.S_mo_390661
