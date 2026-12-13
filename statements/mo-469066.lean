import Mathlib

/-!
# Isbell duality for simplicial sets: Spec(O(X))_0 is not always a point
Source: https://mathoverflow.net/questions/469066
The asker remarks that [Spec o O](X)_0 is always just a point. Here
O(X)_n = Nat(X, Delta^n) (a cosimplicial set) and Spec(Y)_0 = Nat(Y, Delta_0), where
Delta_0 is the corepresentable cosimplicial set m |-> Hom([0],[m]).
We show this fails for a nonempty simplicial set (two disjoint vertices): there are two
distinct natural transformations O(X) -> Delta_0.
-/

open CategoryTheory Opposite Simplicial

namespace OMA.S_mo_469066

theorem main : ∃ X : SSet.{0}, Nonempty (X.obj (op ⦋0⦌)) ∧
    ∃ t₁ t₂ : (SSet.stdSimplex ⋙ coyoneda.obj (op X)) ⟶ coyoneda.obj (op ⦋0⦌), t₁ ≠ t₂ := by
  sorry

end OMA.S_mo_469066
