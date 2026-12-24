import Mathlib

/-!
Source: https://mathoverflow.net/questions/314059
Credit: @Kay0k1

Ordered distinct-point chart model for the Procesi bundle: on functions indexed by permutations the coefficientwise connection obeys Leibniz and commutes with every sheet relabeling, and its curvature vanishes for commuting coordinate derivations. Thus the flat chart model has zero curvature in every complex structure. No extension across collisions or analytic connection construction.
-/

open CategoryTheory

namespace OMA.S_mo_314059

theorem main : ∀ (n : ℕ) {R : Type} [CommRing R] (D E : R →+ R)
    (hd : ∀ a b, D (a*b) = D a*b + a*D b) (hc : Function.Commute D E)
    (s : Equiv.Perm (Fin n) → R) (a : R) (p : Equiv.Perm (Equiv.Perm (Fin n))),
    let nabla := fun (d : R →+ R) (v : Equiv.Perm (Fin n) → R) i => d (v i)
    nabla D (a • s) = D a • s + a • nabla D s ∧
    nabla D (s ∘ p) = (nabla D s) ∘ p ∧
    nabla D (nabla E s) - nabla E (nabla D s) = 0 := by
  sorry

end OMA.S_mo_314059
