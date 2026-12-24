import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.ZMod.Basic

/-!
Source: https://mathoverflow.net/questions/430970
Credit: @Kay0k1

A quantitative obstruction to the congruence subgroup property in the
positive first Betti number case. Work in a lattice or finite-index
subgroup G mapping onto the integers. Let K range over its principal
congruence subgroups. Suppose all congruence abelianizations have exponent
dividing d: every d-th power is a product of an element of K and an
element of the derived subgroup.

Then for each n > 0 one cyclic quotient of order d*n detects at least
n distinct residues on EVERY K, witnessed by an injection. In particular
the kernel of the character modulo 2d contains no K. This separates
the obstruction coming from the congruence quotients from the input
about the lattice itself. It does not establish those inputs from rank,
or treat the property T cases of the rank-one conjecture.
-/

namespace OMA.S_mo_430970

def Derived (G : Type) [Group G] : Subgroup G :=
  Subgroup.closure {z | ∃ x y : G, z = x*y*x⁻¹*y⁻¹}

theorem main :
    ∀ (G : Type) [Group G] (C : Set (Subgroup G)) (d : ℕ), 0 < d →
      (∀ K ∈ C, ∀ g : G, ∃ k ∈ K, ∃ c ∈ Derived G, g^d = k*c) →
      ∀ χ : G → ℤ, (∀ x y, χ (x*y) = χ x + χ y) →
      Function.Surjective χ →
      (∀ n : ℕ, 0 < n → ∀ K ∈ C, ∃ f : Fin n → K,
        Function.Injective (fun i => (χ (f i) : ZMod (d*n)))) ∧
      ¬ ∃ K ∈ C, ∀ k ∈ K, (χ k : ZMod (d*2)) = 0 := by
  sorry

end OMA.S_mo_430970
