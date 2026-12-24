import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.End
import Mathlib.Data.Int.Basic

/-!
Source: https://mathoverflow.net/questions/379866
Credit: @Kay0k1

The dihedral interpolation question for the standard integral Cartan
construction. On the two toral generators the Lusztig symmetries act
on the exponent lattice by the simple reflections with off-diagonal
Cartan entries -a and -b. Even if the ambient automorphisms need not be
involutions, their alternating words agree on this torus precisely at
multiples of the length below. Length zero denotes infinite order.

Thus no other finite dihedral type can be obtained with this integral
torus action merely by changing the coefficient field. The test is valid
inside any object with an injectively parametrized torus. It concerns
the obstruction on the Cartan part, not sufficiency of the relations
on the remaining quantum group generators.
-/

namespace OMA.S_mo_379866

abbrev Lattice := ℤ × ℤ

def word {V : Type} (s t : Equiv.Perm V) : ℕ → Equiv.Perm V
  | 0 => 1
  | n+1 => s * word t s n

def lengthOf (d : ℤ) : ℕ :=
  if d = 0 then 2 else if d = 1 then 3 else if d = 2 then 4 else if d = 3 then 6 else 0

theorem main :
    ∀ (a b : ℤ), 0 ≤ a → 0 ≤ b → (a = 0 ↔ b = 0) →
      ∀ (V : Type) (K : Lattice → V), Function.Injective K →
      ∀ S T : Equiv.Perm V,
        (∀ p, S (K p) = K (a * p.2 - p.1, p.2)) →
        (∀ p, T (K p) = K (p.1, b * p.1 - p.2)) →
        ∀ m : ℕ, (∀ p, word S T m (K p) = word T S m (K p)) ↔ lengthOf (a*b) ∣ m := by
  sorry

end OMA.S_mo_379866
