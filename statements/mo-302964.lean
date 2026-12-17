import Mathlib

/-! # The closed subgroup of the idele corresponding to the maximal elementary p-extension of a global field
Source: MathOverflow question 302964
For every number field K and every prime p, the product of the principal ideles
with the p-th powers of ideles is closed in the full idele group of K.
The idele group is the unit group of the adele ring, with the topology induced
by sending each unit to the pair of its value and its inverse.
The principal ideles are the diagonal images of the units of K. -/

namespace OMA.S_mo_302964

theorem main :
    ∀ (K : Type*) [Field K] [NumberField K], ∀ p : ℕ, Nat.Prime p →
      IsClosed
        {x : (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)ˣ |
          ∃ (a : Kˣ) (y : (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)ˣ),
            x = Units.map
              (algebraMap K (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)).toMonoidHom a *
              y ^ p} := by
  sorry

end OMA.S_mo_302964