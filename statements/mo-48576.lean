import Mathlib

/-!
Source: https://mathoverflow.net/questions/48576
Credit: @Kay0k1

For the commutator relator, the bicommutant of the two commuting generators is commutative, excluding any noncommutative factor. Algebraic bicommutant argument only, not a classification.
-/

namespace OMA.S_mo_48576

theorem main :
  ∀ (A : Type) [Monoid A] (a b : A), a*b=b*a →
    let L := fun x : A => ∀ z : A, z*a=a*z → z*b=b*z → x*z=z*x
    ∀ x y : A, L x → L y → x*y=y*x := by
  sorry

end OMA.S_mo_48576
