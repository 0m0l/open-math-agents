import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/315639
Credit: @Kay0k1

Write the maximal quadratic order O in an integral basis 1,t. The second
coordinate c is onto with kernel the rational integers. For any unital
subring R, in particular an endomorphism order in this setting, the index
is exactly the modulus cutting out R on that coordinate. Every positive
modulus occurs inside the same O: the inverse image of its multiples is
closed under products by writing an element as an integer plus a multiple
of the modulus. Thus the order hypothesis alone gives no uniform bound.
Index zero denotes infinite index. This does not show which orders occur
as rational endomorphism rings of abelian surfaces.
-/

namespace OMA.S_mo_315639


theorem main :
    ∀ (O : Type) [CommRing O] (c : O →+ ℤ), Function.Surjective c →
      (∀ x, c x = 0 ↔ ∃ a : ℤ, x = (a : O)) →
      (∀ R : Subring O, ∀ x, x ∈ R ↔ (R.toAddSubgroup.index : ℤ) ∣ c x) ∧
      (∀ n : ℕ, 0 < n → ∃ R : Subring O, R.toAddSubgroup.index = n ∧
        ∀ x, x ∈ R ↔ ∃ (a : ℤ) (y : O), x = a + (n : O) * y) := by
  sorry

end OMA.S_mo_315639
