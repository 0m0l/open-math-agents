import Mathlib

/-!
Source: https://mathoverflow.net/questions/387115
Credit: @Kay0k1

Disjoint-union case at the level of duality groups: two perfect additive pairings in complementary degrees induce a perfect pairing on products, for arbitrary trace target. Assumes component dualities and product decomposition, not a connected branched cover.
-/

namespace OMA.S_mo_387115

theorem main :
  ∀ (A B C D T : Type) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup T] (p : C → (A →+ T)) (q : D → (B →+ T)),
    Function.Bijective p → Function.Bijective q →
    ∀ f : A × B →+ T, ∃! z : C × D, ∀ a b, f (a,b) = p z.1 a + q z.2 b := by
  sorry

end OMA.S_mo_387115
