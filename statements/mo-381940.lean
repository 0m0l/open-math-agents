import Mathlib

/-!
Source: https://mathoverflow.net/questions/381940
Credit: @Kay0k1

Exact flag-transitivity criterion for a compound with equivariant component projection: transitivity on components and transitivity of one stabilizer on its flags. No geometric classification.
-/

namespace OMA.S_mo_381940

theorem main :
  ∀ (G F C : Type) [Group G] [MulAction G F] [MulAction G C]
    (p : F → C), Function.Surjective p → (∀ (g : G) x, p (g • x) = g • p x) →
    ∀ c : C, (∀ x y : F, ∃ g : G, g • x = y) ↔
    (∀ i j : C, ∃ g : G, g • i = j) ∧
    (∀ x y, p x = c → p y = c → ∃ g : G, g • c = c ∧ g • x = y) := by
  sorry

end OMA.S_mo_381940
