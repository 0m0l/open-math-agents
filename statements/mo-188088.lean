import Mathlib

/-!
Source: https://mathoverflow.net/questions/188088
Credit: @Kay0k1

Generator word construction for curves in a specified orbit. Given a transport word and an equivariant twist assignment, output the explicit conjugated list and prove its product. No orbit search.
-/

namespace OMA.S_mo_188088

theorem main :
  ∀ (G C : Type) [Group G] [MulAction G C] (T : C → G),
    (∀ g x, T (g • x) = g * T x * g⁻¹) → ∀ (a : C) (w : List G),
    (w ++ [T a] ++ w.reverse.map (fun g => g⁻¹)).prod = T (w.prod • a) := by
  sorry

end OMA.S_mo_188088
