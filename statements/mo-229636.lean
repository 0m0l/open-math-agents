import Mathlib

/-!
Source: https://mathoverflow.net/questions/229636
Credit: @Kay0k1

Pointwise eta-Einstein contact metric case with Killing soliton field. Contracting the reduced soliton equation horizontally and along the unit Reeb vector forces the eta term to vanish and fixes the soliton constant. No flow existence assertion.
-/

namespace OMA.S_mo_229636

theorem main :
  ∀ (V : Type) (g : V → V → ℝ) (η : V → ℝ) (ξ u : V) (a b c : ℝ),
    g ξ ξ = 1 → η ξ = 1 → g u u = 1 → η u = 0 →
    (∀ x y, a * g x y + b * η x * η y = c * g x y) →
    b = 0 ∧ a = c := by
  sorry

end OMA.S_mo_229636
