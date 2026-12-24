import Mathlib

/-!
Source: https://mathoverflow.net/questions/133928
Credit: @Kay0k1

Descent on the image of a gluing map: for group models with cobordism and concordance measured by difference subgroups, recovery descends exactly when the pulled-back cobordism subgroup lies in the concordance subgroup. Not a proof of the geometric subgroup inclusion.
-/

namespace OMA.S_mo_133928

theorem main :
  ∀ (G H : Type) [Group G] [Group H] (f : G →* H) (C : Subgroup G) (D : Subgroup H),
    (∀ x y, (f x)⁻¹ * f y ∈ D → x⁻¹ * y ∈ C) ↔ D.comap f ≤ C := by
  sorry

end OMA.S_mo_133928
