import Mathlib

/-!
Source: https://mathoverflow.net/questions/79991
Credit: @Kay0k1

For an inertia diffeomorphism f modeled as an equivalence of underlying types, correction to identity on fundamental groups is possible exactly when the inverse induced automorphism is realized by an allowed self-map. Assumes composition law; no exotic sphere constructed.
-/

namespace OMA.S_mo_79991

theorem main :
  ∀ (X Y G : Type) [Group G] (f : X ≃ Y) (allowed : (Y ≃ Y) → Prop)
    (ind : (X ≃ Y) → G) (act : (Y ≃ Y) → G),
    (∀ g, allowed g → ind (f.trans g) = act g * ind f) →
    ((∃ g, allowed g ∧ ind (f.trans g) = 1) ↔ ∃ g, allowed g ∧ act g = (ind f)⁻¹) := by
  sorry

end OMA.S_mo_79991
