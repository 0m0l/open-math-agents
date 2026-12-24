import Mathlib
/- Source: https://mathoverflow.net/questions/249090
Credit: @Kay0k1
Squaring cover: any two continuous lifts on a connected space differ by a global sign. Taking the reference lift to be the punctured plane inclusion classifies its deck maps. No general realization theorem.
-/

namespace OMA.S_mo_249090

theorem main :
  ∀ (X : Type) [TopologicalSpace X] [ConnectedSpace X] (f g : X → ℂ),
    Continuous f → Continuous g → (∀ z, g z ≠ 0) → (∀ z, f z ^ 2 = g z ^ 2) →
    (∀ z, f z = g z) ∨ (∀ z, f z = -g z) := by
  sorry

end OMA.S_mo_249090
