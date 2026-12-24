import Mathlib

/-!
Source: https://mathoverflow.net/questions/169068
Credit: @Kay0k1

Discrete potential theory for unital positive Reynolds operators satisfying
the averaging identity on real functions. We derive idempotence and the
unique discounted Green potential for every source. For nonnegative sources,
uniform boundedness above of this potential as the discount approaches one
is equivalent to vanishing of the averaged source. This concerns averaging
operators, not a historical survey or arbitrary nonunital Reynolds operators.
-/

namespace OMA.S_mo_169068

def averaging {X : Type} (P : (X → ℝ) →ₗ[ℝ] (X → ℝ)) : Prop :=
  P 1 = 1 ∧ Monotone P ∧ ∀ f g, P (f * P g) = P f * P g

theorem main :
    ∀ (X : Type) (P : (X → ℝ) →ₗ[ℝ] (X → ℝ)), averaging P →
    ∀ f : X → ℝ, 0 ≤ f →
    (∀ t : ℝ, 0 ≤ t → t < 1 → ∀ g : X → ℝ,
      g = f + t • P g ↔ g = f + (t / (1 - t)) • P f) ∧
    ((∃ B : X → ℝ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      f + (t / (1 - t)) • P f ≤ B) ↔ P f = 0) := by
  sorry

end OMA.S_mo_169068
