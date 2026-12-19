import Mathlib

/-! Source: https://mathoverflow.net/questions/352357 -/

namespace OMA.S_mo_352357

/-- In the opposite ring, this expresses that a right ideal is essential in an overideal. -/
def essentialIn {S : Type*} [Ring S] (I K : Ideal S) : Prop :=
  I ≤ K ∧ ∀ J : Ideal S, J ≤ K → J ≠ ⊥ →
    ∃ x : S, x ∈ J ∧ x ∈ I ∧ x ≠ 0

/-- A left annihilator in the opposite ring is a right annihilator in the original ring. -/
def annihilator {S : Type*} [Ring S] (a : S) : Ideal S :=
  LinearMap.ker ((LinearMap.id : S →ₗ[S] S).smulRight a)

/-- An extending right nonsingular ring is right Rickart. -/
theorem main : ∀ (R : Type) [Ring R],
    (∀ a : Rᵐᵒᵖ, essentialIn (annihilator a) ⊤ → a = 0) →
    (∀ I : Ideal Rᵐᵒᵖ, ∃ K L : Ideal Rᵐᵒᵖ, IsCompl K L ∧ essentialIn I K) →
    ∀ a : Rᵐᵒᵖ, ∃ e : Rᵐᵒᵖ, e * e = e ∧
      ∀ x : Rᵐᵒᵖ, x * a = 0 ↔ ∃ y : Rᵐᵒᵖ, x = y * e := by sorry

end OMA.S_mo_352357
