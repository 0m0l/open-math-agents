import OMAStatements.S_mo_14189
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_14189.main := by
  intro f g₁ g₂ g₃ n₁ n₂ n₃ c₁ c₂ c₃ h1 h2 h3
  have hK : c₁ ^ n₁ * c₂ ^ n₂ * c₃ ^ n₃ ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> exact pow_ne_zero _ ‹_›
  have key : ∀ s : ℂ, f s * (c₁ * g₁ s)^n₁ * (c₂ * g₂ s)^n₂ * (c₃ * g₃ s)^n₃ =
      (c₁ ^ n₁ * c₂ ^ n₂ * c₃ ^ n₃) * (f s * (g₁ s)^n₁ * (g₂ s)^n₂ * (g₃ s)^n₃) := by
    intro s; simp only [mul_pow]; ring
  simp only [key]
  exact forall_congr' fun s => mul_right_inj' hK
