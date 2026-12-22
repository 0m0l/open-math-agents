import OMAStatements.S_mo_14189
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_14189.main := by
  intro f g₁ g₂ g₃ n₁ n₂ n₃ c₁ c₂ c₃ h1 h2 h3
  have hC : c₁^n₁ * c₂^n₂ * c₃^n₃ ≠ 0 := by positivity
  refine forall_congr' fun s => ?_
  simp only [mul_pow]
  have e : ∀ t : ℂ, f t * (c₁^n₁ * g₁ t^n₁) * (c₂^n₂ * g₂ t^n₂) * (c₃^n₃ * g₃ t^n₃)
      = (c₁^n₁ * c₂^n₂ * c₃^n₃) * (f t * g₁ t^n₁ * g₂ t^n₂ * g₃ t^n₃) := fun t => by ring
  rw [e, e, mul_right_inj' hC]
