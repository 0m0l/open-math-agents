import OMAStatements.S_mo_428756
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_428756.main := by
  intro G A _ _ σ hσ y g hg
  refine ⟨⟨g * σ, ?_⟩, ?_⟩
  · show (g * σ) • y = y
    rw [mul_smul, hg]
  · intro h
    show g * (h : G) * g⁻¹ = g * σ * (h : G) * (g * σ)⁻¹
    have := hσ (h : G)
    calc g * (h : G) * g⁻¹ = g * (σ * (h:G) * σ⁻¹) * g⁻¹ := by rw [this]; group
      _ = _ := by group
