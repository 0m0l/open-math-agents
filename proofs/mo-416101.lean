import OMAStatements.S_mo_416101
import Mathlib

open OMA.S_mo_416101

theorem OMA.solution : type_of% @OMA.S_mo_416101.main := by
  intro S V L I T ℓ β ρ₁ ρ₂ μ δ ρ α γ hD hμ h1 h2
  dsimp [uCoefficient, weightDenominator] at hD ⊢
  field_simp [hD, hμ]
  linear_combination δ * h1 + (μ + δ) * h2
