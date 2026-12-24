import OMAStatements.S_mo_155506
import Mathlib

-- Credit: @cjchaffin
-- x₁ x₂ - x₂ x₁ = y₁ s₁ - s₁ y₁ ≠ 0, since y₁ s₁ sends 0 to 1 while s₁ y₁ sends 0 to 3.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155506.main) := by
  open OMA.S_mo_155506 in
  intro h
  have hne1 : y₂ * y₁ ≠ y₁ * s₁ := fun e => by
    have := congrArg (fun f : Equiv.Perm ℤ => f 0) e
    simp [y₁, y₂, s₁] at this
  have hne2 : s₁ * y₁ ≠ y₁ * s₁ := fun e => by
    have := congrArg (fun f : Equiv.Perm ℤ => f 0) e
    simp [y₁, s₁] at this
  have hne3 : y₁ * y₂ ≠ y₁ * s₁ := fun e => by
    have := congrArg (fun f : Equiv.Perm ℤ => f 0) e
    simp [y₁, y₂, s₁] at this
  have := congrArg (fun f : MonoidAlgebra ℚ (Equiv.Perm ℤ) => f.coeff (y₁ * s₁)) h
  simp [x₁, x₂, mul_add, add_mul, MonoidAlgebra.single_mul_single, hne1, hne2, hne3] at this
