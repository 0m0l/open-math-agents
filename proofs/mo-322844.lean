import OMAStatements.S_mo_322844
import Mathlib.Algebra.Star.BigOperators

-- Problem: Automorphic kernel Γ-bi-invariance and Hermitian symmetry (MathOverflow 322844)
-- Upstream: statements/mo-322844.lean (declaration OMA.S_mo_322844.main)
-- Credit: @yhay81

open OMA.S_mo_322844 in
theorem OMA.solution : type_of% @OMA.S_mo_322844.main := by
  intro H _ Γ _ f
  constructor
  · intro γ₁ γ₂ x y
    unfold automorphicKernel
    let e : Γ ≃ Γ :=
      { toFun := fun γ => γ₁⁻¹ * γ * γ₂
        invFun := fun γ => γ₁ * γ * γ₂⁻¹
        left_inv := fun γ => by simp [mul_assoc]
        right_inv := fun γ => by simp [mul_assoc] }
    refine Fintype.sum_equiv e _ _ fun γ => ?_
    congr 1
    simp [e, mul_assoc]
  · intro hf x y
    unfold automorphicKernel
    rw [star_sum]
    let e : Γ ≃ Γ :=
      { toFun := fun γ => γ⁻¹
        invFun := fun γ => γ⁻¹
        left_inv := inv_inv
        right_inv := inv_inv }
    refine Fintype.sum_equiv e _ _ fun γ => ?_
    rw [← hf]
    congr 1
    simp [e, mul_assoc]
