import OMAStatements.S_mo_478879
import Mathlib

open scoped TensorProduct
open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_478879.main := by
  intro A
  letI inst : Algebra (A ⊗[ℚ] A) A :=
    (Algebra.TensorProduct.lmul' (S := A) ℚ).toRingHom.toAlgebra
  refine ⟨inferInstance, ?_⟩
  intro hP
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hP
  let e := polyEquivTensor ℚ (Polynomial ℚ)
  let r : ℚ[X] ⊗[ℚ] ℚ[X] := (X : ℚ[X]) ⊗ₜ (1 : ℚ[X]) - (1 : ℚ[X]) ⊗ₜ (X : ℚ[X])
  have hr : r • (1 : A) = 0 := by
    rw [Algebra.smul_def]
    show Algebra.TensorProduct.lmul' ℚ r * 1 = 0
    simp [r, Algebra.TensorProduct.lmul'_apply_tmul]
  have her : e.symm r = C X - X := by
    simp [r, e, polyEquivTensor_symm_apply_tmul_eq_smul]
    rw [Polynomial.smul_eq_C_mul, mul_one]
  have hreg : ∀ y : ℚ[X] ⊗[ℚ] ℚ[X], r * y = 0 → y = 0 := by
    intro y hy
    have h1 : e.symm r * e.symm y = 0 := by rw [← map_mul, hy, map_zero]
    rw [her] at h1
    have h2 : (C X - X : ℚ[X][X]) ≠ 0 := by
      rw [← neg_sub]; exact neg_ne_zero.mpr (X_sub_C_ne_zero _)
    have h3 := (mul_eq_zero.mp h1).resolve_left h2
    simpa using h3
  have h0 : s (1 : A) = 0 := by
    have : r • s (1 : A) = 0 := by rw [← map_smul, hr, map_zero]
    ext i
    have := congrArg (fun f => f i) this
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at this
    simpa using hreg _ this
  have := LinearMap.congr_fun hs (1 : A)
  simp [h0] at this
