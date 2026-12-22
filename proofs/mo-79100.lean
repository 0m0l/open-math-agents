import OMAStatements.S_mo_79100
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.TensorProduct.Basic

open OMA.S_mo_79100
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_79100.main := by
  intro hloc
  let x : ℂ ⊗[ℝ] ℂ := (1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I
  let y : ℂ ⊗[ℝ] ℂ := (1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) - Complex.I ⊗ₜ[ℝ] Complex.I
  have hxy : x * y = 0 := by
    simp only [x, y, add_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, Complex.I_mul_I]
    rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
    abel
  have hadd : IsUnit (x + y) := by
    have heq : x + y = algebraMap ℝ (ℂ ⊗[ℝ] ℂ) 2 := by
      have h2 : (2 : ℝ) = (1 : ℝ) + (1 : ℝ) := by norm_num
      rw [h2, map_add, map_one]
      change ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I) +
             ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) - Complex.I ⊗ₜ[ℝ] Complex.I) =
             (1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + (1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ)
      abel
    rw [heq]
    exact (isUnit_iff_ne_zero.2 (by norm_num : (2 : ℝ) ≠ 0)).map (algebraMap ℝ (ℂ ⊗[ℝ] ℂ))
  have hor : IsUnit x ∨ IsUnit y := IsLocalRing.isUnit_or_isUnit_of_isUnit_add hadd
  let φ₁ : ℂ ⊗[ℝ] ℂ →ₗ[ℝ] ℂ := TensorProduct.lift (LinearMap.mul ℝ ℂ)
  let φ₂ : ℂ ⊗[ℝ] ℂ →ₗ[ℝ] ℂ :=
    TensorProduct.lift (LinearMap.mk₂ ℝ (fun a b : ℂ => a * starRingEnd ℂ b)
      (fun a₁ a₂ b => by ring) (fun c a b => by simp [mul_assoc])
      (fun a b₁ b₂ => by simp [mul_add])
      (fun c a b => by simp [Complex.real_smul, mul_left_comm]))
  have hx_ne : x ≠ 0 := by
    intro h0
    have h2 : φ₂ x = 0 := by rw [h0, map_zero]
    simp only [x, φ₂, map_add, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      map_one, Complex.conj_I, mul_one, mul_neg, Complex.I_mul_I, neg_neg] at h2
    norm_num at h2
  have hy_ne : y ≠ 0 := by
    intro h0
    have h2 : φ₁ y = 0 := by rw [h0, map_zero]
    simp only [y, φ₁, map_sub, TensorProduct.lift.tmul, LinearMap.mul_apply',
      mul_one, Complex.I_mul_I, sub_neg_eq_add] at h2
    norm_num at h2
  rcases hor with hxU | hyU
  · exact hy_ne (hxU.mul_right_eq_zero.1 hxy)
  · exact hx_ne (hyU.mul_left_eq_zero.1 hxy)
