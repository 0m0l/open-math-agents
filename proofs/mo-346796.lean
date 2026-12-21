import OMAStatements.S_mo_346796
import Mathlib
-- Credit: @pankajarm

open scoped InnerProductSpace Real
open MeasureTheory

namespace OMA.X206w5

noncomputable def Kx (α s : ℝ) (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((2 * (π : ℂ)) ^ 3)⁻¹ *
    ∫ ξ : EuclideanSpace ℝ (Fin 3),
      Complex.I * (ξ j : ℂ) *
        Complex.exp (-((s * ‖ξ‖ ^ (2 * α) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ))

lemma fr3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp

lemma Lpow (α t : ℝ) (hα : 0 < α) (ht : 0 < t) :
    t * (t ^ (-(2 * α)⁻¹)) ^ (2 * α) = 1 := by
  rw [← Real.rpow_mul ht.le, show -(2 * α)⁻¹ * (2 * α) = -1 by field_simp,
    Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']

lemma part1 (α t : ℝ) (hα : 0 < α) (ht : 0 < t) (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    Kx α t j x = ((t ^ (-(2 * α)⁻¹) : ℝ) : ℂ) ^ 4 * Kx α 1 j (t ^ (-(2 * α)⁻¹) • x) := by
  set L := t ^ (-(2 * α)⁻¹) with hL
  have hLpos : 0 < L := Real.rpow_pos_of_pos ht _
  have hLp : t * L ^ (2 * α) = 1 := Lpow α t hα ht
  set F : EuclideanSpace ℝ (Fin 3) → ℂ := fun ξ => Complex.I * (ξ j : ℂ) *
        Complex.exp (-((t * ‖ξ‖ ^ (2 * α) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) with hF
  set G : EuclideanSpace ℝ (Fin 3) → ℂ := fun ξ => Complex.I * (ξ j : ℂ) *
        Complex.exp (-((1 * ‖ξ‖ ^ (2 * α) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (⟪ξ, L • x⟫_ℝ : ℂ)) with hG
  have key : ∀ η, F (L • η) = (L : ℂ) * G η := by
    intro η
    simp only [hF, hG]
    have h1 : (L • η) j = L * η j := by simp
    have h2 : t * ‖L • η‖ ^ (2 * α) = 1 * ‖η‖ ^ (2 * α) := by
      rw [norm_smul, Real.norm_of_nonneg hLpos.le, Real.mul_rpow hLpos.le (norm_nonneg _),
        ← mul_assoc, hLp]
    have h3 : ⟪L • η, x⟫_ℝ = ⟪η, L • x⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right]
    rw [h1, h2, h3]
    push_cast
    ring
  have hint := Measure.integral_comp_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    F L (hR := hLpos.le)
  rw [fr3] at hint
  simp only [key] at hint
  rw [integral_const_mul] at hint
  have hF' : ∫ ξ, F ξ = (L : ℂ) ^ 4 * ∫ ξ, G ξ := by
    have h3 : (L ^ 3 : ℝ) ≠ 0 := by positivity
    rw [Complex.real_smul] at hint
    have : ∫ ξ, F ξ = ((L ^ 3 : ℝ) : ℂ) * ((L : ℂ) * ∫ ξ, G ξ) := by
      rw [hint, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h3, Complex.ofReal_one,
        one_mul]
    rw [this]
    push_cast
    ring
  unfold Kx
  change _ * ∫ ξ, F ξ = _ * (_ * ∫ ξ, G ξ)
  rw [hF']
  ring

lemma normK (α t : ℝ) (hα : 0 < α) (ht : 0 < t) (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖Kx α t j x‖ = (t ^ (-(2 * α)⁻¹)) ^ 4 * ‖Kx α 1 j (t ^ (-(2 * α)⁻¹) • x)‖ := by
  rw [part1 α t hα ht j x, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le]

lemma part2 (α t : ℝ) (hα : 0 < α) (ht : 0 < t) (j : Fin 3) :
    (∫ x : EuclideanSpace ℝ (Fin 3), ‖Kx α t j x‖) =
      t ^ (-(2 * α)⁻¹) * ∫ y : EuclideanSpace ℝ (Fin 3), ‖Kx α 1 j y‖ := by
  set L := t ^ (-(2 * α)⁻¹) with hL
  have hLpos : 0 < L := Real.rpow_pos_of_pos ht _
  simp only [normK α t hα ht j]
  rw [integral_const_mul]
  have hint := Measure.integral_comp_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (fun y => ‖Kx α 1 j y‖) L (hR := hLpos.le)
  rw [fr3, smul_eq_mul] at hint
  rw [hint, ← mul_assoc]
  have h4 : L ^ 4 * (L ^ 3)⁻¹ = L := by
    rw [pow_succ, mul_comm (L ^ 3) L, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  rw [h4]

lemma part3 (α t : ℝ) (hα : 0 < α) (ht : 0 < t) (j : Fin 3)
    (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (M : ℝ) (_hM : 0 ≤ M) (hφ : ∀ y, ‖φ y‖ ≤ M)
    (hK : Integrable (fun y => ‖Kx α 1 j y‖)) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖∫ y : EuclideanSpace ℝ (Fin 3), Kx α t j (x - y) * φ y‖ ≤
      t ^ (-(2 * α)⁻¹) * (∫ z : EuclideanSpace ℝ (Fin 3), ‖Kx α 1 j z‖) * M := by
  set L := t ^ (-(2 * α)⁻¹) with hL
  have hLpos : 0 < L := Real.rpow_pos_of_pos ht _
  have hKt : Integrable (fun y => ‖Kx α t j y‖) := by
    simp only [normK α t hα ht j]
    exact (hK.comp_smul hLpos.ne').const_mul _
  have hKt' : Integrable (fun y => ‖Kx α t j (x - y)‖ * M) :=
    (hKt.comp_sub_left x).mul_const M
  calc ‖∫ y : EuclideanSpace ℝ (Fin 3), Kx α t j (x - y) * φ y‖
      ≤ ∫ y, ‖Kx α t j (x - y)‖ * M := by
        apply norm_integral_le_of_norm_le hKt'
        refine Filter.Eventually.of_forall (fun y => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hφ y) (norm_nonneg _)
    _ = (∫ y, ‖Kx α t j y‖) * M := by
        rw [integral_mul_const, integral_sub_left_eq_self (fun y => ‖Kx α t j y‖)]
    _ = L * (∫ z : EuclideanSpace ℝ (Fin 3), ‖Kx α 1 j z‖) * M := by
        rw [part2 α t hα ht j]

end OMA.X206w5

theorem OMA.solution : type_of% @OMA.S_mo_346796.main := by
  intro α t hα ht K j
  exact ⟨fun x => OMA.X206w5.part1 α t hα ht j x, OMA.X206w5.part2 α t hα ht j,
    fun φ M hM hφ hK x _ => OMA.X206w5.part3 α t hα ht j φ M hM hφ hK x⟩
