import OMAStatements.S_mo_358460
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_358460.main := by
  intro G _ _ n _ _ ρ w f
  unfold OMA.S_mo_358460.fourier OMA.S_mo_358460.laplacian
  have hB : ∑ x, (∑ g, w g * f (g⁻¹ * x)) • ((ρ x : Matrix n n ℂ)) =
      ∑ g, ∑ y, (w g * f y) • ((ρ g : Matrix n n ℂ) * ρ y) := by
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun x => ?_)
    simp only [Equiv.coe_mulLeft]
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
  have hA : ∑ x, (∑ g, w g * (f x - f (g⁻¹ * x))) • ((ρ x : Matrix n n ℂ)) =
      ∑ x, (∑ g, w g * f x) • ((ρ x : Matrix n n ℂ)) - ∑ x, (∑ g, w g * f (g⁻¹ * x)) • ((ρ x : Matrix n n ℂ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sub_smul, ← Finset.sum_sub_distrib]
    simp [mul_sub]
  rw [hA, hB, sub_mul, Finset.sum_mul]
  congr 1
  · rw [smul_mul_assoc, Matrix.one_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, smul_smul]
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_mul_smul_comm]
