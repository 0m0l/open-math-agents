import OMAStatements.S_mo_75599
import Mathlib

open OMA.S_mo_75599 in
theorem OMA.solution : type_of% @OMA.S_mo_75599.main := by
  refine ⟨fun R _ _ => ?_, fun R S _ _ _ _ φ f => rfl⟩
  let H : R → (ℤ →+ Split R) := fun r =>
    { toFun := fun n => ⟨0, n • r⟩
      map_zero' := by ext <;> simp
      map_add' := by intro m n; ext <;> simp [add_smul] }
  have hH : ∀ r, H r ∈ sections R := by
    intro r n
    ext
    · simp [H, QuadraticAlgebra.re_star]
    · simp [H, QuadraticAlgebra.im_star]
  have hre : ∀ f : sections R, (f.1 1).re = 0 := by
    intro f
    have h := congrArg QuadraticAlgebra.re (f.2 1)
    rw [QuadraticAlgebra.re_star, map_neg] at h
    simp at h
    have h2 : (2 : R) * (f.1 1).re = 0 := by linear_combination h
    have : (f.1 1).re = (algebraMap ℚ R 2⁻¹) * (2 * (f.1 1).re) := by
      rw [← mul_assoc, show (2 : R) = algebraMap ℚ R 2 from (map_ofNat _ 2).symm, ← map_mul]; norm_num
    rw [this, h2, mul_zero]
  refine ⟨{ toFun := fun f => (f.1 1).im
            invFun := fun r => ⟨H r, hH r⟩
            left_inv := fun f => ?_
            right_inv := fun r => by simp [H]
            map_add' := fun f g => rfl }, fun f => rfl⟩
  apply Subtype.ext
  apply AddMonoidHom.ext_int
  ext
  · simp [H, hre f]
  · simp [H]
