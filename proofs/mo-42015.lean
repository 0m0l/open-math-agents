import OMAStatements.S_mo_42015
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_42015.main := by
  intro q hq ⟨I, h1, h2⟩
  have hf : (fun u : Matrix.unitaryGroup (Fin 2) ℂ => (u.val.det) * ((u⁻¹ * (1 : Matrix.unitaryGroup (Fin 2) ℂ)).val.det)) = fun _ => (1 : ℂ) * 1 := by
    funext u
    rw [mul_one, ← Matrix.det_mul]
    have : (u * u⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ).val = 1 := by rw [mul_inv_cancel]; rfl
    rw [← Submonoid.coe_mul, this, Matrix.det_one, mul_one]
  rw [hf, h1] at h2
  simp [OMA.S_mo_42015.rho, Matrix.det_diagonal, Fin.prod_univ_two] at h2
  exact hq (by simpa using h2)
