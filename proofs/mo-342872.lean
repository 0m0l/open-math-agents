import OMAStatements.S_mo_342872
import Mathlib
open OMA.S_mo_342872

/-- Counterexample: four arrows from vertex 0 to 1 and five from 1 to 2; the inverse Cartan matrix is
`!![1, -4, 20; 0, 1, -5; 0, 0, 1]`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342872.main) := fun h => by
  have h3 := h 3 !![0, 4, 0; 0, 0, 5; 0, 0, 0] (by simp [Fin.forall_fin_succ])
  rw [Matrix.inv_eq_right_inv (B := !![1, -4, 20; 0, 1, -5; 0, 0, 1]) (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cartan, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply] <;> norm_num)] at h3
  simp [cartan, Fin.sum_univ_three, Matrix.one_apply] at h3
  norm_num at h3
