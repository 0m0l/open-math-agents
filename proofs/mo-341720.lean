import OMAStatements.S_mo_341720
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_341720.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_12 => rw [Matrix.det_fin_two]; simp [OMA.S_mo_341720.J]
  all_goals first
    | (intro z hz; simp [OMA.S_mo_341720.q, OMA.S_mo_341720.v]; positivity)
    | (intro h; have := congrFun h 0; simp [OMA.S_mo_341720.E, OMA.S_mo_341720.v, mulVec, dotProduct, Fin.sum_univ_two] at this)
    | (ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_341720.comm, OMA.S_mo_341720.E, OMA.S_mo_341720.F, OMA.S_mo_341720.H, OMA.S_mo_341720.J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> norm_num)
    | (ext i; fin_cases i <;> simp [OMA.S_mo_341720.F, OMA.S_mo_341720.H, OMA.S_mo_341720.v, mulVec, dotProduct, Fin.sum_univ_two])
    | (simp [OMA.S_mo_341720.q, OMA.S_mo_341720.v, OMA.S_mo_341720.E, mulVec, dotProduct, Fin.sum_univ_two])
