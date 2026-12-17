import OMAStatements.S_mo_361190

open OMA.S_mo_361190

namespace OMA.P_mo_361190
end OMA.P_mo_361190

theorem OMA.solution : type_of% @OMA.S_mo_361190.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [g]
  · refine ⟨!![1, -1, 0; 0, 1, 0; 0, 0, 1], ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [g, Matrix.mul_apply, Fin.sum_univ_three]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [h]
  · refine ⟨!![1, 0, -1; 0, 1, 0; 0, 0, 1], ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [h, Matrix.mul_apply, Fin.sum_univ_three]
  · intro i
    fin_cases i <;> simp [g, h]
  · refine ⟨s, ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [s, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [s, g, h, Matrix.mul_apply, Fin.sum_univ_three]
  · rintro ⟨X, hU, ⟨B, _, h2⟩, hX⟩
    have e := congrFun (congrFun hX 0) 1
    simp [g, h, Matrix.mul_apply, Fin.sum_univ_three] at e
    have h21 : X 2 1 = 0 := hU 2 1 (by decide)
    have h10 : X 1 0 = 0 := hU 1 0 (by decide)
    have h20 : X 2 0 = 0 := hU 2 0 (by decide)
    have h00 : X 0 0 = 0 := by linear_combination e + h21
    have f := congrFun (congrFun h2 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, h00, h10, h20] at f
