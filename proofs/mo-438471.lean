import OMAStatements.S_mo_438471
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_438471.main := by
  constructor
  · intro A hA
    have h00 : A 0 0 = - A 0 0 := by
      simpa using congrFun (congrFun hA 0) 0
    have h11 : A 1 1 = - A 1 1 := by
      simpa using congrFun (congrFun hA 1) 1
    have h10 : A 1 0 = - A 0 1 := by
      simpa using congrFun (congrFun hA 0) 1
    have h00' : A 0 0 = 0 := by linarith
    have h11' : A 1 1 = 0 := by linarith
    refine ⟨A 0 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_438471.J, h00', h11', h10]
    · rw [Matrix.det_fin_two]
      rw [h00', h11', h10]
      ring
  · constructor
    · exact isConnected_Ioi
    · constructor
      · exact isConnected_Iio
      · ext t
        simp
