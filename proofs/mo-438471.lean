import OMAStatements.S_mo_438471
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_438471.main := by
  refine ⟨fun A hA => ?_, isConnected_Ioi, isConnected_Iio, ?_⟩
  · have h00 := congrFun (congrFun hA 0) 0
    have h11 := congrFun (congrFun hA 1) 1
    have h10 := congrFun (congrFun hA 1) 0
    simp at h00 h11 h10
    have a0 : A 0 0 = 0 := by linarith
    have a1 : A 1 1 = 0 := by linarith
    refine ⟨A 0 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_438471.J] <;> linarith
    · rw [Matrix.det_fin_two, a0, a1]
      linear_combination (-A 0 1) * h10
  · ext t
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_setOf_eq]
    constructor
    · rintro (h | h)
      · exact h.ne'
      · exact h.ne
    · intro h
      rcases lt_or_gt_of_ne h with h | h
      · right
        exact h
      · left
        exact h
