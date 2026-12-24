import OMAStatements.S_mo_65724
import Mathlib.GroupTheory.IndexNormal

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_65724.main := by
  intro G _ H hH
  refine ⟨Subgroup.normal_of_index_eq_two hH, ?_⟩
  refine ⟨{
    toFun := fun g => if g ∈ H then 1 else -1
    map_one' := by simp [H.one_mem]
    map_mul' := by
      intro x y
      by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;>
        simp [Subgroup.mul_mem_iff_of_index_two hH, hx, hy]
  }, ?_⟩
  intro g
  simp
