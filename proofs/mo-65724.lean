import OMAStatements.S_mo_65724
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Algebra.Ring.Units

open OMA.S_mo_65724

theorem OMA.solution : type_of% @OMA.S_mo_65724.main := by
  classical
  intro G _ H hH
  refine ⟨Subgroup.normal_of_index_eq_two hH, ?_⟩
  let sign : G →* ℤˣ :=
    { toFun := fun g => if g ∈ H then 1 else -1
      map_one' := if_pos H.one_mem
      map_mul' := by
        intro a b
        by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;>
          simp [Subgroup.mul_mem_iff_of_index_two hH, ha, hb] }
  refine ⟨sign, fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · exact if_pos hg
  · exact if_neg hg
