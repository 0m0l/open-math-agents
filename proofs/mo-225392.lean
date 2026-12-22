import OMAStatements.S_mo_225392
import Mathlib
open OMA.S_mo_225392 in
theorem OMA.solution : type_of% @OMA.S_mo_225392.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext m
    simp only [upper, lower, torus, Set.mem_inter_iff, Set.mem_setOf_eq]
    tauto
  · intro h
    have : (!![1,1;0,1] : Mat) ∈ upper := by
      simp [upper, Matrix.det_fin_two_of]
    rw [h] at this
    simp [lower] at this
  · intro t ht
    simp [upper, lower, Matrix.det_fin_two_of, ht]
