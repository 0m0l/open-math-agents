import OMAStatements.S_mo_224928
import Mathlib

open OMA.S_mo_224928 in
theorem OMA.solution : type_of% @OMA.S_mo_224928.main := by
  refine ⟨!![Complex.I, 0; 0, -Complex.I], ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · simp [Matrix.trace, Fin.sum_univ_two]
  · intro h
    have hU : (!![3/5, -4/5; 4/5, 3/5] : M) ∈ G := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_ofNat] <;> norm_num
      · simp [Matrix.det_fin_two]; norm_num
    have := congrFun (congrFun (h ⟨_, hU⟩ ⟨_, hU⟩) 0) 0
    simp [generator, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.vecMul, dotProduct, map_ofNat, Matrix.vecHead, Matrix.vecTail] at this
    have h2 := congrArg Complex.im this
    norm_num at h2
