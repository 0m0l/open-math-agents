import OMAStatements.S_mo_245331
import Mathlib

-- Problem: Bott-type projections in $C^*$-algebras
-- Upstream: formal-conjectures statements/mo-245331.lean:0 (declaration OMA.S_mo_245331.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_245331.main := by
  intro h
  set a : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0] with ha
  have hs : star a = !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, Matrix.star_apply]
  have hM : a * star a + 1 = !![2, 0; 0, 1] := by
    rw [hs, ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      norm_num
  have hinv : (a * star a + 1)⁻¹ = !![1/2, 0; 0, 1] := by
    rw [hM]
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hu : IsUnit (a * star a + 1) := by
    rw [hM, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    norm_num
  have key := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ => M (Sum.inl 0) (Sum.inl 0))
    (h a hu)
  rw [hinv, hs] at key
  simp [Matrix.fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two, ha] at key

