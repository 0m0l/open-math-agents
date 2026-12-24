import OMAStatements.S_mo_127743

open OMA.S_mo_127743

theorem OMA.solution : type_of% @OMA.S_mo_127743.main := by
  intro U A B C M N
  refine ⟨?_, ?_, ?_⟩
  · intro z hz i j
    beta_reduce
    have h0 : (A z * 1 - 1 * A z) i j = 0 := by simp
    rw [h0]
    exact hasDerivAt_const z _
  · intro hM hN z hz i j
    beta_reduce
    have h := ((hN z hz i 0).fun_mul (hM z hz 0 j)).add ((hN z hz i 1).fun_mul (hM z hz 1 j))
    have hf : (fun t => (N t * M t) i j) = (fun t => N t i 0 * M t 0 j + N t i 1 * M t 1 j) := by
      funext t
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hf]
    refine h.congr_deriv ?_
    simp only [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two]
    ring
  · intro hM y hy z hz i
    beta_reduce
    have h := ((hM z hz i 0).fun_mul (hy z hz 0)).add ((hM z hz i 1).fun_mul (hy z hz 1))
    have hf : (fun t => (M t).mulVec (y t) i) = (fun t => M t i 0 * y t 0 + M t i 1 * y t 1) := by
      funext t
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hf]
    refine h.congr_deriv ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two]
    ring
