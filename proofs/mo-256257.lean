import OMAStatements.S_mo_256257

-- Problem: the intersection forms of P^1 x P^1 and the blown-up plane (MathOverflow 256257)
-- Upstream: formal-conjectures statements/mo-256257.lean (declaration OMA.S_mo_256257.main)
-- Credit: @yhay81
-- Over ℤ the (0,0) entry of Pᵀ H P is 2 P₀₀ P₁₀ ≠ 1; over ℂ take P = !![1, 1; 1/2, -1/2].

theorem OMA.solution : type_of% @OMA.S_mo_256257.main := by
  refine ⟨?_, !![1, 1; 1 / 2, -1 / 2], ?_, ?_⟩
  · rintro ⟨P, hP⟩
    have h := congrFun (congrFun hP 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    have h2 : (2 : ℤ) ∣ 1 := ⟨P 1 0 * P 0 0, by linarith⟩
    norm_num at h2
  · rw [Matrix.det_fin_two_of]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
