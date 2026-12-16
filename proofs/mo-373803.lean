import OMAStatements.S_mo_373803
import Mathlib
-- Credit: @pankajarm

noncomputable def rotOMA : Module.End ℝ (Fin 2 → ℝ) :=
  Matrix.toLin' !![0, -1; 1, 0]

theorem rotOMA_noEig (μ : ℝ) : ¬ rotOMA.HasEigenvalue μ := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv0 := hv.2
  have he := hv.apply_eq_smul
  have e0 := congrFun he 0
  have e1 := congrFun he 1
  simp [rotOMA, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
  apply hv0
  have hy : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 0), sq_nonneg μ]
  have hx : v 0 = 0 := by rw [hy] at e1; linarith
  ext i; fin_cases i <;> simp [hx, hy]

theorem OMA.solution : type_of% @OMA.S_mo_373803.main := by
  refine ⟨?_, ⟨rotOMA, rotOMA_noEig⟩⟩
  intro V _ _ _ _ T
  exact Module.End.exists_eigenvalue T
