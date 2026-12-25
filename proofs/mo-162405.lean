import OMAStatements.S_mo_162405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_162405.main := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro a b D hD ha hlt
    dsimp only
    have hD0 : (0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD.le
    have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hsqD : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt hD0
    have hltR : (b : ℝ) ^ 2 * (D : ℝ) < (a : ℝ) ^ 2 := by exact_mod_cast hlt
    have habs : |(b : ℝ) * Real.sqrt (D : ℝ)| < (a : ℝ) := by
      have hsq : ((b : ℝ) * Real.sqrt (D : ℝ)) ^ 2 < (a : ℝ) ^ 2 := by
        rw [mul_pow, hsqD]; exact hltR
      exact abs_lt_of_sq_lt_sq hsq ha0.le
    have h1 : -(a : ℝ) + (b : ℝ) * Real.sqrt (D : ℝ) < 0 := by linarith [(abs_lt.mp habs).2]
    have h2 : -(a : ℝ) - (b : ℝ) * Real.sqrt (D : ℝ) < 0 := by linarith [(abs_lt.mp habs).1]
    have hprod : (-(a : ℝ) + (b : ℝ) * Real.sqrt (D : ℝ)) * (-(a : ℝ) - (b : ℝ) * Real.sqrt (D : ℝ)) =
        (a : ℝ) ^ 2 - (b : ℝ) ^ 2 * (D : ℝ) := by nlinarith [hsqD]
    exact ⟨h1, h2, by ring, hprod, by linarith⟩
  · intro p α hp hα
    refine ⟨?_, ?_⟩
    · calc ‖∑ i : Fin 4, α i‖
          ≤ ∑ i : Fin 4, ‖α i‖ := norm_sum_le _ _
        _ = ∑ _i : Fin 4, Real.sqrt p := Finset.sum_congr rfl fun i _ ↦ hα i
        _ = 4 * Real.sqrt p := by simp [Finset.sum_const, nsmul_eq_mul]
    · calc ‖∏ i : Fin 4, α i‖
          = ∏ i : Fin 4, ‖α i‖ := norm_prod _ _
        _ = ∏ _i : Fin 4, Real.sqrt p := Finset.prod_congr rfl fun i _ ↦ hα i
        _ = Real.sqrt p ^ 4 := by simp [Finset.prod_const]
        _ = (Real.sqrt p ^ 2) ^ 2 := by ring
        _ = p ^ 2 := by rw [Real.sq_sqrt hp]
