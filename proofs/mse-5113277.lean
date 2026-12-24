import OMAStatements.S_mse_5113277

open OMA.S_mse_5113277 MeasureTheory
open scoped ENNReal NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_5113277.main) := by
  intro h
  let u : ℝ → Space → Space := fun t _ i => if i = 0 then t else 0
  let p : ℝ → Space → ℝ := fun _ x => -x 0
  have hs : SmoothUnforced 1 u p := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = 0 <;> simp only [u, hi, if_true, if_false] <;> fun_prop
    · unfold p
      fun_prop
    · intro x
      ext i
      simp [u]
    · intro t _ x
      simp [spatialDeriv, u]
    · intro t _ x i
      by_cases hi : i = 0
      · subst i
        simp [spatialDeriv, u, p, deriv_neg]
      · simp [spatialDeriv, u, p, hi, Function.update_of_ne (Ne.symm hi)]
  obtain ⟨C, hC⟩ := h 1 one_pos u p hs
  have hb := hC 1 zero_le_one
  simp [energy, u, lintegral_const, measure_univ_of_isAddLeftInvariant] at hb
