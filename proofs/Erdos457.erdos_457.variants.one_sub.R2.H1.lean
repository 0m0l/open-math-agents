-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos457_erdos_457_variants_one_sub_R2

/-! Convert the cleared-denominator bound into the one-minus-epsilon threshold for Erdos 457. -/

theorem OMA.solution : OMA.R_Erdos457_erdos_457_variants_one_sub_R2.H1 := by
  rintro ⟨m, hm⟩
  refine ⟨1 / ((m : ℝ) + 1), by positivity, hm.mono fun n hn => ?_⟩
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hdiv : (1 - 1 / ((m : ℝ) + 1)) * Real.log n ^ 2 = ((m : ℝ) * Real.log n ^ 2) / ((m : ℝ) + 1) := by
    field_simp
    ring
  rw [hdiv, lt_div_iff₀ hm1]
  linarith
