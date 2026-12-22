import OMAReductions.R_Green76_green_76_variants_exists_constant_R1_H1_R1

-- Step Green76.green_76.variants.exists_constant.R1.H1.R1.H1: hypothesis H1 of reduction Green76.green_76.variants.exists_constant.R1.H1.R1
-- Credit: @saundersashley201
-- H1 := (∃ m k : ℕ, ∀ A : Finset (ℝ × ℝ), ∃ A' : Finset (ℝ × ℝ),     (m + 1) * #A' ≤ m * #A ∧ Green76.HitsRichRectangles k A A') →   (∃ c : ℝ, c < 1 ∧ ∃ k : ℕ, ∀ A : Finset (ℝ × ℝ), ∃ A' : Finset (ℝ × ℝ),     (#A' : ℝ) ≤ c * #A ∧ Green76.HitsRichRectangles k A A')

open scoped Finset

theorem OMA.solution : OMA.R_Green76_green_76_variants_exists_constant_R1_H1_R1.H1 := by
  rintro ⟨m, k, h⟩
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨(m : ℝ) / ((m : ℝ) + 1), ?_, k, fun A => ?_⟩
  · rw [div_lt_one hm]
    linarith
  · obtain ⟨A', hcard, hhit⟩ := h A
    refine ⟨A', ?_, hhit⟩
    have hreal : ((m : ℝ) + 1) * (#A' : ℝ) ≤ (m : ℝ) * (#A : ℝ) := by
      exact_mod_cast hcard
    rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm]
    exact hreal
