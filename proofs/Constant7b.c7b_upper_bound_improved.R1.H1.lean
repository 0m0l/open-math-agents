import OMAReductions.R_Constant7b_c7b_upper_bound_improved_R1

-- Step Constant7b.c7b_upper_bound_improved.R1.H1: hypothesis H1 of reduction Constant7b.c7b_upper_bound_improved.R1
-- Credit: @circular-reference-101
-- H1 := (∃ μ : ℝ≥0, (μ : ℝ≥0∞) < 10 ^ 143 ∧ ¬ LiouvilleWith μ (Real.Gamma (1 / 4))) →   Constant7b.C7b < 10 ^ 143

open ENNReal NNReal in
theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_improved_R1.H1 := by
  rintro ⟨μ, hμ, hL⟩
  refine lt_of_le_of_lt ?_ hμ
  unfold Constant7b.C7b Constant7a.irrationalityExponent
  apply sSup_le
  rintro _ ⟨p, hp, rfl⟩
  by_contra hlt
  push Not at hlt
  have hlt' : (μ : ℝ) < (p : ℝ) := by exact_mod_cast hlt
  exact hL (hp.mono hlt'.le)
