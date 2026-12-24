import OMAReductions.R_arxiv_2210_06768_R1

-- Step arxiv-2210.06768.R1.H1: hypothesis H1 of reduction arxiv-2210.06768.R1
-- Credit: @Deldor14

open Set Real MeasureTheory

theorem OMA.solution : OMA.R_arxiv_2210_06768_R1.H1 := by
  unfold OMA.R_arxiv_2210_06768_R1.H1 OMA.S_arxiv_2210_06768.eulerGompertz
  let f : ℝ → ℝ := fun t => exp (-t)
  have im : f '' Ioi 0 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨exp_pos _, exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩
    · intro hx
      exact ⟨-log x, neg_pos.mpr (log_neg hx.1 hx.2), by simp [f, exp_log hx.1]⟩
  have inj : InjOn f (Ioi 0) := by
    intro x _ y _ h
    exact neg_injective (Real.exp_injective h)
  have der : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt f (exp (-t) * (-1)) (Ioi 0) t :=
    fun t _ => ((hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).hasDerivWithinAt
  rw [← im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi der inj]
  simp only [f, Real.log_exp, mul_neg_one, abs_neg, abs_of_pos (exp_pos _), smul_eq_mul,
    sub_neg_eq_add, add_comm (1:ℝ), ← mul_div_assoc, mul_one]
