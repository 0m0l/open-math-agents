import OMAReductions.R_Erdos734_erdos_734_R2

open Filter Asymptotics

theorem OMA.solution :
    OMA.R_Erdos734_erdos_734_R2.H1 := by
  rintro ⟨C, hev⟩
  refine ⟨Real.sqrt (C : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hev] with n ⟨H, hpbd, hlt, hcount⟩
  refine ⟨H, hpbd, hlt, fun t => ?_⟩
  have h1 : (({e ∈ H | e.card = t}.card : ℝ)) ^ 2 ≤ (Real.sqrt (C : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg C), Real.sq_sqrt (Nat.cast_nonneg n)]
    exact_mod_cast hcount t
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (Nat.cast_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h2
  nlinarith [Real.sqrt_nonneg (n : ℝ)]
