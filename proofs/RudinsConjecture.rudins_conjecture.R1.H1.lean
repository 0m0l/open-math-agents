import OMAReductions.R_RudinsConjecture_rudins_conjecture_R1

open Filter Asymptotics

theorem OMA.solution :
    OMA.R_RudinsConjecture_rudins_conjecture_R1.H1 := by
  rintro ⟨C, hC⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.sqrt (C : ℝ), Eventually.of_forall fun N => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← Real.sqrt_mul (Nat.cast_nonneg C)]
  have h1 : (RudinsConjecture.Qmax N : ℝ) ^ 2 ≤ (C : ℝ) * (N : ℝ) := by exact_mod_cast hC N
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h2
