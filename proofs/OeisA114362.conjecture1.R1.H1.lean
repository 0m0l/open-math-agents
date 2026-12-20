import OMAReductions.R_OeisA114362_conjecture1_R1

-- Step OeisA114362.conjecture1.R1.H1: Mathlib: zeta at s with re s > 1 is the sum of 1/(m+1)^s; the real series is summable with positive terms.

theorem OMA.solution : OMA.R_OeisA114362_conjecture1_R1.H1 := by
  intro n hn
  simp only
  have hs : Summable (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ) ^ n) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hn)
  refine ⟨?_, ?_⟩
  · rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; exact_mod_cast hn), Complex.ofReal_tsum]
    congr 1
    funext m
    rw [Complex.cpow_natCast]
    push_cast
    rfl
  · exact hs.tsum_pos (fun m => by positivity) 0 (by positivity)
