import OMAReductions.R_Irrational_irrational_eulerMascheroniConstant_R2

/-! The logarithms cancel in twice the nth harmonic sum minus the n²th.
The upper and lower monotone sequences defining Euler's constant bound
its approximation error by the logarithm of 1 + 1/n. -/

private theorem harmonic_error (n : ℕ) (hn : 0 < n) :
    0 < (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant ∧
    (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant < 1 / (n : ℝ) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlo := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hhi := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  simp only [Real.eulerMascheroniSeq', if_neg hn.ne'] at hhi
  unfold Real.eulerMascheroniSeq at hlo
  have logdiff : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div (by positivity : (n : ℝ) + 1 ≠ 0) hnR.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (n : ℝ) + 1) hnR)
    have eq : ((n : ℝ) + 1) / n - 1 = 1 / (n : ℝ) := by field_simp <;> ring
    rwa [eq] at h
  constructor <;> linarith

theorem OMA.solution : OMA.R_Irrational_irrational_eulerMascheroniConstant_R2.H1 := by
  intro N hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨h1, h2⟩ := harmonic_error N hN
  obtain ⟨h3, h4⟩ := harmonic_error (N ^ 2) (by positivity)
  have hpow : Real.log (((N ^ 2 : ℕ) : ℝ)) = 2 * Real.log N := by
    push_cast
    rw [Real.log_pow]
    norm_num
  rw [hpow] at h3 h4
  rw [Nat.cast_pow] at h4
  have hrecip : (1 : ℝ) / (N : ℝ)^2 ≤ 1 / (N : ℝ) :=
    one_div_le_one_div_of_le hNR (by nlinarith)
  have hhalf : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  rw [show (2 : ℝ) / N = 2 * (1 / (N : ℝ)) by ring, abs_lt]
  constructor <;> linarith only [h1, h2, h3, h4, hrecip, hhalf]
