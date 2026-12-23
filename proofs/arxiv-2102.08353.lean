import OMAStatements.S_arxiv_2102_08353

open OMA.S_arxiv_2102_08353

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_08353.main := by
  intro m j hm hj hj' y
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hjR : (m : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hj
  have hjR' : (j : ℝ) ≤ 2 * (m : ℝ) + 2 := by exact_mod_cast hj'
  let n := nn m j
  let d := KK m + y ^ 2
  have hn : 0 ≤ n := by dsimp [n, nn]; linarith
  have hn' : 2 * n ≤ (m : ℝ) := by dsimp [n, nn]; linarith
  have hms : (m : ℝ) ≤ (m : ℝ)^2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by linarith) (sub_nonneg.mpr hmR)]
  have hd : 20 * (m : ℝ)^2 ≤ d := by dsimp [d, KK]; nlinarith [sq_nonneg y]
  have hd20 : 20 ≤ d := by linarith
  have hdp : 0 < d := by linarith
  have hfirst : -(1 : ℝ)/20 ≤ -2 * n / d := by
    apply (le_div_iff₀ hdp).2
    linarith
  have hrest : 0 ≤ 2 * n * (n - 1) * y ^ 2 / d ^ 2 + n * y ^ 2 / d := by
    rw [show 2 * n * (n - 1) * y ^ 2 / d ^ 2 + n * y ^ 2 / d =
      n * y ^ 2 * (2 * (n - 1) + d) / d ^ 2 by field_simp <;> ring]
    exact div_nonneg (mul_nonneg (mul_nonneg hn (sq_nonneg y)) (by linarith)) (sq_nonneg d)
  change (m : ℝ) + 1 - 1 / 20 ≤ -2 * n / d + 2 * n * (n - 1) * y ^ 2 / d ^ 2 +
    n * y ^ 2 / d + j - 1
  linarith
