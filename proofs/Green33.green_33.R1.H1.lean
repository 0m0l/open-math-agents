-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Green33_green_33_R1
/-! The squared cardinality bound gives the required approximation along additive bases. -/

theorem OMA.solution : OMA.R_Green33_green_33_R1.H1 := by
  intro h ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  rw [Filter.frequently_atTop]
  intro Q
  obtain ⟨q, hQ, A, hA, hb⟩ := h (n + 1) (by omega) Q
  refine ⟨q, hQ, A, hA, ?_⟩
  let x := (A.card : ℝ) / Real.sqrt q
  have hq : 0 < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
  have ht := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hfactor : 1 ≤ x + Real.sqrt 2 := by
    have := Real.sqrt_nonneg 2
    nlinarith
  have hreal : ((n : ℝ) + 1) * |(A.card : ℝ)^2 - 2 * q| ≤ q := by
    exact_mod_cast hb
  change |x - Real.sqrt 2| < ε
  apply lt_of_le_of_lt _ hn
  calc
    |x - Real.sqrt 2| ≤ |x - Real.sqrt 2| * (x + Real.sqrt 2) :=
      le_mul_of_one_le_right (abs_nonneg _) hfactor
    _ = |x^2 - 2| := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ x + Real.sqrt 2), ← abs_mul]
      congr 1
      nlinarith
    _ = |((A.card : ℝ)^2 - 2 * q) / q| := by
      congr 1
      dsimp [x]
      rw [div_pow, Real.sq_sqrt hq.le]
      field_simp
    _ = |(A.card : ℝ)^2 - 2 * q| / q := by rw [abs_div, abs_of_pos hq]
    _ ≤ 1 / ((n : ℝ) + 1) := by
      apply (div_le_div_iff₀ hq (by positivity)).2
      linarith
