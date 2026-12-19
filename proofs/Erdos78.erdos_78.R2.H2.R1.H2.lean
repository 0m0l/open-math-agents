import OMAReductions.R_Erdos78_erdos_78_R2_H2_R1

/-! Counting lemma: `C(⌈C log n⌉/2, ⌈c log n⌉) > n^d` for large `C`.
Take `A = ⌈exp((d+1)/c)⌉`, so `A^j ≥ n^(d+1)` when `j ≥ c log n`, and `A^j ≤ C((A+1)j, j)`
(from `j! C(N,j) ≥ (N+1-j)^j` and `j! ≤ j^j`). The constant `C = 2(A+1)c + 2(A+1) + 2` makes
`(A+1)j ≤ ⌈C log n⌉/2` once `log n ≥ 1`. -/

open Filter Real

namespace OMA.Proof_Erdos78_erdos_78_R2_H2_R1_H2

/-- `A ^ j ≤ C((A+1) j, j)`: from `j! · C(N, j) = N(N-1)…(N-j+1) ≥ (N+1-j)^j ≥ (A j)^j ≥ A^j · j!`. -/
lemma pow_le_choose_mul (A j : ℕ) : A ^ j ≤ ((A + 1) * j).choose j := by
  have h1 := Nat.pow_sub_le_descFactorial ((A + 1) * j) j
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have hAj : A * j ≤ (A + 1) * j + 1 - j := by
    have : (A + 1) * j = A * j + j := by ring
    omega
  have h2 : A ^ j * j.factorial ≤ ((A + 1) * j + 1 - j) ^ j :=
    calc A ^ j * j.factorial ≤ A ^ j * j ^ j := Nat.mul_le_mul_left _ (Nat.factorial_le_pow j)
      _ = (A * j) ^ j := (mul_pow A j j).symm
      _ ≤ _ := Nat.pow_le_pow_left hAj j
  have h3 : A ^ j * j.factorial ≤ ((A + 1) * j).choose j * j.factorial := by
    rw [mul_comm (Nat.choose _ _)]; exact h2.trans h1
  exact Nat.le_of_mul_le_mul_right h3 (Nat.factorial_pos j)

theorem main : ∀ c : ℝ, 0 < c → ∀ d : ℕ, ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    n ^ d < (⌈C * log n⌉₊ / 2).choose ⌈c * log n⌉₊ := by
  intro c hc d
  set A : ℕ := ⌈exp ((d + 1) / c)⌉₊ with hA
  have hAexp : exp ((d + 1) / c) ≤ A := Nat.le_ceil _
  have hApos : (0 : ℝ) < A := lt_of_lt_of_le (exp_pos _) hAexp
  have hlogA : (d + 1) / c ≤ log A := by
    rw [← log_exp ((d + 1) / c)]; exact log_le_log (exp_pos _) hAexp
  have hdc : 0 ≤ (d + 1) / c := by positivity
  refine ⟨2 * (A + 1) * c + 2 * (A + 1) + 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : 1 ≤ log (n : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by linarith [exp_one_lt_d9])
  have hlogpos : 0 ≤ c * log (n : ℝ) := by positivity
  have hj : (⌈c * log n⌉₊ : ℝ) < c * log n + 1 := Nat.ceil_lt_add_one hlogpos
  have hjge : c * log n ≤ (⌈c * log n⌉₊ : ℝ) := Nat.le_ceil _
  have hM : (2 * (A + 1) * c + 2 * (A + 1) + 2) * log n ≤
      (⌈(2 * (A + 1) * c + 2 * (A + 1) + 2) * log n⌉₊ : ℝ) := Nat.le_ceil _
  have hRj : (A + 1) * ⌈c * log n⌉₊ ≤ ⌈(2 * (A + 1) * c + 2 * (A + 1) + 2) * log n⌉₊ / 2 := by
    have hreal : (2 * ((A + 1) * ⌈c * log n⌉₊) + 1 : ℝ) ≤
        ⌈(2 * (A + 1) * c + 2 * (A + 1) + 2) * log n⌉₊ := by
      have hA1 : (0 : ℝ) ≤ (A : ℝ) + 1 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hj.le hA1,
        mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (A : ℝ) + 4) (sub_nonneg.mpr hlog1)]
    have hnat : 2 * ((A + 1) * ⌈c * log n⌉₊) + 1 ≤
        ⌈(2 * (A + 1) * c + 2 * (A + 1) + 2) * log n⌉₊ := by exact_mod_cast hreal
    omega
  have hchoose := (pow_le_choose_mul A ⌈c * log n⌉₊).trans (Nat.choose_le_choose _ hRj)
  have hreal : (n : ℝ) ^ d < (A : ℝ) ^ ⌈c * log n⌉₊ := by
    have hnpos : (0 : ℝ) < n := by linarith
    rw [← exp_log (pow_pos hnpos d), ← exp_log (pow_pos hApos _), exp_lt_exp, log_pow, log_pow]
    have hk : ((d : ℝ) + 1) * log n ≤ (⌈c * log n⌉₊ : ℝ) * log A :=
      calc ((d : ℝ) + 1) * log n = (c * log n) * ((d + 1) / c) := by field_simp
        _ ≤ (⌈c * log n⌉₊ : ℝ) * log A :=
          mul_le_mul hjge hlogA hdc (Nat.cast_nonneg _)
    nlinarith
  have hnat : n ^ d < A ^ ⌈c * log n⌉₊ := by exact_mod_cast hreal
  exact lt_of_lt_of_le hnat hchoose

end OMA.Proof_Erdos78_erdos_78_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos78_erdos_78_R2_H2_R1.H2 :=
  OMA.Proof_Erdos78_erdos_78_R2_H2_R1_H2.main
