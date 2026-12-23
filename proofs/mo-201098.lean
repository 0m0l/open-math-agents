import OMAStatements.S_mo_201098

open OMA.S_mo_201098

namespace OMA.P_mo_201098

lemma f_summable (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    Summable (fun k : ℕ => (-1 : ℝ)^k * x^((2 : ℕ)^k)) := by
  apply (summable_geometric_of_lt_one hx.le hx').of_norm_bounded
  intro k
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    Real.norm_of_nonneg hx.le]
  exact pow_le_pow_of_le_one hx.le hx'.le k.lt_two_pow_self.le

lemma f_square (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    f x + f (x^2) = x := by
  have h := (f_summable x hx hx').tsum_eq_zero_add
  have ht : (∑' k : ℕ, (-1 : ℝ)^(k+1) * x^((2 : ℕ)^(k+1))) =
      - f (x^2) := by
    unfold f
    rw [← tsum_neg]
    apply tsum_congr
    intro k
    rw [pow_succ (-1 : ℝ), pow_succ' (2 : ℕ), pow_mul]
    ring
  change f x = (-1 : ℝ)^0 * x^((2 : ℕ)^0) +
    (∑' k : ℕ, (-1 : ℝ)^(k+1) * x^((2 : ℕ)^(k+1))) at h
  rw [ht] at h
  simp at h
  linarith

lemma g_summable (x : ℝ) :
    Summable (fun j : ℕ => Real.log x ^ j / ((j.factorial : ℝ) * (1 + 2 ^ j))) := by
  apply (Real.summable_pow_div_factorial |Real.log x|).of_norm_bounded
  intro j
  have hp : (0 : ℝ) < j.factorial := by positivity
  have hq : (0 : ℝ) < (j.factorial : ℝ) * (1 + 2 ^ j) := by positivity
  simp only [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hq]
  apply div_le_div_of_nonneg_left (by positivity) hp
  nlinarith [show (0 : ℝ) ≤ 2^j by positivity]

lemma g_square (x : ℝ) (hx : 0 < x) : g x + g (x^2) = x := by
  unfold g
  rw [← (g_summable x).tsum_add (g_summable (x^2))]
  calc
    _ = ∑' j : ℕ, Real.log x ^ j / (j.factorial : ℝ) := by
      apply tsum_congr
      intro j
      rw [Real.log_pow, Nat.cast_ofNat, mul_pow]
      have hp : (0 : ℝ) < j.factorial := by positivity
      have hq : (0 : ℝ) < 1 + 2 ^ j := by positivity
      field_simp
      <;> ring
    _ = Real.exp (Real.log x) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    _ = x := Real.exp_log hx

lemma d_square (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    d (x^2) = -d x := by
  unfold d
  linarith [f_square x hx hx', g_square x hx]

end OMA.P_mo_201098

open OMA.P_mo_201098

theorem OMA.solution : type_of% @OMA.S_mo_201098.main := by
  intro x hx hx' h
  change d (x ^ ((2 : ℝ) ^ (h + 2))) = d (x ^ ((2 : ℝ) ^ h))
  have hy : 0 < x ^ ((2 : ℝ) ^ h) := by positivity
  have hy' : x ^ ((2 : ℝ) ^ h) < 1 :=
    Real.rpow_lt_one hx.le hx' (by positivity)
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul hx.le]
  have he : (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) * (2 : ℝ) := by
    rw [Real.rpow_two, pow_two]
  rw [he, Real.rpow_mul hy.le]
  simp only [Real.rpow_two]
  rw [d_square _ (by positivity) (pow_lt_one₀ hy.le hy' (by decide)),
    d_square _ hy hy', neg_neg]
