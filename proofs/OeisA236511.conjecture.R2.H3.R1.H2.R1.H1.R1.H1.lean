import OMAReductions.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H1_R1

-- Chebyshev lower bound psi(N) >= 0.9 N for N >= 2^25, via the classical combination
-- log(30m)! - log(15m)! - log(10m)! - log(6m)! + log m! (Chebyshev 1852).

namespace OMA.Sol_OeisA236511_cheb

lemma log_fact_sum (M : ℕ) :
    Real.log (M.factorial : ℝ) = ∑ n ∈ Finset.Ioc 0 M, Real.log (n : ℝ) := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le k), Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), ← ih]
    ring

lemma log_fact_eq (M K : ℕ) (hMK : M ≤ K) :
    Real.log (M.factorial : ℝ) =
      ∑ n ∈ Finset.Icc 1 K, ArithmeticFunction.vonMangoldt n * ((M / n : ℕ) : ℝ) := by
  rw [log_fact_sum]
  have h2 := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum ArithmeticFunction.vonMangoldt M
  rw [ArithmeticFunction.vonMangoldt_mul_zeta] at h2
  simp only [ArithmeticFunction.log_apply] at h2
  rw [h2]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
    omega
  · intro n hn hn'
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn hn'
    have : M / n = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]; simp

lemma coef_le (q : ℕ) :
    (q : ℝ) - ((q / 2 : ℕ) : ℝ) - ((q / 3 : ℕ) : ℝ) - ((q / 5 : ℕ) : ℝ)
      + ((q / 30 : ℕ) : ℝ) ≤ 1 := by
  have h : q + q / 30 ≤ 1 + q / 2 + q / 3 + q / 5 := by omega
  have h' : ((q + q / 30 : ℕ) : ℝ) ≤ ((1 + q / 2 + q / 3 + q / 5 : ℕ) : ℝ) := by
    exact_mod_cast h
  simp only [Nat.cast_add, Nat.cast_one] at h'
  linarith

lemma comb_le_psi (m : ℕ) :
    Real.log ((30 * m).factorial : ℝ) - Real.log ((15 * m).factorial : ℝ)
      - Real.log ((10 * m).factorial : ℝ) - Real.log ((6 * m).factorial : ℝ)
      + Real.log (m.factorial : ℝ) ≤
    ∑ n ∈ Finset.Icc 1 (30 * m), ArithmeticFunction.vonMangoldt n := by
  rw [log_fact_eq (30 * m) (30 * m) le_rfl, log_fact_eq (15 * m) (30 * m) (by omega),
    log_fact_eq (10 * m) (30 * m) (by omega), log_fact_eq (6 * m) (30 * m) (by omega),
    log_fact_eq m (30 * m) (by omega)]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  have e2 : 15 * m / n = 30 * m / n / 2 := by
    rw [Nat.div_right_comm]; congr 1; omega
  have e3 : 10 * m / n = 30 * m / n / 3 := by
    rw [Nat.div_right_comm]; congr 1; omega
  have e5 : 6 * m / n = 30 * m / n / 5 := by
    rw [Nat.div_right_comm]; congr 1; omega
  have e30 : m / n = 30 * m / n / 30 := by
    rw [Nat.div_right_comm]; congr 1; omega
  rw [e2, e3, e5, e30]
  have hc := coef_le (30 * m / n)
  have hL : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have := mul_le_mul_of_nonneg_left hc hL
  linarith

lemma log_fact_lower (n : ℕ) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) hpos.le n
  have h2 : Real.log ((n : ℝ) ^ n / n.factorial) ≤ n := by
    have := Real.log_le_log (by positivity) h
    rwa [Real.log_exp] at this
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at h2
  linarith

lemma log_fact_upper (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n - n + Real.log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hx : 1 - (((k : ℝ) + 1) / k)⁻¹ ≤ Real.log (((k : ℝ) + 1) / k) :=
      Real.one_sub_inv_le_log_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at hx
    have hinv : (((k : ℝ) + 1) / k)⁻¹ = 1 - 1 / ((k : ℝ) + 1) := by
      field_simp; ring
    have h1 : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log k := by
      rw [hinv] at hx; linarith
    have key : 1 ≤ ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 1) - Real.log k) := by
      calc (1 : ℝ) = ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    push_cast
    nlinarith [key, ih]

lemma log_pow_le {a b : ℝ} {i j : ℕ} (ha : 0 < a) (h : a ^ i ≤ b ^ j) :
    (i : ℝ) * Real.log a ≤ (j : ℝ) * Real.log b := by
  have := Real.log_le_log (by positivity) h
  rwa [Real.log_pow, Real.log_pow] at this

lemma log_le_aux (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / 1024 + 6 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / 1024 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at h
  have h1024 : Real.log 1024 = 10 * Real.log 2 := by
    rw [show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  linarith

lemma main_bound (m : ℕ) (hm : 1000 ≤ m) :
    (27 : ℝ) * m + 27 ≤ ∑ n ∈ Finset.Icc 1 (30 * m), ArithmeticFunction.vonMangoldt n := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmR : (1000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcomb := comb_le_psi m
  have l30 := log_fact_lower (30 * m)
  have l1 := log_fact_lower m
  have u15 := log_fact_upper (15 * m) (by omega)
  have u10 := log_fact_upper (10 * m) (by omega)
  have u6 := log_fact_upper (6 * m) (by omega)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at l30 u15 u10 u6
  have d30 : Real.log (30 * (m : ℝ)) = Real.log 2 + Real.log 3 + Real.log 5 + Real.log m := by
    rw [show (30 : ℝ) * m = 2 * 3 * 5 * m by ring, Real.log_mul (by positivity) hm0.ne',
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have d15 : Real.log (15 * (m : ℝ)) = Real.log 3 + Real.log 5 + Real.log m := by
    rw [show (15 : ℝ) * m = 3 * 5 * m by ring, Real.log_mul (by positivity) hm0.ne',
      Real.log_mul (by norm_num) (by norm_num)]
  have d10 : Real.log (10 * (m : ℝ)) = Real.log 2 + Real.log 5 + Real.log m := by
    rw [show (10 : ℝ) * m = 2 * 5 * m by ring, Real.log_mul (by positivity) hm0.ne',
      Real.log_mul (by norm_num) (by norm_num)]
  have d6 : Real.log (6 * (m : ℝ)) = Real.log 2 + Real.log 3 + Real.log m := by
    rw [show (6 : ℝ) * m = 2 * 3 * m by ring, Real.log_mul (by positivity) hm0.ne',
      Real.log_mul (by norm_num) (by norm_num)]
  rw [d30] at l30
  rw [d15] at u15
  rw [d10] at u10
  rw [d6] at u6
  have b2lo : (0.6931 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have b2hi : Real.log 2 ≤ (0.6932 : ℝ) := by
    have := Real.log_two_lt_d9; linarith
  have b3lo : (11 / 7 : ℝ) * Real.log 2 ≤ Real.log 3 := by
    have := log_pow_le (a := 2) (b := 3) (i := 11) (j := 7) (by norm_num) (by norm_num)
    push_cast at this; linarith
  have b5lo : (16 / 7 : ℝ) * Real.log 2 ≤ Real.log 5 := by
    have := log_pow_le (a := 2) (b := 5) (i := 16) (j := 7) (by norm_num) (by norm_num)
    push_cast at this; linarith
  have b3hi : Real.log 3 ≤ 2 * Real.log 2 := by
    have := log_pow_le (a := 3) (b := 2) (i := 1) (j := 2) (by norm_num) (by norm_num)
    push_cast at this; linarith
  have b5hi : Real.log 5 ≤ 3 * Real.log 2 := by
    have := log_pow_le (a := 5) (b := 2) (i := 1) (j := 3) (by norm_num) (by norm_num)
    push_cast at this; linarith
  have bm := log_le_aux (m : ℝ) hm0
  have p2 : (m : ℝ) * (0.6931 : ℝ) ≤ (m : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left b2lo hm0.le
  have p3 : (m : ℝ) * ((11 / 7 : ℝ) * Real.log 2) ≤ (m : ℝ) * Real.log 3 :=
    mul_le_mul_of_nonneg_left b3lo hm0.le
  have p5 : (m : ℝ) * ((16 / 7 : ℝ) * Real.log 2) ≤ (m : ℝ) * Real.log 5 :=
    mul_le_mul_of_nonneg_left b5lo hm0.le
  nlinarith [p2, p3, p5, bm, b3hi, b5hi, b2hi, hcomb, l30, l1, u15, u10, u6, hmR]

end OMA.Sol_OeisA236511_cheb

theorem OMA.solution : OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H1_R1.H1
  intro N hN
  have hN' : 33554432 ≤ N := by norm_num at hN; exact hN
  have hdm : 30 * (N / 30) ≤ N := Nat.mul_div_le N 30
  have hlt : N ≤ 30 * (N / 30) + 30 := by omega
  have hm : 1000 ≤ N / 30 := by omega
  have hb := OMA.Sol_OeisA236511_cheb.main_bound (N / 30) hm
  have hmono : ∑ n ∈ Finset.Icc 1 (30 * (N / 30)), ArithmeticFunction.vonMangoldt n ≤
      ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Icc_subset_Icc_right hdm
    · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg
  have hNR : (N : ℝ) ≤ 30 * ((N / 30 : ℕ) : ℝ) + 30 := by exact_mod_cast hlt
  linarith
