import FormalConjectures.ErdosProblems.«1004»

open Filter

theorem OMA.solution : type_of% @Erdos1004.erdos_1004.variants.le_of_isDistinctTotientRun := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1000] with n hn (hL : 1000 ≤ Real.log n) K hrun
  let z := (n : ℝ) ^ (3⁻¹ : ℝ)
  have hz1 : 1 ≤ z := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hz3 : z ^ 3 = n := Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  obtain ⟨_ | d, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (⌊z⌋₊ + 1) (by omega)
  · omega
  have hzd : z < d := (Nat.lt_floor_add_one z).trans_le (by exact_mod_cast (by omega : ⌊z⌋₊ + 1 ≤ d))
  have hdz : (d : ℝ) ≤ 2 * z + 1 := by
    have := Nat.floor_le (by positivity : 0 ≤ z)
    have : (d : ℝ) ≤ 2 * ⌊z⌋₊ + 1 := by exact_mod_cast (by omega : d ≤ 2 * ⌊z⌋₊ + 1)
    linarith
  obtain ⟨q, hq1, hq2, hq3⟩ : ∃ q, n < d ^ 2 * (q + 1) ∧ q * d ^ 2 ≤ n ∧ q < d :=
    ⟨n / d ^ 2, Nat.lt_mul_div_succ n (pow_pos (by omega) 2), Nat.div_mul_le_self n _,
      Nat.div_lt_of_lt_mul (by exact_mod_cast (by linarith [pow_lt_pow_left₀ hzd (by positivity) three_ne_zero] : (n : ℝ) < d ^ 2 * d))⟩
  have hK : K ≤ 2 * d ^ 2 := by
    by_contra! hK
    have heq : (d * (d * (q + 1))).totient = ((d + 1) * (d * (q + 1))).totient := by
      rw [Nat.totient_mul_of_prime_of_not_dvd hp fun h => (hp.dvd_mul.1 h).elim
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)), Nat.add_sub_cancel]
      have he := Nat.totient_gcd_mul_totient_mul d (d * (q + 1))
      rw [Nat.gcd_mul_right_right] at he
      exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.2 (by omega : 0 < d)) (by linarith)
    nlinarith [hrun ⟨by linarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith [Nat.mul_le_mul_left d hq3]⟩ heq]
  have : (K : ℝ) ≤ 18 * z ^ 2 := by
    have : (K : ℝ) ≤ 2 * d ^ 2 := by exact_mod_cast hK
    nlinarith [mul_le_mul hdz hdz (by positivity) (by positivity)]
  refine this.trans ((Real.log_le_log_iff (by positivity) (by positivity)).1 ?_)
  have hn0 : (0 : ℝ) < n := by positivity
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_rpow hn0,
    Real.log_div hn0.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 18),
    Real.rpow_le_self_of_one_le (by linarith : 1 ≤ Real.log n) (by norm_num : (1 / 3 : ℝ) ≤ 1)]
