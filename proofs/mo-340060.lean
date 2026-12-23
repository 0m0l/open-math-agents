import OMAStatements.S_mo_340060

open OMA.S_mo_340060

namespace OMA.P_mo_340060

lemma mu_sum (m : ℕ) (hm : 1 < m) :
    (∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ)^m) =
      1 / (riemannZeta (m : ℂ)).re := by
  have hs : 1 < (m : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast hm
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h
  have hc : LSeries (fun k : ℕ => (ArithmeticFunction.moebius k : ℂ)) (m : ℂ) =
      Complex.ofReal (∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ)^m) := by
    rw [Complex.ofReal_tsum]
    unfold LSeries
    apply tsum_congr
    intro k
    by_cases hk : k = 0
    · subst k
      simp [Nat.ne_of_gt (lt_trans Nat.zero_lt_one hm)]
    · rw [LSeries.term_of_ne_zero hk, Complex.cpow_natCast]
      push_cast
      rfl
  rw [hc] at h
  have hr := congrArg Complex.re h
  simp [Complex.mul_re] at hr
  rw [one_div]
  exact eq_inv_of_mul_eq_one_right hr

lemma matrix_summable (x : ℝ) :
    Summable (fun p : ℕ × ℕ =>
      (ArithmeticFunction.moebius p.2 : ℝ) / (p.2 : ℝ)^2 *
      ((-x / (p.2 : ℝ)^2)^p.1 / (p.1.factorial : ℝ))) := by
  have ha := NormedSpace.expSeries_div_summable |x|
  have hb : Summable (fun k : ℕ => 1 / (k : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  apply (ha.mul_of_nonneg hb (fun _ => by positivity) (fun _ => by positivity)).of_norm_bounded
  rintro ⟨n,k⟩
  by_cases hk : k = 0
  · subst k
    simp
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ)^2 := one_le_pow₀ hk1
  have hm : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)),
    abs_of_nonneg (Nat.cast_nonneg n.factorial : 0 ≤ (n.factorial : ℝ))]
  have h1 : |(ArithmeticFunction.moebius k : ℝ)| / (k : ℝ)^2 ≤ 1 / (k : ℝ)^2 :=
    div_le_div_of_nonneg_right hm (by positivity)
  have h2 : (|x| / (k : ℝ)^2)^n / (n.factorial : ℝ) ≤ |x|^n / (n.factorial : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (div_le_self (abs_nonneg x) hk2) n) (by positivity)
  rw [mul_comm (|x|^n / (n.factorial : ℝ))]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

end OMA.P_mo_340060

open OMA.P_mo_340060

theorem OMA.solution : type_of% @OMA.S_mo_340060.main := by
  intro x
  let f : ℕ → ℕ → ℝ := fun n k =>
    (ArithmeticFunction.moebius k : ℝ) / (k : ℝ)^2 *
      ((-x / (k : ℝ)^2)^n / (n.factorial : ℝ))
  have h : Summable (Function.uncurry f) := matrix_summable x
  have hk (k : ℕ) : (∑' n, f n k) =
      (ArithmeticFunction.moebius k : ℝ) / (k : ℝ)^2 * Real.exp (-x / (k : ℝ)^2) := by
    have he := NormedSpace.expSeries_div_hasSum_exp (-x / (k : ℝ)^2)
    rw [← Real.exp_eq_exp_ℝ] at he
    exact (he.mul_left ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)^2)).tsum_eq
  have hn (n : ℕ) : (∑' k, f n k) =
      1 / (riemannZeta (2 * ((n : ℂ) + 1))).re * ((-x)^n / (n.factorial : ℝ)) := by
    have he (k : ℕ) : f n k =
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ)^(2*(n+1)) * ((-x)^n / (n.factorial : ℝ)) := by
      dsimp [f]
      rw [div_pow, pow_mul, pow_succ]
      ring
    simp_rw [he]
    rw [tsum_mul_right, mu_sum (2*(n+1)) (by omega)]
    push_cast
    rfl
  constructor
  · exact h.prod_symm.prod.congr hk
  · have hh := h.prod.hasSum
    have hcomm := h.tsum_comm
    simp only [Function.uncurry] at hh
    simp_rw [hk] at hcomm
    rw [← hcomm] at hh
    have hh' := hh.mul_left (-x)
    have he : (fun n : ℕ => -x * (∑' k, f n k)) =
        (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) /
        ((riemannZeta (2 * ((n : ℂ) + 1))).re * Real.Gamma ((n : ℝ) + 1))) := by
      funext n
      rw [hn, Real.Gamma_nat_eq_factorial, neg_pow, pow_succ (-1 : ℝ), pow_succ x]
      ring
    rw [← he]
    exact hh'
