import OMAStatements.S_mo_376081

open OMA.S_mo_376081
open Filter

namespace OMA.P_mo_376081

lemma diff_formula (n k : ℕ) :
    forwardDiff n sample k = (-1 / 2 : ℝ)^n * (1 / 2 : ℝ)^k := by
  induction n generalizing k with
  | zero => simp [forwardDiff, sample]
  | succ n ih =>
    simp only [forwardDiff, ih]
    rw [pow_succ (-1 / 2 : ℝ), pow_succ (1 / 2 : ℝ)]
    ring

lemma term_formula (t : ℝ) (n : ℕ) :
    newtonTerm sample t n = (-1 / 2 : ℝ)^n * binomial t n := by
  simp [newtonTerm, diff_formula]

lemma term_succ (t : ℝ) (n : ℕ) :
    newtonTerm sample t (n+1) =
      newtonTerm sample t n * (-1 / 2) * (t - n) / (n+1) := by
  rw [term_formula, term_formula, binomial, pow_succ]
  ring

lemma newton_sum (t : ℝ) : Summable (newtonTerm sample t) := by
  apply summable_of_ratio_norm_eventually_le (r := 3/4) (by norm_num)
  rw [eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * |t|)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) ≤ n := by positivity
  have hb : |t - (n : ℝ)| ≤ 3 / 2 * ((n : ℝ) + 1) := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (le_refl |t|)]
  rw [term_succ, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  norm_num
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
  have hm := mul_le_mul_of_nonneg_left hb (abs_nonneg (newtonTerm sample t n))
  nlinarith

lemma cardinal_sum (t : ℝ) : Summable (cardinalTerm sample t) := by
  refine Summable.of_norm_bounded (g := fun n => 2 * (1/2 : ℝ)^n)
    (summable_geometric_two.mul_left 2) ?_
  intro n
  cases n with
  | zero =>
    simp only [cardinalTerm, sample, pow_zero, one_mul, Real.norm_eq_abs, mul_one]
    exact (Real.abs_sinc_le_one _).trans (by norm_num)
  | succ n =>
    rw [cardinalTerm, Real.norm_eq_abs, abs_mul, sample, abs_of_nonneg (by positivity)]
    rw [mul_comm (2 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h₁ := Real.abs_sinc_le_one (Real.pi * (t - ((n : ℝ) + 1)))
    have h₂ := Real.abs_sinc_le_one (Real.pi * (t + ((n : ℝ) + 1)))
    exact (abs_add_le _ _).trans (by linarith)

lemma binomial_neg_one (n : ℕ) : binomial (-1) n = (-1 : ℝ)^n := by
  induction n with
  | zero => simp [binomial]
  | succ n ih =>
    rw [binomial, ih, pow_succ]
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    apply (div_eq_iff h).2
    ring

lemma sinc_nat (n : ℕ) (hn : n ≠ 0) : Real.sinc (Real.pi * n) = 0 := by
  rw [mul_comm, Real.sinc_of_ne_zero (mul_ne_zero (by exact_mod_cast hn) Real.pi_ne_zero),
    Real.sin_nat_mul_pi, zero_div]

lemma card_one : cardinalTerm sample (-1) 1 = 1/2 := by
  rw [cardinalTerm]
  simp only [Nat.cast_zero]
  have h : Real.pi * (-1 - (0+1)) = -(Real.pi * (2 : ℕ))  := by norm_num
  rw [h, Real.sinc_neg, sinc_nat 2 (by decide)]
  norm_num [sample, Real.sinc_zero]

lemma card_other (n : ℕ) (hn : n ≠ 1) : cardinalTerm sample (-1) n = 0 := by
  cases n with
  | zero =>
    rw [cardinalTerm, show Real.pi * (-1) = -(Real.pi * (1 : ℕ)) by simp,
      Real.sinc_neg, sinc_nat 1 (by decide), mul_zero]
  | succ n =>
    have hn' : n ≠ 0 := by omega
    rw [cardinalTerm]
    have h : Real.pi * (-1 - ((n : ℝ) + 1)) = -(Real.pi * ((n + 2 : ℕ) : ℝ)) := by
      push_cast
      ring
    have h' : Real.pi * (-1 + ((n : ℝ) + 1)) = Real.pi * n := by ring
    rw [h, h', Real.sinc_neg, sinc_nat (n+2) (by omega), sinc_nat n hn', add_zero, mul_zero]

end OMA.P_mo_376081

open OMA.P_mo_376081

theorem OMA.solution : type_of% @OMA.S_mo_376081.main := by
  refine ⟨fun t => ⟨newton_sum t, cardinal_sum t⟩, ?_, ?_⟩
  · have h : newtonTerm sample (-1) = fun n => (1 / 2 : ℝ)^n := by
      funext n
      rw [term_formula, binomial_neg_one, ← mul_pow]
      norm_num
    rw [h, tsum_geometric_two]
  · rw [tsum_eq_single 1 (fun n hn => card_other n hn), card_one]
