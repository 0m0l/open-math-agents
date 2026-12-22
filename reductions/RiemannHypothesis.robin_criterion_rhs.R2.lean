import FormalConjectures.Paper.RiemannHypothesisEquivalents

-- Credit: @bigdegenenergy
namespace OMA.R_RiemannHypothesis_robin_criterion_rhs_R2

open Real
open scoped ArithmeticFunction.sigma

/-- Robin's inequality for prime integers above the cutoff. -/
def H1 : Prop :=
  ∀ n : ℕ, 5040 < n → n.Prime →
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)

/-- The open remainder: above the cutoff, every nonprime integer is composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 5040 < n → ¬ n.Prime →
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)

theorem prime_case : H1 := by
  intro n hn hp
  have hnR : (5040 : ℝ) < n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hdiv : σ 1 n = 1 + n := by
    simpa [Finset.sum_range_succ] using
      (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp)
  have hcoef : (3 / 2 : ℝ) < exp eulerMascheroniConstant := by
    have hhalf : (0 : ℝ) < eulerMascheroniConstant := by
      linarith [one_half_lt_eulerMascheroniConstant]
    linarith [one_half_lt_eulerMascheroniConstant, add_one_lt_exp hhalf.ne']
  have hexp3 : exp 3 < (27 : ℝ) := by
    calc
      exp 3 = exp 1 ^ 3 := by simpa using (exp_nat_mul 1 3)
      _ < 3 ^ 3 := pow_lt_pow_left₀ exp_one_lt_three (exp_pos _).le (by decide)
      _ = 27 := by norm_num
  have hlog : (3 : ℝ) < log n :=
    (lt_log_iff_exp_lt hnpos).2 (hexp3.trans (by linarith))
  have hloglog : (1 : ℝ) < log (log n) :=
    (lt_log_iff_exp_lt (by linarith : 0 < log n)).2 (exp_one_lt_three.trans hlog)
  calc
    (σ 1 n : ℝ) = 1 + (n : ℝ) := by rw [hdiv, Nat.cast_add, Nat.cast_one]
    _ ≤ (3 / 2 : ℝ) * n := by linarith
    _ < exp eulerMascheroniConstant * n := mul_lt_mul_of_pos_right hcoef hnpos
    _ ≤ exp eulerMascheroniConstant * n * log (log n) := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hloglog.le (mul_nonneg (exp_pos _).le hnpos.le))

theorem main : H1 → H2 → type_of% @RiemannHypothesis.robin_criterion_rhs := by
  intro h1 h2 n hn
  by_cases hp : n.Prime
  · exact h1 n hn hp
  · exact h2 n hn hp

end OMA.R_RiemannHypothesis_robin_criterion_rhs_R2
