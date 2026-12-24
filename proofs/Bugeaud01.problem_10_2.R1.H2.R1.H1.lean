import OMAReductions.R_Bugeaud01_problem_10_2_R1_H2_R1
import Mathlib

/-!
# Factorial approximants to powers of e

Bound the Taylor remainder at one and amplify the error by at most 10 per
power. Even after multiplying by exp n the error is bounded by 2 * 300^n / n!.
-/

open Filter Finset Real

private lemma amplify (x y : ℝ) (hx : |x| ≤ 5) (hy : |y| ≤ 5) (k : ℕ) :
    |x^k - y^k| ≤ 10^k * |x-y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh : |y^k| ≤ 10^k := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg y) (by linarith) k
    calc
      _ = |x * (x^k-y^k) + y^k * (x-y)| := by congr 1; ring
      _ ≤ |x| * |x^k-y^k| + |y^k| * |x-y| := by
        simpa only [abs_mul] using abs_add_le (x * (x^k-y^k)) (y^k * (x-y))
      _ ≤ 5 * (10^k * |x-y|) + 10^k * |x-y| := by gcongr
      _ ≤ _ := by rw [pow_succ]; nlinarith [show 0 ≤ (10:ℝ)^k * |x-y| by positivity]

private lemma approx (n : ℕ) :
    |exp 1 - (↑(∑ i ∈ range (n+1), n.factorial / i.factorial) : ℝ) / n.factorial| ≤
      2 / (n.factorial : ℝ) := by
  have e : (↑(∑ i ∈ range (n+1), n.factorial / i.factorial) : ℝ) / n.factorial =
      ∑ i ∈ range (n+1), (1:ℝ)^i / i.factorial := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [Nat.cast_div_charZero (Nat.factorial_dvd_factorial (by omega : i ≤ n)), one_pow]
    have h₁ : (n.factorial : ℝ) ≠ 0 := by positivity
    have h₂ : (i.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [e]
  apply (Real.exp_bound (x := 1) (by norm_num) (Nat.succ_pos n)).trans
  rw [abs_one,one_pow,one_mul,Nat.factorial_succ]
  push_cast
  have hn : (0:ℝ) < n.factorial := by positivity
  field_simp
  nlinarith [sq_nonneg (n:ℝ)]

theorem OMA.solution : OMA.R_Bugeaud01_problem_10_2_R1_H2_R1.H1 := by
  have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop (300 : ℝ)
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn
  let y : ℝ := (↑(∑ i ∈ range (n+1), n.factorial / i.factorial) : ℝ) / n.factorial
  have he : |exp 1| ≤ 3 := by rw [abs_of_pos (exp_pos _)]; linarith [Real.exp_one_lt_d9]
  have h : |exp 1 - y| ≤ 2 / n.factorial := approx n
  have hy : |y| ≤ 5 := by
    have hf : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hd : 2 / (n.factorial:ℝ) ≤ 2 := div_le_self (by norm_num) hf
    rw [abs_le] at he h ⊢
    constructor <;> linarith
  intro q p k hk
  change |exp (k:ℝ) - y^k| ≤ exp (-(n:ℝ))
  have ep (j : ℕ) : exp (j:ℝ) = exp 1 ^ j := by simp
  rw [exp_neg, ep, ep]
  rw [← one_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (10^k * |exp 1-y|) * exp 1 ^ n := by
      exact mul_le_mul_of_nonneg_right (amplify _ _ (by linarith) hy _) (by positivity)
    _ ≤ (10^(2*n) * (2 / (n.factorial:ℝ))) * 3^n := by
      have he' : exp 1 ≤ 3 := (le_abs_self _).trans he
      gcongr
      norm_num
    _ = 2 * (300^n / (n.factorial:ℝ)) := by
      rw [pow_mul, show (300:ℝ) = 10^2 * 3 by norm_num, mul_pow]
      ring
    _ ≤ 1 := by linarith
