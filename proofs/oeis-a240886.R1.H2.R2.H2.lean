import OMAReductions.R_oeis_a240886_R1_H2_R2

-- Proof of OMA.R_oeis_a240886_R1_H2_R2.H2:
--   For all width >= 1120 and 3^(width-1) <= number <= 3^width,
--   257 * digitSumPrimesBelow number < 256 * number.
--
-- Structure:
--   Part 1: Elementary Chebyshev prime-counting upper bound
--           pi(n) <= 1.0276 * n / log(n) for n >= 3^1119,
--           using 5-term Chebyshev-30 bootstrap + two sparse ±1 schemes at K+1 = 3000
--           + Abel summation via Chebyshev.primeCounting_eq_theta_div_log_add_integral.
--   Part 2: Constrained base-3 exponential moment + 4-step Chebyshev polynomial contraction
--           + Parseval mod q + Selberg sieve (D = 3^52, 3 not dividing d) at u = 12/11.
--   Part 3: Combine bulk + tail with T = (21/20) * width to close OMA.solution.

namespace A240886Tail

open Finset Real ArithmeticFunction
open OMA.S_oeis_a240886

/-! ## Section 1: Elementary logarithm bounds and Stirling bounds on T(x) -/

private theorem atanh_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
  have hconv : Convex ℝ (Set.Ico (0 : ℝ) 1) := convex_Ico 0 1
  have hlog_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
    intro x hx
    have h1 : 0 < 1 + x := by linarith [hx.1]
    have h2 : 0 < 1 - x := by linarith [hx.2]
    have hq : HasDerivAt (fun y : ℝ => (1 + y) / (1 - y))
        ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x := by
      have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      have hb : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      exact ha.div hb h2.ne'
    have hlog := hq.log (div_pos h1 h2).ne'
    convert hlog using 1
    have hne1 : 1 - x ≠ 0 := h2.ne'
    have hne2 : 1 + x ≠ 0 := h1.ne'
    have hne3 : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring
  have hlo : 2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) := by
    let g : ℝ → ℝ := fun y => Real.log ((1 + y) / (1 - y)) - 2 * (y + y ^ 3 / 3 + y ^ 5 / 5)
    have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt g (2 * x ^ 6 / (1 - x ^ 2)) x := by
      intro x hx
      have hpoly : HasDerivAt (fun y : ℝ => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5))
          (2 * (1 + x ^ 2 + x ^ 4)) x := by
        have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
        have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
          rw [show x ^ 2 = ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 3 by norm_num]
          exact (hasDerivAt_pow 3 x).div_const 3
        have h5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (x ^ 4) x := by
          rw [show x ^ 4 = ((5 : ℕ) : ℝ) * x ^ (5 - 1) / 5 by norm_num]
          exact (hasDerivAt_pow 5 x).div_const 5
        exact ((h1.add h3).add h5).const_mul 2
      have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      rw [show 2 * x ^ 6 / (1 - x ^ 2) = 2 / (1 - x ^ 2) - 2 * (1 + x ^ 2 + x ^ 4) by
        field_simp [hne]; ring]
      exact (hlog_deriv x hx).sub hpoly
    have hmono : MonotoneOn g (Set.Ico (0 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg hconv
      · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ico (0 : ℝ) 1 := interior_subset hx
        rw [(hderiv x hx').deriv]
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
        positivity
    have h0 : g 0 ≤ g t := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
    simp only [g, add_zero, sub_zero, div_one, Real.log_one, zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 5 ≠ 0), zero_div, mul_zero, sub_self] at h0
    linarith
  have hhi : Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
    let g : ℝ → ℝ := fun y =>
      2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / (7 * (1 - y ^ 2))) - Real.log ((1 + y) / (1 - y))
    have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt g (4 * x ^ 8 / (7 * (1 - x ^ 2) ^ 2)) x := by
      intro x hx
      have hden : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      have h7 : HasDerivAt (fun y : ℝ => y ^ 7 / (7 * (1 - y ^ 2)))
          ((7 * x ^ 6 * (7 * (1 - x ^ 2)) - x ^ 7 * (7 * (-2 * x))) / (7 * (1 - x ^ 2)) ^ 2) x := by
        have ha : HasDerivAt (fun y : ℝ => y ^ 7) (7 * x ^ 6) x := by
          rw [show 7 * x ^ 6 = ((7 : ℕ) : ℝ) * x ^ (7 - 1) by norm_num]
          exact hasDerivAt_pow 7 x
        have hb : HasDerivAt (fun y : ℝ => 7 * (1 - y ^ 2)) (7 * (-2 * x)) x := by
          have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
            rw [show 2 * x = ((2 : ℕ) : ℝ) * x ^ (2 - 1) by norm_num]
            exact hasDerivAt_pow 2 x
          have hsub : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := hsq.const_sub 1
          rw [show 7 * (-2 * x) = 7 * -(2 * x) by ring]
          exact hsub.const_mul 7
        exact ha.div hb (by positivity)
      have hpoly : HasDerivAt (fun y : ℝ => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / (7 * (1 - y ^ 2))))
          (2 * (1 + x ^ 2 + x ^ 4 +
            (7 * x ^ 6 * (7 * (1 - x ^ 2)) - x ^ 7 * (7 * (-2 * x))) / (7 * (1 - x ^ 2)) ^ 2)) x := by
        have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
        have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
          rw [show x ^ 2 = ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 3 by norm_num]
          exact (hasDerivAt_pow 3 x).div_const 3
        have h5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (x ^ 4) x := by
          rw [show x ^ 4 = ((5 : ℕ) : ℝ) * x ^ (5 - 1) / 5 by norm_num]
          exact (hasDerivAt_pow 5 x).div_const 5
        exact (((h1.add h3).add h5).add h7).const_mul 2
      rw [show 4 * x ^ 8 / (7 * (1 - x ^ 2) ^ 2) =
          2 * (1 + x ^ 2 + x ^ 4 +
            (7 * x ^ 6 * (7 * (1 - x ^ 2)) - x ^ 7 * (7 * (-2 * x))) / (7 * (1 - x ^ 2)) ^ 2) -
          2 / (1 - x ^ 2) by field_simp [hden]; ring]
      exact hpoly.sub (hlog_deriv x hx)
    have hmono : MonotoneOn g (Set.Ico (0 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg hconv
      · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ico (0 : ℝ) 1 := interior_subset hx
        rw [(hderiv x hx').deriv]
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
        positivity
    have h0 : g 0 ≤ g t := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
    simp only [g, add_zero, sub_zero, div_one, Real.log_one, zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 5 ≠ 0), zero_pow (by norm_num : 7 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
      zero_div, mul_zero, sub_self, mul_one] at h0
    linarith
  exact ⟨hlo, hhi⟩

private theorem log_step_bounds {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    let t := (b - a) / (b + a)
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log b - Real.log a ∧
    Real.log b - Real.log a ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
  intro t
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hrat : (1 + t) / (1 - t) = b / a := by
    have hba : b + a ≠ 0 := by linarith
    have h1pt : 1 + t = (2 * b) / (b + a) := by
      dsimp [t]; rw [one_add_div hba]; ring
    have h1mt : 1 - t = (2 * a) / (b + a) := by
      dsimp [t]; rw [one_sub_div hba]; ring
    rw [h1pt, h1mt, div_div_div_cancel_right₀ hba, mul_div_mul_left _ _ (by norm_num)]
  have h := atanh_bounds ht0 ht1
  rw [hrat, Real.log_div (by linarith) ha.ne'] at h
  exact h

private theorem log2_bounds :
    (693147180 / 10 ^ 9 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (693147181 / 10 ^ 9 : ℝ) := by
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private theorem log3_bounds :
    (1098612288 / 10 ^ 9 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (1098612289 / 10 ^ 9 : ℝ) := by
  constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]

private theorem log5_bounds :
    (16094378 / 10 ^ 7 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ (16094380 / 10 ^ 7 : ℝ) := by
  have h := log_step_bounds (a := 4) (b := 5) (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h4] at h
  norm_num at h
  constructor <;> linarith [log2_bounds.1, log2_bounds.2, h.1, h.2]

private theorem log7_bounds :
    (19459101 / 10 ^ 7 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ (19459102 / 10 ^ 7 : ℝ) := by
  have h := log_step_bounds (a := 6) (b := 7) (by norm_num) (by norm_num)
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h6] at h
  norm_num at h
  constructor <;> linarith [log2_bounds.1, log2_bounds.2, log3_bounds.1, log3_bounds.2, h.1, h.2]

private theorem log11_bounds :
    (23978951 / 10 ^ 7 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ (23978954 / 10 ^ 7 : ℝ) := by
  have h := log_step_bounds (a := 10) (b := 11) (by norm_num) (by norm_num)
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h10] at h
  norm_num at h
  constructor <;> linarith [log2_bounds.1, log2_bounds.2, log5_bounds.1, log5_bounds.2, h.1, h.2]

private theorem log13_bounds :
    (25649493 / 10 ^ 7 : ℝ) ≤ Real.log 13 ∧ Real.log 13 ≤ (25649494 / 10 ^ 7 : ℝ) := by
  have h := log_step_bounds (a := 12) (b := 13) (by norm_num) (by norm_num)
  have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  rw [h12] at h
  norm_num at h
  constructor <;> linarith [log2_bounds.1, log2_bounds.2, log3_bounds.1, log3_bounds.2, h.1, h.2]

private theorem log17_bounds :
    (28332133 / 10 ^ 7 : ℝ) ≤ Real.log 17 ∧ Real.log 17 ≤ (28332134 / 10 ^ 7 : ℝ) := by
  have h := log_step_bounds (a := 16) (b := 17) (by norm_num) (by norm_num)
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  rw [h16] at h
  norm_num at h
  constructor <;> linarith [log2_bounds.1, log2_bounds.2, h.1, h.2]

private theorem log19_bounds :
    (29444389 / 10 ^ 7 : ℝ) ≤ Real.log 19 ∧ Real.log 19 ≤ (29444390 / 10 ^ 7 : ℝ) := by
  have h := log_step_bounds (a := 18) (b := 19) (by norm_num) (by norm_num)
  have h18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  rw [h18] at h
  norm_num at h
  constructor <;> linarith [log2_bounds.1, log2_bounds.2, log3_bounds.1, log3_bounds.2, h.1, h.2]

private theorem log23_bounds :
    (31354940 / 10 ^ 7 : ℝ) ≤ Real.log 23 ∧ Real.log 23 ≤ (31354944 / 10 ^ 7 : ℝ) := by
  have h := log_step_bounds (a := 22) (b := 23) (by norm_num) (by norm_num)
  have h22 : Real.log 22 = Real.log 2 + Real.log 11 := by
    rw [show (22 : ℝ) = 2 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h22] at h
  norm_num at h
  constructor <;> linarith [log2_bounds.1, log2_bounds.2, log11_bounds.1, log11_bounds.2, h.1, h.2]

private theorem log29_bounds :
    (33672957 / 10 ^ 7 : ℝ) ≤ Real.log 29 ∧ Real.log 29 ≤ (33672959 / 10 ^ 7 : ℝ) := by
  have h := log_step_bounds (a := 28) (b := 29) (by norm_num) (by norm_num)
  have h28 : Real.log 28 = 2 * Real.log 2 + Real.log 7 := by
    rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  rw [h28] at h
  norm_num at h
  constructor <;> linarith [log2_bounds.1, log2_bounds.2, log7_bounds.1, log7_bounds.2, h.1, h.2]

private theorem log31_bounds :
    (34339870 / 10 ^ 7 : ℝ) ≤ Real.log 31 ∧ Real.log 31 ≤ (34339873 / 10 ^ 7 : ℝ) := by
  have h := log_step_bounds (a := 30) (b := 31) (by norm_num) (by norm_num)
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  rw [h30] at h
  norm_num at h
  constructor <;> linarith [log2_bounds.1, log2_bounds.2, log3_bounds.1, log3_bounds.2,
    log5_bounds.1, log5_bounds.2, h.1, h.2]

private theorem log37_bounds :
    (36109179 / 10 ^ 7 : ℝ) ≤ Real.log 37 ∧ Real.log 37 ≤ (36109180 / 10 ^ 7 : ℝ) := by
  have h := log_step_bounds (a := 36) (b := 37) (by norm_num) (by norm_num)
  have h36 : Real.log 36 = 2 * Real.log 2 + 2 * Real.log 3 := by
    rw [show (36 : ℝ) = 2 ^ 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; norm_num
  rw [h36] at h
  norm_num at h
  constructor <;> linarith [log2_bounds.1, log2_bounds.2, log3_bounds.1, log3_bounds.2, h.1, h.2]

private theorem log41_bounds :
    (37135719 / 10 ^ 7 : ℝ) ≤ Real.log 41 ∧ Real.log 41 ≤ (37135722 / 10 ^ 7 : ℝ) := by
  have h := log_step_bounds (a := 40) (b := 41) (by norm_num) (by norm_num)
  have h40 : Real.log 40 = 3 * Real.log 2 + Real.log 5 := by
    rw [show (40 : ℝ) = 2 ^ 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  rw [h40] at h
  norm_num at h
  constructor <;> linarith [log2_bounds.1, log2_bounds.2, log5_bounds.1, log5_bounds.2, h.1, h.2]

/-- The summatory logarithm `T(x) = ∑_{1 ≤ n ≤ x} log n`. -/
private noncomputable def Tfun (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, Real.log (n : ℝ)

private theorem Tfun_eq_sum_vonMangoldt (x : ℝ) :
    Tfun x = ∑ d ∈ Icc 1 ⌊x⌋₊, Λ d * ((⌊x⌋₊ / d : ℕ) : ℝ) := by
  unfold Tfun
  have h1 : ∑ n ∈ Icc 1 ⌊x⌋₊, Real.log (n : ℝ) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, Λ d := by
    refine sum_congr rfl fun n _ => ?_
    exact ArithmeticFunction.vonMangoldt_sum.symm
  rw [h1]
  have h2 : ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, Λ d =
      ∑ d ∈ Icc 1 ⌊x⌋₊, ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (d ∣ ·), Λ d := by
    have hrhs : ∀ n ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, Λ d =
        ∑ d ∈ (Icc 1 ⌊x⌋₊).filter (· ∣ n), Λ d := by
      intro n hn
      have hn0 : n ≠ 0 := by simp only [mem_Icc] at hn; omega
      congr 1
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Icc, hn0, ne_eq, not_false_eq_true, and_true]
      constructor
      · intro hd
        have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn0)
        have hdle : d ≤ ⌊x⌋₊ := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans (mem_Icc.mp hn).2
        exact ⟨⟨hdpos, hdle⟩, hd⟩
      · exact fun h => h.2
    rw [sum_congr rfl hrhs]
    simp_rw [sum_filter]
    rw [sum_comm]
  rw [h2]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hdpos : 0 < d := by simp only [mem_Icc] at hd; omega
  have hcard : ((Icc 1 ⌊x⌋₊).filter (d ∣ ·)).card = ⌊x⌋₊ / d := by
    have hbij : ((Icc 1 ⌊x⌋₊).filter (d ∣ ·)) = (Icc 1 (⌊x⌋₊ / d)).image (fun k => d * k) := by
      ext n
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hn1, hn2⟩, ⟨k, rfl⟩⟩
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          simp [this] at hn1
        have hk2 : k ≤ ⌊x⌋₊ / d := (Nat.le_div_iff_mul_le hdpos).mpr (by simpa [mul_comm] using hn2)
        exact ⟨k, ⟨hk1, hk2⟩, rfl⟩
      · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
        · exact Nat.mul_pos hdpos hk1
        · exact (Nat.le_div_iff_mul_le hdpos).mp hk2 |> fun h => by simpa [mul_comm] using h
    rw [hbij, card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hdpos hab)]
    simp
  exact_mod_cast hcard

private theorem xlogx_sub_x_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * Real.log a ≤ (b * Real.log b - b) - (a * Real.log a - a) ∧
    (b * Real.log b - b) - (a * Real.log a - a) ≤ (b - a) * Real.log b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have h2 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  rw [Real.log_div hb.ne' ha.ne'] at h2
  have hm1 : b * (Real.log a - Real.log b) ≤ b * (a / b - 1) :=
    mul_le_mul_of_nonneg_left h1 hb.le
  have hm2 : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) :=
    mul_le_mul_of_nonneg_left h2 ha.le
  have hb1 : b * (a / b - 1) = a - b := by field_simp
  have ha1 : a * (b / a - 1) = b - a := by field_simp
  rw [hb1] at hm1
  rw [ha1] at hm2
  constructor <;> linarith

private theorem Tfun_nat_bounds (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N + 1 ≤ ∑ n ∈ Icc 1 N, Real.log (n : ℝ) ∧
    ∑ n ∈ Icc 1 N, Real.log (n : ℝ) ≤ (N : ℝ) * Real.log N - N + Real.log (N + 1 : ℝ) + 1 := by
  have hlo : (N : ℝ) * Real.log N - N + 1 ≤ ∑ n ∈ Icc 1 N, Real.log (n : ℝ) := by
    induction N with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have ih' := ih hm
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hstep := (xlogx_sub_x_bounds (a := (m : ℝ)) (b := (m + 1 : ℝ))
          (by exact_mod_cast hm) (by linarith)).2
        push_cast at hstep ⊢
        linarith
  have hhi_aux : ∑ n ∈ Icc 1 N, Real.log (n : ℝ) ≤
      ((N + 1 : ℝ) * Real.log (N + 1) - (N + 1)) - (1 * Real.log 1 - 1) := by
    clear hlo
    induction N with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp only [Real.log_one, mul_zero, zero_sub, sub_neg_eq_add]
        have h12 := (xlogx_sub_x_bounds (a := 1) (b := 2) (by norm_num) (by norm_num)).1
        simp only [Real.log_one, mul_zero] at h12
        norm_num at h12 ⊢; linarith
      · have ih' := ih hm
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hstep := (xlogx_sub_x_bounds (a := (m + 1 : ℝ)) (b := (m + 2 : ℝ))
          (by positivity) (by linarith)).1
        push_cast at hstep ih' ⊢
        have hadd : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
        rw [hadd]
        linarith
  have hdiff : (N : ℝ) * (Real.log (N + 1) - Real.log N) ≤ 1 := by
    have hpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hlog := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < N + 1 by linarith) hpos)
    rw [Real.log_div (by linarith) hpos.ne'] at hlog
    have := mul_le_mul_of_nonneg_left hlog hpos.le
    have hsimp : (N : ℝ) * ((N + 1) / N - 1) = 1 := by field_simp; ring
    linarith
  simp only [Real.log_one, mul_zero, zero_sub, sub_neg_eq_add] at hhi_aux
  exact ⟨hlo, by linarith⟩

private theorem Tfun_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x - Real.log x ≤ Tfun x ∧
    Tfun x ≤ x * Real.log x - x + Real.log (x + 1) + 1 := by
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := by
    dsimp [N]
    rw [Nat.le_floor_iff (by linarith)]
    norm_num
    exact hx
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hnat := Tfun_nat_bounds N hN1
  have hdiff := xlogx_sub_x_bounds hNpos hNx
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlo : x * Real.log x - x - Real.log x ≤ Tfun x := by
    have h1 : (x - N) * Real.log x ≤ Real.log x := by nlinarith
    unfold Tfun
    linarith [hnat.1, hdiff.2, h1]
  have hhi : Tfun x ≤ x * Real.log x - x + Real.log (x + 1) + 1 := by
    have h1 : 0 ≤ (x - N) * Real.log (N : ℝ) := mul_nonneg (by linarith) hlogN_nonneg
    have h2 : Real.log ((N : ℝ) + 1) ≤ Real.log (x + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    unfold Tfun
    linarith [hnat.2, hdiff.1, h1, h2]
  exact ⟨hlo, hhi⟩

/-! ## Section 2: General Chebyshev schemes and prime counting upper bound -/

/-- Indicator sum for a list of half-open natural intervals `[a, b)`. -/
private def indSum (segs : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  segs.foldr (fun p acc => (if p.1 ≤ k ∧ k < p.2 then 1 else 0) + acc) 0

private theorem sum_ind_interval {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (if a ≤ ⌊x⌋₊ / n ∧ ⌊x⌋₊ / n < b then (1 : ℝ) else 0) =
      Chebyshev.psi (x / a) - Chebyshev.psi (x / b) := by
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have hfl_a : ⌊x / (a : ℝ)⌋₊ = ⌊x⌋₊ / a := Nat.floor_div_natCast x a
  have hfl_b : ⌊x / (b : ℝ)⌋₊ = ⌊x⌋₊ / b := Nat.floor_div_natCast x b
  have hsub : ⌊x⌋₊ / b ≤ ⌊x⌋₊ / a := Nat.div_le_div_left hab ha0
  have hle_x : ⌊x⌋₊ / a ≤ ⌊x⌋₊ := Nat.div_le_self _ _
  have hpsi_a : Chebyshev.psi (x / a) = ∑ n ∈ Icc 1 (⌊x⌋₊ / a), Λ n := by
    rw [Chebyshev.psi, hfl_a, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  have hpsi_b : Chebyshev.psi (x / b) = ∑ n ∈ Icc 1 (⌊x⌋₊ / b), Λ n := by
    rw [Chebyshev.psi, hfl_b, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  rw [hpsi_a, hpsi_b]
  have hfilter : ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (if a ≤ ⌊x⌋₊ / n ∧ ⌊x⌋₊ / n < b then (1 : ℝ) else 0) =
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => a ≤ ⌊x⌋₊ / n ∧ ⌊x⌋₊ / n < b), Λ n := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => by split_ifs <;> ring
  rw [hfilter]
  have hset : (Icc 1 ⌊x⌋₊).filter (fun n => a ≤ ⌊x⌋₊ / n ∧ ⌊x⌋₊ / n < b) =
      Icc 1 (⌊x⌋₊ / a) \ Icc 1 (⌊x⌋₊ / b) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_sdiff, not_and, not_le]
    constructor
    · rintro ⟨⟨hn1, _⟩, hge, hlt⟩
      have hn0 : 0 < n := hn1
      have hna : n ≤ ⌊x⌋₊ / a := by
        rw [Nat.le_div_iff_mul_le ha0]
        have := (Nat.le_div_iff_mul_le hn0).mp hge
        linarith
      have hnb : ⌊x⌋₊ / b < n := by
        by_contra hle
        push_neg at hle
        have hmul : n * b ≤ ⌊x⌋₊ := (Nat.le_div_iff_mul_le hb0).mp hle
        have : b ≤ ⌊x⌋₊ / n := (Nat.le_div_iff_mul_le hn0).mpr (by linarith)
        omega
      exact ⟨⟨hn1, hna⟩, fun _ => hnb⟩
    · rintro ⟨⟨hn1, hna⟩, hnb⟩
      have hn0 : 0 < n := hn1
      have hnb' : ⌊x⌋₊ / b < n := hnb hn1
      have hmul : a * n ≤ ⌊x⌋₊ := by
        have := (Nat.le_div_iff_mul_le ha0).mp hna
        linarith
      have hge : a ≤ ⌊x⌋₊ / n := (Nat.le_div_iff_mul_le hn0).mpr (by linarith)
      have hlt : ⌊x⌋₊ / n < b := by
        by_contra hge_b
        push_neg at hge_b
        have hbmul : b * n ≤ ⌊x⌋₊ := (Nat.le_div_iff_mul_le hn0).mp hge_b
        have : n ≤ ⌊x⌋₊ / b := (Nat.le_div_iff_mul_le hb0).mpr (by linarith)
        omega
      exact ⟨⟨hn1, hna.trans hle_x⟩, hge, hlt⟩
  rw [hset, Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right hsub)]

private theorem sum_indSum_mul_vonMangoldt (segs : List (ℕ × ℕ))
    (hsegs : ∀ p ∈ segs, 1 ≤ p.1 ∧ p.1 ≤ p.2) {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (indSum segs (⌊x⌋₊ / n) : ℝ) =
      (segs.map (fun p => Chebyshev.psi (x / p.1) - Chebyshev.psi (x / p.2))).sum := by
  induction segs with
  | nil => simp [indSum]
  | cons hd tl ih =>
    have hhd := hsegs hd (by simp)
    have htl : ∀ p ∈ tl, 1 ≤ p.1 ∧ p.1 ≤ p.2 := fun p hp => hsegs p (by simp [hp])
    have hind : ∀ k, indSum (hd :: tl) k =
        (if hd.1 ≤ k ∧ k < hd.2 then 1 else 0) + indSum tl k := fun _ => rfl
    simp only [List.map_cons, List.sum_cons]
    have hsplit : ∀ n ∈ Icc 1 ⌊x⌋₊,
        Λ n * (indSum (hd :: tl) (⌊x⌋₊ / n) : ℝ) =
        Λ n * (if hd.1 ≤ ⌊x⌋₊ / n ∧ ⌊x⌋₊ / n < hd.2 then (1 : ℝ) else 0) +
        Λ n * (indSum tl (⌊x⌋₊ / n) : ℝ) := by
      intro n _
      rw [hind]
      push_cast
      split_ifs <;> ring
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_ind_interval hhd.1 hhd.2 hx, ih htl]

private theorem indSum_eq_zero {segs : List (ℕ × ℕ)} {k : ℕ}
    (h : ∀ p ∈ segs, k < p.1 ∨ p.2 ≤ k) : indSum segs k = 0 := by
  induction segs with
  | nil => rfl
  | cons hd tl ih =>
    have hhd := h hd (by simp)
    have h0 : (if hd.1 ≤ k ∧ k < hd.2 then 1 else 0) = 0 := by
      rw [if_neg]; omega
    change (if hd.1 ≤ k ∧ k < hd.2 then 1 else 0) + indSum tl k = 0
    rw [h0, zero_add]
    exact ih fun p hp => h p (by simp [hp])

private theorem sum_tail_vonMangoldt {K : ℕ} (hK : 1 ≤ K) {x : ℝ} :
    ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (if K ≤ ⌊x⌋₊ / n then (1 : ℝ) else 0) =
      Chebyshev.psi (x / K) := by
  have hK0 : 0 < K := hK
  have hfl : ⌊x / (K : ℝ)⌋₊ = ⌊x⌋₊ / K := Nat.floor_div_natCast x K
  rw [Chebyshev.psi, hfl, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  rw [show (∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (if K ≤ ⌊x⌋₊ / n then (1 : ℝ) else 0)) =
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => K ≤ ⌊x⌋₊ / n), Λ n by
    rw [sum_filter]; refine sum_congr rfl fun n _ => by split_ifs <;> ring]
  congr 1
  ext n
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hn1, _⟩, hge⟩
    have hn0 : 0 < n := hn1
    refine ⟨hn1, (Nat.le_div_iff_mul_le hK0).mpr ?_⟩
    have := (Nat.le_div_iff_mul_le hn0).mp hge
    linarith
  · rintro ⟨hn1, hn2⟩
    have hn0 : 0 < n := hn1
    have hmul : n * K ≤ ⌊x⌋₊ := (Nat.le_div_iff_mul_le hK0).mp hn2
    exact ⟨⟨hn1, hn2.trans (Nat.div_le_self _ _)⟩, (Nat.le_div_iff_mul_le hn0).mpr (by linarith)⟩

/-- Structural binary-tree range checker for fast kernel verification without `native_decide`. -/
private def checkAll (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => if lo < hi then f lo else true
  | d + 1, lo, hi =>
    if hi ≤ lo then true
    else
      let mid := (lo + hi) / 2
      checkAll f d lo mid && checkAll f d mid hi

private theorem checkAll_sound {f : ℕ → Bool} :
    ∀ (d lo hi : ℕ), hi - lo ≤ 2 ^ d → checkAll f d lo hi = true →
      ∀ k, lo ≤ k → k < hi → f k = true := by
  intro d
  induction d with
  | zero =>
    intro lo hi hle h k hk1 hk2
    have hlt : lo < hi := by omega
    have heq : k = lo := by omega
    subst heq
    simpa [checkAll, hlt] using h
  | succ d ih =>
    intro lo hi hle h k hk1 hk2
    have hnot : ¬ hi ≤ lo := by omega
    simp only [checkAll, hnot, ↓reduceIte, Bool.and_eq_true] at h
    set mid := (lo + hi) / 2
    by_cases hkm : k < mid
    · exact ih lo mid (by rw [pow_succ'] at hle; omega) h.1 k hk1 hkm
    · exact ih mid hi (by rw [pow_succ'] at hle; omega) h.2 k (by omega) hk2

/-- General scheme identity for `∑ (m, v) ∈ terms, v * T(x / m)`. -/
private theorem scheme_identity (terms : List (ℕ × ℝ))
    (hpos : ∀ p ∈ terms, 1 ≤ p.1) (x : ℝ) :
    (terms.map (fun p => p.2 * Tfun (x / p.1))).sum =
      ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (terms.map (fun p => p.2 * ((⌊x⌋₊ / n / p.1 : ℕ) : ℝ))).sum := by
  induction terms with
  | nil => simp
  | cons hd tl ih =>
    have hhd : 1 ≤ hd.1 := hpos hd (by simp)
    have htl : ∀ p ∈ tl, 1 ≤ p.1 := fun p hp => hpos p (by simp [hp])
    simp only [List.map_cons, List.sum_cons]
    rw [ih htl]
    have hT : hd.2 * Tfun (x / hd.1) =
        ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (hd.2 * ((⌊x⌋₊ / n / hd.1 : ℕ) : ℝ)) := by
      rw [Tfun_eq_sum_vonMangoldt, mul_sum]
      have hfl : ⌊x / (hd.1 : ℝ)⌋₊ = ⌊x⌋₊ / hd.1 := Nat.floor_div_natCast x hd.1
      rw [hfl]
      have hsub : Icc 1 (⌊x⌋₊ / hd.1) ⊆ Icc 1 ⌊x⌋₊ :=
        Finset.Icc_subset_Icc_right (Nat.div_le_self _ _)
      rw [← Finset.sum_subset hsub]
      · refine sum_congr rfl fun n _ => ?_
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
        ring
      · intro n hn hnot
        simp only [mem_Icc] at hn hnot
        have hgt : ⌊x⌋₊ / hd.1 < n := by omega
        have hzero : ⌊x⌋₊ / n / hd.1 = 0 := by
          rw [Nat.div_div_eq_div_mul, Nat.div_eq_zero_iff]
          right
          have hd0 : 0 < hd.1 := hhd
          have : ⌊x⌋₊ < n * hd.1 := by
            by_contra hle
            push_neg at hle
            have := (Nat.le_div_iff_mul_le hd0).mpr hle
            omega
          exact this
        simp [hzero]
    rw [hT, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => by ring

/-- General asymptotic estimate for `∑ (m, v) ∈ terms, v * T(x / m)` when `∑ v / m = 0`. -/
private theorem scheme_stirling (terms : List (ℕ × ℝ))
    (hpos : ∀ p ∈ terms, 1 ≤ p.1)
    (hbal : (terms.map (fun p => p.2 / (p.1 : ℝ))).sum = 0)
    {x : ℝ} (hx : ∀ p ∈ terms, (p.1 : ℝ) ≤ x) :
    let A := (terms.map (fun p => -(p.2 * Real.log (p.1 : ℝ) / (p.1 : ℝ)))).sum
    let E := (terms.map (fun p => |p.2|)).sum * (Real.log (x + 1) + 1)
    A * x - E ≤ (terms.map (fun p => p.2 * Tfun (x / p.1))).sum ∧
    (terms.map (fun p => p.2 * Tfun (x / p.1))).sum ≤ A * x + E := by
  intro A E
  have h1 : ∀ p ∈ terms,
      let r := p.2 * ((x / p.1) * Real.log (x / p.1) - x / p.1)
      r - |p.2| * (Real.log (x + 1) + 1) ≤ p.2 * Tfun (x / p.1) ∧
      p.2 * Tfun (x / p.1) ≤ r + |p.2| * (Real.log (x + 1) + 1) := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast hpos p hp
    have hpx : (p.1 : ℝ) ≤ x := hx p hp
    have hge1 : 1 ≤ x / (p.1 : ℝ) := (one_le_div (by linarith)).mpr hpx
    have htb := Tfun_bounds hge1
    have hlog_le : Real.log (x / (p.1 : ℝ) + 1) ≤ Real.log (x + 1) :=
      Real.log_le_log (by linarith) (by
        have : x / (p.1 : ℝ) ≤ x := div_le_self (by linarith) hp1
        linarith)
    have hlog_le' : Real.log (x / (p.1 : ℝ)) ≤ Real.log (x + 1) + 1 := by
      have : Real.log (x / (p.1 : ℝ)) ≤ Real.log (x / (p.1 : ℝ) + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith
    have hlo_t : (x / p.1) * Real.log (x / p.1) - x / p.1 - (Real.log (x + 1) + 1) ≤
        Tfun (x / p.1) := by linarith [htb.1, hlog_le']
    have hhi_t : Tfun (x / p.1) ≤
        (x / p.1) * Real.log (x / p.1) - x / p.1 + (Real.log (x + 1) + 1) := by
      linarith [htb.2, hlog_le]
    rcases le_total 0 p.2 with hnn | hnp
    · rw [abs_of_nonneg hnn]
      constructor
      · nlinarith
      · nlinarith
    · rw [abs_of_nonpos hnp]
      constructor
      · nlinarith
      · nlinarith
  have hmain : (terms.map (fun p => p.2 * ((x / (p.1 : ℝ)) * Real.log (x / (p.1 : ℝ)) - x / (p.1 : ℝ)))).sum =
      A * x := by
    cases hterms : terms with
    | nil => simp [A, hterms]
    | cons hd tl =>
      have hxpos : 0 < x := by
        have h1 : (1 : ℝ) ≤ hd.1 := by exact_mod_cast hpos hd (by simp [hterms])
        linarith [hx hd (by simp [hterms])]
      have hrewrite : ∀ p ∈ terms,
          p.2 * ((x / (p.1 : ℝ)) * Real.log (x / (p.1 : ℝ)) - x / (p.1 : ℝ)) =
          (p.2 / (p.1 : ℝ)) * (x * Real.log x - x) + (-(p.2 * Real.log (p.1 : ℝ) / (p.1 : ℝ))) * x := by
        intro p hp
        have hp0 : (p.1 : ℝ) ≠ 0 := by
          have : (1 : ℝ) ≤ p.1 := by exact_mod_cast hpos p hp
          linarith
        rw [Real.log_div hxpos.ne' hp0]
        field_simp [hp0]
        ring
      have hsum_eq : ∀ l : List (ℕ × ℝ),
          (∀ p ∈ l, p.2 * ((x / (p.1 : ℝ)) * Real.log (x / (p.1 : ℝ)) - x / (p.1 : ℝ)) =
            (p.2 / (p.1 : ℝ)) * (x * Real.log x - x) + (-(p.2 * Real.log (p.1 : ℝ) / (p.1 : ℝ))) * x) →
          (l.map (fun p => p.2 * ((x / (p.1 : ℝ)) * Real.log (x / (p.1 : ℝ)) - x / (p.1 : ℝ)))).sum =
          (l.map (fun p => p.2 / (p.1 : ℝ))).sum * (x * Real.log x - x) +
          (l.map (fun p => -(p.2 * Real.log (p.1 : ℝ) / (p.1 : ℝ)))).sum * x := by
        intro l
        induction l with
        | nil => simp
        | cons hd' tl' ih =>
          intro hl
          simp only [List.map_cons, List.sum_cons]
          rw [hl hd' (by simp), ih (fun p hp => hl p (by simp [hp]))]
          ring
      rw [← hterms, hsum_eq terms hrewrite, hbal, zero_mul, zero_add]
  have hsum_ineq : ∀ l : List (ℕ × ℝ),
      (∀ p ∈ l,
        p.2 * ((x / p.1) * Real.log (x / p.1) - x / p.1) - |p.2| * (Real.log (x + 1) + 1) ≤
          p.2 * Tfun (x / p.1) ∧
        p.2 * Tfun (x / p.1) ≤
          p.2 * ((x / p.1) * Real.log (x / p.1) - x / p.1) + |p.2| * (Real.log (x + 1) + 1)) →
      (l.map (fun p => p.2 * ((x / p.1) * Real.log (x / p.1) - x / p.1))).sum -
        (l.map (fun p => |p.2|)).sum * (Real.log (x + 1) + 1) ≤
        (l.map (fun p => p.2 * Tfun (x / p.1))).sum ∧
      (l.map (fun p => p.2 * Tfun (x / p.1))).sum ≤
        (l.map (fun p => p.2 * ((x / p.1) * Real.log (x / p.1) - x / p.1))).sum +
        (l.map (fun p => |p.2|)).sum * (Real.log (x + 1) + 1) := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      intro hl
      have hhd := hl hd (by simp)
      have htl := ih (fun p hp => hl p (by simp [hp]))
      simp only [List.map_cons, List.sum_cons]
      constructor <;> linarith
  have hres := hsum_ineq terms h1
  rw [hmain] at hres
  exact hres

/-- Global lower and upper bounds on `F(k) = ∑ v * ⌊k / m⌋` when `∑ v / m = 0`. -/
private theorem scheme_F_global_bounds (terms : List (ℕ × ℝ))
    (hpos : ∀ p ∈ terms, 1 ≤ p.1)
    (hbal : (terms.map (fun p => p.2 / (p.1 : ℝ))).sum = 0) (k : ℕ) :
    -((terms.map (fun p => max p.2 0)).sum) ≤
      (terms.map (fun p => p.2 * ((k / p.1 : ℕ) : ℝ))).sum ∧
    (terms.map (fun p => p.2 * ((k / p.1 : ℕ) : ℝ))).sum ≤
      (terms.map (fun p => max (-p.2) 0)).sum := by
  have hdiv : ∀ p ∈ terms,
      (k : ℝ) / p.1 - 1 ≤ ((k / p.1 : ℕ) : ℝ) ∧ ((k / p.1 : ℕ) : ℝ) ≤ (k : ℝ) / p.1 := by
    intro p hp
    have hp0 : (0 : ℝ) < p.1 := by exact_mod_cast hpos p hp
    have hfl : ((k / p.1 : ℕ) : ℝ) = (⌊(k : ℝ) / p.1⌋₊ : ℝ) := by
      rw [Nat.floor_div_eq_div]
    rw [hfl]
    exact ⟨by linarith [Nat.lt_floor_add_one ((k : ℝ) / p.1)], Nat.floor_le (by positivity)⟩
  have hterm : ∀ p ∈ terms,
      p.2 * ((k : ℝ) / p.1) - max p.2 0 ≤ p.2 * ((k / p.1 : ℕ) : ℝ) ∧
      p.2 * ((k / p.1 : ℕ) : ℝ) ≤ p.2 * ((k : ℝ) / p.1) + max (-p.2) 0 := by
    intro p hp
    have hd := hdiv p hp
    rcases le_total 0 p.2 with hnn | hnp
    · rw [max_eq_left hnn, max_eq_right (by linarith)]
      constructor <;> nlinarith
    · rw [max_eq_right hnp, max_eq_left (by linarith)]
      constructor <;> nlinarith
  have hsum : ∀ l : List (ℕ × ℝ),
      (∀ p ∈ l, p.2 * ((k : ℝ) / p.1) - max p.2 0 ≤ p.2 * ((k / p.1 : ℕ) : ℝ) ∧
        p.2 * ((k / p.1 : ℕ) : ℝ) ≤ p.2 * ((k : ℝ) / p.1) + max (-p.2) 0) →
      (l.map (fun p => p.2 / (p.1 : ℝ))).sum * (k : ℝ) - (l.map (fun p => max p.2 0)).sum ≤
        (l.map (fun p => p.2 * ((k / p.1 : ℕ) : ℝ))).sum ∧
      (l.map (fun p => p.2 * ((k / p.1 : ℕ) : ℝ))).sum ≤
        (l.map (fun p => p.2 / (p.1 : ℝ))).sum * (k : ℝ) + (l.map (fun p => max (-p.2) 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      intro hl
      have hhd := hl hd (by simp)
      have htl := ih (fun p hp => hl p (by simp [hp]))
      simp only [List.map_cons, List.sum_cons]
      have heq : hd.2 * ((k : ℝ) / hd.1) = hd.2 / hd.1 * k := by ring
      rw [heq] at hhd
      constructor <;> linarith
  have hres := hsum terms hterm
  rw [hbal, zero_mul, zero_sub, zero_add] at hres
  exact hres

/-! ### Step 0: Chebyshev-30 baseline (`0.92 * x ≤ ψ x ≤ 1.111 * x` for `x ≥ 10^12`) -/

private def terms30 : List (ℕ × ℝ) :=
  [(1, 1), (30, 1), (2, -1), (3, -1), (5, -1)]

private theorem cheb30_F_bounds (k : ℕ) :
    let F30 := (k : ℝ) + ((k / 30 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ) - ((k / 3 : ℕ) : ℝ) - ((k / 5 : ℕ) : ℝ)
    (if 1 ≤ k ∧ k < 6 then (1 : ℝ) else 0) ≤ F30 ∧ F30 ≤ 1 := by
  have hmod : ∀ r < 30,
      (r / 2 + r / 3 + r / 5 + (if 1 ≤ r ∧ r < 6 then 1 else 0) ≤ r) ∧
      (r ≤ r / 2 + r / 3 + r / 5 + 1) := by decide
  set q := k / 30
  set r := k % 30
  have hr : r < 30 := Nat.mod_lt k (by decide)
  have hk : k = 30 * q + r := (Nat.div_add_mod k 30).symm
  have h2 : k / 2 = 15 * q + r / 2 := by rw [hk, show 30 * q + r = 2 * (15 * q) + r by omega, Nat.mul_add_div (by decide)]
  have h3 : k / 3 = 10 * q + r / 3 := by rw [hk, show 30 * q + r = 3 * (10 * q) + r by omega, Nat.mul_add_div (by decide)]
  have h5 : k / 5 = 6 * q + r / 5 := by rw [hk, show 30 * q + r = 5 * (6 * q) + r by omega, Nat.mul_add_div (by decide)]
  have hrm := hmod r hr
  have hnat : (k / 2 + k / 3 + k / 5 + (if 1 ≤ k ∧ k < 6 then 1 else 0) ≤ k + k / 30) ∧
      (k + k / 30 ≤ k / 2 + k / 3 + k / 5 + 1) := by
    have hq : k / 30 = q := rfl
    split_ifs at hrm ⊢ <;> omega
  constructor
  · have h1 : ((k / 2 + k / 3 + k / 5 + (if 1 ≤ k ∧ k < 6 then 1 else 0) : ℕ) : ℝ) ≤
        ((k + k / 30 : ℕ) : ℝ) := by exact_mod_cast hnat.1
    push_cast at h1
    split_ifs at h1 ⊢ <;> linarith
  · have h2' : ((k + k / 30 : ℕ) : ℝ) ≤ ((k / 2 + k / 3 + k / 5 + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat.2
    push_cast at h2'
    linarith

private theorem cheb30_A_bounds :
    let A := (terms30.map (fun p => -(p.2 * Real.log (p.1 : ℝ) / (p.1 : ℝ)))).sum
    (921 / 1000 : ℝ) ≤ A ∧ A ≤ (922 / 1000 : ℝ) := by
  dsimp [terms30]
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_one, Real.log_one,
    Nat.cast_ofNat, h30]
  constructor <;> linarith [log2_bounds.1, log2_bounds.2, log3_bounds.1, log3_bounds.2,
    log5_bounds.1, log5_bounds.2]

private theorem log_add_one_le_mul_x {x : ℝ} (hx : 10 ^ 5 ≤ x) :
    5 * (Real.log (x + 1) + 1) ≤ (3 / 1000 : ℝ) * x := by
  have h1 : Real.log ((x + 1) / 100000) ≤ (x + 1) / 100000 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by linarith) (by norm_num)] at h1
  have hlog105 : Real.log (100000 : ℝ) ≤ 12 := by
    rw [show (100000 : ℝ) = (2 * 5) ^ 5 by norm_num, Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num)]
    push_cast
    linarith [log2_bounds.2, log5_bounds.2]
  have h1' : Real.log (x + 1) ≤ (x + 1) / 100000 + 11 := by
    have hsum := add_le_add h1 hlog105
    rw [sub_add_cancel] at hsum
    linarith only [hsum]
  have hx' : (100000 : ℝ) ≤ x := by norm_num at hx; exact hx
  linarith only [h1', hx']

private theorem psi_cheb30_upper_all (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ (111 / 100 : ℝ) * x + 6 * 10 ^ 5 := by
  have hnat : ∀ N : ℕ, Chebyshev.psi (N : ℝ) ≤ (111 / 100 : ℝ) * N + 6 * 10 ^ 5 := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      by_cases hsmall : N < 10 ^ 5
      · have hcrude := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (by positivity)
        have hlog4 : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log2_bounds.2]
        have hNle : (N : ℝ) ≤ 10 ^ 5 := by exact_mod_cast hsmall.le
        nlinarith
      · push_neg at hsmall
        have hNx : (10 ^ 5 : ℝ) ≤ N := by exact_mod_cast hsmall
        have hpos : ∀ p ∈ terms30, 1 ≤ p.1 := by simp [terms30]
        have hbal : (terms30.map (fun p => p.2 / (p.1 : ℝ))).sum = 0 := by
          simp [terms30]; norm_num
        have hle : ∀ p ∈ terms30, (p.1 : ℝ) ≤ N := by
          intro p hp; simp only [terms30, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> linarith
        have hst := (scheme_stirling terms30 hpos hbal hle).2
        have hid := scheme_identity terms30 hpos (N : ℝ)
        have hE : (terms30.map (fun p => |p.2|)).sum = 5 := by simp [terms30]; norm_num
        rw [hE] at hst
        have hdiff : Chebyshev.psi (N : ℝ) - Chebyshev.psi ((N : ℝ) / 6) ≤
            (terms30.map (fun p => p.2 * Tfun ((N : ℝ) / p.1))).sum := by
          rw [hid]
          have h16 := sum_ind_interval (a := 1) (b := 6) (by omega) (by omega) (x := (N : ℝ)) (by positivity)
          simp only [Nat.cast_one, Nat.cast_ofNat, div_one] at h16
          rw [← h16]
          refine Finset.sum_le_sum fun n _ => ?_
          apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
          have hb := (cheb30_F_bounds (⌊(N : ℝ)⌋₊ / n)).1
          simp only [terms30, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.div_one]
          linarith
        have hdiv_lt : N / 6 < N := Nat.div_lt_self (by omega) (by norm_num)
        have hih := ih (N / 6) hdiv_lt
        have hpsi6 : Chebyshev.psi ((N : ℝ) / 6) = Chebyshev.psi ((N / 6 : ℕ) : ℝ) := by
          rw [Chebyshev.psi_eq_psi_coe_floor ((N : ℝ) / 6),
            show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Nat.floor_div_eq_div]
        have hdiv_le : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
          rw [le_div_iff₀ (by norm_num)]
          exact_mod_cast Nat.div_mul_le_self N 6
        have hA := cheb30_A_bounds.2
        have hlog := log_add_one_le_mul_x hNx
        rw [hpsi6] at hdiff
        have hAN : (terms30.map (fun p => -(p.2 * Real.log (p.1 : ℝ) / (p.1 : ℝ)))).sum * (N : ℝ) ≤
            (922 / 1000 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hA (by positivity)
        linarith
  rw [Chebyshev.psi_eq_psi_coe_floor x]
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  linarith [hnat ⌊x⌋₊]

private theorem psi_cheb30_base {x : ℝ} (hx : 10 ^ 12 ≤ x) :
    (92 / 100 : ℝ) * x ≤ Chebyshev.psi x ∧ Chebyshev.psi x ≤ (1111 / 1000 : ℝ) * x := by
  constructor
  · have hpos : ∀ p ∈ terms30, 1 ≤ p.1 := by simp [terms30]
    have hbal : (terms30.map (fun p => p.2 / (p.1 : ℝ))).sum = 0 := by
      simp [terms30]; norm_num
    have hle : ∀ p ∈ terms30, (p.1 : ℝ) ≤ x := by
      intro p hp; simp only [terms30, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> linarith
    have hst := (scheme_stirling terms30 hpos hbal hle).1
    have hid := scheme_identity terms30 hpos x
    have hE : (terms30.map (fun p => |p.2|)).sum = 5 := by simp [terms30]; norm_num
    rw [hE] at hst
    have hS_le : (terms30.map (fun p => p.2 * Tfun (x / p.1))).sum ≤ Chebyshev.psi x := by
      rw [hid, Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
      refine Finset.sum_le_sum fun n _ => ?_
      have h1 : (terms30.map (fun p => p.2 * ((⌊x⌋₊ / n / p.1 : ℕ) : ℝ))).sum ≤ 1 := by
        have hb := (cheb30_F_bounds (⌊x⌋₊ / n)).2
        simp only [terms30, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.div_one]
        linarith
      calc Λ n * (terms30.map (fun p => p.2 * ((⌊x⌋₊ / n / p.1 : ℕ) : ℝ))).sum
          ≤ Λ n * 1 := mul_le_mul_of_nonneg_left h1 ArithmeticFunction.vonMangoldt_nonneg
        _ = Λ n := mul_one _
    have hA := cheb30_A_bounds.1
    have hlog : 5 * (Real.log (x + 1) + 1) ≤ (1 / 1000 : ℝ) * x := by
      have h1 : Real.log ((x + 1) / 1000000000000) ≤ (x + 1) / 1000000000000 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by linarith) (by norm_num)] at h1
      have hlog12 : Real.log (1000000000000 : ℝ) ≤ 28 := by
        rw [show (1000000000000 : ℝ) = (2 * 5) ^ 12 by norm_num, Real.log_pow,
          Real.log_mul (by norm_num) (by norm_num)]
        push_cast
        linarith [log2_bounds.2, log5_bounds.2]
      have h1' : Real.log (x + 1) ≤ (x + 1) / 1000000000000 + 27 := by
        have hsum := add_le_add h1 hlog12
        rw [sub_add_cancel] at hsum
        linarith only [hsum]
      have hx' : (1000000000000 : ℝ) ≤ x := by norm_num at hx; exact hx
      linarith only [h1', hx']
    have hAx : (921 / 1000 : ℝ) * x ≤
        (terms30.map (fun p => -(p.2 * Real.log (p.1 : ℝ) / (p.1 : ℝ)))).sum * x :=
      mul_le_mul_of_nonneg_right hA (by linarith)
    linarith
  · have hup := psi_cheb30_upper_all x (by linarith)
    linarith

/-! ### Step 1: Sparse ±1 schemes at K+1 = 3000 (`pr41_p16_t9` and `pr31_p11_t4`) -/

private def posU : List ℕ :=
  [1, 6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39, 46, 51, 55, 57]

private def negU : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 30, 31, 37, 41, 42, 66, 70, 78, 102, 105, 110, 114]

private def posL : List ℕ :=
  [1, 6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38]

private def negL : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 30, 31, 42, 66, 70]

private noncomputable def vclU : ℝ := 2815846261700 / 10141675450907
private noncomputable def vclL : ℝ := 3947814400 / 955049953

private noncomputable def termsU : List (ℕ × ℝ) :=
  posU.map (·, 1) ++ negU.map (·, -1) ++ [(3000, vclU)]

private noncomputable def termsL : List (ℕ × ℝ) :=
  posL.map (·, 1) ++ negL.map (·, -1) ++ [(3000, vclL)]

private def spU : List (ℕ × ℕ) :=
  [(53, 58), (59, 65), (71, 77), (47, 87), (43, 93), (1, 95), (107, 116), (103, 119),
   (101, 123), (97, 124), (127, 148), (167, 187), (191, 209), (165, 210), (149, 221),
   (227, 261), (271, 299), (269, 328), (263, 345), (379, 437), (349, 638), (641, 820),
   (937, 1148), (1279, 1479), (1483, 1740)]

private def smU : List (ℕ × ℕ) :=
  [(222, 223), (1276, 1277), (1480, 1481), (2668, 2671)]

private def shpL : List (ℕ × ℕ) :=
  [(93, 101), (92, 103)]

private def shmL : List (ℕ × ℕ) :=
  [(37, 39), (41, 57), (61, 62), (73, 77), (79, 87), (89, 91), (105, 119), (131, 1881),
   (43, 46), (47, 51), (53, 55), (83, 85), (107, 117), (181, 203), (241, 322), (619, 663),
   (109, 116), (317, 319), (113, 115)]

private def FU_pos (k : ℕ) : ℕ :=
  k + k/6 + k/10 + k/14 + k/15 + k/21 + k/22 + k/26 + k/33 + k/34 + k/35 + k/38 + k/39 +
    k/46 + k/51 + k/55 + k/57

private def FU_neg (k : ℕ) : ℕ :=
  k/2 + k/3 + k/5 + k/7 + k/11 + k/13 + k/17 + k/19 + k/23 + k/29 + k/30 + k/31 + k/37 +
    k/41 + k/42 + k/66 + k/70 + k/78 + k/102 + k/105 + k/110 + k/114

private def FL_pos (k : ℕ) : ℕ :=
  k + k/6 + k/10 + k/14 + k/15 + k/21 + k/22 + k/26 + k/33 + k/34 + k/35 + k/38

private def FL_neg (k : ℕ) : ℕ :=
  k/2 + k/3 + k/5 + k/7 + k/11 + k/13 + k/17 + k/19 + k/23 + k/29 + k/30 + k/31 + k/42 +
    k/66 + k/70

private def checkU_k (k : ℕ) : Bool :=
  let hp := if k < 1740 then indSum spU k else 0
  let hm := if k = 222 ∨ k = 1276 ∨ k = 1480 ∨ (2668 ≤ k ∧ k < 2671) then indSum smU k else 0
  decide (FU_neg k + hp ≤ FU_pos k + hm)

private def checkL_k (k : ℕ) : Bool :=
  let hp := if 92 ≤ k ∧ k < 103 then indSum shpL k else 0
  let hm := if 37 ≤ k ∧ k < 1881 then indSum shmL k else 0
  decide (FL_pos k + hp ≤ FL_neg k + 1 + hm)

private theorem checkU_all : checkAll checkU_k 12 1 3000 = true := by decide
private theorem checkL_all : checkAll checkL_k 12 1 3000 = true := by decide

private theorem FU_pointwise {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 3000) :
    FU_neg k + indSum spU k ≤ FU_pos k + indSum smU k := by
  have hc := checkAll_sound 12 1 3000 (by norm_num) checkU_all k hk1 hk2
  dsimp [checkU_k] at hc
  have h1 : (if k < 1740 then indSum spU k else 0) = indSum spU k := by
    split_ifs with h
    · rfl
    · symm
      refine indSum_eq_zero fun p hp => ?_
      simp only [spU, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have h2 : (if k = 222 ∨ k = 1276 ∨ k = 1480 ∨ (2668 ≤ k ∧ k < 2671) then indSum smU k else 0) =
      indSum smU k := by
    split_ifs with h
    · rfl
    · symm
      refine indSum_eq_zero fun p hp => ?_
      simp only [smU, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> omega
  rw [h1, h2, decide_eq_true_eq] at hc
  exact hc

private theorem FL_pointwise {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 3000) :
    FL_pos k + indSum shpL k ≤ FL_neg k + 1 + indSum shmL k := by
  have hc := checkAll_sound 12 1 3000 (by norm_num) checkL_all k hk1 hk2
  dsimp [checkL_k] at hc
  have h1 : (if 92 ≤ k ∧ k < 103 then indSum shpL k else 0) = indSum shpL k := by
    split_ifs with h
    · rfl
    · symm
      refine indSum_eq_zero fun p hp => ?_
      simp only [shpL, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> omega
  have h2 : (if 37 ≤ k ∧ k < 1881 then indSum shmL k else 0) = indSum shmL k := by
    split_ifs with h
    · rfl
    · symm
      refine indSum_eq_zero fun p hp => ?_
      simp only [shmL, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  rw [h1, h2, decide_eq_true_eq] at hc
  exact hc

private theorem termsU_bal : (termsU.map (fun p => p.2 / (p.1 : ℝ))).sum = 0 := by
  simp [termsU, posU, negU, vclU]; norm_num

private theorem termsL_bal : (termsL.map (fun p => p.2 / (p.1 : ℝ))).sum = 0 := by
  simp [termsL, posL, negL, vclL]; norm_num

private theorem termsU_pos : ∀ p ∈ termsU, 1 ≤ p.1 := by
  intro p hp; simp only [termsU, posU, negU, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | rfl
  · rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · omega

private theorem termsL_pos : ∀ p ∈ termsL, 1 ≤ p.1 := by
  intro p hp; simp only [termsL, posL, negL, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | rfl
  · rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · omega

private theorem termsU_A_le :
    (termsU.map (fun p => -(p.2 * Real.log (p.1 : ℝ) / (p.1 : ℝ)))).sum ≤ (1042805 / 10 ^ 6 : ℝ) := by
  have hlog : ∀ (a b : ℝ), 0 < a → 0 < b → Real.log (a * b) = Real.log a + Real.log b :=
    fun a b ha hb => Real.log_mul ha.ne' hb.ne'
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by rw [show (6:ℝ)=2*3 by norm_num]; exact hlog 2 3 (by norm_num) (by norm_num)
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by rw [show (10:ℝ)=2*5 by norm_num]; exact hlog 2 5 (by norm_num) (by norm_num)
  have h14 : Real.log 14 = Real.log 2 + Real.log 7 := by rw [show (14:ℝ)=2*7 by norm_num]; exact hlog 2 7 (by norm_num) (by norm_num)
  have h15 : Real.log 15 = Real.log 3 + Real.log 5 := by rw [show (15:ℝ)=3*5 by norm_num]; exact hlog 3 5 (by norm_num) (by norm_num)
  have h21 : Real.log 21 = Real.log 3 + Real.log 7 := by rw [show (21:ℝ)=3*7 by norm_num]; exact hlog 3 7 (by norm_num) (by norm_num)
  have h22 : Real.log 22 = Real.log 2 + Real.log 11 := by rw [show (22:ℝ)=2*11 by norm_num]; exact hlog 2 11 (by norm_num) (by norm_num)
  have h26 : Real.log 26 = Real.log 2 + Real.log 13 := by rw [show (26:ℝ)=2*13 by norm_num]; exact hlog 2 13 (by norm_num) (by norm_num)
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by rw [show (30:ℝ)=6*5 by norm_num, hlog 6 5 (by norm_num) (by norm_num), h6]
  have h33 : Real.log 33 = Real.log 3 + Real.log 11 := by rw [show (33:ℝ)=3*11 by norm_num]; exact hlog 3 11 (by norm_num) (by norm_num)
  have h34 : Real.log 34 = Real.log 2 + Real.log 17 := by rw [show (34:ℝ)=2*17 by norm_num]; exact hlog 2 17 (by norm_num) (by norm_num)
  have h35 : Real.log 35 = Real.log 5 + Real.log 7 := by rw [show (35:ℝ)=5*7 by norm_num]; exact hlog 5 7 (by norm_num) (by norm_num)
  have h38 : Real.log 38 = Real.log 2 + Real.log 19 := by rw [show (38:ℝ)=2*19 by norm_num]; exact hlog 2 19 (by norm_num) (by norm_num)
  have h39 : Real.log 39 = Real.log 3 + Real.log 13 := by rw [show (39:ℝ)=3*13 by norm_num]; exact hlog 3 13 (by norm_num) (by norm_num)
  have h42 : Real.log 42 = Real.log 2 + Real.log 3 + Real.log 7 := by rw [show (42:ℝ)=6*7 by norm_num, hlog 6 7 (by norm_num) (by norm_num), h6]
  have h46 : Real.log 46 = Real.log 2 + Real.log 23 := by rw [show (46:ℝ)=2*23 by norm_num]; exact hlog 2 23 (by norm_num) (by norm_num)
  have h51 : Real.log 51 = Real.log 3 + Real.log 17 := by rw [show (51:ℝ)=3*17 by norm_num]; exact hlog 3 17 (by norm_num) (by norm_num)
  have h55 : Real.log 55 = Real.log 5 + Real.log 11 := by rw [show (55:ℝ)=5*11 by norm_num]; exact hlog 5 11 (by norm_num) (by norm_num)
  have h57 : Real.log 57 = Real.log 3 + Real.log 19 := by rw [show (57:ℝ)=3*19 by norm_num]; exact hlog 3 19 (by norm_num) (by norm_num)
  have h66 : Real.log 66 = Real.log 2 + Real.log 3 + Real.log 11 := by rw [show (66:ℝ)=6*11 by norm_num, hlog 6 11 (by norm_num) (by norm_num), h6]
  have h70 : Real.log 70 = Real.log 2 + Real.log 5 + Real.log 7 := by rw [show (70:ℝ)=10*7 by norm_num, hlog 10 7 (by norm_num) (by norm_num), h10]
  have h78 : Real.log 78 = Real.log 2 + Real.log 3 + Real.log 13 := by rw [show (78:ℝ)=6*13 by norm_num, hlog 6 13 (by norm_num) (by norm_num), h6]
  have h102 : Real.log 102 = Real.log 2 + Real.log 3 + Real.log 17 := by rw [show (102:ℝ)=6*17 by norm_num, hlog 6 17 (by norm_num) (by norm_num), h6]
  have h105 : Real.log 105 = Real.log 3 + Real.log 5 + Real.log 7 := by rw [show (105:ℝ)=15*7 by norm_num, hlog 15 7 (by norm_num) (by norm_num), h15]
  have h110 : Real.log 110 = Real.log 2 + Real.log 5 + Real.log 11 := by rw [show (110:ℝ)=10*11 by norm_num, hlog 10 11 (by norm_num) (by norm_num), h10]
  have h114 : Real.log 114 = Real.log 2 + Real.log 3 + Real.log 19 := by rw [show (114:ℝ)=6*19 by norm_num, hlog 6 19 (by norm_num) (by norm_num), h6]
  have h3000 : Real.log 3000 = 3 * Real.log 2 + Real.log 3 + 3 * Real.log 5 := by
    rw [show (3000:ℝ) = 2 ^ 3 * 3 * 5 ^ 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; norm_num
  have hA_eq : (termsU.map (fun p => -(p.2 * Real.log (p.1 : ℝ) / (p.1 : ℝ)))).sum =
      (19367309482237 / 152125131763605 : ℝ) * Real.log 2 +
      (3671651073568 / 50708377254535 : ℝ) * Real.log 3 +
      (2283450464093 / 43464323361030 : ℝ) * Real.log 5 +
      (3 / 70 : ℝ) * Real.log 7 + (7 / 330 : ℝ) * Real.log 11 +
      (1 / 39 : ℝ) * Real.log 13 + (1 / 51 : ℝ) * Real.log 17 +
      (1 / 57 : ℝ) * Real.log 19 + (1 / 46 : ℝ) * Real.log 23 +
      (1 / 29 : ℝ) * Real.log 29 + (1 / 31 : ℝ) * Real.log 31 +
      (1 / 37 : ℝ) * Real.log 37 + (1 / 41 : ℝ) * Real.log 41 := by
    simp only [termsU, posU, negU, vclU, List.append_eq, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_one, Real.log_one,
      Nat.cast_ofNat, h6, h10, h14, h15, h21, h22, h26, h30, h33, h34, h35, h38, h39, h42, h46,
      h51, h55, h57, h66, h70, h78, h102, h105, h110, h114, h3000]
    ring
  rw [hA_eq]
  linarith [log2_bounds.2, log3_bounds.2, log5_bounds.2, log7_bounds.2, log11_bounds.2,
    log13_bounds.2, log17_bounds.2, log19_bounds.2, log23_bounds.2, log29_bounds.2,
    log31_bounds.2, log37_bounds.2, log41_bounds.2]

private theorem termsL_A_ge :
    (1012600 / 10 ^ 6 : ℝ) ≤ (termsL.map (fun p => -(p.2 * Real.log (p.1 : ℝ) / (p.1 : ℝ)))).sum := by
  have hlog : ∀ (a b : ℝ), 0 < a → 0 < b → Real.log (a * b) = Real.log a + Real.log b :=
    fun a b ha hb => Real.log_mul ha.ne' hb.ne'
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by rw [show (6:ℝ)=2*3 by norm_num]; exact hlog 2 3 (by norm_num) (by norm_num)
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by rw [show (10:ℝ)=2*5 by norm_num]; exact hlog 2 5 (by norm_num) (by norm_num)
  have h14 : Real.log 14 = Real.log 2 + Real.log 7 := by rw [show (14:ℝ)=2*7 by norm_num]; exact hlog 2 7 (by norm_num) (by norm_num)
  have h15 : Real.log 15 = Real.log 3 + Real.log 5 := by rw [show (15:ℝ)=3*5 by norm_num]; exact hlog 3 5 (by norm_num) (by norm_num)
  have h21 : Real.log 21 = Real.log 3 + Real.log 7 := by rw [show (21:ℝ)=3*7 by norm_num]; exact hlog 3 7 (by norm_num) (by norm_num)
  have h22 : Real.log 22 = Real.log 2 + Real.log 11 := by rw [show (22:ℝ)=2*11 by norm_num]; exact hlog 2 11 (by norm_num) (by norm_num)
  have h26 : Real.log 26 = Real.log 2 + Real.log 13 := by rw [show (26:ℝ)=2*13 by norm_num]; exact hlog 2 13 (by norm_num) (by norm_num)
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by rw [show (30:ℝ)=6*5 by norm_num, hlog 6 5 (by norm_num) (by norm_num), h6]
  have h33 : Real.log 33 = Real.log 3 + Real.log 11 := by rw [show (33:ℝ)=3*11 by norm_num]; exact hlog 3 11 (by norm_num) (by norm_num)
  have h34 : Real.log 34 = Real.log 2 + Real.log 17 := by rw [show (34:ℝ)=2*17 by norm_num]; exact hlog 2 17 (by norm_num) (by norm_num)
  have h35 : Real.log 35 = Real.log 5 + Real.log 7 := by rw [show (35:ℝ)=5*7 by norm_num]; exact hlog 5 7 (by norm_num) (by norm_num)
  have h38 : Real.log 38 = Real.log 2 + Real.log 19 := by rw [show (38:ℝ)=2*19 by norm_num]; exact hlog 2 19 (by norm_num) (by norm_num)
  have h42 : Real.log 42 = Real.log 2 + Real.log 3 + Real.log 7 := by rw [show (42:ℝ)=6*7 by norm_num, hlog 6 7 (by norm_num) (by norm_num), h6]
  have h66 : Real.log 66 = Real.log 2 + Real.log 3 + Real.log 11 := by rw [show (66:ℝ)=6*11 by norm_num, hlog 6 11 (by norm_num) (by norm_num), h6]
  have h70 : Real.log 70 = Real.log 2 + Real.log 5 + Real.log 7 := by rw [show (70:ℝ)=10*7 by norm_num, hlog 10 7 (by norm_num) (by norm_num), h10]
  have h3000 : Real.log 3000 = 3 * Real.log 2 + Real.log 3 + 3 * Real.log 5 := by
    rw [show (3000:ℝ) = 2 ^ 3 * 3 * 5 ^ 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; norm_num
  have hA_eq : (termsL.map (fun p => -(p.2 * Real.log (p.1 : ℝ) / (p.1 : ℝ)))).sum =
      (1500014677 / 14325749295 : ℝ) * Real.log 2 +
      (3108501101 / 33426748355 : ℝ) * Real.log 3 +
      (9676508459 / 200560490130 : ℝ) * Real.log 5 +
      (1 / 30 : ℝ) * Real.log 7 + (1 / 33 : ℝ) * Real.log 11 +
      (1 / 26 : ℝ) * Real.log 13 + (1 / 34 : ℝ) * Real.log 17 +
      (1 / 38 : ℝ) * Real.log 19 + (1 / 23 : ℝ) * Real.log 23 +
      (1 / 29 : ℝ) * Real.log 29 + (1 / 31 : ℝ) * Real.log 31 := by
    simp only [termsL, posL, negL, vclL, List.append_eq, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_one, Real.log_one,
      Nat.cast_ofNat, h6, h10, h14, h15, h21, h22, h26, h30, h33, h34, h35, h38, h42, h66, h70, h3000]
    ring
  rw [hA_eq]
  linarith [log2_bounds.1, log3_bounds.1, log5_bounds.1, log7_bounds.1, log11_bounds.1,
    log13_bounds.1, log17_bounds.1, log19_bounds.1, log23_bounds.1, log29_bounds.1,
    log31_bounds.1]

private theorem list_psi_diff_lower (segs : List (ℕ × ℕ)) {L U X x : ℝ}
    (hsegs : ∀ p ∈ segs, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ (p.2 : ℝ) ≤ 3000)
    (hx : 3000 * X ≤ x) (hX : 0 < X)
    (hpsi : ∀ y ≥ X, L * y ≤ Chebyshev.psi y ∧ Chebyshev.psi y ≤ U * y) :
    ((segs.map (fun p => (L / (p.1 : ℝ) - U / (p.2 : ℝ)))).sum) * x ≤
      (segs.map (fun p => Chebyshev.psi (x / p.1) - Chebyshev.psi (x / p.2))).sum := by
  induction segs with
  | nil => simp
  | cons hd tl ih =>
    have hhd := hsegs hd (by simp)
    have htl : ∀ p ∈ tl, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ (p.2 : ℝ) ≤ 3000 := fun p hp => hsegs p (by simp [hp])
    simp only [List.map_cons, List.sum_cons]
    have h1 : X ≤ x / hd.1 := by
      have hp1 : (0 : ℝ) < hd.1 := by exact_mod_cast hhd.1
      have hp1le : (hd.1 : ℝ) ≤ 3000 := by
        have : (hd.1 : ℝ) ≤ hd.2 := by exact_mod_cast hhd.2.1
        linarith [hhd.2.2]
      rw [le_div_iff₀ hp1]
      nlinarith
    have h2 : X ≤ x / hd.2 := by
      have hp2 : (0 : ℝ) < hd.2 := by exact_mod_cast (hhd.1.trans hhd.2.1)
      rw [le_div_iff₀ hp2]
      nlinarith [hhd.2.2]
    have hl := (hpsi (x / hd.1) h1).1
    have hu := (hpsi (x / hd.2) h2).2
    have hih := ih htl
    have hlin : (L / (hd.1 : ℝ) - U / (hd.2 : ℝ)) * x = L * (x / hd.1) - U * (x / hd.2) := by ring
    linarith

private theorem list_psi_diff_upper (segs : List (ℕ × ℕ)) {L U X x : ℝ}
    (hsegs : ∀ p ∈ segs, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ (p.2 : ℝ) ≤ 3000)
    (hx : 3000 * X ≤ x) (hX : 0 < X)
    (hpsi : ∀ y ≥ X, L * y ≤ Chebyshev.psi y ∧ Chebyshev.psi y ≤ U * y) :
    (segs.map (fun p => Chebyshev.psi (x / p.1) - Chebyshev.psi (x / p.2))).sum ≤
      ((segs.map (fun p => (U / (p.1 : ℝ) - L / (p.2 : ℝ)))).sum) * x := by
  induction segs with
  | nil => simp
  | cons hd tl ih =>
    have hhd := hsegs hd (by simp)
    have htl : ∀ p ∈ tl, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ (p.2 : ℝ) ≤ 3000 := fun p hp => hsegs p (by simp [hp])
    simp only [List.map_cons, List.sum_cons]
    have h1 : X ≤ x / hd.1 := by
      have hp1 : (0 : ℝ) < hd.1 := by exact_mod_cast hhd.1
      have hp1le : (hd.1 : ℝ) ≤ 3000 := by
        have : (hd.1 : ℝ) ≤ hd.2 := by exact_mod_cast hhd.2.1
        linarith [hhd.2.2]
      rw [le_div_iff₀ hp1]
      nlinarith
    have h2 : X ≤ x / hd.2 := by
      have hp2 : (0 : ℝ) < hd.2 := by exact_mod_cast (hhd.1.trans hhd.2.1)
      rw [le_div_iff₀ hp2]
      nlinarith [hhd.2.2]
    have hu := (hpsi (x / hd.1) h1).2
    have hl := (hpsi (x / hd.2) h2).1
    have hih := ih htl
    have hlin : (U / (hd.1 : ℝ) - L / (hd.2 : ℝ)) * x = U * (x / hd.1) - L * (x / hd.2) := by ring
    linarith

private def spU_pre : List (ℕ × ℕ) :=
  [(53, 58), (59, 65), (71, 77), (47, 87), (43, 93)]

private def spU_suf : List (ℕ × ℕ) :=
  [(107, 116), (103, 119), (101, 123), (97, 124), (127, 148), (167, 187), (191, 209),
   (165, 210), (149, 221), (227, 261), (271, 299), (269, 328), (263, 345), (379, 437),
   (349, 638), (641, 820), (937, 1148), (1279, 1479), (1483, 1740)]

private def spU_rest : List (ℕ × ℕ) := spU_pre ++ spU_suf

private theorem spU_map_sum_split (f : ℕ × ℕ → ℝ) :
    (spU.map f).sum = f (1, 95) + (spU_rest.map f).sum := by
  change ((spU_pre ++ (1, 95) :: spU_suf).map f).sum = f (1, 95) + ((spU_pre ++ spU_suf).map f).sum
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
  ring

private theorem list_map_sub_div_sum (segs : List (ℕ × ℕ)) (A B : ℝ) :
    (segs.map (fun p => A / (p.1 : ℝ) - B / (p.2 : ℝ))).sum =
    A * (segs.map (fun p => (1 : ℝ) / p.1)).sum - B * (segs.map (fun p => (1 : ℝ) / p.2)).sum := by
  induction segs with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem termsL_abs_sum_le : (termsL.map (fun p => |p.2|)).sum ≤ 50 := by
  simp only [termsL, posL, negL, vclL, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

private theorem termsL_neg_sum_eq : (termsL.map (fun p => max (-p.2) 0)).sum = 15 := by
  simp only [termsL, posL, negL, vclL, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

private theorem termsU_abs_sum_le : (termsU.map (fun p => |p.2|)).sum ≤ 50 := by
  simp only [termsU, posU, negU, vclU, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

private theorem termsU_pos_sum_le : (termsU.map (fun p => max p.2 0)).sum ≤ (173 / 10 : ℝ) := by
  simp only [termsU, posU, negU, vclU, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

private theorem coeff_L_lower : (23517 / 100000 : ℝ) ≤
    (shpL.map (fun p => (1 : ℝ) / p.1)).sum + (shmL.map (fun p => (1 : ℝ) / p.2)).sum := by
  simp [shpL, shmL]; norm_num

private theorem coeff_U_lower : (14 / 3000 : ℝ) + (shpL.map (fun p => (1 : ℝ) / p.2)).sum +
    (shmL.map (fun p => (1 : ℝ) / p.1)).sum ≤ (2641 / 10000 : ℝ) := by
  simp [shpL, shmL]; norm_num

private theorem coeff_U_upper : (173 / 30000 : ℝ) + (1 / 95 : ℝ) +
    (spU_rest.map (fun p => (1 : ℝ) / p.2)).sum + (smU.map (fun p => (1 : ℝ) / p.1)).sum ≤
    (17021 / 100000 : ℝ) := by
  simp [spU_rest, spU_pre, spU_suf, smU]; norm_num

private theorem coeff_L_upper : (4927 / 25000 : ℝ) ≤
    (spU_rest.map (fun p => (1 : ℝ) / p.1)).sum + (smU.map (fun p => (1 : ℝ) / p.2)).sum := by
  simp [spU_rest, spU_pre, spU_suf, smU]; norm_num

private theorem affine_bootstrap_log_err {y : ℝ} (hy12 : 10 ^ 12 ≤ y) :
    50 * (Real.log (y + 1) + 1) ≤ (1 / 10 ^ 6 : ℝ) * y := by
  have h1 : Real.log ((y + 1) / 1000000000000) ≤ (y + 1) / 1000000000000 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by linarith) (by norm_num)] at h1
  have hlog12 : Real.log (1000000000000 : ℝ) ≤ 28 := by
    rw [show (1000000000000 : ℝ) = (2 * 5) ^ 12 by norm_num, Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num)]
    push_cast
    linarith [log2_bounds.2, log5_bounds.2]
  have h1' : Real.log (y + 1) ≤ (y + 1) / 1000000000000 + 27 := by
    have hsum := add_le_add h1 hlog12
    rw [sub_add_cancel] at hsum
    linarith only [hsum]
  have hy12' : (1000000000000 : ℝ) ≤ y := by norm_num at hy12; exact hy12
  rw [show (1 / 10 ^ 6 : ℝ) = 1 / 1000000 by norm_num]
  linarith only [h1', hy12']

private theorem affine_bootstrap_lower {L U X y : ℝ} (hL : 0 ≤ L) (hX : 10 ^ 12 ≤ X)
    (hpsi : ∀ y ≥ X, L * y ≤ Chebyshev.psi y ∧ Chebyshev.psi y ≤ U * y) (hy : 3000 * X ≤ y) :
    ((101259 / 100000 : ℝ) + (23517 / 100000 : ℝ) * L - (2641 / 10000 : ℝ) * U) * y ≤
      Chebyshev.psi y := by
  have hXpos : 0 < X := by linarith
  have hy12 : 10 ^ 12 ≤ y := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hlog_err := affine_bootstrap_log_err hy12
  have hU_nonneg : 0 ≤ U := by
    have := (hpsi X le_rfl).2
    have hnn := Chebyshev.psi_nonneg X
    nlinarith
  have hpsi3000 : Chebyshev.psi (y / 3000) ≤ U * (y / 3000) :=
    (hpsi (y / 3000) (by linarith)).2
  have hle : ∀ p ∈ termsL, (p.1 : ℝ) ≤ y := by
    intro p hp
    simp only [termsL, posL, negL, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | rfl
    · rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> linarith
    · rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> linarith
    · norm_num; linarith
  have hst := (scheme_stirling termsL termsL_pos termsL_bal hle).1
  have hid := scheme_identity termsL termsL_pos y
  have hpt : ∀ k : ℕ, 1 ≤ k →
      (termsL.map (fun p => p.2 * ((k / p.1 : ℕ) : ℝ))).sum ≤
        1 - (indSum shpL k : ℝ) + (indSum shmL k : ℝ) +
        14 * (if 3000 ≤ k then (1 : ℝ) else 0) := by
    intro k hk1
    by_cases hk : k < 3000
    · have hdiv0 : k / 3000 = 0 := Nat.div_eq_of_lt hk
      have hfl_eq : (termsL.map (fun p => p.2 * ((k / p.1 : ℕ) : ℝ))).sum =
          (FL_pos k : ℝ) - (FL_neg k : ℝ) := by
        simp only [termsL, posL, negL, FL_pos, FL_neg, List.map_append,
          List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          hdiv0, Nat.cast_zero, mul_zero, add_zero, Nat.div_one, Nat.cast_add]
        ring
      rw [hfl_eq, if_neg (by omega)]
      have hp : ((FL_pos k + indSum shpL k : ℕ) : ℝ) ≤ ((FL_neg k + 1 + indSum shmL k : ℕ) : ℝ) := by
        exact_mod_cast FL_pointwise hk1 hk
      push_cast at hp
      linarith
    · push_neg at hk
      have hglob := (scheme_F_global_bounds termsL termsL_pos termsL_bal k).2
      rw [termsL_neg_sum_eq] at hglob
      have hshp0 : indSum shpL k = 0 := by
        refine indSum_eq_zero fun p hp => ?_
        simp only [shpL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> omega
      rw [if_pos hk, hshp0]
      have hshm_nn : (0 : ℝ) ≤ indSum shmL k := Nat.cast_nonneg _
      simp only [Nat.cast_zero, sub_zero, mul_one]
      linarith
  have hS_le : (termsL.map (fun p => p.2 * Tfun (y / p.1))).sum ≤
      Chebyshev.psi y -
      (shpL.map (fun p => Chebyshev.psi (y / p.1) - Chebyshev.psi (y / p.2))).sum +
      (shmL.map (fun p => Chebyshev.psi (y / p.1) - Chebyshev.psi (y / p.2))).sum +
      14 * Chebyshev.psi (y / 3000) := by
    rw [hid]
    have hsum_le : ∑ n ∈ Icc 1 ⌊y⌋₊, Λ n * (termsL.map (fun p => p.2 * ((⌊y⌋₊ / n / p.1 : ℕ) : ℝ))).sum ≤
        ∑ n ∈ Icc 1 ⌊y⌋₊, (Λ n - Λ n * (indSum shpL (⌊y⌋₊ / n) : ℝ) +
          Λ n * (indSum shmL (⌊y⌋₊ / n) : ℝ) +
          14 * (Λ n * (if 3000 ≤ ⌊y⌋₊ / n then (1 : ℝ) else 0))) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ ⌊y⌋₊ / n := by
        simp only [mem_Icc] at hn
        exact Nat.div_pos hn.2 hn.1
      have := mul_le_mul_of_nonneg_left (hpt (⌊y⌋₊ / n) hn1) (ArithmeticFunction.vonMangoldt_nonneg (n := n))
      linarith
    refine hsum_le.trans_eq ?_
    rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have hshp_ok : ∀ p ∈ shpL, 1 ≤ p.1 ∧ p.1 ≤ p.2 := by
      intro p hp; simp only [shpL, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> omega
    have hshm_ok : ∀ p ∈ shmL, 1 ≤ p.1 ∧ p.1 ≤ p.2 := by
      intro p hp; simp only [shmL, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    rw [sum_indSum_mul_vonMangoldt shpL hshp_ok (by linarith),
      sum_indSum_mul_vonMangoldt shmL hshm_ok (by linarith),
      sum_tail_vonMangoldt (by omega), Nat.cast_ofNat]
    rw [show ∑ n ∈ Icc 1 ⌊y⌋₊, Λ n = Chebyshev.psi y by
      rw [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]]
  have hshp_bd : ∀ p ∈ shpL, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ (p.2 : ℝ) ≤ 3000 := by
    intro p hp; simp only [shpL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hshm_bd : ∀ p ∈ shmL, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ (p.2 : ℝ) ≤ 3000 := by
    intro p hp; simp only [shmL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hlo_shp := list_psi_diff_lower shpL hshp_bd hy hXpos hpsi
  have hhi_shm := list_psi_diff_upper shmL hshm_bd hy hXpos hpsi
  rw [list_map_sub_div_sum] at hlo_shp hhi_shm
  have hlog_nn : 0 ≤ Real.log (y + 1) + 1 := by
    have : 0 ≤ Real.log (y + 1) := Real.log_nonneg (by linarith)
    linarith
  have hE_le : (termsL.map (fun p => |p.2|)).sum * (Real.log (y + 1) + 1) ≤ (1 / 10 ^ 6 : ℝ) * y := by
    nlinarith [termsL_abs_sum_le]
  have hAL_mul : (1012600 / 10 ^ 6 : ℝ) * y ≤
      (termsL.map (fun p => -(p.2 * Real.log (p.1 : ℝ) / (p.1 : ℝ)))).sum * y :=
    mul_le_mul_of_nonneg_right termsL_A_ge hy0
  have hL_mul : (23517 / 100000 : ℝ) * L ≤
      L * ((shpL.map (fun p => (1 : ℝ) / p.1)).sum + (shmL.map (fun p => (1 : ℝ) / p.2)).sum) := by
    linarith [mul_le_mul_of_nonneg_left coeff_L_lower hL]
  have hU_mul : U * ((14 / 3000 : ℝ) + (shpL.map (fun p => (1 : ℝ) / p.2)).sum +
      (shmL.map (fun p => (1 : ℝ) / p.1)).sum) ≤ (2641 / 10000 : ℝ) * U := by
    linarith [mul_le_mul_of_nonneg_left coeff_U_lower hU_nonneg]
  have hLU_y : ((23517 / 100000 : ℝ) * L - (2641 / 10000 : ℝ) * U) * y ≤
      (L * (shpL.map (fun p => (1 : ℝ) / p.1)).sum - U * (shpL.map (fun p => (1 : ℝ) / p.2)).sum) * y -
      (U * (shmL.map (fun p => (1 : ℝ) / p.1)).sum - L * (shmL.map (fun p => (1 : ℝ) / p.2)).sum) * y -
      14 * (U * (y / 3000)) := by
    have h1 : (23517 / 100000 : ℝ) * L - (2641 / 10000 : ℝ) * U ≤
        (L * (shpL.map (fun p => (1 : ℝ) / p.1)).sum - U * (shpL.map (fun p => (1 : ℝ) / p.2)).sum) -
        (U * (shmL.map (fun p => (1 : ℝ) / p.1)).sum - L * (shmL.map (fun p => (1 : ℝ) / p.2)).sum) -
        (14 / 3000 : ℝ) * U := by
      linarith only [hL_mul, hU_mul]
    have h2 := mul_le_mul_of_nonneg_right h1 hy0
    have heq : (L * (shpL.map (fun p => (1 : ℝ) / p.1)).sum - U * (shpL.map (fun p => (1 : ℝ) / p.2)).sum) * y -
        (U * (shmL.map (fun p => (1 : ℝ) / p.1)).sum - L * (shmL.map (fun p => (1 : ℝ) / p.2)).sum) * y -
        14 * (U * (y / 3000)) =
        ((L * (shpL.map (fun p => (1 : ℝ) / p.1)).sum - U * (shpL.map (fun p => (1 : ℝ) / p.2)).sum) -
        (U * (shmL.map (fun p => (1 : ℝ) / p.1)).sum - L * (shmL.map (fun p => (1 : ℝ) / p.2)).sum) -
        (14 / 3000 : ℝ) * U) * y := by
      ring
    rw [heq]
    exact h2
  have hconst : ((101259 / 100000 : ℝ) + (23517 / 100000 : ℝ) * L - (2641 / 10000 : ℝ) * U) * y ≤
      (1012600 / 10 ^ 6 : ℝ) * y - (1 / 10 ^ 6 : ℝ) * y +
      ((23517 / 100000 : ℝ) * L - (2641 / 10000 : ℝ) * U) * y := by
    have h1 : (101259 / 100000 : ℝ) + (23517 / 100000 : ℝ) * L - (2641 / 10000 : ℝ) * U ≤
        (1012600 / 10 ^ 6 : ℝ) - 1 / 10 ^ 6 + ((23517 / 100000 : ℝ) * L - (2641 / 10000 : ℝ) * U) := by
      linarith
    calc ((101259 / 100000 : ℝ) + (23517 / 100000 : ℝ) * L - (2641 / 10000 : ℝ) * U) * y
        ≤ ((1012600 / 10 ^ 6 : ℝ) - 1 / 10 ^ 6 +
            ((23517 / 100000 : ℝ) * L - (2641 / 10000 : ℝ) * U)) * y :=
          mul_le_mul_of_nonneg_right h1 hy0
      _ = (1012600 / 10 ^ 6 : ℝ) * y - (1 / 10 ^ 6 : ℝ) * y +
            ((23517 / 100000 : ℝ) * L - (2641 / 10000 : ℝ) * U) * y := by ring
  linarith only [hst, hAL_mul, hE_le, hS_le, hlo_shp, hhi_shm, hpsi3000, hLU_y, hconst]

private theorem affine_bootstrap_upper {L U X y : ℝ} (hL : 0 ≤ L) (hX : 10 ^ 12 ≤ X)
    (hpsi : ∀ y ≥ X, L * y ≤ Chebyshev.psi y ∧ Chebyshev.psi y ≤ U * y) (hy : 3000 * X ≤ y) :
    Chebyshev.psi y ≤
      ((104281 / 100000 : ℝ) + (17021 / 100000 : ℝ) * U - (4927 / 25000 : ℝ) * L) * y := by
  have hXpos : 0 < X := by linarith
  have hy12 : 10 ^ 12 ≤ y := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hlog_err := affine_bootstrap_log_err hy12
  have hU_nonneg : 0 ≤ U := by
    have := (hpsi X le_rfl).2
    have hnn := Chebyshev.psi_nonneg X
    nlinarith
  have hpsi3000 : Chebyshev.psi (y / 3000) ≤ U * (y / 3000) :=
    (hpsi (y / 3000) (by linarith)).2
  have hle : ∀ p ∈ termsU, (p.1 : ℝ) ≤ y := by
    intro p hp
    simp only [termsU, posU, negU, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | rfl
    · rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> linarith
    · rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> linarith
    · norm_num; linarith
  have hst := (scheme_stirling termsU termsU_pos termsU_bal hle).2
  have hid := scheme_identity termsU termsU_pos y
  have hpt : ∀ k : ℕ, 1 ≤ k →
      (indSum spU k : ℝ) - (indSum smU k : ℝ) - (173 / 10 : ℝ) * (if 3000 ≤ k then (1 : ℝ) else 0) ≤
        (termsU.map (fun p => p.2 * ((k / p.1 : ℕ) : ℝ))).sum := by
    intro k hk1
    by_cases hk : k < 3000
    · have hdiv0 : k / 3000 = 0 := Nat.div_eq_of_lt hk
      have hfu_eq : (termsU.map (fun p => p.2 * ((k / p.1 : ℕ) : ℝ))).sum =
          (FU_pos k : ℝ) - (FU_neg k : ℝ) := by
        simp only [termsU, posU, negU, FU_pos, FU_neg, List.map_append,
          List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          hdiv0, Nat.cast_zero, mul_zero, add_zero, Nat.div_one, Nat.cast_add]
        ring
      rw [hfu_eq, if_neg (by omega)]
      have hp : ((FU_neg k + indSum spU k : ℕ) : ℝ) ≤ ((FU_pos k + indSum smU k : ℕ) : ℝ) := by
        exact_mod_cast FU_pointwise hk1 hk
      push_cast at hp
      linarith
    · push_neg at hk
      have hglob := (scheme_F_global_bounds termsU termsU_pos termsU_bal k).1
      have hsp0 : indSum spU k = 0 := by
        refine indSum_eq_zero fun p hp => ?_
        simp only [spU, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      rw [if_pos hk, hsp0]
      have hsm_nn : (0 : ℝ) ≤ indSum smU k := Nat.cast_nonneg _
      simp only [Nat.cast_zero, mul_one]
      linarith [termsU_pos_sum_le]
  have hS_ge :
      (spU.map (fun p => Chebyshev.psi (y / p.1) - Chebyshev.psi (y / p.2))).sum -
      (smU.map (fun p => Chebyshev.psi (y / p.1) - Chebyshev.psi (y / p.2))).sum -
      (173 / 10 : ℝ) * Chebyshev.psi (y / 3000) ≤
      (termsU.map (fun p => p.2 * Tfun (y / p.1))).sum := by
    rw [hid]
    have hsum_le : ∑ n ∈ Icc 1 ⌊y⌋₊,
        (Λ n * (indSum spU (⌊y⌋₊ / n) : ℝ) - Λ n * (indSum smU (⌊y⌋₊ / n) : ℝ) -
          (173 / 10 : ℝ) * (Λ n * (if 3000 ≤ ⌊y⌋₊ / n then (1 : ℝ) else 0))) ≤
        ∑ n ∈ Icc 1 ⌊y⌋₊, Λ n * (termsU.map (fun p => p.2 * ((⌊y⌋₊ / n / p.1 : ℕ) : ℝ))).sum := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ ⌊y⌋₊ / n := by
        simp only [mem_Icc] at hn
        exact Nat.div_pos hn.2 hn.1
      have := mul_le_mul_of_nonneg_left (hpt (⌊y⌋₊ / n) hn1) (ArithmeticFunction.vonMangoldt_nonneg (n := n))
      linarith
    refine le_trans ?_ hsum_le
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum]
    have hsp_ok : ∀ p ∈ spU, 1 ≤ p.1 ∧ p.1 ≤ p.2 := by
      intro p hp; simp only [spU, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have hsm_ok : ∀ p ∈ smU, 1 ≤ p.1 ∧ p.1 ≤ p.2 := by
      intro p hp; simp only [smU, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> omega
    rw [sum_indSum_mul_vonMangoldt spU hsp_ok (by linarith),
      sum_indSum_mul_vonMangoldt smU hsm_ok (by linarith),
      sum_tail_vonMangoldt (by omega), Nat.cast_ofNat]
  have hspU_split :
      (spU.map (fun p => Chebyshev.psi (y / p.1) - Chebyshev.psi (y / p.2))).sum =
      (Chebyshev.psi y - Chebyshev.psi (y / 95)) +
      (spU_rest.map (fun p => Chebyshev.psi (y / p.1) - Chebyshev.psi (y / p.2))).sum := by
    rw [spU_map_sum_split]
    simp only [Nat.cast_one, div_one, Nat.cast_ofNat]
  have hsp_bd : ∀ p ∈ spU_rest, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ (p.2 : ℝ) ≤ 3000 := by
    intro p hp
    simp only [spU_rest, spU_pre, spU_suf, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp
    · rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num
    · rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hsm_bd : ∀ p ∈ smU, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ (p.2 : ℝ) ≤ 3000 := by
    intro p hp; simp only [smU, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  have hlo_sp := list_psi_diff_lower spU_rest hsp_bd hy hXpos hpsi
  have hhi_sm := list_psi_diff_upper smU hsm_bd hy hXpos hpsi
  rw [list_map_sub_div_sum] at hlo_sp hhi_sm
  rw [hspU_split] at hS_ge
  have hpsi95 : Chebyshev.psi (y / 95) ≤ U * (y / 95) :=
    (hpsi (y / 95) (by linarith)).2
  have hlog_nn : 0 ≤ Real.log (y + 1) + 1 := by
    have : 0 ≤ Real.log (y + 1) := Real.log_nonneg (by linarith)
    linarith
  have hE_le : (termsU.map (fun p => |p.2|)).sum * (Real.log (y + 1) + 1) ≤ (1 / 10 ^ 6 : ℝ) * y := by
    nlinarith [termsU_abs_sum_le]
  have hAU_mul : (termsU.map (fun p => -(p.2 * Real.log (p.1 : ℝ) / (p.1 : ℝ)))).sum * y ≤
      (1042805 / 10 ^ 6 : ℝ) * y :=
    mul_le_mul_of_nonneg_right termsU_A_le hy0
  have hUu_mul : U * ((173 / 30000 : ℝ) + (1 / 95 : ℝ) +
      (spU_rest.map (fun p => (1 : ℝ) / p.2)).sum + (smU.map (fun p => (1 : ℝ) / p.1)).sum) ≤
      (17021 / 100000 : ℝ) * U := by
    linarith [mul_le_mul_of_nonneg_left coeff_U_upper hU_nonneg]
  have hLu_mul : (4927 / 25000 : ℝ) * L ≤
      L * ((spU_rest.map (fun p => (1 : ℝ) / p.1)).sum + (smU.map (fun p => (1 : ℝ) / p.2)).sum) := by
    linarith [mul_le_mul_of_nonneg_left coeff_L_upper hL]
  have hUL_y : (173 / 10 : ℝ) * (U * (y / 3000)) + U * (y / 95) +
      (U * (smU.map (fun p => (1 : ℝ) / p.1)).sum - L * (smU.map (fun p => (1 : ℝ) / p.2)).sum) * y -
      (L * (spU_rest.map (fun p => (1 : ℝ) / p.1)).sum - U * (spU_rest.map (fun p => (1 : ℝ) / p.2)).sum) * y ≤
      ((17021 / 100000 : ℝ) * U - (4927 / 25000 : ℝ) * L) * y := by
    have h1 : (173 / 30000 : ℝ) * U + (1 / 95 : ℝ) * U +
        (U * (smU.map (fun p => (1 : ℝ) / p.1)).sum - L * (smU.map (fun p => (1 : ℝ) / p.2)).sum) -
        (L * (spU_rest.map (fun p => (1 : ℝ) / p.1)).sum - U * (spU_rest.map (fun p => (1 : ℝ) / p.2)).sum) ≤
        (17021 / 100000 : ℝ) * U - (4927 / 25000 : ℝ) * L := by
      linarith only [hUu_mul, hLu_mul]
    have h2 := mul_le_mul_of_nonneg_right h1 hy0
    have heq : (173 / 10 : ℝ) * (U * (y / 3000)) + U * (y / 95) +
        (U * (smU.map (fun p => (1 : ℝ) / p.1)).sum - L * (smU.map (fun p => (1 : ℝ) / p.2)).sum) * y -
        (L * (spU_rest.map (fun p => (1 : ℝ) / p.1)).sum - U * (spU_rest.map (fun p => (1 : ℝ) / p.2)).sum) * y =
        ((173 / 30000 : ℝ) * U + (1 / 95 : ℝ) * U +
        (U * (smU.map (fun p => (1 : ℝ) / p.1)).sum - L * (smU.map (fun p => (1 : ℝ) / p.2)).sum) -
        (L * (spU_rest.map (fun p => (1 : ℝ) / p.1)).sum - U * (spU_rest.map (fun p => (1 : ℝ) / p.2)).sum)) * y := by
      ring
    rw [heq]
    exact h2
  have hconst : (1042805 / 10 ^ 6 : ℝ) * y + (1 / 10 ^ 6 : ℝ) * y +
      ((17021 / 100000 : ℝ) * U - (4927 / 25000 : ℝ) * L) * y ≤
      ((104281 / 100000 : ℝ) + (17021 / 100000 : ℝ) * U - (4927 / 25000 : ℝ) * L) * y := by
    have h1 : (1042805 / 10 ^ 6 : ℝ) + 1 / 10 ^ 6 + ((17021 / 100000 : ℝ) * U - (4927 / 25000 : ℝ) * L) ≤
        (104281 / 100000 : ℝ) + (17021 / 100000 : ℝ) * U - (4927 / 25000 : ℝ) * L := by
      linarith
    calc (1042805 / 10 ^ 6 : ℝ) * y + (1 / 10 ^ 6 : ℝ) * y +
          ((17021 / 100000 : ℝ) * U - (4927 / 25000 : ℝ) * L) * y
        = ((1042805 / 10 ^ 6 : ℝ) + 1 / 10 ^ 6 +
            ((17021 / 100000 : ℝ) * U - (4927 / 25000 : ℝ) * L)) * y := by ring
      _ ≤ ((104281 / 100000 : ℝ) + (17021 / 100000 : ℝ) * U - (4927 / 25000 : ℝ) * L) * y :=
          mul_le_mul_of_nonneg_right h1 hy0
  linarith only [hst, hAU_mul, hE_le, hS_ge, hlo_sp, hhi_sm, hpsi95, hpsi3000, hUL_y, hconst]

private theorem affine_bootstrap_step {L U X : ℝ} (hL : 0 ≤ L) (hX : 10 ^ 12 ≤ X)
    (hpsi : ∀ y ≥ X, L * y ≤ Chebyshev.psi y ∧ Chebyshev.psi y ≤ U * y) :
    ∀ y ≥ 3000 * X,
      ((101259 / 100000 : ℝ) + (23517 / 100000 : ℝ) * L - (2641 / 10000 : ℝ) * U) * y ≤ Chebyshev.psi y ∧
      Chebyshev.psi y ≤
        ((104281 / 100000 : ℝ) + (17021 / 100000 : ℝ) * U - (4927 / 25000 : ℝ) * L) * y :=
  fun _ hy => ⟨affine_bootstrap_lower hL hX hpsi hy, affine_bootstrap_upper hL hX hpsi hy⟩

private theorem psi_sharp_upper {x : ℝ} (hx : 10 ^ 40 ≤ x) :
    Chebyshev.psi x ≤ (10267 / 10000 : ℝ) * x := by
  have step : ∀ {L U L' U' X : ℝ}, 0 ≤ L → 10 ^ 12 ≤ X →
      (∀ y ≥ X, L * y ≤ Chebyshev.psi y ∧ Chebyshev.psi y ≤ U * y) →
      L' ≤ (101259 / 100000 : ℝ) + (23517 / 100000 : ℝ) * L - (2641 / 10000 : ℝ) * U →
      (104281 / 100000 : ℝ) + (17021 / 100000 : ℝ) * U - (4927 / 25000 : ℝ) * L ≤ U' →
      ∀ y ≥ 3000 * X, L' * y ≤ Chebyshev.psi y ∧ Chebyshev.psi y ≤ U' * y := by
    intro L U L' U' X hL hX hpsi hL' hU' y hy
    have h := affine_bootstrap_step hL hX hpsi y hy
    have hypos : 0 ≤ y := by linarith
    exact ⟨by nlinarith, by nlinarith⟩
  have h0 : ∀ y ≥ (10 ^ 12 : ℝ), (92 / 100 : ℝ) * y ≤ Chebyshev.psi y ∧ Chebyshev.psi y ≤ (1111 / 1000 : ℝ) * y :=
    fun y hy => psi_cheb30_base hy
  have h1 := step (L' := 9355 / 10000) (U' := 10507 / 10000) (by norm_num) (by norm_num) h0 (by norm_num) (by norm_num)
  have h2 := step (L' := 9551 / 10000) (U' := 10373 / 10000) (by norm_num) (by norm_num) h1 (by norm_num) (by norm_num)
  have h3 := step (L' := 9632 / 10000) (U' := 10312 / 10000) (by norm_num) (by norm_num) h2 (by norm_num) (by norm_num)
  have h4 := step (L' := 9667 / 10000) (U' := 10286 / 10000) (by norm_num) (by norm_num) h3 (by norm_num) (by norm_num)
  have h5 := step (L' := 9682 / 10000) (U' := 10274 / 10000) (by norm_num) (by norm_num) h4 (by norm_num) (by norm_num)
  have h6 := step (L' := 9689 / 10000) (U' := 10269 / 10000) (by norm_num) (by norm_num) h5 (by norm_num) (by norm_num)
  have h7 := step (L' := 9692 / 10000) (U' := 10267 / 10000) (by norm_num) (by norm_num) h6 (by norm_num) (by norm_num)
  exact (h7 x (by linarith)).2

/-! ### Step 2: Abel summation (`π(n) ≤ 1.0276 * n / log n` for `n ≥ 3^1119`) -/

private theorem primeCounting_sharp_upper {n : ℕ} (hn : 3 ^ 1119 ≤ n) :
    (n.primeCounting : ℝ) ≤ (10276 / 10000 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
  have hn96 : (10 ^ 96 : ℝ) ≤ (n : ℝ) := by
    have h19 : (10 : ℝ) ^ 9 ≤ (3 : ℝ) ^ 19 := by norm_num
    have h3_1119 : (10 : ℝ) ^ 96 ≤ (3 : ℝ) ^ 1119 := by
      calc (10 : ℝ) ^ 96 ≤ (10 : ℝ) ^ (9 * 11) := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ = ((10 : ℝ) ^ 9) ^ 11 := by rw [pow_mul]
        _ ≤ ((3 : ℝ) ^ 19) ^ 11 := pow_le_pow_left₀ (by positivity) h19 11
        _ = (3 : ℝ) ^ 209 := by rw [← pow_mul]
        _ ≤ (3 : ℝ) ^ 1119 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact h3_1119.trans (by exact_mod_cast hn)
  have hn2 : (2 : ℝ) ≤ n := by linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_ge : (1229 : ℝ) ≤ Real.log (n : ℝ) := by
    have hnx : (3 : ℝ) ^ 1119 ≤ n := by exact_mod_cast hn
    have h1 : Real.log ((3 : ℝ) ^ 1119) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hnx
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [log3_bounds.1]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  -- Bound log n <= 4 * n^(1/4) via sqrt(sqrt n)
  have hsqrt_n : (10 ^ 48 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by positivity) hn_pos.le]
    have hsq : ((10 : ℝ) ^ 48) ^ 2 = (10 : ℝ) ^ 96 := by rw [← pow_mul]
    exact hsq.le.trans hn96
  have hqsqrt_n : (10 ^ 24 : ℝ) ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
    rw [Real.le_sqrt (by positivity) (Real.sqrt_nonneg _)]
    have hsq : ((10 : ℝ) ^ 24) ^ 2 = (10 : ℝ) ^ 48 := by rw [← pow_mul]
    exact hsq.le.trans hsqrt_n
  have hlog_le_4q : Real.log (n : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (n : ℝ)) := by
    have h1 : Real.log (Real.sqrt (Real.sqrt (n : ℝ))) ≤ Real.sqrt (Real.sqrt (n : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos))
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hn_pos.le] at h1
    linarith
  have hlog_sq_le : Real.log (n : ℝ) ^ 2 ≤ 16 * Real.sqrt (n : ℝ) := by
    have hsq : Real.log (n : ℝ) ^ 2 ≤ (4 * Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le_4q 2
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)] at hsq
    linarith
  set X : ℝ := 10 ^ 40
  set N1 : ℝ := (n : ℝ) / Real.log (n : ℝ) ^ 2
  have hX_le_N1 : X ≤ N1 := by
    dsimp [X, N1]
    rw [le_div_iff₀ (by positivity)]
    have h1 : (10 ^ 40 : ℝ) * Real.log (n : ℝ) ^ 2 ≤ (10 ^ 40 : ℝ) * (16 * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)
    have h2 : (16 * 10 ^ 40 : ℝ) ≤ Real.sqrt (n : ℝ) := by linarith
    have h3 : (16 * 10 ^ 40 : ℝ) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hn_pos.le] at h3
    linarith
  have hN1_le_n : N1 ≤ n := by
    dsimp [N1]
    exact div_le_self hn_pos.le (by nlinarith)
  have h2_le_X : (2 : ℝ) ≤ X := by dsimp [X]; norm_num
  -- Lower bound on log N1 = log n - 2 * log (log n) >= 0.988 * log n
  have hlog_N1 : (988 / 1000 : ℝ) * Real.log (n : ℝ) ≤ Real.log N1 := by
    dsimp [N1]
    rw [Real.log_div hn_pos.ne' (by positivity), Real.log_pow]
    push_cast
    have hll : Real.log (Real.log (n : ℝ) / 1229) ≤ Real.log (n : ℝ) / 1229 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hlog_pos.ne' (by norm_num)] at hll
    have hlog1229 : Real.log (1229 : ℝ) ≤ 72 / 10 := by
      have h1 : Real.log (1229 : ℝ) ≤ Real.log ((2 : ℝ) ^ 4 * (3 : ℝ) ^ 4) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      linarith [log2_bounds.2, log3_bounds.2]
    linarith
  have hlog_X : (90 : ℝ) ≤ Real.log X := by
    dsimp [X]
    rw [Real.log_pow, show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    push_cast
    linarith [log2_bounds.1, log5_bounds.1]
  -- Apply Abel summation from Mathlib!
  have habel := Chebyshev.primeCounting_eq_theta_div_log_add_integral hn2
  rw [Nat.floor_natCast] at habel
  have hint_full : ∀ a b : ℝ, 2 ≤ a → a ≤ b → b ≤ n →
      IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2)) MeasureTheory.volume a b := by
    intro a b ha hab hbn
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq n).mono_set
      (Set.Icc_subset_Icc ha hbn)
  have hsplit1 : ∫ t in (2 : ℝ)..(n : ℝ), Chebyshev.theta t / (t * Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..X, Chebyshev.theta t / (t * Real.log t ^ 2)) +
      (∫ t in X..N1, Chebyshev.theta t / (t * Real.log t ^ 2)) +
      (∫ t in N1..(n : ℝ), Chebyshev.theta t / (t * Real.log t ^ 2)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hint_full 2 X le_rfl h2_le_X (hX_le_N1.trans hN1_le_n))
          (hint_full X N1 h2_le_X hX_le_N1 hN1_le_n),
        intervalIntegral.integral_add_adjacent_intervals
          (hint_full 2 N1 le_rfl (h2_le_X.trans hX_le_N1) hN1_le_n)
          (hint_full N1 n (h2_le_X.trans hX_le_N1) hN1_le_n le_rfl)]
  have hint1 : ∫ t in (2 : ℝ)..X, Chebyshev.theta t / (t * Real.log t ^ 2) ≤ 3 * X := by
    have hbound : ∫ t in (2 : ℝ)..X, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        ∫ t in (2 : ℝ)..X, (3 : ℝ) := by
      refine intervalIntegral.integral_mono_on h2_le_X
        (hint_full 2 X le_rfl h2_le_X (hX_le_N1.trans hN1_le_n))
        intervalIntegrable_const fun t ht => ?_
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlt2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
      have hlogt_pos : 0 < Real.log t := by linarith [log2_bounds.1]
      have hth := Chebyshev.theta_le_log4_mul_x ht_pos.le
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [div_le_iff₀ (by positivity)]
      have h3 : Real.log 4 ≤ 3 * Real.log t ^ 2 := by
        nlinarith [log2_bounds.1, log2_bounds.2, hlog4, hlt2]
      nlinarith
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hbound
    linarith
  have hint2 : ∫ t in X..N1, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      (10267 / 10000 : ℝ) / 90 ^ 2 * N1 := by
    have hbound : ∫ t in X..N1, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        ∫ t in X..N1, ((10267 / 10000 : ℝ) / 90 ^ 2) := by
      refine intervalIntegral.integral_mono_on hX_le_N1
        (hint_full X N1 h2_le_X hX_le_N1 hN1_le_n)
        intervalIntegrable_const fun t ht => ?_
      have ht_pos : 0 < t := by linarith [ht.1, h2_le_X]
      have hlt : 90 ≤ Real.log t := hlog_X.trans (Real.log_le_log (by positivity) ht.1)
      have hlogt_pos : 0 < Real.log t := by linarith
      have hth : Chebyshev.theta t ≤ (10267 / 10000 : ℝ) * t :=
        (Chebyshev.theta_le_psi t).trans (psi_sharp_upper ht.1)
      rw [div_le_iff₀ (by positivity)]
      have hsq : (90 : ℝ) ^ 2 ≤ Real.log t ^ 2 := by nlinarith
      have hdiv : (10267 / 10000 : ℝ) * t ≤ (10267 / 10000 : ℝ) / 90 ^ 2 * (t * Real.log t ^ 2) := by
        have h90 : (90 : ℝ) ^ 2 ≠ 0 := by norm_num
        calc (10267 / 10000 : ℝ) * t
            = (10267 / 10000 : ℝ) / 90 ^ 2 * (t * 90 ^ 2) := by field_simp
          _ ≤ (10267 / 10000 : ℝ) / 90 ^ 2 * (t * Real.log t ^ 2) := by gcongr
      linarith
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hbound
    have hXnn : 0 ≤ X := by dsimp [X]; positivity
    nlinarith
  have hint3 : ∫ t in N1..(n : ℝ), Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      (10267 / 10000 : ℝ) / ((988 / 1000 : ℝ) * Real.log (n : ℝ)) ^ 2 * n := by
    have hbound : ∫ t in N1..(n : ℝ), Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        ∫ t in N1..(n : ℝ), ((10267 / 10000 : ℝ) / ((988 / 1000 : ℝ) * Real.log (n : ℝ)) ^ 2) := by
      refine intervalIntegral.integral_mono_on hN1_le_n
        (hint_full N1 n (h2_le_X.trans hX_le_N1) hN1_le_n le_rfl)
        intervalIntegrable_const fun t ht => ?_
      have htX : X ≤ t := hX_le_N1.trans ht.1
      have ht_pos : 0 < t := by linarith [h2_le_X]
      have hlt : (988 / 1000 : ℝ) * Real.log (n : ℝ) ≤ Real.log t :=
        hlog_N1.trans (Real.log_le_log (by linarith [h2_le_X, hX_le_N1]) ht.1)
      have hlogt_pos : 0 < Real.log t := by linarith [mul_pos (by norm_num : (0 : ℝ) < 988 / 1000) hlog_pos]
      have hth : Chebyshev.theta t ≤ (10267 / 10000 : ℝ) * t :=
        (Chebyshev.theta_le_psi t).trans (psi_sharp_upper htX)
      rw [div_le_iff₀ (by positivity)]
      have hsq : ((988 / 1000 : ℝ) * Real.log (n : ℝ)) ^ 2 ≤ Real.log t ^ 2 := by nlinarith
      have hne : ((988 / 1000 : ℝ) * Real.log (n : ℝ)) ^ 2 ≠ 0 := by positivity
      calc Chebyshev.theta t ≤ (10267 / 10000 : ℝ) * t := hth
        _ = (10267 / 10000 : ℝ) / ((988 / 1000 : ℝ) * Real.log (n : ℝ)) ^ 2 *
              (t * ((988 / 1000 : ℝ) * Real.log (n : ℝ)) ^ 2) := by field_simp
        _ ≤ (10267 / 10000 : ℝ) / ((988 / 1000 : ℝ) * Real.log (n : ℝ)) ^ 2 * (t * Real.log t ^ 2) := by
            gcongr
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hbound
    have hN1nn : 0 ≤ N1 := by linarith [h2_le_X, hX_le_N1]
    have hcoeff_nn : 0 ≤ (10267 / 10000 : ℝ) / ((988 / 1000 : ℝ) * Real.log (n : ℝ)) ^ 2 := by positivity
    nlinarith
  -- Combine theta(n)/log(n) + hint1 + hint2 + hint3!
  have hth_n : Chebyshev.theta (n : ℝ) / Real.log (n : ℝ) ≤
      (10267 / 10000 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
    have hth : Chebyshev.theta (n : ℝ) ≤ (10267 / 10000 : ℝ) * n :=
      (Chebyshev.theta_le_psi n).trans (psi_sharp_upper (by dsimp [X] at *; linarith))
    exact div_le_div_of_nonneg_right hth hlog_pos.le
  have h1_tiny : 3 * X ≤ (1 / 10 ^ 6 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have hq_le : Real.sqrt (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by linarith
      rw [Real.sqrt_le_left (Real.sqrt_nonneg _)]
      have := le_mul_of_one_le_left (Real.sqrt_nonneg (n : ℝ)) h1
      rwa [← sq] at this
    have hlog_le_sq : Real.log (n : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by linarith
    have hA : (3 * X) * Real.log (n : ℝ) ≤ (12 * X) * Real.sqrt (n : ℝ) := by
      have h3X : 0 ≤ 3 * X := by dsimp [X]; positivity
      have := mul_le_mul_of_nonneg_left hlog_le_sq h3X
      linarith
    have hB : 12 * X ≤ (1 / 10 ^ 6 : ℝ) * Real.sqrt (n : ℝ) := by dsimp [X]; linarith
    have hC : (12 * X) * Real.sqrt (n : ℝ) ≤ ((1 / 10 ^ 6 : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _)
    have hD : ((1 / 10 ^ 6 : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) = (1 / 10 ^ 6 : ℝ) * (n : ℝ) := by
      rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
    linarith
  have h2_tiny : (10267 / 10000 : ℝ) / 90 ^ 2 * N1 ≤ (1 / 10 ^ 5 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
    dsimp [N1]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hlog_pos]
    have hnum : (10267 / 10000 : ℝ) / 90 ^ 2 ≤ (1 / 10 ^ 5 : ℝ) * 1229 := by norm_num
    have h1 : (10267 / 10000 : ℝ) / 90 ^ 2 ≤ (1 / 10 ^ 5 : ℝ) * Real.log (n : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hn_pos.le) hlog_pos.le
    linarith [show (1 / 10 ^ 5 : ℝ) * Real.log (n : ℝ) * (n : ℝ) * Real.log (n : ℝ) =
      (1 / 10 ^ 5 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ^ 2 by ring]
  have h3_bound : (10267 / 10000 : ℝ) / ((988 / 1000 : ℝ) * Real.log (n : ℝ)) ^ 2 * n ≤
      (88 / 100000 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hlog_pos]
    have hnum : (10267 / 10000 : ℝ) ≤ (88 / 100000 : ℝ) * (988 / 1000 : ℝ) ^ 2 * 1229 := by norm_num
    have h1 : (10267 / 10000 : ℝ) ≤ (88 / 100000 : ℝ) * (988 / 1000 : ℝ) ^ 2 * Real.log (n : ℝ) := by
      have : (88 / 100000 : ℝ) * (988 / 1000 : ℝ) ^ 2 * 1229 ≤
          (88 / 100000 : ℝ) * (988 / 1000 : ℝ) ^ 2 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      linarith
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hn_pos.le) hlog_pos.le
    linarith [show (88 / 100000 : ℝ) * (988 / 1000 : ℝ) ^ 2 * Real.log (n : ℝ) * (n : ℝ) * Real.log (n : ℝ) =
      (88 / 100000 : ℝ) * (n : ℝ) * ((988 / 1000 : ℝ) * Real.log (n : ℝ)) ^ 2 by ring]
  rw [habel, hsplit1]
  have htot : (10267 / 10000 : ℝ) * n / Real.log n + (1 / 10 ^ 6 : ℝ) * n / Real.log n +
      (1 / 10 ^ 5 : ℝ) * n / Real.log n + (88 / 100000 : ℝ) * n / Real.log n =
      (1027591 / 1000000 : ℝ) * n / Real.log n := by ring
  have hfin : (1027591 / 1000000 : ℝ) * n / Real.log n ≤ (10276 / 10000 : ℝ) * n / Real.log n := by
    apply div_le_div_of_nonneg_right _ hlog_pos.le
    linarith
  linarith

/-! ## Section 3: Constrained base-3 exponential moment -/

private theorem digits_sum_append (n d : ℕ) (hd : d < 3) :
    (Nat.digits 3 (d + 3 * n)).sum = d + (Nat.digits 3 n).sum :=
  OMA.R_oeis_a240886_R1.digit_append n d hd

private theorem digits_sum_add_mul_pow (a : ℕ) :
    ∀ (L m : ℕ), m < 3 ^ L →
      (Nat.digits 3 (m + a * 3 ^ L)).sum = (Nat.digits 3 m).sum + (Nat.digits 3 a).sum := by
  intro L
  induction L with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0; simp
  | succ L ih =>
    intro m hm
    have hm_eq : m = m % 3 + 3 * (m / 3) := (Nat.mod_add_div m 3).symm
    have hmod : m % 3 < 3 := Nat.mod_lt m (by decide)
    have hdiv : m / 3 < 3 ^ L := by
      rw [pow_succ'] at hm
      exact Nat.div_lt_of_lt_mul hm
    have hrew : m + a * 3 ^ (L + 1) = m % 3 + 3 * (m / 3 + a * 3 ^ L) := by
      calc m + a * 3 ^ (L + 1) = (m % 3 + 3 * (m / 3)) + a * (3 * 3 ^ L) := by rw [← hm_eq, pow_succ']
        _ = m % 3 + 3 * (m / 3 + a * 3 ^ L) := by ring
    rw [hrew, digits_sum_append _ _ hmod, ih (m / 3) hdiv]
    conv_rhs => rw [hm_eq, digits_sum_append _ _ hmod]
    omega

private theorem digits_sum_le_two_mul : ∀ (k m : ℕ), m < 3 ^ k → (Nat.digits 3 m).sum ≤ 2 * k := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have : m = 0 := by omega
    subst this; simp
  | succ k ih =>
    intro m hm
    have hm_eq : m = m % 3 + 3 * (m / 3) := (Nat.mod_add_div m 3).symm
    have hmod : m % 3 < 3 := Nat.mod_lt m (by decide)
    have hdiv : m / 3 < 3 ^ k := by rw [pow_succ'] at hm; exact Nat.div_lt_of_lt_mul hm
    rw [hm_eq, digits_sum_append _ _ hmod]
    have := ih (m / 3) hdiv
    omega

private theorem sum_range_three_mul {α : Type*} [AddCommMonoid α] (g : ℕ → α) (n : ℕ) :
    ∑ m ∈ range (3 * n), g m = ∑ m ∈ range n, (g (0 + 3 * m) + g (1 + 3 * m) + g (2 + 3 * m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    simp only [zero_add]
    rw [show 3 * n + 1 = 1 + 3 * n by omega, show 3 * n + 2 = 2 + 3 * n by omega]
    abel

private theorem sum_u_digits_pow (u : ℝ) (w : ℕ) :
    ∑ m ∈ range (3 ^ w), u ^ (Nat.digits 3 m).sum = (1 + u + u ^ 2) ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ', sum_range_three_mul]
    calc ∑ m ∈ range (3 ^ w),
            (u ^ (Nat.digits 3 (0 + 3 * m)).sum +
             u ^ (Nat.digits 3 (1 + 3 * m)).sum +
             u ^ (Nat.digits 3 (2 + 3 * m)).sum)
        = ∑ m ∈ range (3 ^ w), (1 + u + u ^ 2) * u ^ (Nat.digits 3 m).sum := by
          refine sum_congr rfl fun m _ => ?_
          rw [digits_sum_append m 0 (by decide), digits_sum_append m 1 (by decide),
            digits_sum_append m 2 (by decide)]
          simp only [zero_add, pow_add, pow_one]; ring
      _ = (1 + u + u ^ 2) * ∑ m ∈ range (3 ^ w), u ^ (Nat.digits 3 m).sum := by rw [← mul_sum]
      _ = (1 + u + u ^ 2) ^ (w + 1) := by rw [ih, ← pow_succ']

private theorem sum_u_digits_constrained {u : ℝ} (hu : 1 ≤ u) :
    ∀ (w n : ℕ), n ≤ 3 ^ w →
      ∑ m ∈ range n, u ^ (Nat.digits 3 m).sum ≤ (n : ℝ) * ((1 + u + u ^ 2) / 3) ^ w := by
  intro w
  set A : ℝ := (1 + u + u ^ 2) / 3
  have hA1 : 1 ≤ A := by dsimp [A]; nlinarith
  have hA0 : 0 ≤ A := by linarith
  induction w with
  | zero =>
    intro n hn
    have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl <;> simp
  | succ w ih =>
    intro n hn
    have hpow_eq : (1 + u + u ^ 2) ^ w = (3 : ℝ) ^ w * A ^ w := by
      dsimp [A]; rw [div_pow, mul_div_cancel₀ _ (by positivity)]
    by_cases h1 : n ≤ 3 ^ w
    · calc ∑ m ∈ range n, u ^ (Nat.digits 3 m).sum
          ≤ (n : ℝ) * A ^ w := ih n h1
        _ ≤ (n : ℝ) * A ^ (w + 1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pow_nonneg hA0 w) hA1) (Nat.cast_nonneg n)
    · by_cases h2 : n ≤ 2 * 3 ^ w
      · set r := n - 3 ^ w
        have hr : r ≤ 3 ^ w := by omega
        have hn_eq : n = 3 ^ w + r := by omega
        rw [hn_eq, Finset.sum_range_add, sum_u_digits_pow, hpow_eq]
        have hshift : ∑ m ∈ range r, u ^ (Nat.digits 3 (3 ^ w + m)).sum =
            u * ∑ m ∈ range r, u ^ (Nat.digits 3 m).sum := by
          rw [mul_sum]
          refine sum_congr rfl fun m hm => ?_
          have hm' : m < 3 ^ w := lt_of_lt_of_le (mem_range.mp hm) hr
          rw [show 3 ^ w + m = m + 1 * 3 ^ w by ring, digits_sum_add_mul_pow 1 w m hm']
          have h1d : (Nat.digits 3 1).sum = 1 := by decide
          rw [h1d, pow_add, pow_one, mul_comm]
        rw [hshift]
        have hih := ih r hr
        have hAw : 0 ≤ A ^ w := pow_nonneg hA0 w
        have hlin : (3 : ℝ) ^ w + u * (r : ℝ) ≤ ((3 : ℝ) ^ w + r) * A := by
          have hdiff : ((3 : ℝ) ^ w + r) * A - ((3 : ℝ) ^ w + u * (r : ℝ)) =
              ((3 : ℝ) ^ w * (u ^ 2 + u - 2) + (r : ℝ) * (u - 1) ^ 2) / 3 := by
            dsimp [A]; ring
          have ht1 : 0 ≤ (3 : ℝ) ^ w * (u ^ 2 + u - 2) :=
            mul_nonneg (by positivity) (by nlinarith)
          have ht2 : 0 ≤ (r : ℝ) * (u - 1) ^ 2 :=
            mul_nonneg (Nat.cast_nonneg r) (sq_nonneg _)
          linarith
        have hcomb : (3 : ℝ) ^ w * A ^ w + u * ((r : ℝ) * A ^ w) ≤
            ((3 ^ w + r : ℕ) : ℝ) * A ^ (w + 1) := by
          rw [pow_succ]; push_cast
          have hmul := mul_le_mul_of_nonneg_right hlin hAw
          linarith [show ((3 : ℝ) ^ w + u * (r : ℝ)) * A ^ w = (3 : ℝ) ^ w * A ^ w + u * ((r : ℝ) * A ^ w) by ring,
            show ((3 : ℝ) ^ w + (r : ℝ)) * A * A ^ w = ((3 : ℝ) ^ w + (r : ℝ)) * (A ^ w * A) by ring]
        have hu0 : 0 ≤ u := by linarith
        have hstep := mul_le_mul_of_nonneg_left hih hu0
        linarith
      · set r := n - 2 * 3 ^ w
        have hr : r ≤ 3 ^ w := by rw [pow_succ'] at hn; omega
        have hn_eq : n = 2 * 3 ^ w + r := by omega
        have h2w : 2 * 3 ^ w = 3 ^ w + 3 ^ w := by ring
        rw [hn_eq, Finset.sum_range_add, h2w, Finset.sum_range_add, sum_u_digits_pow, hpow_eq]
        have hmid : ∑ m ∈ range (3 ^ w), u ^ (Nat.digits 3 (3 ^ w + m)).sum =
            u * ((3 : ℝ) ^ w * A ^ w) := by
          rw [← hpow_eq, ← sum_u_digits_pow, mul_sum]
          refine sum_congr rfl fun m hm => ?_
          have hm' : m < 3 ^ w := mem_range.mp hm
          rw [show 3 ^ w + m = m + 1 * 3 ^ w by ring, digits_sum_add_mul_pow 1 w m hm']
          have h1d : (Nat.digits 3 1).sum = 1 := by decide
          rw [h1d, pow_add, pow_one, mul_comm]
        have htop : ∑ m ∈ range r, u ^ (Nat.digits 3 (3 ^ w + 3 ^ w + m)).sum =
            u ^ 2 * ∑ m ∈ range r, u ^ (Nat.digits 3 m).sum := by
          rw [mul_sum]
          refine sum_congr rfl fun m hm => ?_
          have hm' : m < 3 ^ w := lt_of_lt_of_le (mem_range.mp hm) hr
          rw [show 3 ^ w + 3 ^ w + m = m + 2 * 3 ^ w by ring, digits_sum_add_mul_pow 2 w m hm']
          have h2d : (Nat.digits 3 2).sum = 2 := by decide
          rw [h2d, pow_add, mul_comm]
        rw [hmid, htop]
        have hih := ih r hr
        have hr_le : (r : ℝ) ≤ (3 : ℝ) ^ w := by exact_mod_cast hr
        have hAw : 0 ≤ A ^ w := pow_nonneg hA0 w
        have hlin : (1 + u) * (3 : ℝ) ^ w + u ^ 2 * (r : ℝ) ≤ (2 * (3 : ℝ) ^ w + r) * A := by
          have hdiff : (2 * (3 : ℝ) ^ w + r) * A - ((1 + u) * (3 : ℝ) ^ w + u ^ 2 * (r : ℝ)) =
              ((3 : ℝ) ^ w - r) * (2 * u + 1) * (u - 1) / 3 := by
            dsimp [A]; ring
          have hnn1 : 0 ≤ (3 : ℝ) ^ w - (r : ℝ) := by linarith
          have hnn2 : 0 ≤ 2 * u + 1 := by linarith
          have hnn3 : 0 ≤ u - 1 := by linarith
          have hnn : 0 ≤ ((3 : ℝ) ^ w - r) * (2 * u + 1) * (u - 1) / 3 := by positivity
          linarith
        have hfin : (3 : ℝ) ^ w * A ^ w + u * ((3 : ℝ) ^ w * A ^ w) + u ^ 2 * ((r : ℝ) * A ^ w) ≤
            ((2 * 3 ^ w + r : ℕ) : ℝ) * A ^ (w + 1) := by
          rw [pow_succ A w]; push_cast
          have hmul := mul_le_mul_of_nonneg_right hlin hAw
          linarith [show ((1 + u) * (3 : ℝ) ^ w + u ^ 2 * (r : ℝ)) * A ^ w =
              (3 : ℝ) ^ w * A ^ w + u * ((3 : ℝ) ^ w * A ^ w) + u ^ 2 * ((r : ℝ) * A ^ w) by ring,
            show (2 * (3 : ℝ) ^ w + (r : ℝ)) * A * A ^ w = (2 * (3 : ℝ) ^ w + (r : ℝ)) * (A ^ w * A) by ring]
        have hstep := mul_le_mul_of_nonneg_left hih (sq_nonneg u)
        rw [h2w] at hfin
        linarith

/-! ## Section 4: 4-step Chebyshev polynomial contraction (`u = 12/11`, `rho = 7/125`) -/

private def leP (p q : ℤ × ℤ) : Bool := decide (p.1 * q.2 ≤ q.1 * p.2)
private def minP (p q : ℤ × ℤ) : ℤ × ℤ := if leP p q then p else q
private def maxP (p q : ℤ × ℤ) : ℤ × ℤ := if leP p q then q else p
private def mulP (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 * q.1, p.2 * q.2)

private def fsqP (p : ℤ × ℤ) : ℤ × ℤ :=
  (17953 * p.2 ^ 2 + 69960 * p.1 * p.2 + 69696 * p.1 ^ 2, 157609 * p.2 ^ 2)

private def T3P (p : ℤ × ℤ) : ℤ × ℤ :=
  (4 * p.1 ^ 3 - 3 * p.1 * p.2 ^ 2, p.2 ^ 3)

private def ivMaxFsqP (a b : ℤ × ℤ) : ℤ × ℤ := maxP (fsqP a) (fsqP b)

private def ivT3LoP (a b : ℤ × ℤ) : ℤ × ℤ :=
  let lo := minP (T3P a) (T3P b)
  if leP a (1, 2) && leP (1, 2) b then minP lo (-1, 1) else lo

private def ivT3HiP (a b : ℤ × ℤ) : ℤ × ℤ :=
  let hi := maxP (T3P a) (T3P b)
  if leP a (-1, 2) && leP (-1, 2) b then maxP hi (1, 1) else hi

private def checkIv4P (na nb : ℤ) : Bool :=
  let a : ℤ × ℤ := (na, 256)
  let b : ℤ × ℤ := (nb, 256)
  let m0 := ivMaxFsqP a b
  let a1 := ivT3LoP a b; let b1 := ivT3HiP a b
  let m1 := ivMaxFsqP a1 b1
  let a2 := ivT3LoP a1 b1; let b2 := ivT3HiP a1 b1
  let m2 := ivMaxFsqP a2 b2
  let a3 := ivT3LoP a2 b2; let b3 := ivT3HiP a2 b2
  let m3 := ivMaxFsqP a3 b3
  let prod := mulP (mulP (mulP m0 m1) m2) m3
  decide (na ≤ nb ∧ prod.1 * 15625 ≤ 49 * prod.2)

private def pts4Z : List ℤ :=
  [-256, -253, -250, -244, -232, -220, -208, -184, -172, -160,
   -148, -136, -124, -118, -112, -88, -64, -40, -28, -16,
   -4, 8, 32, 56, 68, 80, 92, 104, 116, 128]

private def checkChainZ : List ℤ → Bool
  | a :: b :: rest => checkIv4P a b && checkChainZ (b :: rest)
  | _ => true

private theorem checkChainZ_pts4Z : checkChainZ pts4Z = true := by decide

private noncomputable def fsqR (c : ℝ) : ℝ :=
  ((1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) +
    2 * (12 / 11 : ℝ) * (1 + (12 / 11 : ℝ) ^ 2) * c +
    2 * (12 / 11 : ℝ) ^ 2 * (2 * c ^ 2 - 1)) / (397 / 121 : ℝ) ^ 2

private def T3R (c : ℝ) : ℝ := 4 * c ^ 3 - 3 * c

private noncomputable def toR (p : ℤ × ℤ) : ℝ := (p.1 : ℝ) / (p.2 : ℝ)

private theorem leP_iff {p q : ℤ × ℤ} (hp : 0 < p.2) (hq : 0 < q.2) :
    leP p q = true ↔ toR p ≤ toR q := by
  unfold leP toR
  rw [decide_eq_true_eq]
  have hpR : (0 : ℝ) < p.2 := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q.2 := by exact_mod_cast hq
  rw [div_le_div_iff₀ hpR hqR]
  exact_mod_cast Iff.rfl

private theorem minP_pos {p q : ℤ × ℤ} (hp : 0 < p.2) (hq : 0 < q.2) : 0 < (minP p q).2 := by
  unfold minP; split_ifs <;> assumption

private theorem maxP_pos {p q : ℤ × ℤ} (hp : 0 < p.2) (hq : 0 < q.2) : 0 < (maxP p q).2 := by
  unfold maxP; split_ifs <;> assumption

private theorem mulP_pos {p q : ℤ × ℤ} (hp : 0 < p.2) (hq : 0 < q.2) : 0 < (mulP p q).2 :=
  Int.mul_pos hp hq

private theorem fsqP_pos {p : ℤ × ℤ} (hp : 0 < p.2) : 0 < (fsqP p).2 := by
  unfold fsqP; positivity

private theorem T3P_pos {p : ℤ × ℤ} (hp : 0 < p.2) : 0 < (T3P p).2 := by
  unfold T3P; positivity

private theorem ivMaxFsqP_pos {a b : ℤ × ℤ} (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (ivMaxFsqP a b).2 := maxP_pos (fsqP_pos ha) (fsqP_pos hb)

private theorem ivT3LoP_pos {a b : ℤ × ℤ} (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (ivT3LoP a b).2 := by
  unfold ivT3LoP; split_ifs
  · exact minP_pos (minP_pos (T3P_pos ha) (T3P_pos hb)) (by decide)
  · exact minP_pos (T3P_pos ha) (T3P_pos hb)

private theorem ivT3HiP_pos {a b : ℤ × ℤ} (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (ivT3HiP a b).2 := by
  unfold ivT3HiP; split_ifs
  · exact maxP_pos (maxP_pos (T3P_pos ha) (T3P_pos hb)) (by decide)
  · exact maxP_pos (T3P_pos ha) (T3P_pos hb)

private theorem toR_minP {p q : ℤ × ℤ} (hp : 0 < p.2) (hq : 0 < q.2) :
    toR (minP p q) = min (toR p) (toR q) := by
  unfold minP
  by_cases h : leP p q = true
  · rw [if_pos h, min_eq_left ((leP_iff hp hq).mp h)]
  · rw [if_neg h]
    have hgt : toR q < toR p := lt_of_not_ge (fun hle => h ((leP_iff hp hq).mpr hle))
    rw [min_eq_right hgt.le]

private theorem toR_maxP {p q : ℤ × ℤ} (hp : 0 < p.2) (hq : 0 < q.2) :
    toR (maxP p q) = max (toR p) (toR q) := by
  unfold maxP
  by_cases h : leP p q = true
  · rw [if_pos h, max_eq_right ((leP_iff hp hq).mp h)]
  · rw [if_neg h]
    have hgt : toR q < toR p := lt_of_not_ge (fun hle => h ((leP_iff hp hq).mpr hle))
    rw [max_eq_left hgt.le]

private theorem toR_mulP (p q : ℤ × ℤ) : toR (mulP p q) = toR p * toR q := by
  unfold toR mulP; push_cast; ring

private theorem toR_fsqP {p : ℤ × ℤ} (hp : 0 < p.2) : toR (fsqP p) = fsqR (toR p) := by
  unfold toR fsqP fsqR
  have hp0 : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp [hp0]
  ring

private theorem toR_T3P {p : ℤ × ℤ} (hp : 0 < p.2) : toR (T3P p) = T3R (toR p) := by
  unfold toR T3P T3R
  have hp0 : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp [hp0]

private theorem fsqR_nonneg (c : ℝ) : 0 ≤ fsqR c := by
  unfold fsqR
  have hnum : 0 ≤ (1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) +
      2 * (12 / 11 : ℝ) * (1 + (12 / 11 : ℝ) ^ 2) * c +
      2 * (12 / 11 : ℝ) ^ 2 * (2 * c ^ 2 - 1) := by
    nlinarith [sq_nonneg (c + 265 / 528)]
  positivity

private theorem fsqR_le_max {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    fsqR c ≤ max (fsqR a) (fsqR b) := by
  by_cases hab : a = b
  · have : c = a := by linarith
    subst this; exact le_max_left _ _
  · have hlt : a < b := lt_of_le_of_ne (hac.trans hcb) hab
    have hconv : (b - a) * fsqR c ≤ (b - c) * fsqR a + (c - a) * fsqR b := by
      unfold fsqR
      have hden : (0 : ℝ) < (397 / 121 : ℝ) ^ 2 := by positivity
      have hmul : (b - a) * ((1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) +
          2 * (12 / 11 : ℝ) * (1 + (12 / 11 : ℝ) ^ 2) * c +
          2 * (12 / 11 : ℝ) ^ 2 * (2 * c ^ 2 - 1)) ≤
        (b - c) * ((1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) +
          2 * (12 / 11 : ℝ) * (1 + (12 / 11 : ℝ) ^ 2) * a +
          2 * (12 / 11 : ℝ) ^ 2 * (2 * a ^ 2 - 1)) +
        (c - a) * ((1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) +
          2 * (12 / 11 : ℝ) * (1 + (12 / 11 : ℝ) ^ 2) * b +
          2 * (12 / 11 : ℝ) ^ 2 * (2 * b ^ 2 - 1)) := by
        have hdiff :
          (b - c) * ((1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) +
            2 * (12 / 11 : ℝ) * (1 + (12 / 11 : ℝ) ^ 2) * a +
            2 * (12 / 11 : ℝ) ^ 2 * (2 * a ^ 2 - 1)) +
          (c - a) * ((1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) +
            2 * (12 / 11 : ℝ) * (1 + (12 / 11 : ℝ) ^ 2) * b +
            2 * (12 / 11 : ℝ) ^ 2 * (2 * b ^ 2 - 1)) -
          (b - a) * ((1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) +
            2 * (12 / 11 : ℝ) * (1 + (12 / 11 : ℝ) ^ 2) * c +
            2 * (12 / 11 : ℝ) ^ 2 * (2 * c ^ 2 - 1)) =
          4 * (12 / 11 : ℝ) ^ 2 * (b - a) * (c - a) * (b - c) := by ring
        have hnn : 0 ≤ 4 * (12 / 11 : ℝ) ^ 2 * (b - a) * (c - a) * (b - c) := by
          have : 0 ≤ (b - a) * (c - a) := mul_nonneg (by linarith) (by linarith)
          nlinarith
        linarith
      have := div_le_div_of_nonneg_right hmul hden.le
      linarith [show (b - a) * ((1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) +
          2 * (12 / 11 : ℝ) * (1 + (12 / 11 : ℝ) ^ 2) * c +
          2 * (12 / 11 : ℝ) ^ 2 * (2 * c ^ 2 - 1)) / (397 / 121 : ℝ) ^ 2 =
        (b - a) * (((1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) +
          2 * (12 / 11 : ℝ) * (1 + (12 / 11 : ℝ) ^ 2) * c +
          2 * (12 / 11 : ℝ) ^ 2 * (2 * c ^ 2 - 1)) / (397 / 121 : ℝ) ^ 2) by ring,
        show ((b - c) * ((1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) +
          2 * (12 / 11 : ℝ) * (1 + (12 / 11 : ℝ) ^ 2) * a +
          2 * (12 / 11 : ℝ) ^ 2 * (2 * a ^ 2 - 1)) +
          (c - a) * ((1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) +
          2 * (12 / 11 : ℝ) * (1 + (12 / 11 : ℝ) ^ 2) * b +
          2 * (12 / 11 : ℝ) ^ 2 * (2 * b ^ 2 - 1))) / (397 / 121 : ℝ) ^ 2 =
        (b - c) * (((1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) +
          2 * (12 / 11 : ℝ) * (1 + (12 / 11 : ℝ) ^ 2) * a +
          2 * (12 / 11 : ℝ) ^ 2 * (2 * a ^ 2 - 1)) / (397 / 121 : ℝ) ^ 2) +
        (c - a) * (((1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) +
          2 * (12 / 11 : ℝ) * (1 + (12 / 11 : ℝ) ^ 2) * b +
          2 * (12 / 11 : ℝ) ^ 2 * (2 * b ^ 2 - 1)) / (397 / 121 : ℝ) ^ 2) by ring]
    have hmax : (b - c) * fsqR a + (c - a) * fsqR b ≤ (b - a) * max (fsqR a) (fsqR b) := by
      have ha_le : fsqR a ≤ max (fsqR a) (fsqR b) := le_max_left _ _
      have hb_le : fsqR b ≤ max (fsqR a) (fsqR b) := le_max_right _ _
      nlinarith
    nlinarith

private theorem T3R_mono_left {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ -1 / 2) : T3R x ≤ T3R y := by
  have hfac : T3R y - T3R x = (y - x) * (4 * (y ^ 2 + y * x + x ^ 2) - 3) := by unfold T3R; ring
  have hq : 0 ≤ 4 * (y ^ 2 + y * x + x ^ 2) - 3 := by nlinarith
  have hnn : 0 ≤ (y - x) * (4 * (y ^ 2 + y * x + x ^ 2) - 3) := mul_nonneg (by linarith) hq
  linarith

private theorem T3R_anti_mid {x y : ℝ} (hx : -1 / 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    T3R y ≤ T3R x := by
  have hfac : T3R x - T3R y = (y - x) * (3 - 4 * (y ^ 2 + y * x + x ^ 2)) := by unfold T3R; ring
  have hq : 0 ≤ 3 - 4 * (y ^ 2 + y * x + x ^ 2) := by
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
    have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith
    have hxy2 : y * x ≤ 1 / 4 := by nlinarith
    linarith
  have hnn : 0 ≤ (y - x) * (3 - 4 * (y ^ 2 + y * x + x ^ 2)) := mul_nonneg (by linarith) hq
  linarith

private theorem T3R_mono_right {x y : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y) : T3R x ≤ T3R y := by
  have hfac : T3R y - T3R x = (y - x) * (4 * (y ^ 2 + y * x + x ^ 2) - 3) := by unfold T3R; ring
  have hq : 0 ≤ 4 * (y ^ 2 + y * x + x ^ 2) - 3 := by nlinarith
  have hnn : 0 ≤ (y - x) * (4 * (y ^ 2 + y * x + x ^ 2) - 3) := mul_nonneg (by linarith) hq
  linarith

private theorem T3R_bounds {a b : ℤ × ℤ} (hap : 0 < a.2) (hbp : 0 < b.2)
    {c : ℝ} (ha : (-1 : ℝ) ≤ toR a) (hb : toR b ≤ 1)
    (hac : toR a ≤ c) (hcb : c ≤ toR b) :
    toR (ivT3LoP a b) ≤ T3R c ∧ T3R c ≤ toR (ivT3HiP a b) ∧
    (-1 : ℝ) ≤ toR (ivT3LoP a b) ∧ toR (ivT3HiP a b) ≤ 1 := by
  have hT3_lo_ge : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → -1 ≤ T3R x := by
    intro x hx1 _
    have hfac : T3R x + 1 = (x + 1) * (2 * x - 1) ^ 2 := by unfold T3R; ring
    have hnn : 0 ≤ (x + 1) * (2 * x - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hT3_hi_le : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → T3R x ≤ 1 := by
    intro x _ hx2
    have hfac : 1 - T3R x = (1 - x) * (2 * x + 1) ^ 2 := by unfold T3R; ring
    have hnn : 0 ≤ (1 - x) * (2 * x + 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hTa : -1 ≤ T3R (toR a) ∧ T3R (toR a) ≤ 1 :=
    ⟨hT3_lo_ge _ ha (by linarith), hT3_hi_le _ ha (by linarith)⟩
  have hTb : -1 ≤ T3R (toR b) ∧ T3R (toR b) ≤ 1 :=
    ⟨hT3_lo_ge _ (by linarith) hb, hT3_hi_le _ (by linarith) hb⟩
  have hTc1 : -1 ≤ T3R c := hT3_lo_ge c (by linarith) (by linarith)
  have hTc2 : T3R c ≤ 1 := hT3_hi_le c (by linarith) (by linarith)
  have hlo_eq : toR (ivT3LoP a b) =
      if toR a ≤ 1 / 2 ∧ 1 / 2 ≤ toR b then min (min (T3R (toR a)) (T3R (toR b))) (-1)
      else min (T3R (toR a)) (T3R (toR b)) := by
    unfold ivT3LoP
    have hcond : (leP a (1, 2) && leP (1, 2) b) = true ↔ toR a ≤ 1 / 2 ∧ 1 / 2 ≤ toR b := by
      rw [Bool.and_eq_true, leP_iff hap (by decide), leP_iff (by decide) hbp]
      simp [toR]
    by_cases h : toR a ≤ 1 / 2 ∧ 1 / 2 ≤ toR b
    · rw [if_pos h, if_pos (hcond.mpr h),
        toR_minP (minP_pos (T3P_pos hap) (T3P_pos hbp)) (by decide),
        toR_minP (T3P_pos hap) (T3P_pos hbp), toR_T3P hap, toR_T3P hbp]
      simp [toR]
    · rw [if_neg h, if_neg (fun hb => h (hcond.mp hb)),
        toR_minP (T3P_pos hap) (T3P_pos hbp), toR_T3P hap, toR_T3P hbp]
  have hhi_eq : toR (ivT3HiP a b) =
      if toR a ≤ -1 / 2 ∧ -1 / 2 ≤ toR b then max (max (T3R (toR a)) (T3R (toR b))) 1
      else max (T3R (toR a)) (T3R (toR b)) := by
    unfold ivT3HiP
    have hcond : (leP a (-1, 2) && leP (-1, 2) b) = true ↔ toR a ≤ -1 / 2 ∧ -1 / 2 ≤ toR b := by
      rw [Bool.and_eq_true, leP_iff hap (by decide), leP_iff (by decide) hbp]
      simp [toR]
    by_cases h : toR a ≤ -1 / 2 ∧ -1 / 2 ≤ toR b
    · rw [if_pos h, if_pos (hcond.mpr h),
        toR_maxP (maxP_pos (T3P_pos hap) (T3P_pos hbp)) (by decide),
        toR_maxP (T3P_pos hap) (T3P_pos hbp), toR_T3P hap, toR_T3P hbp]
      simp [toR]
    · rw [if_neg h, if_neg (fun hb => h (hcond.mp hb)),
        toR_maxP (T3P_pos hap) (T3P_pos hbp), toR_T3P hap, toR_T3P hbp]
  have hlo : toR (ivT3LoP a b) ≤ T3R c := by
    rw [hlo_eq]
    split_ifs with hcond
    · exact (min_le_right _ _).trans hTc1
    · by_cases h1 : c ≤ -1 / 2
      · exact (min_le_left _ _).trans (T3R_mono_left hac h1)
      · by_cases h2 : c ≤ 1 / 2
        · have hb2 : toR b ≤ 1 / 2 := by
            by_contra hgt; exact hcond ⟨by linarith, by linarith⟩
          exact (min_le_right _ _).trans (T3R_anti_mid (by linarith) hcb hb2)
        · have ha2 : 1 / 2 ≤ toR a := by
            by_contra hlt; exact hcond ⟨by linarith, by linarith⟩
          exact (min_le_left _ _).trans (T3R_mono_right ha2 hac)
  have hhi : T3R c ≤ toR (ivT3HiP a b) := by
    rw [hhi_eq]
    split_ifs with hcond
    · exact hTc2.trans (le_max_right _ _)
    · by_cases h1 : c ≤ -1 / 2
      · have hb1 : toR b ≤ -1 / 2 := by
          by_contra hgt; exact hcond ⟨by linarith, by linarith⟩
        exact (T3R_mono_left hcb hb1).trans (le_max_right _ _)
      · by_cases h2 : c ≤ 1 / 2
        · have ha1 : -1 / 2 ≤ toR a := by
            by_contra hlt; exact hcond ⟨by linarith, by linarith⟩
          exact (T3R_anti_mid ha1 hac h2).trans (le_max_left _ _)
        · exact (T3R_mono_right (by linarith) hcb).trans (le_max_right _ _)
  have hlo_m1 : (-1 : ℝ) ≤ toR (ivT3LoP a b) := by
    rw [hlo_eq]; split_ifs <;> simp [hTa.1, hTb.1]
  have hhi_p1 : toR (ivT3HiP a b) ≤ 1 := by
    rw [hhi_eq]; split_ifs <;> simp [hTa.2, hTb.2]
  exact ⟨hlo, hhi, hlo_m1, hhi_p1⟩

private theorem four_step_iv_sound {na nb : ℤ} (ha : -256 ≤ na) (hb : nb ≤ 256)
    (hok : checkIv4P na nb = true) {c : ℝ}
    (hac : (na : ℝ) / 256 ≤ c) (hcb : c ≤ (nb : ℝ) / 256) :
    fsqR c * fsqR (T3R c) * fsqR (T3R (T3R c)) * fsqR (T3R (T3R (T3R c))) ≤
      (7 / 125 : ℝ) ^ 2 := by
  dsimp [checkIv4P] at hok
  rw [decide_eq_true_eq] at hok
  set a : ℤ × ℤ := (na, 256)
  set b : ℤ × ℤ := (nb, 256)
  have hap : 0 < a.2 := by dsimp [a]; norm_num
  have hbp : 0 < b.2 := by dsimp [b]; norm_num
  have ha1 : (-1 : ℝ) ≤ toR a := by
    have : (-256 : ℝ) ≤ (na : ℝ) := by exact_mod_cast ha
    unfold toR; dsimp [a]; linarith
  have hb1 : toR b ≤ 1 := by
    have : (nb : ℝ) ≤ 256 := by exact_mod_cast hb
    unfold toR; dsimp [b]; linarith
  have hac' : toR a ≤ c := by unfold toR; dsimp [a]; exact hac
  have hcb' : c ≤ toR b := by unfold toR; dsimp [b]; exact hcb
  set m0 := ivMaxFsqP a b
  set a1 := ivT3LoP a b; set b1 := ivT3HiP a b
  set m1 := ivMaxFsqP a1 b1
  set a2 := ivT3LoP a1 b1; set b2 := ivT3HiP a1 b1
  set m2 := ivMaxFsqP a2 b2
  set a3 := ivT3LoP a2 b2; set b3 := ivT3HiP a2 b2
  set m3 := ivMaxFsqP a3 b3
  have ha1p : 0 < a1.2 := ivT3LoP_pos hap hbp
  have hb1p : 0 < b1.2 := ivT3HiP_pos hap hbp
  have ha2p : 0 < a2.2 := ivT3LoP_pos ha1p hb1p
  have hb2p : 0 < b2.2 := ivT3HiP_pos ha1p hb1p
  have ha3p : 0 < a3.2 := ivT3LoP_pos ha2p hb2p
  have hb3p : 0 < b3.2 := ivT3HiP_pos ha2p hb2p
  have hm0p : 0 < m0.2 := ivMaxFsqP_pos hap hbp
  have hm1p : 0 < m1.2 := ivMaxFsqP_pos ha1p hb1p
  have hm2p : 0 < m2.2 := ivMaxFsqP_pos ha2p hb2p
  have hm3p : 0 < m3.2 := ivMaxFsqP_pos ha3p hb3p
  have h0 : fsqR c ≤ toR m0 := by
    dsimp [m0, ivMaxFsqP]
    rw [toR_maxP (fsqP_pos hap) (fsqP_pos hbp), toR_fsqP hap, toR_fsqP hbp]
    exact fsqR_le_max hac' hcb'
  have ht1 := T3R_bounds hap hbp ha1 hb1 hac' hcb'
  have h1 : fsqR (T3R c) ≤ toR m1 := by
    dsimp [m1, ivMaxFsqP]
    rw [toR_maxP (fsqP_pos ha1p) (fsqP_pos hb1p), toR_fsqP ha1p, toR_fsqP hb1p]
    exact fsqR_le_max ht1.1 ht1.2.1
  have ht2 := T3R_bounds ha1p hb1p ht1.2.2.1 ht1.2.2.2 ht1.1 ht1.2.1
  have h2 : fsqR (T3R (T3R c)) ≤ toR m2 := by
    dsimp [m2, ivMaxFsqP]
    rw [toR_maxP (fsqP_pos ha2p) (fsqP_pos hb2p), toR_fsqP ha2p, toR_fsqP hb2p]
    exact fsqR_le_max ht2.1 ht2.2.1
  have ht3 := T3R_bounds ha2p hb2p ht2.2.2.1 ht2.2.2.2 ht2.1 ht2.2.1
  have h3 : fsqR (T3R (T3R (T3R c))) ≤ toR m3 := by
    dsimp [m3, ivMaxFsqP]
    rw [toR_maxP (fsqP_pos ha3p) (fsqP_pos hb3p), toR_fsqP ha3p, toR_fsqP hb3p]
    exact fsqR_le_max ht3.1 ht3.2.1
  have hprod : fsqR c * fsqR (T3R c) * fsqR (T3R (T3R c)) * fsqR (T3R (T3R (T3R c))) ≤
      toR (mulP (mulP (mulP m0 m1) m2) m3) := by
    rw [toR_mulP, toR_mulP, toR_mulP]
    have hp01 := mul_le_mul h0 h1 (fsqR_nonneg _) (le_trans (fsqR_nonneg _) h0)
    have hp012 := mul_le_mul hp01 h2 (fsqR_nonneg _)
      (mul_nonneg (le_trans (fsqR_nonneg _) h0) (le_trans (fsqR_nonneg _) h1))
    exact mul_le_mul hp012 h3 (fsqR_nonneg _)
      (mul_nonneg (mul_nonneg (le_trans (fsqR_nonneg _) h0) (le_trans (fsqR_nonneg _) h1))
        (le_trans (fsqR_nonneg _) h2))
  have hpp : 0 < (mulP (mulP (mulP m0 m1) m2) m3).2 :=
    mulP_pos (mulP_pos (mulP_pos hm0p hm1p) hm2p) hm3p
  have hq : toR (mulP (mulP (mulP m0 m1) m2) m3) ≤ (7 / 125 : ℝ) ^ 2 := by
    unfold toR
    have hppR : (0 : ℝ) < ((mulP (mulP (mulP m0 m1) m2) m3).2 : ℝ) := by exact_mod_cast hpp
    rw [div_le_iff₀ hppR]
    have hZ : (((mulP (mulP (mulP m0 m1) m2) m3).1 * 15625 : ℤ) : ℝ) ≤
        ((49 * (mulP (mulP (mulP m0 m1) m2) m3).2 : ℤ) : ℝ) := by
      exact_mod_cast hok.2
    push_cast at hZ
    linarith
  exact hprod.trans hq

private theorem four_step_contraction {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1 / 2) :
    fsqR c * fsqR (T3R c) * fsqR (T3R (T3R c)) * fsqR (T3R (T3R (T3R c))) ≤
      (7 / 125 : ℝ) ^ 2 := by
  have hchain : ∀ (l : List ℤ) (a b : ℤ),
      l ≠ [] →
      checkChainZ (a :: l) = true →
      (∀ x ∈ a :: l, -256 ≤ x ∧ x ≤ 256) →
      l.getLastD a = b →
      (a : ℝ) / 256 ≤ c → c ≤ (b : ℝ) / 256 →
      fsqR c * fsqR (T3R c) * fsqR (T3R (T3R c)) * fsqR (T3R (T3R (T3R c))) ≤ (7 / 125 : ℝ) ^ 2 := by
    intro l
    induction l with
    | nil => intro _ _ hne; exact absurd rfl hne
    | cons b1 rest ih =>
      intro a b _ hch hmem hlast hac hcb
      cases rest with
      | nil =>
        simp only [List.getLastD_cons, List.getLastD_nil] at hlast
        subst hlast
        have hch' : checkIv4P a b1 = true := by
          simpa [checkChainZ] using hch
        exact four_step_iv_sound (hmem a (by simp)).1 (hmem b1 (by simp)).2 hch' hac hcb
      | cons b2 rest2 =>
        have hsplit : checkIv4P a b1 = true ∧ checkChainZ (b1 :: b2 :: rest2) = true := by
          simpa only [checkChainZ, Bool.and_eq_true] using hch
        by_cases hcb1 : c ≤ (b1 : ℝ) / 256
        · exact four_step_iv_sound (hmem a (by simp)).1 (hmem b1 (by simp)).2 hsplit.1 hac hcb1
        · have hgt : (b1 : ℝ) / 256 ≤ c := le_of_not_ge hcb1
          have hlast' : (b2 :: rest2).getLastD b1 = b := by
            simp only [List.getLastD] at hlast ⊢
            cases h : (b2 :: rest2).getLast? with
            | none => simp at h
            | some v => simp [h] at hlast ⊢; exact hlast
          exact ih b1 b (List.cons_ne_nil b2 rest2) hsplit.2
            (fun x hx => hmem x (List.mem_cons_of_mem a hx)) hlast' hgt hcb
  have hmem : ∀ x ∈ pts4Z, -256 ≤ x ∧ x ≤ 256 := by
    intro x hx
    simp only [pts4Z, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      omega
  have htail_eq : (-256 : ℤ) :: pts4Z.tail = pts4Z := rfl
  refine hchain pts4Z.tail (-256) 128 (by decide) (by rw [htail_eq]; exact checkChainZ_pts4Z)
    (by rw [htail_eq]; exact hmem) (by decide) ?_ ?_
  · norm_num; exact hc1
  · norm_num; exact hc2

/-! ## Section 5: Complex Fourier sum, Parseval mod q, and block contraction -/

private noncomputable def eC (y : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * y) * Complex.I)

private noncomputable def fC (y : ℝ) : ℂ :=
  1 + (12 / 11 : ℂ) * eC y + (12 / 11 : ℂ) ^ 2 * eC (2 * y)

private noncomputable def FC (L : ℕ) (y : ℝ) : ℂ :=
  ∑ m ∈ range (3 ^ L), ((12 / 11 : ℂ) ^ (Nat.digits 3 m).sum) * eC ((m : ℝ) * y)

private theorem eC_zero : eC 0 = 1 := by simp [eC]

private theorem eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private theorem eC_mul_nat (n : ℕ) (y : ℝ) : eC ((n : ℝ) * y) = eC y ^ n := by
  induction n with
  | zero => simp [eC_zero]
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, eC_add, ih, pow_succ]

private theorem eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  rw [show (↑(2 * Real.pi * (k : ℝ)) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

private theorem norm_eC (y : ℝ) : ‖eC y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * y)

private theorem conj_eC (y : ℝ) : starRingEnd ℂ (eC y) = eC (-y) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private theorem norm_fC_le (y : ℝ) : ‖fC y‖ ≤ (397 / 121 : ℝ) := by
  unfold fC
  calc ‖(1 : ℂ) + (12 / 11 : ℂ) * eC y + (12 / 11 : ℂ) ^ 2 * eC (2 * y)‖
      ≤ ‖(1 : ℂ) + (12 / 11 : ℂ) * eC y‖ + ‖(12 / 11 : ℂ) ^ 2 * eC (2 * y)‖ := norm_add_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖(12 / 11 : ℂ) * eC y‖) + ‖(12 / 11 : ℂ) ^ 2 * eC (2 * y)‖ := by
        gcongr; exact norm_add_le _ _
    _ = 1 + (12 / 11 : ℝ) + (12 / 11 : ℝ) ^ 2 := by
        simp only [norm_one, norm_mul, norm_pow, norm_eC, mul_one]
        have h1 : ‖(12 / 11 : ℂ)‖ = (12 / 11 : ℝ) := by
          rw [show (12 / 11 : ℂ) = ((12 / 11 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
          norm_num
        rw [h1]
    _ = 397 / 121 := by norm_num

private theorem norm_fC_sq (y : ℝ) :
    ‖fC y‖ ^ 2 = (397 / 121 : ℝ) ^ 2 * fsqR (Real.cos (2 * Real.pi * y)) := by
  have he1 : eC y = ↑(Real.cos (2 * Real.pi * y)) + ↑(Real.sin (2 * Real.pi * y)) * Complex.I := by
    unfold eC; exact Complex.exp_ofReal_mul_I (2 * Real.pi * y)
  have he2 : eC (2 * y) = eC y * eC y := by
    rw [show (2 : ℝ) * y = y + y by ring, eC_add]
  have hre : (fC y).re = 1 + (12 / 11 : ℝ) * Real.cos (2 * Real.pi * y) +
      (12 / 11 : ℝ) ^ 2 * (Real.cos (2 * Real.pi * y) ^ 2 - Real.sin (2 * Real.pi * y) ^ 2) := by
    unfold fC
    rw [he2, he1]
    have h12 : (12 / 11 : ℂ) = ((12 / 11 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, sq, sq]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : (fC y).im = (12 / 11 : ℝ) * Real.sin (2 * Real.pi * y) +
      (12 / 11 : ℝ) ^ 2 * (2 * Real.cos (2 * Real.pi * y) * Real.sin (2 * Real.pi * y)) := by
    unfold fC
    rw [he2, he1]
    have h12 : (12 / 11 : ℂ) = ((12 / 11 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, sq, sq]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hsq : ‖fC y‖ ^ 2 = (fC y).re ^ 2 + (fC y).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hsq, hre, him, fsqR]
  have hsc : Real.sin (2 * Real.pi * y) ^ 2 = 1 - Real.cos (2 * Real.pi * y) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * y)]
  have hsin4 : Real.sin (2 * Real.pi * y) ^ 4 = (1 - Real.cos (2 * Real.pi * y) ^ 2) ^ 2 := by
    rw [show Real.sin (2 * Real.pi * y) ^ 4 = (Real.sin (2 * Real.pi * y) ^ 2) ^ 2 by ring, hsc]
  set c := Real.cos (2 * Real.pi * y)
  set s := Real.sin (2 * Real.pi * y)
  have hring :
      (1 + (12 / 11 : ℝ) * c + (12 / 11 : ℝ) ^ 2 * (c ^ 2 - s ^ 2)) ^ 2 +
      ((12 / 11 : ℝ) * s + (12 / 11 : ℝ) ^ 2 * (2 * c * s)) ^ 2 =
      1 + 2 * (12 / 11 : ℝ) * c + (12 / 11 : ℝ) ^ 2 * (3 * c ^ 2 - s ^ 2) +
      2 * (12 / 11 : ℝ) ^ 3 * c * (c ^ 2 + s ^ 2) +
      (12 / 11 : ℝ) ^ 4 * (c ^ 2 + s ^ 2) ^ 2 := by ring
  rw [hring, hsc]
  ring

private theorem FC_eq_prod (L : ℕ) (y : ℝ) :
    FC L y = ∏ t ∈ range L, fC ((3 : ℝ) ^ t * y) := by
  induction L generalizing y with
  | zero => simp [FC, eC_zero]
  | succ L ih =>
    unfold FC
    rw [pow_succ', sum_range_three_mul, Finset.prod_range_succ']
    simp only [pow_zero, one_mul]
    have hshift : ∏ k ∈ range L, fC ((3 : ℝ) ^ (k + 1) * y) =
        ∏ t ∈ range L, fC ((3 : ℝ) ^ t * (3 * y)) := by
      refine prod_congr rfl fun k _ => ?_
      rw [pow_succ]; congr 1; ring
    rw [hshift, ← ih (3 * y)]
    unfold FC
    rw [Finset.sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [digits_sum_append m 0 (by decide), digits_sum_append m 1 (by decide),
      digits_sum_append m 2 (by decide)]
    simp only [zero_add, pow_add, pow_one, fC]
    have h0 : eC (((3 * m : ℕ) : ℝ) * y) = eC ((m : ℝ) * (3 * y)) := by push_cast; congr 1; ring
    have h1 : eC (((1 + 3 * m : ℕ) : ℝ) * y) = eC y * eC ((m : ℝ) * (3 * y)) := by
      rw [← eC_add]; push_cast; congr 1; ring
    have h2 : eC (((2 + 3 * m : ℕ) : ℝ) * y) = eC (2 * y) * eC ((m : ℝ) * (3 * y)) := by
      rw [← eC_add]; push_cast; congr 1; ring
    rw [h0, h1, h2]
    ring

private theorem orthog_mod {q : ℕ} (hq : 0 < q) (a : ℤ) :
    ∑ r ∈ range q, eC ((r : ℝ) * (a : ℝ) / q) = if (q : ℤ) ∣ a then (q : ℂ) else 0 := by
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have h1 : ∀ r ∈ range q, eC ((r : ℝ) * ((q * k : ℤ) : ℝ) / q) = 1 := by
      intro r _
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have heq : (r : ℝ) * ((q * k : ℤ) : ℝ) / q = ((r * k : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [heq, eC_int]
    rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul, mul_one]
  · set ζ : ℂ := eC ((a : ℝ) / q)
    have hpow : ∀ r ∈ range q, eC ((r : ℝ) * (a : ℝ) / q) = ζ ^ r := by
      intro r _
      dsimp [ζ]
      rw [← eC_mul_nat, mul_div_assoc]
    rw [sum_congr rfl hpow]
    have hne : ζ ≠ 1 := by
      intro h1
      dsimp [ζ, eC] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have heq : ((a : ℂ) / q) = (k : ℂ) := by
        apply mul_right_cancel₀ hpi
        calc ((a : ℂ) / q) * (2 * Real.pi * Complex.I)
            = ↑(2 * Real.pi * ((a : ℝ) / q)) * Complex.I := by push_cast; ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      have ha_eq : (a : ℂ) = (q : ℂ) * (k : ℂ) := by
        rw [div_eq_iff hq0] at heq
        rw [heq, mul_comm]
      have ha_int : a = (q : ℤ) * k := by exact_mod_cast ha_eq
      exact hdvd ⟨k, ha_int⟩
    rw [geom_sum_eq hne]
    have hzq : ζ ^ q = 1 := by
      dsimp [ζ]
      rw [← eC_mul_nat]
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      rw [mul_div_cancel₀ _ hq0, eC_int]
    rw [hzq, sub_self, zero_div]

private theorem parseval_mod {q w1 : ℕ} (hq : 0 < q) (h3 : 3 ^ w1 ≤ q) :
    ∑ r ∈ range q, ‖FC w1 ((r : ℝ) / q)‖ ^ 2 =
      (q : ℝ) * (1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) ^ w1 := by
  have hC : ((∑ r ∈ range q, ‖FC w1 ((r : ℝ) / q)‖ ^ 2 : ℝ) : ℂ) =
      ((q : ℝ) * (1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) ^ w1 : ℝ) := by
    push_cast
    have hnorm : ∀ r ∈ range q, (‖FC w1 ((r : ℝ) / q)‖ : ℂ) ^ 2 =
        FC w1 ((r : ℝ) / q) * starRingEnd ℂ (FC w1 ((r : ℝ) / q)) := by
      intro r _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [sum_congr rfl hnorm]
    have hexp : ∀ r ∈ range q,
        FC w1 ((r : ℝ) / q) * starRingEnd ℂ (FC w1 ((r : ℝ) / q)) =
        ∑ m1 ∈ range (3 ^ w1), ∑ m2 ∈ range (3 ^ w1),
          ((12 / 11 : ℂ) ^ ((Nat.digits 3 m1).sum + (Nat.digits 3 m2).sum)) *
            eC ((r : ℝ) * (((m1 : ℤ) - (m2 : ℤ) : ℤ) : ℝ) / q) := by
      intro r _
      unfold FC
      rw [map_sum, Finset.sum_mul_sum]
      refine sum_congr rfl fun m1 _ => sum_congr rfl fun m2 _ => ?_
      simp only [map_mul, map_pow, conj_eC]
      have huconj : starRingEnd ℂ (12 / 11 : ℂ) = (12 / 11 : ℂ) := by
        rw [show (12 / 11 : ℂ) = ((12 / 11 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
      rw [huconj, pow_add]
      have he : eC ((m1 : ℝ) * ((r : ℝ) / q)) * eC (-((m2 : ℝ) * ((r : ℝ) / q))) =
          eC ((r : ℝ) * (((m1 : ℤ) - (m2 : ℤ) : ℤ) : ℝ) / q) := by
        rw [← eC_add]; congr 1; push_cast; ring
      calc ((12 / 11 : ℂ) ^ (Nat.digits 3 m1).sum * eC ((m1 : ℝ) * ((r : ℝ) / q))) *
            ((12 / 11 : ℂ) ^ (Nat.digits 3 m2).sum * eC (-((m2 : ℝ) * ((r : ℝ) / q))))
          = ((12 / 11 : ℂ) ^ (Nat.digits 3 m1).sum * (12 / 11 : ℂ) ^ (Nat.digits 3 m2).sum) *
            (eC ((m1 : ℝ) * ((r : ℝ) / q)) * eC (-((m2 : ℝ) * ((r : ℝ) / q)))) := by ring
        _ = _ := by rw [he]
    rw [sum_congr rfl hexp, Finset.sum_comm]
    have hswap : ∑ m1 ∈ range (3 ^ w1), ∑ r ∈ range q, ∑ m2 ∈ range (3 ^ w1),
          ((12 / 11 : ℂ) ^ ((Nat.digits 3 m1).sum + (Nat.digits 3 m2).sum)) *
            eC ((r : ℝ) * (((m1 : ℤ) - (m2 : ℤ) : ℤ) : ℝ) / q) =
        ∑ m1 ∈ range (3 ^ w1), ∑ m2 ∈ range (3 ^ w1),
          ((12 / 11 : ℂ) ^ ((Nat.digits 3 m1).sum + (Nat.digits 3 m2).sum)) *
            (∑ r ∈ range q, eC ((r : ℝ) * (((m1 : ℤ) - (m2 : ℤ) : ℤ) : ℝ) / q)) := by
      refine sum_congr rfl fun m1 _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun m2 _ => by rw [← Finset.mul_sum]
    rw [hswap]
    have hdiag : ∀ m1 ∈ range (3 ^ w1),
        ∑ m2 ∈ range (3 ^ w1),
          ((12 / 11 : ℂ) ^ ((Nat.digits 3 m1).sum + (Nat.digits 3 m2).sum)) *
            (∑ r ∈ range q, eC ((r : ℝ) * (((m1 : ℤ) - (m2 : ℤ) : ℤ) : ℝ) / q)) =
        (q : ℂ) * ((12 / 11 : ℂ) ^ 2) ^ (Nat.digits 3 m1).sum := by
      intro m1 hm1
      have hm1' : m1 < q := lt_of_lt_of_le (mem_range.mp hm1) h3
      have hterm : ∀ m2 ∈ range (3 ^ w1),
          ((12 / 11 : ℂ) ^ ((Nat.digits 3 m1).sum + (Nat.digits 3 m2).sum)) *
            (∑ r ∈ range q, eC ((r : ℝ) * (((m1 : ℤ) - (m2 : ℤ) : ℤ) : ℝ) / q)) =
          if m2 = m1 then (q : ℂ) * ((12 / 11 : ℂ) ^ 2) ^ (Nat.digits 3 m1).sum else 0 := by
        intro m2 hm2
        have hm2' : m2 < q := lt_of_lt_of_le (mem_range.mp hm2) h3
        rw [orthog_mod hq]
        have hiff : ((q : ℤ) ∣ (m1 : ℤ) - (m2 : ℤ)) ↔ m2 = m1 := by
          constructor
          · rintro ⟨k, hk⟩
            have hlt : -(q : ℤ) < (m1 : ℤ) - (m2 : ℤ) ∧ (m1 : ℤ) - (m2 : ℤ) < (q : ℤ) := by omega
            have hk0 : k = 0 := by nlinarith
            rw [hk0, mul_zero] at hk
            omega
          · rintro rfl; simp
        simp only [hiff]
        split_ifs with h2
        · subst h2; rw [← pow_mul, show 2 * (Nat.digits 3 m2).sum = (Nat.digits 3 m2).sum + (Nat.digits 3 m2).sum by omega]; ring
        · ring
      rw [sum_congr rfl hterm, Finset.sum_ite_eq' _ _ _]
      simp [hm1]
    rw [sum_congr rfl hdiag, ← Finset.mul_sum]
    have hmom := sum_u_digits_pow ((12 / 11 : ℝ) ^ 2) w1
    have hmomC : (∑ m ∈ range (3 ^ w1), ((12 / 11 : ℂ) ^ 2) ^ (Nat.digits 3 m).sum) =
        ((1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) ^ w1 : ℝ) := by
      rw [show (1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) =
          1 + (12 / 11 : ℝ) ^ 2 + ((12 / 11 : ℝ) ^ 2) ^ 2 by ring, ← hmom]
      push_cast; rfl
    rw [hmomC]; push_cast; rfl
  exact Complex.ofReal_injective hC

private def repMod (q a : ℕ) : ℕ := min (a % q) (q - a % q)

private theorem cos_repMod {q : ℕ} (hq : 0 < q) (a : ℕ) :
    Real.cos (2 * Real.pi * (a : ℝ) / q) = Real.cos (2 * Real.pi * (repMod q a : ℝ) / q) := by
  have hmod : (a : ℝ) = (a % q : ℕ) + (q : ℝ) * (a / q : ℕ) := by
    exact_mod_cast (Nat.mod_add_div a q).symm
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : 2 * Real.pi * (a : ℝ) / q = 2 * Real.pi * (a % q : ℕ) / q + (a / q : ℕ) * (2 * Real.pi) := by
    rw [hmod]; field_simp
  rw [h1, Real.cos_add_nat_mul_two_pi]
  unfold repMod
  by_cases hle : a % q ≤ q - a % q
  · rw [min_eq_left hle]
  · rw [min_eq_right (le_of_not_ge hle)]
    have hsub : ((q - a % q : ℕ) : ℝ) = (q : ℝ) - (a % q : ℕ) :=
      Nat.cast_sub (Nat.mod_lt a hq).le
    rw [hsub]
    have h2 : 2 * Real.pi * ((q : ℝ) - (a % q : ℕ)) / q = 2 * Real.pi - 2 * Real.pi * (a % q : ℕ) / q := by
      field_simp
    rw [h2, Real.cos_two_pi_sub]

private theorem repMod_triple {q a : ℕ} (h6 : 6 * repMod q a < q) :
    repMod q (3 * a) = 3 * repMod q a := by
  have hq0 : 0 < q := by omega
  have hm : a % q < q := Nat.mod_lt a hq0
  unfold repMod at h6 ⊢
  by_cases hle : a % q ≤ q - a % q
  · rw [min_eq_left hle] at h6 ⊢
    by_cases h0 : a % q = 0
    · have h3m : (3 * a) % q = 0 := by rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod]
      rw [h3m, h0]; simp
    · have h3q : 3 < q := by omega
      have h3m : (3 * a) % q = 3 * (a % q) := by
        rw [Nat.mul_mod, Nat.mod_eq_of_lt h3q, Nat.mod_eq_of_lt (by omega)]
      rw [h3m, min_eq_left (by omega)]
  · rw [min_eq_right (le_of_not_ge hle)] at h6 ⊢
    set d := q - a % q
    have hd : a % q = q - d := by omega
    have h3q : 3 * d < q := by omega
    have h3m : (3 * a) % q = q - 3 * d := by
      have ha_eq : a = q * (a / q) + (q - d) := by
        have := Nat.div_add_mod a q; omega
      have h3a : 3 * a = q * (3 * (a / q) + 2) + (q - 3 * d) := by
        have h1 : 3 * (q - d) = 2 * q + (q - 3 * d) := by omega
        calc 3 * a = 3 * (q * (a / q) + (q - d)) := by conv_lhs => rw [ha_eq]
          _ = q * (3 * (a / q)) + 3 * (q - d) := by ring
          _ = q * (3 * (a / q)) + (2 * q + (q - 3 * d)) := by rw [h1]
          _ = q * (3 * (a / q) + 2) + (q - 3 * d) := by ring
      rw [h3a, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [h3m, min_eq_right (by omega)]
    omega

private theorem block_contraction {q r : ℕ} (hq : 2 ≤ q) (h3q : ¬ 3 ∣ q)
    (hr1 : 1 ≤ r) (hr2 : r < q) :
    ‖∏ t ∈ range (Nat.log 3 q + 4), fC ((3 : ℝ) ^ t * ((r : ℝ) / q))‖ ≤
      (7 / 125 : ℝ) * (397 / 121 : ℝ) ^ (Nat.log 3 q + 4) := by
  set w1 := Nat.log 3 q
  have hq0 : 0 < q := by omega
  have hlt_pow : q < 3 ^ (w1 + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) q
  -- Find t0 <= w1 such that q <= 6 * repMod q (3^t0 * r)
  have hex : ∃ t0 ≤ w1, q ≤ 6 * repMod q (3 ^ t0 * r) := by
    by_contra hall
    push_neg at hall
    have hind : ∀ t ≤ w1, repMod q (3 ^ t * r) = 3 ^ t * repMod q r := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hprev := hall t (by omega)
        have hstep := repMod_triple hprev
        rw [pow_succ', mul_assoc, hstep, ih (by omega)]
        ring
    have hrep_r : 1 ≤ repMod q r := by
      unfold repMod
      rw [Nat.mod_eq_of_lt hr2]
      omega
    have hw1 := hind w1 le_rfl
    have hlt := hall w1 le_rfl
    rw [hw1] at hlt
    have hpow3 : 3 ^ (w1 + 1) = 3 * 3 ^ w1 := pow_succ' 3 w1
    have hge : 6 * 3 ^ w1 ≤ 6 * (3 ^ w1 * repMod q r) := by nlinarith
    omega
  obtain ⟨t0, ht0_le, ht0_ge⟩ := hex
  have hrep_le : 2 * repMod q (3 ^ t0 * r) ≤ q := by
    unfold repMod; have := Nat.mod_lt (3 ^ t0 * r) hq0; omega
  -- Hence c = cos(2*pi*(3^t0 * r)/q) lies in [-1, 1/2]!
  set a0 := 3 ^ t0 * r
  set θ0 : ℝ := 2 * Real.pi * (a0 : ℝ) / q
  set c0 : ℝ := Real.cos θ0
  have hc0_bounds : -1 ≤ c0 ∧ c0 ≤ 1 / 2 := by
    constructor
    · exact Real.neg_one_le_cos _
    · dsimp [c0, θ0]
      rw [cos_repMod hq0 a0]
      have h1 : Real.pi / 3 ≤ 2 * Real.pi * (repMod q a0 : ℝ) / q := by
        have hqpos : (0 : ℝ) < q := by exact_mod_cast hq0
        have hge : (q : ℝ) ≤ 6 * (repMod q a0 : ℝ) := by exact_mod_cast ht0_ge
        rw [div_le_div_iff₀ (by norm_num) hqpos]
        nlinarith [Real.pi_pos]
      have h2 : 2 * Real.pi * (repMod q a0 : ℝ) / q ≤ Real.pi := by
        have hqpos : (0 : ℝ) < q := by exact_mod_cast hq0
        have hle : 2 * (repMod q a0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrep_le
        rw [div_le_iff₀ hqpos]
        nlinarith [Real.pi_pos]
      calc Real.cos (2 * Real.pi * (repMod q a0 : ℝ) / q)
          ≤ Real.cos (Real.pi / 3) :=
            Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h2 h1
        _ = 1 / 2 := Real.cos_pi_div_three
  -- Four consecutive factors t0, t0+1, t0+2, t0+3 in range (w1 + 4)
  have h4sq : ‖fC ((3 : ℝ) ^ t0 * ((r : ℝ) / q))‖ ^ 2 *
      ‖fC ((3 : ℝ) ^ (t0 + 1) * ((r : ℝ) / q))‖ ^ 2 *
      ‖fC ((3 : ℝ) ^ (t0 + 2) * ((r : ℝ) / q))‖ ^ 2 *
      ‖fC ((3 : ℝ) ^ (t0 + 3) * ((r : ℝ) / q))‖ ^ 2 ≤
      ((7 / 125 : ℝ) * (397 / 121 : ℝ) ^ 4) ^ 2 := by
    have harg0 : 2 * Real.pi * ((3 : ℝ) ^ t0 * ((r : ℝ) / q)) = θ0 := by
      dsimp [θ0, a0]; push_cast; ring
    have harg : ∀ j : ℕ, 2 * Real.pi * ((3 : ℝ) ^ (t0 + j) * ((r : ℝ) / q)) = 3 ^ j * θ0 := by
      intro j; dsimp [θ0, a0]; push_cast; rw [pow_add]; ring
    rw [norm_fC_sq, norm_fC_sq, norm_fC_sq, norm_fC_sq,
      harg0, harg 1, harg 2, harg 3]
    simp only [pow_one]
    have hcos1 : Real.cos (3 * θ0) = T3R c0 := by
      dsimp [T3R, c0]; exact Real.cos_three_mul θ0
    have hcos2 : Real.cos (3 ^ 2 * θ0) = T3R (T3R c0) := by
      rw [show (3 : ℝ) ^ 2 * θ0 = 3 * (3 * θ0) by ring, Real.cos_three_mul, hcos1]; rfl
    have hcos3 : Real.cos (3 ^ 3 * θ0) = T3R (T3R (T3R c0)) := by
      rw [show (3 : ℝ) ^ 3 * θ0 = 3 * (3 ^ 2 * θ0) by ring, Real.cos_three_mul, hcos2]; rfl
    rw [hcos1, hcos2, hcos3]
    have h4 := four_step_contraction hc0_bounds.1 hc0_bounds.2
    have hfac : (397 / 121 : ℝ) ^ 2 * fsqR c0 * ((397 / 121 : ℝ) ^ 2 * fsqR (T3R c0)) *
        ((397 / 121 : ℝ) ^ 2 * fsqR (T3R (T3R c0))) *
        ((397 / 121 : ℝ) ^ 2 * fsqR (T3R (T3R (T3R c0)))) =
        ((397 / 121 : ℝ) ^ 4) ^ 2 *
          (fsqR c0 * fsqR (T3R c0) * fsqR (T3R (T3R c0)) * fsqR (T3R (T3R (T3R c0)))) := by ring
    rw [hfac]
    have hgoal : ((397 / 121 : ℝ) ^ 4) ^ 2 * (7 / 125 : ℝ) ^ 2 = ((7 / 125 : ℝ) * (397 / 121 : ℝ) ^ 4) ^ 2 := by ring
    rw [← hgoal]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have h4 : ‖fC ((3 : ℝ) ^ t0 * ((r : ℝ) / q))‖ *
      ‖fC ((3 : ℝ) ^ (t0 + 1) * ((r : ℝ) / q))‖ *
      ‖fC ((3 : ℝ) ^ (t0 + 2) * ((r : ℝ) / q))‖ *
      ‖fC ((3 : ℝ) ^ (t0 + 3) * ((r : ℝ) / q))‖ ≤
      (7 / 125 : ℝ) * (397 / 121 : ℝ) ^ 4 := by
    have hsq' : (‖fC ((3 : ℝ) ^ t0 * ((r : ℝ) / q))‖ *
        ‖fC ((3 : ℝ) ^ (t0 + 1) * ((r : ℝ) / q))‖ *
        ‖fC ((3 : ℝ) ^ (t0 + 2) * ((r : ℝ) / q))‖ *
        ‖fC ((3 : ℝ) ^ (t0 + 3) * ((r : ℝ) / q))‖) ^ 2 ≤
        ((7 / 125 : ℝ) * (397 / 121 : ℝ) ^ 4) ^ 2 := by
      linarith [show (‖fC ((3 : ℝ) ^ t0 * ((r : ℝ) / q))‖ *
        ‖fC ((3 : ℝ) ^ (t0 + 1) * ((r : ℝ) / q))‖ *
        ‖fC ((3 : ℝ) ^ (t0 + 2) * ((r : ℝ) / q))‖ *
        ‖fC ((3 : ℝ) ^ (t0 + 3) * ((r : ℝ) / q))‖) ^ 2 =
        ‖fC ((3 : ℝ) ^ t0 * ((r : ℝ) / q))‖ ^ 2 *
        ‖fC ((3 : ℝ) ^ (t0 + 1) * ((r : ℝ) / q))‖ ^ 2 *
        ‖fC ((3 : ℝ) ^ (t0 + 2) * ((r : ℝ) / q))‖ ^ 2 *
        ‖fC ((3 : ℝ) ^ (t0 + 3) * ((r : ℝ) / q))‖ ^ 2 by ring]
    have hB_nn : 0 ≤ (7 / 125 : ℝ) * (397 / 121 : ℝ) ^ 4 := by positivity
    exact le_of_sq_le_sq hsq' hB_nn
  -- Split range (w1 + 4) into {t0, t0+1, t0+2, t0+3} and its complement!
  let quad : Finset ℕ := {t0, t0 + 1, t0 + 2, t0 + 3}
  have hsub : quad ⊆ range (w1 + 4) := by
    intro t ht; simp only [quad, mem_insert, mem_singleton] at ht
    rw [mem_range]; rcases ht with rfl | rfl | rfl | rfl <;> omega
  have hqcard : quad.card = 4 := by
    dsimp [quad]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    all_goals simp
  rw [norm_prod, ← Finset.prod_sdiff hsub]
  have hquad_prod : ∏ t ∈ quad, ‖fC ((3 : ℝ) ^ t * ((r : ℝ) / q))‖ =
      ‖fC ((3 : ℝ) ^ t0 * ((r : ℝ) / q))‖ *
      ‖fC ((3 : ℝ) ^ (t0 + 1) * ((r : ℝ) / q))‖ *
      ‖fC ((3 : ℝ) ^ (t0 + 2) * ((r : ℝ) / q))‖ *
      ‖fC ((3 : ℝ) ^ (t0 + 3) * ((r : ℝ) / q))‖ := by
    dsimp [quad]
    rw [prod_insert, prod_insert, prod_insert, prod_singleton]
    · ring
    all_goals simp
  have hrest_prod : ∏ t ∈ range (w1 + 4) \ quad, ‖fC ((3 : ℝ) ^ t * ((r : ℝ) / q))‖ ≤
      (397 / 121 : ℝ) ^ w1 := by
    calc ∏ t ∈ range (w1 + 4) \ quad, ‖fC ((3 : ℝ) ^ t * ((r : ℝ) / q))‖
        ≤ ∏ _t ∈ range (w1 + 4) \ quad, (397 / 121 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun t _ => norm_fC_le _)
      _ = (397 / 121 : ℝ) ^ (range (w1 + 4) \ quad).card := by rw [Finset.prod_const]
      _ = (397 / 121 : ℝ) ^ w1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_range, hqcard]; simp
  rw [hquad_prod]
  have hnn2 : 0 ≤ ‖fC ((3 : ℝ) ^ t0 * ((r : ℝ) / q))‖ *
      ‖fC ((3 : ℝ) ^ (t0 + 1) * ((r : ℝ) / q))‖ *
      ‖fC ((3 : ℝ) ^ (t0 + 2) * ((r : ℝ) / q))‖ *
      ‖fC ((3 : ℝ) ^ (t0 + 3) * ((r : ℝ) / q))‖ := by positivity
  calc (∏ t ∈ range (w1 + 4) \ quad, ‖fC ((3 : ℝ) ^ t * ((r : ℝ) / q))‖) *
        (‖fC ((3 : ℝ) ^ t0 * ((r : ℝ) / q))‖ * ‖fC ((3 : ℝ) ^ (t0 + 1) * ((r : ℝ) / q))‖ *
         ‖fC ((3 : ℝ) ^ (t0 + 2) * ((r : ℝ) / q))‖ * ‖fC ((3 : ℝ) ^ (t0 + 3) * ((r : ℝ) / q))‖)
      ≤ (397 / 121 : ℝ) ^ w1 * ((7 / 125 : ℝ) * (397 / 121 : ℝ) ^ 4) :=
        mul_le_mul hrest_prod h4 hnn2 (by positivity)
    _ = (7 / 125 : ℝ) * (397 / 121 : ℝ) ^ (w1 + 4) := by rw [pow_add]; ring

private theorem fC_periodic_int (y : ℝ) (k : ℤ) : fC (y + k) = fC y := by
  unfold fC
  rw [eC_add, eC_int, mul_one, mul_add, eC_add, show (2 : ℝ) * (k : ℝ) = ((2 * k : ℤ) : ℝ) by push_cast; ring,
    eC_int, mul_one]

private theorem fC_mod_nat {q : ℕ} (hq : 0 < q) (a : ℕ) :
    fC ((a : ℝ) / q) = fC (((a % q : ℕ) : ℝ) / q) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdiv : (a : ℝ) / q = ((a % q : ℕ) : ℝ) / q + (((a / q : ℕ) : ℤ) : ℝ) := by
    have hnat : (a : ℝ) = (a % q : ℕ) + (q : ℝ) * (a / q : ℕ) := by
      exact_mod_cast (Nat.mod_add_div a q).symm
    rw [Int.cast_natCast, hnat]
    field_simp
  rw [hdiv, fC_periodic_int]

private theorem FC_mod_nat {q : ℕ} (hq : 0 < q) (L a : ℕ) :
    FC L ((a : ℝ) / q) = FC L (((a % q : ℕ) : ℝ) / q) := by
  rw [FC_eq_prod, FC_eq_prod]
  refine prod_congr rfl fun t _ => ?_
  have h1 : (3 : ℝ) ^ t * ((a : ℝ) / q) = ((3 ^ t * a : ℕ) : ℝ) / q := by push_cast; ring
  have h2 : (3 : ℝ) ^ t * (((a % q : ℕ) : ℝ) / q) = ((3 ^ t * (a % q) : ℕ) : ℝ) / q := by push_cast; ring
  have hmod : (3 ^ t * a) % q = (3 ^ t * (a % q)) % q := by
    rw [Nat.mul_mod, Nat.mul_mod (3 ^ t) (a % q), Nat.mod_mod]
  rw [h1, h2, fC_mod_nat hq, hmod, ← fC_mod_nat hq]

private theorem sum_range_bijection_mul_pow {q : ℕ} (hq : 0 < q) (h3q : ¬ 3 ∣ q) (s : ℕ)
    (g : ℕ → ℝ) :
    ∑ r ∈ range q, g ((3 ^ s * r) % q) = ∑ r ∈ range q, g r := by
  have hcop : Nat.Coprime (3 ^ s) q :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3) |>.mpr h3q).pow_left s
  refine Finset.sum_bij (fun r _ => (3 ^ s * r) % q) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r _; exact mem_range.mpr (Nat.mod_lt _ hq)
  · intro r1 hr1 r2 hr2 heq
    have h1 : r1 < q := mem_range.mp hr1
    have h2 : r2 < q := mem_range.mp hr2
    have hcong : 3 ^ s * r1 ≡ 3 ^ s * r2 [MOD q] := heq
    have hcan : r1 ≡ r2 [MOD q] := Nat.ModEq.cancel_left_of_coprime hcop.symm hcong
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hcan
    exact hcan
  · intro y hy
    have hy' : y < q := mem_range.mp hy
    -- Existential inverse via ZMod or Bezout (Nat.gcdA)
    let inv := (Nat.gcdA (3 ^ s) q % (q : ℤ)).toNat
    have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
    have hmod_nn : 0 ≤ Nat.gcdA (3 ^ s) q % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
    have hinv_eq : (inv : ℤ) = Nat.gcdA (3 ^ s) q % (q : ℤ) := Int.toNat_of_nonneg hmod_nn
    have hbez : (3 ^ s : ℤ) * Nat.gcdA (3 ^ s) q + (q : ℤ) * Nat.gcdB (3 ^ s) q = 1 := by
      have := Nat.gcd_eq_gcd_ab (3 ^ s) q
      rw [hcop.gcd_eq_one] at this
      exact this.symm
    let r := (inv * y) % q
    refine ⟨r, mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
    have hr_mod : ((3 ^ s * r : ℕ) : ℤ) % (q : ℤ) = (y : ℤ) % (q : ℤ) := by
      have h1 : ((3 ^ s * r : ℕ) : ℤ) ≡ (3 ^ s : ℤ) * (inv : ℤ) * (y : ℤ) [ZMOD (q : ℤ)] := by
        dsimp [r]
        push_cast
        have := Int.mod_modEq ((inv : ℤ) * (y : ℤ)) (q : ℤ)
        calc (3 ^ s : ℤ) * (((inv * y) % q : ℕ) : ℤ)
            = (3 ^ s : ℤ) * (((inv : ℤ) * (y : ℤ)) % (q : ℤ)) := by push_cast; rfl
          _ ≡ (3 ^ s : ℤ) * ((inv : ℤ) * (y : ℤ)) [ZMOD (q : ℤ)] :=
              Int.ModEq.mul_left _ this
          _ = (3 ^ s : ℤ) * (inv : ℤ) * (y : ℤ) := by ring
      have h2 : (3 ^ s : ℤ) * (inv : ℤ) ≡ 1 [ZMOD (q : ℤ)] := by
        rw [hinv_eq]
        calc (3 ^ s : ℤ) * (Nat.gcdA (3 ^ s) q % (q : ℤ))
            ≡ (3 ^ s : ℤ) * Nat.gcdA (3 ^ s) q [ZMOD (q : ℤ)] :=
              Int.ModEq.mul_left _ (Int.mod_modEq _ _)
          _ = 1 - (q : ℤ) * Nat.gcdB (3 ^ s) q := by linarith
          _ ≡ 1 - 0 [ZMOD (q : ℤ)] := Int.ModEq.sub_left 1 (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
          _ = 1 := by ring
      have h3 := h1.trans ((h2.mul_right (y : ℤ)).trans (by rw [one_mul]))
      exact h3
    have hy_mod : ((y : ℤ) % (q : ℤ)) = (y : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg y) (by exact_mod_cast hy')
    rw [hy_mod, ← Int.natCast_emod] at hr_mod
    exact_mod_cast hr_mod

private theorem fourier_L1_bound {q L : ℕ} (hq1 : 1 ≤ q) (h3q : ¬ 3 ∣ q)
    (hq_le : q ≤ 3 ^ 104) (hL : 1110 ≤ L) :
    (1 / (q : ℝ)) * ∑ r ∈ Ioo 0 q, ‖FC L ((r : ℝ) / q)‖ ≤
      (397 / 121 : ℝ) ^ L * (3 / (q : ℝ)) * (399 / 397 : ℝ) ^ 103 * (7 / 125 : ℝ) ^ 8 := by
  by_cases hqeq1 : q = 1
  · subst hqeq1; simp; positivity
  have hq2 : 2 ≤ q := by omega
  have hq0 : 0 < q := by omega
  set w1 := Nat.log 3 q
  have h3_le : 3 ^ w1 ≤ q := Nat.pow_log_le_self 3 hq0.ne'
  have hlt_pow : q < 3 ^ (w1 + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) q
  have hw1_le : w1 ≤ 103 := by
    have hq_lt : q < 3 ^ 104 := by
      rcases lt_or_eq_of_le hq_le with h | h
      · exact h
      · exfalso; apply h3q; rw [h]; exact dvd_pow_self 3 (by decide)
    have : w1 < 104 := (Nat.log_lt_iff_lt_pow (by decide : 1 < 3) hq0.ne').mpr hq_lt
    omega
  have h10 : 2 * w1 + 8 * (w1 + 4) ≤ L := by omega
  -- Factor ‖FC L (r/q)‖ for 0 < r < q into two w1-blocks, eight (w1+4)-blocks, and remainder!
  have hfactor : ∀ r ∈ Ioo 0 q,
      ‖FC L ((r : ℝ) / q)‖ ≤
        ‖FC w1 ((r : ℝ) / q)‖ * ‖FC w1 (((3 ^ w1 * r) % q : ℕ) / q : ℝ)‖ *
          ((7 / 125 : ℝ) ^ 8 * (397 / 121 : ℝ) ^ (L - 2 * w1)) := by
    intro r hr
    have hr1 : 1 ≤ r := (mem_Ioo.mp hr).1
    have hr2 : r < q := (mem_Ioo.mp hr).2
    rw [FC_eq_prod, norm_prod]
    -- Split product over range L into 0..w1, w1..2*w1, and 8 blocks of size w1+4, plus rest
    have hprod_split : ∀ (a b : ℕ) (g : ℕ → ℝ),
        ∏ t ∈ range (a + b), g t = (∏ t ∈ range a, g t) * ∏ t ∈ range b, g (a + t) := by
      intro a b g
      induction b with
      | zero => simp
      | succ b ih => rw [← add_assoc, prod_range_succ, prod_range_succ, ih, mul_assoc]
    have hL_eq : L = 2 * w1 + (8 * (w1 + 4) + (L - (2 * w1 + 8 * (w1 + 4)))) := by omega
    conv_lhs => rw [hL_eq]
    rw [hprod_split (2 * w1), hprod_split (8 * (w1 + 4)),
      show 2 * w1 = w1 + w1 by ring, hprod_split w1 w1]
    have hfirst : ∏ t ∈ range w1, ‖fC ((3 : ℝ) ^ t * ((r : ℝ) / q))‖ = ‖FC w1 ((r : ℝ) / q)‖ := by
      rw [FC_eq_prod, norm_prod]
    have hsecond : ∏ t ∈ range w1, ‖fC ((3 : ℝ) ^ (w1 + t) * ((r : ℝ) / q))‖ =
        ‖FC w1 (((3 ^ w1 * r) % q : ℕ) / q : ℝ)‖ := by
      rw [← FC_mod_nat hq0 w1 (3 ^ w1 * r), FC_eq_prod, norm_prod]
      refine prod_congr rfl fun t _ => ?_
      have harg : (3 : ℝ) ^ (w1 + t) * ((r : ℝ) / q) = (3 : ℝ) ^ t * (((3 ^ w1 * r : ℕ) : ℝ) / q) := by
        rw [pow_add]; push_cast; ring
      rw [harg]
    have hblock : ∀ j : ℕ,
        ∏ t ∈ range (w1 + 4), ‖fC ((3 : ℝ) ^ (w1 + w1 + (j * (w1 + 4) + t)) * ((r : ℝ) / q))‖ ≤
          (7 / 125 : ℝ) * (397 / 121 : ℝ) ^ (w1 + 4) := by
      intro j
      set s := w1 + w1 + j * (w1 + 4)
      set rj := (3 ^ s * r) % q
      have hcop : Nat.Coprime (3 ^ s) q :=
        (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3) |>.mpr h3q).pow_left s
      have hrj1 : 1 ≤ rj := by
        by_contra h0
        have hzd : q ∣ 3 ^ s * r := Nat.dvd_of_mod_eq_zero (by omega)
        have hrd : q ∣ r := hcop.symm.dvd_of_dvd_mul_left hzd
        exact absurd (Nat.le_of_dvd hr1 hrd) (by omega)
      have hrj2 : rj < q := Nat.mod_lt _ hq0
      have heq_p : ∏ t ∈ range (w1 + 4), ‖fC ((3 : ℝ) ^ (s + t) * ((r : ℝ) / q))‖ =
          ‖∏ t ∈ range (w1 + 4), fC ((3 : ℝ) ^ t * ((rj : ℝ) / q))‖ := by
        rw [norm_prod]
        refine prod_congr rfl fun t _ => ?_
        congr 1
        have h1 : (3 : ℝ) ^ (s + t) * ((r : ℝ) / q) = ((3 ^ t * (3 ^ s * r) : ℕ) : ℝ) / q := by
          rw [pow_add]; push_cast; ring
        have h2 : (3 : ℝ) ^ t * ((rj : ℝ) / q) = ((3 ^ t * rj : ℕ) : ℝ) / q := by
          push_cast; ring
        have hmod : (3 ^ t * (3 ^ s * r)) % q = (3 ^ t * rj) % q := by
          dsimp [rj]
          rw [Nat.mul_mod, Nat.mul_mod (3 ^ t) ((3 ^ s * r) % q), Nat.mod_mod]
        rw [h1, h2, fC_mod_nat hq0, hmod, ← fC_mod_nat hq0]
      have hrew : ∀ t, w1 + w1 + (j * (w1 + 4) + t) = s + t := fun t => by dsimp [s]; omega
      simp_rw [hrew]
      rw [heq_p]
      exact block_contraction hq2 h3q hrj1 hrj2
    have h8blocks : ∀ k : ℕ,
        ∏ t ∈ range (k * (w1 + 4)), ‖fC ((3 : ℝ) ^ (w1 + w1 + t) * ((r : ℝ) / q))‖ ≤
          ((7 / 125 : ℝ) * (397 / 121 : ℝ) ^ (w1 + 4)) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, hprod_split (k * (w1 + 4)) (w1 + 4), pow_succ]
        have hrew : ∀ t, w1 + w1 + (k * (w1 + 4) + t) = w1 + w1 + (k * (w1 + 4) + t) := fun _ => rfl
        exact mul_le_mul ih (hblock k) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    have hrem : ∏ t ∈ range (L - (2 * w1 + 8 * (w1 + 4))),
          ‖fC ((3 : ℝ) ^ (w1 + w1 + (8 * (w1 + 4) + t)) * ((r : ℝ) / q))‖ ≤
        (397 / 121 : ℝ) ^ (L - (2 * w1 + 8 * (w1 + 4))) := by
      calc _ ≤ ∏ _t ∈ range (L - (2 * w1 + 8 * (w1 + 4))), (397 / 121 : ℝ) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => norm_fC_le _)
        _ = _ := by rw [Finset.prod_const, card_range]
    rw [hfirst, hsecond]
    have h8 := h8blocks 8
    have htail_mul : ((7 / 125 : ℝ) * (397 / 121 : ℝ) ^ (w1 + 4)) ^ 8 *
        (397 / 121 : ℝ) ^ (L - (2 * w1 + 8 * (w1 + 4))) =
        (7 / 125 : ℝ) ^ 8 * (397 / 121 : ℝ) ^ (L - 2 * w1) := by
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
      congr 2; omega
    have hmid_le : (∏ t ∈ range (8 * (w1 + 4)), ‖fC ((3 : ℝ) ^ (w1 + w1 + t) * ((r : ℝ) / q))‖) *
        (∏ t ∈ range (L - (2 * w1 + 8 * (w1 + 4))),
          ‖fC ((3 : ℝ) ^ (w1 + w1 + (8 * (w1 + 4) + t)) * ((r : ℝ) / q))‖) ≤
        (7 / 125 : ℝ) ^ 8 * (397 / 121 : ℝ) ^ (L - 2 * w1) := by
      rw [← htail_mul]
      exact mul_le_mul h8 hrem (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    have hnn12 : 0 ≤ ‖FC w1 ((r : ℝ) / q)‖ * ‖FC w1 (((3 ^ w1 * r) % q : ℕ) / q : ℝ)‖ := by positivity
    have h2w : w1 + w1 = 2 * w1 := by omega
    rw [show L - (w1 + w1 + 8 * (w1 + 4)) = L - (2 * w1 + 8 * (w1 + 4)) by rw [h2w],
      show L - (w1 + w1) = L - 2 * w1 by rw [h2w]]
    exact mul_le_mul_of_nonneg_left hmid_le hnn12
  -- Sum over r ∈ Ioo 0 q and apply AM-GM (a*b <= (a^2 + b^2)/2) + Parseval!
  have hsum_ab : ∑ r ∈ Ioo 0 q, ‖FC w1 ((r : ℝ) / q)‖ * ‖FC w1 (((3 ^ w1 * r) % q : ℕ) / q : ℝ)‖ ≤
      (q : ℝ) * (1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) ^ w1 := by
    calc ∑ r ∈ Ioo 0 q, ‖FC w1 ((r : ℝ) / q)‖ * ‖FC w1 (((3 ^ w1 * r) % q : ℕ) / q : ℝ)‖
        ≤ ∑ r ∈ range q, ‖FC w1 ((r : ℝ) / q)‖ * ‖FC w1 (((3 ^ w1 * r) % q : ℕ) / q : ℝ)‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => mem_range.mpr (mem_Ioo.mp hr).2)
            (fun _ _ _ => by positivity)
      _ ≤ ∑ r ∈ range q, (‖FC w1 ((r : ℝ) / q)‖ ^ 2 + ‖FC w1 (((3 ^ w1 * r) % q : ℕ) / q : ℝ)‖ ^ 2) / 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          nlinarith [sq_nonneg (‖FC w1 ((r : ℝ) / q)‖ - ‖FC w1 (((3 ^ w1 * r) % q : ℕ) / q : ℝ)‖)]
      _ = ((∑ r ∈ range q, ‖FC w1 ((r : ℝ) / q)‖ ^ 2) +
           (∑ r ∈ range q, ‖FC w1 (((3 ^ w1 * r) % q : ℕ) / q : ℝ)‖ ^ 2)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ∑ r ∈ range q, ‖FC w1 ((r : ℝ) / q)‖ ^ 2 := by
          rw [sum_range_bijection_mul_pow hq0 h3q w1 (fun r => ‖FC w1 ((r : ℝ) / q)‖ ^ 2)]; ring
      _ = (q : ℝ) * (1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) ^ w1 := parseval_mod hq0 h3_le
  have hsum_L : ∑ r ∈ Ioo 0 q, ‖FC L ((r : ℝ) / q)‖ ≤
      (q : ℝ) * (1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) ^ w1 *
        ((7 / 125 : ℝ) ^ 8 * (397 / 121 : ℝ) ^ (L - 2 * w1)) := by
    calc ∑ r ∈ Ioo 0 q, ‖FC L ((r : ℝ) / q)‖
        ≤ ∑ r ∈ Ioo 0 q, (‖FC w1 ((r : ℝ) / q)‖ * ‖FC w1 (((3 ^ w1 * r) % q : ℕ) / q : ℝ)‖ *
            ((7 / 125 : ℝ) ^ 8 * (397 / 121 : ℝ) ^ (L - 2 * w1))) :=
          Finset.sum_le_sum hfactor
      _ = (∑ r ∈ Ioo 0 q, ‖FC w1 ((r : ℝ) / q)‖ * ‖FC w1 (((3 ^ w1 * r) % q : ℕ) / q : ℝ)‖) *
            ((7 / 125 : ℝ) ^ 8 * (397 / 121 : ℝ) ^ (L - 2 * w1)) := by rw [← Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum_ab (by positivity)
  -- Convert (1 + u^2 + u^4)^w1 / (397/121)^(2*w1) = ((399/397)/3)^w1 <= (3/q) * (399/397)^103!
  have hbeta : (1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) =
      ((399 / 397 : ℝ) / 3) * (397 / 121 : ℝ) ^ 2 := by norm_num
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq0
  have h3q_inv : (1 : ℝ) / (3 : ℝ) ^ w1 ≤ 3 / (q : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hqpos]
    have hlt' : (q : ℝ) ≤ (3 : ℝ) ^ (w1 + 1) := by exact_mod_cast hlt_pow.le
    rw [pow_succ'] at hlt'; linarith
  have hpow_beta : (399 / 397 : ℝ) ^ w1 ≤ (399 / 397 : ℝ) ^ 103 :=
    pow_le_pow_right₀ (by norm_num) hw1_le
  have hL_pow : (397 / 121 : ℝ) ^ (2 * w1) * (397 / 121 : ℝ) ^ (L - 2 * w1) = (397 / 121 : ℝ) ^ L := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  calc (1 / (q : ℝ)) * ∑ r ∈ Ioo 0 q, ‖FC L ((r : ℝ) / q)‖
      ≤ (1 / (q : ℝ)) * ((q : ℝ) * (1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) ^ w1 *
          ((7 / 125 : ℝ) ^ 8 * (397 / 121 : ℝ) ^ (L - 2 * w1))) :=
        mul_le_mul_of_nonneg_left hsum_L (by positivity)
    _ = (1 + (12 / 11 : ℝ) ^ 2 + (12 / 11 : ℝ) ^ 4) ^ w1 *
          ((7 / 125 : ℝ) ^ 8 * (397 / 121 : ℝ) ^ (L - 2 * w1)) := by field_simp
    _ = ((399 / 397 : ℝ) ^ w1 * (1 / (3 : ℝ) ^ w1)) *
          ((397 / 121 : ℝ) ^ (2 * w1) * (397 / 121 : ℝ) ^ (L - 2 * w1)) * (7 / 125 : ℝ) ^ 8 := by
        rw [hbeta, mul_pow, div_pow, ← pow_mul, show 2 * w1 = w1 * 2 by ring]; ring
    _ = ((399 / 397 : ℝ) ^ w1 * (1 / (3 : ℝ) ^ w1)) * (397 / 121 : ℝ) ^ L * (7 / 125 : ℝ) ^ 8 := by
        rw [hL_pow]
    _ ≤ ((399 / 397 : ℝ) ^ 103 * (3 / (q : ℝ))) * (397 / 121 : ℝ) ^ L * (7 / 125 : ℝ) ^ 8 := by
        gcongr
    _ = (397 / 121 : ℝ) ^ L * (3 / (q : ℝ)) * (399 / 397 : ℝ) ^ 103 * (7 / 125 : ℝ) ^ 8 := by ring

private theorem sum_div_q_block {a L q : ℕ} (hq1 : 1 ≤ q) (h3q : ¬ 3 ∣ q)
    (hq_le : q ≤ 3 ^ 104) (hL : 1110 ≤ L) :
    let u : ℝ := 12 / 11
    let main : ℝ := (1 / (q : ℝ)) * (u + u ^ 2) * (397 / 121 : ℝ) ^ L
    let err : ℝ := (u + u ^ 2) * (397 / 121 : ℝ) ^ L * (3 / (q : ℝ)) * (399 / 397 : ℝ) ^ 103 * (7 / 125 : ℝ) ^ 8
    |((∑ m ∈ range (3 ^ (L + 1)),
        if ¬ 3 ∣ m ∧ q ∣ (m + a * 3 ^ (L + 1)) then u ^ (Nat.digits 3 m).sum else 0) - main)| ≤ err := by
  intro u main err
  have hq0 : 0 < q := hq1
  -- Split range (3^(L+1)) = 3 * 3^L by residue mod 3: only d0 = 1 and d0 = 2 survive ¬ 3 ∣ m!
  have hsplit3 : ∑ m ∈ range (3 ^ (L + 1)),
        (if ¬ 3 ∣ m ∧ q ∣ (m + a * 3 ^ (L + 1)) then u ^ (Nat.digits 3 m).sum else 0) =
      u * (∑ m ∈ range (3 ^ L), if q ∣ (1 + 3 * m + a * 3 ^ (L + 1)) then u ^ (Nat.digits 3 m).sum else 0) +
      u ^ 2 * (∑ m ∈ range (3 ^ L), if q ∣ (2 + 3 * m + a * 3 ^ (L + 1)) then u ^ (Nat.digits 3 m).sum else 0) := by
    have hrange3 : range (3 ^ (L + 1)) = range (3 * 3 ^ L) := by rw [pow_succ']
    rw [hrange3, sum_range_three_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    have hd1 : ¬ 3 ∣ 1 + 3 * m := by omega
    have hd2 : ¬ 3 ∣ 2 + 3 * m := by omega
    have h0 : (if ¬ 3 ∣ (0 + 3 * m) ∧ q ∣ (0 + 3 * m + a * 3 ^ (L + 1)) then u ^ (Nat.digits 3 (0 + 3 * m)).sum else 0) = 0 :=
      if_neg fun h => h.1 (by simp)
    rw [h0, zero_add]
    have h1 : (if ¬ 3 ∣ (1 + 3 * m) ∧ q ∣ (1 + 3 * m + a * 3 ^ (L + 1)) then u ^ (Nat.digits 3 (1 + 3 * m)).sum else 0) =
        u * (if q ∣ (1 + 3 * m + a * 3 ^ (L + 1)) then u ^ (Nat.digits 3 m).sum else 0) := by
      by_cases hq1' : q ∣ (1 + 3 * m + a * 3 ^ (L + 1))
      · rw [if_pos ⟨hd1, hq1'⟩, if_pos hq1', digits_sum_append m 1 (by decide), pow_add u 1, pow_one]
      · rw [if_neg (fun h => hq1' h.2), if_neg hq1', mul_zero]
    have h2 : (if ¬ 3 ∣ (2 + 3 * m) ∧ q ∣ (2 + 3 * m + a * 3 ^ (L + 1)) then u ^ (Nat.digits 3 (2 + 3 * m)).sum else 0) =
        u ^ 2 * (if q ∣ (2 + 3 * m + a * 3 ^ (L + 1)) then u ^ (Nat.digits 3 m).sum else 0) := by
      by_cases hq2' : q ∣ (2 + 3 * m + a * 3 ^ (L + 1))
      · rw [if_pos ⟨hd2, hq2'⟩, if_pos hq2', digits_sum_append m 2 (by decide), pow_add u 2]
      · rw [if_neg (fun h => hq2' h.2), if_neg hq2', mul_zero]
    rw [h1, h2]
  -- For any shift c : ℕ, relate ∑ m < 3^L [q | c + 3*m] u^{s_3(m)} to FC L via orthog_mod!
  have hshift_bound : ∀ c : ℕ,
      |(∑ m ∈ range (3 ^ L), if q ∣ (c + 3 * m) then u ^ (Nat.digits 3 m).sum else 0) -
        (1 / (q : ℝ)) * (397 / 121 : ℝ) ^ L| ≤
      (397 / 121 : ℝ) ^ L * (3 / (q : ℝ)) * (399 / 397 : ℝ) ^ 103 * (7 / 125 : ℝ) ^ 8 := by
    intro c
    have hC_eq : ((∑ m ∈ range (3 ^ L), if q ∣ (c + 3 * m) then u ^ (Nat.digits 3 m).sum else 0 : ℝ) : ℂ) =
        (1 / (q : ℂ)) * ∑ r ∈ range q, eC ((r : ℝ) * (c : ℝ) / q) * FC L (((3 * r) % q : ℕ) / q : ℝ) := by
      have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
      have h1 : ∀ m ∈ range (3 ^ L),
          ((if q ∣ (c + 3 * m) then u ^ (Nat.digits 3 m).sum else 0 : ℝ) : ℂ) =
          (1 / (q : ℂ)) * (u : ℂ) ^ (Nat.digits 3 m).sum *
            (∑ r ∈ range q, eC ((r : ℝ) * ((c + 3 * m : ℕ) : ℤ) / q)) := by
        intro m _
        rw [orthog_mod hq0]
        have hiff : ((q : ℤ) ∣ ((c + 3 * m : ℕ) : ℤ)) ↔ q ∣ (c + 3 * m) := Int.ofNat_dvd
        simp only [hiff]
        split_ifs
        · push_cast; field_simp
        · simp
      push_cast
      rw [sum_congr rfl h1]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [← FC_mod_nat hq0 L (3 * r)]
      unfold FC
      rw [Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun m _ => ?_
      have he : eC ((r : ℝ) * ((c + 3 * m : ℕ) : ℤ) / q) =
          eC ((r : ℝ) * (c : ℝ) / q) * eC ((m : ℝ) * ((3 * r : ℕ) : ℝ) / q) := by
        rw [← eC_add]; congr 1; push_cast; ring
      rw [he]
      have huC : (u : ℂ) = (12 / 11 : ℂ) := by dsimp [u]; push_cast; rfl
      rw [huC]
      have harg : (m : ℝ) * ((3 * r : ℕ) : ℝ) / q = (m : ℝ) * (((3 * r : ℕ) : ℝ) / q) := by ring
      rw [harg]; ring
    have hr0 : eC ((0 : ℝ) * (c : ℝ) / q) * FC L (((3 * 0) % q : ℕ) / q : ℝ) =
        ((397 / 121 : ℝ) ^ L : ℂ) := by
      simp only [zero_mul, mul_zero, zero_div, Nat.zero_mod, Nat.cast_zero, eC_zero, one_mul]
      unfold FC
      simp only [mul_zero, eC_zero, mul_one]
      have hmom := sum_u_digits_pow (12 / 11 : ℝ) L
      have h397 : (1 + (12 / 11 : ℝ) + (12 / 11 : ℝ) ^ 2) = 397 / 121 := by norm_num
      rw [h397] at hmom
      rw [← Complex.ofReal_pow, ← hmom]; push_cast; rfl
    have hsplit_r : ∑ r ∈ range q, eC ((r : ℝ) * (c : ℝ) / q) * FC L (((3 * r) % q : ℕ) / q : ℝ) =
        ((397 / 121 : ℝ) ^ L : ℂ) +
        ∑ r ∈ Ioo 0 q, eC ((r : ℝ) * (c : ℝ) / q) * FC L (((3 * r) % q : ℕ) / q : ℝ) := by
      have hrange : range q = insert 0 (Ioo 0 q) := by
        ext r; simp only [mem_range, mem_insert, mem_Ioo]; omega
      rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, hr0]
    have hdiff_C : (((∑ m ∈ range (3 ^ L), if q ∣ (c + 3 * m) then u ^ (Nat.digits 3 m).sum else 0) -
        (1 / (q : ℝ)) * (397 / 121 : ℝ) ^ L : ℝ) : ℂ) =
        (1 / (q : ℂ)) * ∑ r ∈ Ioo 0 q, eC ((r : ℝ) * (c : ℝ) / q) * FC L (((3 * r) % q : ℕ) / q : ℝ) := by
      rw [Complex.ofReal_sub, hC_eq, hsplit_r, mul_add]
      push_cast
      ring
    have hnorm_eq : |(∑ m ∈ range (3 ^ L), if q ∣ (c + 3 * m) then u ^ (Nat.digits 3 m).sum else 0) -
        (1 / (q : ℝ)) * (397 / 121 : ℝ) ^ L| =
        ‖(1 / (q : ℂ)) * ∑ r ∈ Ioo 0 q, eC ((r : ℝ) * (c : ℝ) / q) * FC L (((3 * r) % q : ℕ) / q : ℝ)‖ := by
      rw [← hdiff_C, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, norm_mul]
    have hqnorm : ‖(1 / (q : ℂ))‖ = 1 / (q : ℝ) := by
      rw [one_div, norm_inv, Complex.norm_natCast, one_div]
    rw [hqnorm]
    have hsum_norm : ‖∑ r ∈ Ioo 0 q, eC ((r : ℝ) * (c : ℝ) / q) * FC L (((3 * r) % q : ℕ) / q : ℝ)‖ ≤
        ∑ r ∈ Ioo 0 q, ‖FC L ((r : ℝ) / q)‖ := by
      calc _ ≤ ∑ r ∈ Ioo 0 q, ‖eC ((r : ℝ) * (c : ℝ) / q) * FC L (((3 * r) % q : ℕ) / q : ℝ)‖ :=
            norm_sum_le _ _
        _ = ∑ r ∈ Ioo 0 q, ‖FC L (((3 * r) % q : ℕ) / q : ℝ)‖ := by
            refine sum_congr rfl fun r _ => by rw [norm_mul, norm_eC, one_mul]
        _ = ∑ r ∈ Ioo 0 q, ‖FC L ((r : ℝ) / q)‖ := by
            have hfull := sum_range_bijection_mul_pow hq0 h3q 1 (fun r => ‖FC L ((r : ℝ) / q)‖)
            simp only [pow_one] at hfull
            have hrange : range q = insert 0 (Ioo 0 q) := by
              ext r; simp only [mem_range, mem_insert, mem_Ioo]; omega
            rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hfull
            simp only [mul_zero, Nat.zero_mod] at hfull
            linarith
    exact (mul_le_mul_of_nonneg_left hsum_norm (by positivity)).trans (fourier_L1_bound hq1 h3q hq_le hL)
  rw [hsplit3]
  have h1 := hshift_bound (1 + a * 3 ^ (L + 1))
  have h2 := hshift_bound (2 + a * 3 ^ (L + 1))
  have hrew1 : ∀ m, 1 + 3 * m + a * 3 ^ (L + 1) = 1 + a * 3 ^ (L + 1) + 3 * m := fun m => by omega
  have hrew2 : ∀ m, 2 + 3 * m + a * 3 ^ (L + 1) = 2 + a * 3 ^ (L + 1) + 3 * m := fun m => by omega
  simp_rw [hrew1, hrew2]
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  set S1 := ∑ m ∈ range (3 ^ L), if q ∣ (1 + a * 3 ^ (L + 1) + 3 * m) then u ^ (Nat.digits 3 m).sum else 0
  set S2 := ∑ m ∈ range (3 ^ L), if q ∣ (2 + a * 3 ^ (L + 1) + 3 * m) then u ^ (Nat.digits 3 m).sum else 0
  have hdiff : u * S1 + u ^ 2 * S2 - main =
      u * (S1 - (1 / (q : ℝ)) * (397 / 121 : ℝ) ^ L) +
      u ^ 2 * (S2 - (1 / (q : ℝ)) * (397 / 121 : ℝ) ^ L) := by dsimp [main]; ring
  rw [hdiff]
  calc |u * (S1 - (1 / (q : ℝ)) * (397 / 121 : ℝ) ^ L) +
        u ^ 2 * (S2 - (1 / (q : ℝ)) * (397 / 121 : ℝ) ^ L)|
      ≤ |u * (S1 - (1 / (q : ℝ)) * (397 / 121 : ℝ) ^ L)| +
        |u ^ 2 * (S2 - (1 / (q : ℝ)) * (397 / 121 : ℝ) ^ L)| := abs_add_le _ _
    _ = u * |S1 - (1 / (q : ℝ)) * (397 / 121 : ℝ) ^ L| +
        u ^ 2 * |S2 - (1 / (q : ℝ)) * (397 / 121 : ℝ) ^ L| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg (sq_nonneg u)]
    _ ≤ err := by dsimp [err]; nlinarith

/-! ## Section 6: Selberg sieve (`D = 3^52`, `3 ∤ d`) -/

private def Sset (D : ℕ) : Finset ℕ :=
  (Icc 1 D).filter (fun d => Squarefree d ∧ ¬ 3 ∣ d)

private noncomputable def Gval (D : ℕ) : ℝ :=
  ∑ d ∈ Sset D, (1 : ℝ) / (Nat.totient d : ℝ)

private noncomputable def lam (D d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d : ℝ) * (d : ℝ) / Gval D) *
    ∑ k ∈ (Sset D).filter (d ∣ ·), (1 : ℝ) / (Nat.totient k : ℝ)

private theorem Gval_pos {D : ℕ} (hD : 1 ≤ D) : 0 < Gval D := by
  unfold Gval
  refine Finset.sum_pos' (fun d hd => ?_) ⟨1, ?_, ?_⟩
  · have hd1 : 0 < d := by simp only [Sset, mem_filter, mem_Icc] at hd; omega
    have hphi : 0 < Nat.totient d := Nat.totient_pos.mpr hd1
    positivity
  · simp only [Sset, mem_filter, mem_Icc]
    exact ⟨⟨le_rfl, hD⟩, squarefree_one, by decide⟩
  · simp

private theorem lam_one {D : ℕ} (hD : 1 ≤ D) : lam D 1 = 1 := by
  unfold lam
  have hG : Gval D ≠ 0 := (Gval_pos hD).ne'
  have hfilt : (Sset D).filter (1 ∣ ·) = Sset D := by
    ext k; simp
  rw [hfilt, ArithmeticFunction.moebius_apply_one]
  simp only [Int.cast_one, Nat.cast_one]
  change ((1 : ℝ) * 1 / Gval D) * Gval D = 1
  field_simp

private theorem sum_inv_totient_divisors_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ∑ a ∈ d.divisors, (1 : ℝ) / (Nat.totient a : ℝ) = (d : ℝ) / (Nat.totient d : ℝ) := by
  -- Use induction on d.primeFactors via d = ∏ p ∈ d.primeFactors, p!
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ∑ a ∈ (∏ p ∈ s, p).divisors, (1 : ℝ) / (Nat.totient a : ℝ) =
        ((∏ p ∈ s, p : ℕ) : ℝ) / (Nat.totient (∏ p ∈ s, p) : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro hs
      have hp : p.Prime := hs p (mem_insert_self p s)
      have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
      set m := ∏ q ∈ s, q
      have hcop : Nat.Coprime p m := by
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd,
          (Finset.prod_pos fun q hq => (hs' q hq).pos).ne'⟩
        rw [Nat.primeFactors_prod hs'] at hmem
        exact hps hmem
      rw [Finset.prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp]
      have hdiv_mul : (p * m).divisors =
          (m.divisors).image (fun a => a) ∪ (m.divisors).image (fun a => p * a) := by
        ext x
        simp only [Nat.mem_divisors, mem_union, mem_image, id_eq]
        have hm0 : m ≠ 0 := (Finset.prod_pos fun q hq => (hs' q hq).pos).ne'
        have hpm0 : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm0
        simp only [hm0, hpm0, ne_eq, not_false_eq_true, and_true]
        constructor
        · intro hxd
          by_cases hpx : p ∣ x
          · obtain ⟨a, rfl⟩ := hpx
            right; exact ⟨a, (mul_dvd_mul_iff_left hp.ne_zero).mp hxd, rfl⟩
          · left; exact ⟨x, (hp.coprime_iff_not_dvd.mpr hpx).symm.dvd_of_dvd_mul_left hxd, rfl⟩
        · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
          · exact dvd_mul_of_dvd_right ha p
          · exact mul_dvd_mul_left p ha
      have hdisj : Disjoint ((m.divisors).image (fun a => a)) ((m.divisors).image (fun a => p * a)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_image] at hx1 hx2
        obtain ⟨a1, ha1, rfl⟩ := hx1
        obtain ⟨a2, ha2, hpa⟩ := hx2
        have hpm : p ∣ m := dvd_trans ⟨a2, hpa.symm⟩ (Nat.dvd_of_mem_divisors ha1)
        exact (hp.coprime_iff_not_dvd.mp hcop) hpm
      rw [hdiv_mul, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => h),
        Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
      have hterm : ∑ a ∈ m.divisors, (1 : ℝ) / (Nat.totient (p * a) : ℝ) =
          (1 / ((p - 1 : ℕ) : ℝ)) * ∑ a ∈ m.divisors, (1 : ℝ) / (Nat.totient a : ℝ) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun a ha => ?_
        have hcopa : Nat.Coprime p a := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors ha)
        rw [Nat.totient_mul hcopa, Nat.totient_prime hp]
        push_cast; ring
      rw [hterm]
      have hih := ih hs'
      have hfact : ∑ a ∈ m.divisors, (1 : ℝ) / (Nat.totient a : ℝ) +
          (1 / ((p - 1 : ℕ) : ℝ)) * ∑ a ∈ m.divisors, (1 : ℝ) / (Nat.totient a : ℝ) =
          (1 + 1 / ((p - 1 : ℕ) : ℝ)) * ∑ a ∈ m.divisors, (1 : ℝ) / (Nat.totient a : ℝ) := by ring
      rw [hfact, hih]
      have hp1 : 1 ≤ p := hp.one_le
      have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
      have hp_sub_ne : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        linarith
      have hm_phi_ne : (Nat.totient m : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Finset.prod_pos fun q hq => (hs' q hq).pos)).ne'
      have hm_cast : (m : ℝ) = ∏ i ∈ s, (i : ℝ) := by dsimp [m]; rw [Nat.cast_prod]
      push_cast
      rw [hp_sub, hm_cast]
      field_simp
      ring
  have hpf := Nat.prod_primeFactors_of_squarefree hd
  have hres := hprod d.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
  rwa [hpf] at hres

private theorem abs_lam_le_one {D d : ℕ} (hD : 1 ≤ D) (hd : d ∈ Sset D) : |lam D d| ≤ 1 := by
  have hd_mem := hd
  simp only [Sset, mem_filter, mem_Icc] at hd_mem
  have hd1 : 1 ≤ d := hd_mem.1.1
  have hd_sf : Squarefree d := hd_mem.2.1
  have hd_n3 : ¬ 3 ∣ d := hd_mem.2.2
  have hGpos : 0 < Gval D := Gval_pos hD
  have hphi_d : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd1
  unfold lam
  rw [abs_mul, abs_div, abs_mul, abs_of_pos hGpos,
    show |(d : ℝ)| = (d : ℝ) from abs_of_nonneg (Nat.cast_nonneg d)]
  have hmu_le : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  have hsum_nn : 0 ≤ ∑ k ∈ (Sset D).filter (d ∣ ·), (1 : ℝ) / (Nat.totient k : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [abs_of_nonneg hsum_nn]
  -- Reindex k = d * r with r ∈ Rset := (Sset (D / d)).filter (Nat.Coprime d)
  let Rset : Finset ℕ := (Sset (D / d)).filter (Nat.Coprime d)
  have hfilt_eq : (Sset D).filter (d ∣ ·) = Rset.image (fun r => d * r) := by
    ext k
    simp only [Rset, Sset, mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨⟨hk1, hkD⟩, hksf, hkn3⟩, ⟨r, rfl⟩⟩
      have hsf_mul := Nat.squarefree_mul_iff.mp hksf
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk1
      have hrD : r ≤ D / d := (Nat.le_div_iff_mul_le hd1).mpr (by linarith)
      have hrn3 : ¬ 3 ∣ r := fun h3r => hkn3 (dvd_mul_of_dvd_right h3r d)
      exact ⟨r, ⟨⟨⟨hr1, hrD⟩, hsf_mul.2.2, hrn3⟩, hsf_mul.1⟩, rfl⟩
    · rintro ⟨r, ⟨⟨⟨hr1, hrD⟩, hrsf, hrn3⟩, hcop⟩, rfl⟩
      refine ⟨⟨⟨Nat.mul_pos hd1 hr1, ?_⟩, Nat.squarefree_mul_iff.mpr ⟨hcop, hd_sf, hrsf⟩, ?_⟩,
        dvd_mul_right d r⟩
      · have := (Nat.le_div_iff_mul_le hd1).mp hrD; linarith
      · intro h3dr
        rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h3dr with h | h
        · exact hd_n3 h
        · exact hrn3 h
  have hsum_k : ∑ k ∈ (Sset D).filter (d ∣ ·), (1 : ℝ) / (Nat.totient k : ℝ) =
      (1 / (Nat.totient d : ℝ)) * ∑ r ∈ Rset, (1 : ℝ) / (Nat.totient r : ℝ) := by
    rw [hfilt_eq, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd1 h), Finset.mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hcop : Nat.Coprime d r := (mem_filter.mp hr).2
    rw [Nat.totient_mul hcop]; push_cast; ring
  have hprod_le_G : ((d : ℝ) / (Nat.totient d : ℝ)) * ∑ r ∈ Rset, (1 : ℝ) / (Nat.totient r : ℝ) ≤
      Gval D := by
    rw [← sum_inv_totient_divisors_of_squarefree hd_sf, Finset.sum_mul_sum]
    rw [← Finset.sum_product']
    unfold Gval
    have hmap : ∀ p ∈ d.divisors ×ˢ Rset, p.1 * p.2 ∈ Sset D := by
      intro p hp
      simp only [mem_product, Nat.mem_divisors, Rset, Sset, mem_filter, mem_Icc] at hp ⊢
      obtain ⟨⟨had, _⟩, ⟨⟨hr1, hrD⟩, hrsf, hrn3⟩, hcop⟩ := hp
      have ha1 : 1 ≤ p.1 := Nat.pos_of_dvd_of_pos had hd1
      have hale : p.1 ≤ d := Nat.le_of_dvd hd1 had
      have hasf : Squarefree p.1 := hd_sf.squarefree_of_dvd had
      have han3 : ¬ 3 ∣ p.1 := fun h3a => hd_n3 (h3a.trans had)
      have hcop_ar : Nat.Coprime p.1 p.2 := hcop.coprime_dvd_left had
      refine ⟨⟨Nat.mul_pos ha1 hr1, ?_⟩, Nat.squarefree_mul_iff.mpr ⟨hcop_ar, hasf, hrsf⟩, ?_⟩
      · calc p.1 * p.2 ≤ d * p.2 := Nat.mul_le_mul_right p.2 hale
          _ ≤ d * (D / d) := Nat.mul_le_mul_left d hrD
          _ ≤ D := Nat.mul_div_le D d
      · intro h3
        rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h3 with h | h
        · exact han3 h
        · exact hrn3 h
    have hinj : ∀ p1 ∈ d.divisors ×ˢ Rset, ∀ p2 ∈ d.divisors ×ˢ Rset,
        p1.1 * p1.2 = p2.1 * p2.2 → p1 = p2 := by
      intro p1 hp1 p2 hp2 heq
      simp only [mem_product, Nat.mem_divisors, Rset, mem_filter] at hp1 hp2
      have hgcd_eq : ∀ a r : ℕ, a ∣ d → Nat.Coprime d r → Nat.gcd (a * r) d = a := by
        intro a r had hcop
        apply Nat.dvd_antisymm
        · have hg_cop : Nat.Coprime (Nat.gcd (a * r) d) r :=
            hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _)
          exact hg_cop.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
        · exact Nat.dvd_gcd (dvd_mul_right a r) had
      have hgcd1 : Nat.gcd (p1.1 * p1.2) d = p1.1 := hgcd_eq p1.1 p1.2 hp1.1.1 hp1.2.2
      have hgcd2 : Nat.gcd (p2.1 * p2.2) d = p2.1 := hgcd_eq p2.1 p2.2 hp2.1.1 hp2.2.2
      have h1 : p1.1 = p2.1 := by rw [← hgcd1, heq, hgcd2]
      have ha1 : 0 < p1.1 := Nat.pos_of_dvd_of_pos hp1.1.1 hd1
      have h2 : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left ha1 (by rw [← h1] at heq; exact heq)
      exact Prod.ext h1 h2
    have hterm : ∑ p ∈ d.divisors ×ˢ Rset, ((1 : ℝ) / (Nat.totient p.1 : ℝ)) * ((1 : ℝ) / (Nat.totient p.2 : ℝ)) =
        ∑ p ∈ d.divisors ×ˢ Rset, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ) := by
      refine sum_congr rfl fun p hp => ?_
      simp only [mem_product, Nat.mem_divisors, Rset, mem_filter] at hp
      have hcop : Nat.Coprime p.1 p.2 := hp.2.2.coprime_dvd_left hp.1.1
      rw [Nat.totient_mul hcop]; push_cast; ring
    rw [hterm]
    calc ∑ p ∈ d.divisors ×ˢ Rset, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ)
        = ∑ n ∈ (d.divisors ×ˢ Rset).image (fun p : ℕ × ℕ => p.1 * p.2), (1 : ℝ) / (Nat.totient n : ℝ) :=
          (Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / (Nat.totient n : ℝ)) hinj).symm
      _ ≤ ∑ n ∈ Sset D, (1 : ℝ) / (Nat.totient n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hmap) (fun _ _ _ => by positivity)
  rw [hsum_k]
  have hbound : ((d : ℝ) / Gval D) * ((1 / (Nat.totient d : ℝ)) * ∑ r ∈ Rset, (1 : ℝ) / (Nat.totient r : ℝ)) ≤ 1 := by
    rw [show ((d : ℝ) / Gval D) * ((1 / (Nat.totient d : ℝ)) * ∑ r ∈ Rset, (1 : ℝ) / (Nat.totient r : ℝ)) =
        (((d : ℝ) / (Nat.totient d : ℝ)) * ∑ r ∈ Rset, (1 : ℝ) / (Nat.totient r : ℝ)) / Gval D by ring]
    exact (div_le_one hGpos).mpr hprod_le_G
  have hnn : 0 ≤ ((d : ℝ) / Gval D) * ((1 / (Nat.totient d : ℝ)) * ∑ r ∈ Rset, (1 : ℝ) / (Nat.totient r : ℝ)) := by
    have : 0 ≤ ∑ r ∈ Rset, (1 : ℝ) / (Nat.totient r : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  calc |(ArithmeticFunction.moebius d : ℝ)| * (d : ℝ) / Gval D *
        ((1 / (Nat.totient d : ℝ)) * ∑ r ∈ Rset, (1 : ℝ) / (Nat.totient r : ℝ))
      = |(ArithmeticFunction.moebius d : ℝ)| *
          (((d : ℝ) / Gval D) * ((1 / (Nat.totient d : ℝ)) * ∑ r ∈ Rset, (1 : ℝ) / (Nat.totient r : ℝ))) := by ring
    _ ≤ 1 * (((d : ℝ) / Gval D) * ((1 / (Nat.totient d : ℝ)) * ∑ r ∈ Rset, (1 : ℝ) / (Nat.totient r : ℝ))) :=
        mul_le_mul_of_nonneg_right hmu_le hnn
    _ ≤ 1 := by linarith

private theorem sum_moebius_divisors_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ n.divisors, (ArithmeticFunction.moebius t : ℝ) = if n = 1 then 1 else 0 := by
  have hZ : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
      (1 : ArithmeticFunction ℤ) n := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hZ
  have hR : ((∑ t ∈ n.divisors, ArithmeticFunction.moebius t : ℤ) : ℝ) =
      ((if n = 1 then (1 : ℤ) else 0) : ℝ) := by exact_mod_cast hZ
  push_cast at hR
  split_ifs at hR ⊢ <;> simpa using hR

private theorem selberg_dual_sum {D e : ℕ} (hD : 1 ≤ D) (he : e ∈ Sset D) :
    ∑ d ∈ (Sset D).filter (e ∣ ·), lam D d / (d : ℝ) =
      (ArithmeticFunction.moebius e : ℝ) / (Gval D * (Nat.totient e : ℝ)) := by
  have he_mem := he
  simp only [Sset, mem_filter, mem_Icc] at he_mem
  have h1 : ∀ d ∈ (Sset D).filter (e ∣ ·),
      lam D d / (d : ℝ) =
        ((ArithmeticFunction.moebius d : ℝ) / Gval D) *
          ∑ k ∈ (Sset D).filter (d ∣ ·), (1 : ℝ) / (Nat.totient k : ℝ) := by
    intro d hd
    have hd1 : (d : ℝ) ≠ 0 := by
      simp only [Sset, mem_filter, mem_Icc] at hd
      exact_mod_cast (show d ≠ 0 by omega)
    unfold lam
    field_simp
  rw [sum_congr rfl h1]
  -- Swap sum over d and k: e | d | k, k ∈ Sset D!
  have hswap : ∑ d ∈ (Sset D).filter (e ∣ ·),
        ((ArithmeticFunction.moebius d : ℝ) / Gval D) *
          ∑ k ∈ (Sset D).filter (d ∣ ·), (1 : ℝ) / (Nat.totient k : ℝ) =
      (1 / Gval D) * ∑ k ∈ (Sset D).filter (e ∣ ·),
        ((1 : ℝ) / (Nat.totient k : ℝ)) *
          ∑ d ∈ (Sset D).filter (fun d => e ∣ d ∧ d ∣ k), (ArithmeticFunction.moebius d : ℝ) := by
    simp_rw [Finset.mul_sum]
    have hL : ∑ d ∈ (Sset D).filter (e ∣ ·),
          ∑ k ∈ (Sset D).filter (d ∣ ·),
            ((ArithmeticFunction.moebius d : ℝ) / Gval D) * ((1 : ℝ) / (Nat.totient k : ℝ)) =
        ∑ d ∈ Sset D, ∑ k ∈ Sset D,
          if e ∣ d ∧ d ∣ k then ((ArithmeticFunction.moebius d : ℝ) / Gval D) * ((1 : ℝ) / (Nat.totient k : ℝ)) else 0 := by
      rw [Finset.sum_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases hed : e ∣ d
      · rw [if_pos hed, Finset.sum_filter]
        refine sum_congr rfl fun k _ => by simp [hed]
      · rw [if_neg hed]
        symm
        refine Finset.sum_eq_zero fun k _ => by simp [hed]
    have hR : ∑ k ∈ (Sset D).filter (e ∣ ·),
          ∑ d ∈ (Sset D).filter (fun d => e ∣ d ∧ d ∣ k),
            (1 / Gval D) * (((1 : ℝ) / (Nat.totient k : ℝ)) * (ArithmeticFunction.moebius d : ℝ)) =
        ∑ k ∈ Sset D, ∑ d ∈ Sset D,
          if e ∣ d ∧ d ∣ k then ((ArithmeticFunction.moebius d : ℝ) / Gval D) * ((1 : ℝ) / (Nat.totient k : ℝ)) else 0 := by
      rw [Finset.sum_filter]
      refine sum_congr rfl fun k _ => ?_
      by_cases hek : e ∣ k
      · rw [if_pos hek, Finset.sum_filter]
        refine sum_congr rfl fun d _ => by split_ifs <;> ring
      · rw [if_neg hek]
        symm
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [if_neg (fun h => hek (h.1.trans h.2))]
    rw [hL, Finset.sum_comm, ← hR]
  rw [hswap]
  -- Evaluate inner sum for each k ∈ (Sset D).filter (e ∣ ·): equals μ(e) if k = e else 0!
  have hinner : ∀ k ∈ (Sset D).filter (e ∣ ·),
      ((1 : ℝ) / (Nat.totient k : ℝ)) *
        ∑ d ∈ (Sset D).filter (fun d => e ∣ d ∧ d ∣ k), (ArithmeticFunction.moebius d : ℝ) =
      if k = e then (ArithmeticFunction.moebius e : ℝ) / (Nat.totient e : ℝ) else 0 := by
    intro k hk
    have hk_mem := hk
    simp only [Sset, mem_filter, mem_Icc] at hk_mem
    obtain ⟨⟨⟨hk1, hkD⟩, hksf, hkn3⟩, hek⟩ := hk_mem
    obtain ⟨m, rfl⟩ := hek
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk1
    have hcop_em : Nat.Coprime e m := (Nat.squarefree_mul_iff.mp hksf).1
    have hfilt_eq : (Sset D).filter (fun d => e ∣ d ∧ d ∣ e * m) = m.divisors.image (fun t => e * t) := by
      ext d
      simp only [Sset, mem_filter, mem_Icc, mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, hdem⟩
        have htm : t ∣ m := (mul_dvd_mul_iff_left (by omega : e ≠ 0)).mp hdem
        exact ⟨t, ⟨htm, by omega⟩, rfl⟩
      · rintro ⟨t, ⟨htm, _⟩, rfl⟩
        have ht1 : 1 ≤ t := Nat.pos_of_dvd_of_pos htm hm1
        have het_dvd : e * t ∣ e * m := mul_dvd_mul_left e htm
        refine ⟨⟨⟨Nat.mul_pos he_mem.1.1 ht1, (Nat.le_of_dvd hk1 het_dvd).trans hkD⟩,
          hksf.squarefree_of_dvd het_dvd, fun h3 => hkn3 (h3.trans het_dvd)⟩,
          dvd_mul_right e t, het_dvd⟩
    rw [hfilt_eq, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left he_mem.1.1 h)]
    have hmu_split : ∑ t ∈ m.divisors, (ArithmeticFunction.moebius (e * t) : ℝ) =
        (ArithmeticFunction.moebius e : ℝ) * ∑ t ∈ m.divisors, (ArithmeticFunction.moebius t : ℝ) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have hcop_et : Nat.Coprime e t := hcop_em.coprime_dvd_right (Nat.dvd_of_mem_divisors ht)
      have := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_et
      exact_mod_cast this
    rw [hmu_split, sum_moebius_divisors_eq m hm1]
    have hiff : e * m = e ↔ m = 1 := by
      constructor
      · intro h; exact Nat.eq_of_mul_eq_mul_left he_mem.1.1 (by simpa using h)
      · rintro rfl; simp
    simp only [hiff]
    split_ifs with h1
    · rw [h1]; ring
    · ring
  rw [sum_congr rfl hinner, Finset.sum_ite_eq' _ _ _]
  have he_in : e ∈ (Sset D).filter (e ∣ ·) := mem_filter.mpr ⟨he, dvd_rfl⟩
  rw [if_pos he_in]; ring

private theorem selberg_main_quad {D : ℕ} (hD : 1 ≤ D) :
    ∑ d1 ∈ Sset D, ∑ d2 ∈ Sset D, lam D d1 * lam D d2 / (Nat.lcm d1 d2 : ℝ) = 1 / Gval D := by
  have hlcm : ∀ d1 ∈ Sset D, ∀ d2 ∈ Sset D,
      lam D d1 * lam D d2 / (Nat.lcm d1 d2 : ℝ) =
        ∑ e ∈ Sset D, if e ∣ d1 ∧ e ∣ d2 then
          (Nat.totient e : ℝ) * (lam D d1 / (d1 : ℝ)) * (lam D d2 / (d2 : ℝ)) else 0 := by
    intro d1 hd1 d2 hd2
    have h1 : 1 ≤ d1 := by simp only [Sset, mem_filter, mem_Icc] at hd1; omega
    have h2 : 1 ≤ d2 := by simp only [Sset, mem_filter, mem_Icc] at hd2; omega
    have hg0 : 0 < Nat.gcd d1 d2 := Nat.gcd_pos_of_pos_left d2 h1
    have hmul : (Nat.gcd d1 d2 : ℝ) * (Nat.lcm d1 d2 : ℝ) = (d1 : ℝ) * (d2 : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d1 d2
    have hlcm_ne : (Nat.lcm d1 d2 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.lcm_ne_zero (by omega) (by omega))
    have hd1_ne : (d1 : ℝ) ≠ 0 := by exact_mod_cast (show d1 ≠ 0 by omega)
    have hd2_ne : (d2 : ℝ) ≠ 0 := by exact_mod_cast (show d2 ≠ 0 by omega)
    have hdiv_eq : lam D d1 * lam D d2 / (Nat.lcm d1 d2 : ℝ) =
        (Nat.gcd d1 d2 : ℝ) * (lam D d1 / (d1 : ℝ)) * (lam D d2 / (d2 : ℝ)) := by
      have : (Nat.gcd d1 d2 : ℝ) / ((d1 : ℝ) * (d2 : ℝ)) = 1 / (Nat.lcm d1 d2 : ℝ) := by
        rw [div_eq_div_iff (mul_ne_zero hd1_ne hd2_ne) hlcm_ne, one_mul, hmul]
      calc lam D d1 * lam D d2 / (Nat.lcm d1 d2 : ℝ)
          = lam D d1 * lam D d2 * (1 / (Nat.lcm d1 d2 : ℝ)) := by ring
        _ = lam D d1 * lam D d2 * ((Nat.gcd d1 d2 : ℝ) / ((d1 : ℝ) * (d2 : ℝ))) := by rw [← this]
        _ = _ := by ring
    rw [hdiv_eq]
    have htot : (Nat.gcd d1 d2 : ℝ) = ∑ e ∈ (Nat.gcd d1 d2).divisors, (Nat.totient e : ℝ) := by
      exact_mod_cast (Nat.sum_totient (Nat.gcd d1 d2)).symm
    rw [htot, Finset.sum_mul, Finset.sum_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext e
    simp only [Nat.mem_divisors, Sset, mem_filter, mem_Icc]
    have hd1m := hd1; simp only [Sset, mem_filter, mem_Icc] at hd1m
    constructor
    · rintro ⟨he_gcd, _⟩
      have he1 : e ∣ d1 := he_gcd.trans (Nat.gcd_dvd_left d1 d2)
      have he2 : e ∣ d2 := he_gcd.trans (Nat.gcd_dvd_right d1 d2)
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos he1 h1, (Nat.le_of_dvd h1 he1).trans hd1m.1.2⟩,
        hd1m.2.1.squarefree_of_dvd he1, fun h3 => hd1m.2.2 (h3.trans he1)⟩, he1, he2⟩
    · rintro ⟨_, he1, he2⟩
      exact ⟨Nat.dvd_gcd he1 he2, hg0.ne'⟩
  calc ∑ d1 ∈ Sset D, ∑ d2 ∈ Sset D, lam D d1 * lam D d2 / (Nat.lcm d1 d2 : ℝ)
      = ∑ d1 ∈ Sset D, ∑ d2 ∈ Sset D, ∑ e ∈ Sset D,
          if e ∣ d1 ∧ e ∣ d2 then
            (Nat.totient e : ℝ) * (lam D d1 / (d1 : ℝ)) * (lam D d2 / (d2 : ℝ)) else 0 :=
        sum_congr rfl fun d1 hd1 => sum_congr rfl fun d2 hd2 => hlcm d1 hd1 d2 hd2
    _ = ∑ e ∈ Sset D, ∑ d1 ∈ Sset D, ∑ d2 ∈ Sset D,
          (if e ∣ d1 ∧ e ∣ d2 then
            (Nat.totient e : ℝ) * (lam D d1 / (d1 : ℝ)) * (lam D d2 / (d2 : ℝ)) else 0) := by
        have hstep1 : (∑ d1 ∈ Sset D, ∑ d2 ∈ Sset D, ∑ e ∈ Sset D,
              if e ∣ d1 ∧ e ∣ d2 then
                (Nat.totient e : ℝ) * (lam D d1 / (d1 : ℝ)) * (lam D d2 / (d2 : ℝ)) else 0) =
            ∑ d1 ∈ Sset D, ∑ e ∈ Sset D, ∑ d2 ∈ Sset D,
              if e ∣ d1 ∧ e ∣ d2 then
                (Nat.totient e : ℝ) * (lam D d1 / (d1 : ℝ)) * (lam D d2 / (d2 : ℝ)) else 0 :=
          sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hstep1, Finset.sum_comm]
    _ = ∑ e ∈ Sset D, (Nat.totient e : ℝ) *
          (∑ d ∈ (Sset D).filter (e ∣ ·), lam D d / (d : ℝ)) ^ 2 := by
        refine sum_congr rfl fun e _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_filter]
        refine sum_congr rfl fun d1 _ => ?_
        by_cases he1 : e ∣ d1
        · rw [if_pos he1, Finset.mul_sum, Finset.sum_filter]
          refine sum_congr rfl fun d2 _ => by split_ifs <;> simp_all <;> ring
        · rw [if_neg he1]
          exact Finset.sum_eq_zero fun d2 _ => if_neg (fun h => he1 h.1)
    _ = ∑ e ∈ Sset D, (Nat.totient e : ℝ) *
          ((ArithmeticFunction.moebius e : ℝ) / (Gval D * (Nat.totient e : ℝ))) ^ 2 := by
        refine sum_congr rfl fun e he => by rw [selberg_dual_sum hD he]
    _ = (1 / Gval D ^ 2) * ∑ e ∈ Sset D, (1 : ℝ) / (Nat.totient e : ℝ) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun e he => ?_
        have he_mem := he; simp only [Sset, mem_filter, mem_Icc] at he_mem
        have hmu_sq : (ArithmeticFunction.moebius e : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree he_mem.2.1]
          push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hphi_ne : (Nat.totient e : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.totient_pos.mpr he_mem.1.1).ne'
        have hG_ne : Gval D ≠ 0 := (Gval_pos hD).ne'
        rw [div_pow, hmu_sq]; field_simp
    _ = 1 / Gval D := by
        change (1 / Gval D ^ 2) * Gval D = 1 / Gval D
        have hG_ne : Gval D ≠ 0 := (Gval_pos hD).ne'
        field_simp

private theorem sum_inv_primeFactors_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (B : ℕ) :
    ∑ n ∈ (Icc 1 B).filter (fun n => n.primeFactors = s), (1 : ℝ) / (n : ℝ) ≤
      ∏ p ∈ s, (1 / ((p : ℝ) - 1)) := by
  induction s using Finset.induction_on generalizing B with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Icc 1 B).filter (fun n => n.primeFactors = ∅) ⊆ {1} := by
      intro n hn
      simp only [mem_filter, mem_Icc, mem_singleton] at hn ⊢
      by_contra hne
      have hmin := Nat.minFac_prime hne
      have hmem : n.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hmin, Nat.minFac_dvd n, by omega⟩
      rw [hn.2] at hmem
      exact Finset.notMem_empty _ hmem
    calc ∑ n ∈ (Icc 1 B).filter (fun n => n.primeFactors = ∅), (1 : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert p t hpt ih =>
    have hp : p.Prime := hs p (mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hpt]
    -- Every n in LHS factors uniquely as p^k * m with k ∈ Icc 1 B, m ∈ (Icc 1 B).filter (primeFactors = t)
    let Tset := (Icc 1 B).filter (fun m => m.primeFactors = t)
    have hgeom : ∑ k ∈ Icc 1 B, (1 : ℝ) / ((p : ℝ) ^ k) ≤ 1 / ((p : ℝ) - 1) := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have h1 : ∀ k : ℕ, ∑ j ∈ Icc 1 k, (1 : ℝ) / ((p : ℝ) ^ j) =
          (1 - (1 / (p : ℝ)) ^ k) / ((p : ℝ) - 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_Icc_succ_top (by omega), ihk]
          have hne1 : (p : ℝ) ≠ 0 := by linarith
          have hne2 : (p : ℝ) - 1 ≠ 0 := by linarith
          rw [pow_succ, pow_succ, one_div_pow]
          field_simp [hne1, hne2]
          ring
      rw [h1 B]
      have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      rw [div_le_div_iff_of_pos_right hpos]
      have : 0 ≤ (1 / (p : ℝ)) ^ B := by positivity
      linarith
    have hsub : (Icc 1 B).filter (fun n => n.primeFactors = insert p t) ⊆
        ((Icc 1 B) ×ˢ Tset).image (fun km => p ^ km.1 * km.2) := by
      intro n hn
      simp only [mem_filter, mem_Icc, mem_image, mem_product, Tset] at hn ⊢
      obtain ⟨⟨hn1, hnB⟩, hpf⟩ := hn
      set k := n.factorization p
      have hk1 : 1 ≤ k := by
        have hmem : p ∈ n.primeFactors := by rw [hpf]; exact mem_insert_self p t
        have hsupp : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsupp)
      have hkB : k ≤ B := by
        have hpk : p ^ k ≤ n := Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p)
        have hlt : k < 2 ^ k := Nat.lt_two_pow_self
        have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        omega
      set m := n / p ^ k
      have hm_mul : p ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm_mul; omega
      have hmB : m ≤ B := (Nat.div_le_self n (p ^ k)).trans hnB
      have hnp : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
      have hmpf : m.primeFactors = t := by
        ext q
        constructor
        · intro hq
          have hqm := Nat.mem_primeFactors.mp hq
          have hqn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
            ⟨hqm.1, hqm.2.1.trans ⟨p ^ k, by rw [mul_comm, hm_mul]⟩, by omega⟩
          rw [hpf, mem_insert] at hqn
          rcases hqn with rfl | hqt
          · exact absurd hqm.2.1 hnp
          · exact hqt
        · intro hqt
          have hq_prime : q.Prime := ht q hqt
          have hqp : q ≠ p := fun h => hpt (h ▸ hqt)
          have hqn : q ∈ n.primeFactors := by rw [hpf]; exact mem_insert_of_mem hqt
          have hq_dvd : q ∣ p ^ k * m := by rw [hm_mul]; exact (Nat.mem_primeFactors.mp hqn).2.1
          have hcop : Nat.Coprime q (p ^ k) :=
            ((Nat.coprime_primes hq_prime hp).mpr hqp).pow_right k
          exact Nat.mem_primeFactors.mpr ⟨hq_prime, hcop.dvd_of_dvd_mul_left hq_dvd, by omega⟩
      exact ⟨(k, m), ⟨⟨hk1, hkB⟩, ⟨hm1, hmB⟩, hmpf⟩, hm_mul⟩
    have hinj : ∀ x ∈ (Icc 1 B) ×ˢ Tset, ∀ y ∈ (Icc 1 B) ×ˢ Tset,
        p ^ x.1 * x.2 = p ^ y.1 * y.2 → x = y := by
      intro x hx y hy heq
      simp only [mem_product, mem_Icc, Tset, mem_filter] at hx hy
      have hx_ne : x.2 ≠ 0 := by omega
      have hy_ne : y.2 ≠ 0 := by omega
      have hnpx : ¬ p ∣ x.2 := fun h => hpt (by rw [← hx.2.2]; exact Nat.mem_primeFactors.mpr ⟨hp, h, hx_ne⟩)
      have hnpy : ¬ p ∣ y.2 := fun h => hpt (by rw [← hy.2.2]; exact Nat.mem_primeFactors.mpr ⟨hp, h, hy_ne⟩)
      have hfx : (p ^ x.1 * x.2).factorization p = x.1 := by
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hx_ne, Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hnpx, add_zero]
      have hfy : (p ^ y.1 * y.2).factorization p = y.1 := by
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hy_ne, Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hnpy, add_zero]
      have h1 : x.1 = y.1 := by rw [← hfx, heq, hfy]
      have h2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos x.1) (by rw [← h1] at heq; exact heq)
      exact Prod.ext h1 h2
    calc ∑ n ∈ (Icc 1 B).filter (fun n => n.primeFactors = insert p t), (1 : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ ((Icc 1 B) ×ˢ Tset).image (fun km : ℕ × ℕ => p ^ km.1 * km.2), (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ km ∈ (Icc 1 B) ×ˢ Tset, (1 : ℝ) / ((p ^ km.1 * km.2 : ℕ) : ℝ) :=
          Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) hinj
      _ = (∑ k ∈ Icc 1 B, (1 : ℝ) / ((p : ℝ) ^ k)) * ∑ m ∈ Tset, (1 : ℝ) / (m : ℝ) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
          refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
          push_cast; ring
      _ ≤ (1 / ((p : ℝ) - 1)) * ∏ q ∈ t, (1 / ((q : ℝ) - 1)) :=
          mul_le_mul hgeom (ih ht B) (Finset.sum_nonneg fun _ _ => by positivity)
            (by have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
                have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
                positivity)

private theorem Gval_ge_harmonic (D : ℕ) :
    ∑ n ∈ (Icc 1 D).filter (fun n => ¬ 3 ∣ n), (1 : ℝ) / (n : ℝ) ≤ Gval D := by
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hmaps : ∀ n ∈ (Icc 1 D).filter (fun n => ¬ 3 ∣ n), rad n ∈ Sset D := by
    intro n hn
    simp only [mem_filter, mem_Icc, Sset] at hn ⊢
    obtain ⟨⟨hn1, hnD⟩, hn3⟩ := hn
    have hrad_dvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hrad1 : 1 ≤ rad n := Nat.pos_of_dvd_of_pos hrad_dvd hn1
    have hrad_sf : Squarefree (rad n) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      have hpf_rad : (rad n).primeFactors = n.primeFactors := Nat.primeFactors_prod_primeFactors n
      have hp_dvd : p ∣ rad n := dvd_trans (dvd_mul_left p p) hp2
      have hp_in : p ∈ n.primeFactors := by
        rw [← hpf_rad]; exact Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩
      have hsplit : rad n = p * ∏ q ∈ n.primeFactors.erase p, q :=
        (Finset.mul_prod_erase n.primeFactors id hp_in).symm
      rw [hsplit] at hp2
      have hp_er : p ∣ ∏ q ∈ n.primeFactors.erase p, q := (mul_dvd_mul_iff_left hp.ne_zero).mp hp2
      have ⟨q, hq_er, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hp_er
      have hq_prime : q.Prime := (Nat.mem_primeFactors.mp (mem_of_mem_erase hq_er)).1
      have heq : p = q := ((hq_prime.dvd_iff_eq hp.ne_one).mp hpq).symm
      exact (mem_erase.mp hq_er).1 heq.symm
    exact ⟨⟨hrad1, (Nat.le_of_dvd hn1 hrad_dvd).trans hnD⟩, hrad_sf, fun h3 => hn3 (h3.trans hrad_dvd)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold Gval
  refine Finset.sum_le_sum fun d hd => ?_
  have hd_mem := hd; simp only [Sset, mem_filter, mem_Icc] at hd_mem
  have hsub : ((Icc 1 D).filter (fun n => ¬ 3 ∣ n)).filter (fun n => rad n = d) ⊆
      (Icc 1 D).filter (fun n => n.primeFactors = d.primeFactors) := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    refine ⟨hn.1.1, ?_⟩
    rw [← hn.2]
    exact (Nat.primeFactors_prod_primeFactors n).symm
  have hphi_prod : (1 : ℝ) / (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)) := by
    have hphi : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) := by
      have h1 := Nat.totient_mul_prod_primeFactors d
      -- For squarefree d, d = prod p, so d.totient * prod p = d * prod (p - 1) => d.totient = prod (p - 1)!
      rw [Nat.prod_primeFactors_of_squarefree hd_mem.2.1] at h1
      exact Nat.eq_of_mul_eq_mul_right hd_mem.1.1 (by simpa [mul_comm] using h1)
    rw [hphi, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_le
    rw [Nat.cast_sub hp1, one_div]; push_cast; rfl
  rw [hphi_prod]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (sum_inv_primeFactors_le d.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1) D)

private theorem harmonic_coprime3_lower {M : ℕ} (hM : 3 ≤ M) :
    (617 / 280 : ℝ) + Real.log ((3 * M + 1 : ℝ) / 10) - (1 / 3 : ℝ) * Real.log ((M : ℝ) / 3) ≤
      ∑ n ∈ (Icc 1 (3 * M)).filter (fun n => ¬ 3 ∣ n), (1 : ℝ) / (n : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm3 : m < 3
    · have hm : m = 2 := by omega
      subst hm
      have hlog1 : Real.log ((3 * (2 + 1 : ℕ) + 1 : ℝ) / 10) = 0 := by norm_num
      have hlog2 : Real.log (((2 + 1 : ℕ) : ℝ) / 3) = 0 := by norm_num
      rw [hlog1, hlog2]
      have hset : (Icc 1 (3 * (2 + 1))).filter (fun n => ¬ 3 ∣ n) = {1, 2, 4, 5, 7, 8} := by decide
      rw [hset]
      simp
      norm_num
    · push_neg at hm3
      have hih := ih hm3
      have hsplit : (Icc 1 (3 * (m + 1))).filter (fun n => ¬ 3 ∣ n) =
          insert (3 * m + 2) (insert (3 * m + 1) ((Icc 1 (3 * m)).filter (fun n => ¬ 3 ∣ n))) := by
        ext n
        simp only [mem_filter, mem_Icc, mem_insert]
        omega
      rw [hsplit, Finset.sum_insert, Finset.sum_insert]
      · have hstep : Real.log ((3 * (m + 1 : ℕ) + 1 : ℝ) / 10) - Real.log ((3 * m + 1 : ℝ) / 10) -
            (1 / 3 : ℝ) * (Real.log (((m + 1 : ℕ) : ℝ) / 3) - Real.log ((m : ℝ) / 3)) ≤
            (1 : ℝ) / (3 * m + 1 : ℕ) + (1 : ℝ) / (3 * m + 2 : ℕ) := by
          have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
          have h1 : Real.log (((3 * m + 2 : ℝ)) / (3 * m + 1)) ≤ 1 / (3 * m + 1) := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (3 * m + 2) / (3 * m + 1) by positivity)
            have hsub : (3 * (m : ℝ) + 2) / (3 * m + 1) - 1 = 1 / (3 * m + 1) := by field_simp; ring
            linarith
          have h2 : Real.log (((3 * m + 3 : ℝ)) / (3 * m + 2)) ≤ 1 / (3 * m + 2) := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (3 * m + 3) / (3 * m + 2) by positivity)
            have hsub : (3 * (m : ℝ) + 3) / (3 * m + 2) - 1 = 1 / (3 * m + 2) := by field_simp; ring
            linarith
          have h3 : Real.log (((3 * m + 4 : ℝ)) / (3 * m + 3)) ≤ 1 / (3 * m + 3) := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (3 * m + 4) / (3 * m + 3) by positivity)
            have hsub : (3 * (m : ℝ) + 4) / (3 * m + 3) - 1 = 1 / (3 * m + 3) := by field_simp; ring
            linarith
          have h4 : 1 / ((m : ℝ) + 1) ≤ Real.log (((m : ℝ) + 1) / m) := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / (m + 1) by positivity)
            rw [Real.log_div hmpos.ne' (by linarith)] at this
            rw [Real.log_div (by linarith) hmpos.ne']
            have hsub : (m : ℝ) / (m + 1) - 1 = -(1 / (m + 1)) := by field_simp; ring
            linarith
          rw [Real.log_div (by positivity) (by positivity)] at h1 h2 h3
          rw [Real.log_div (by positivity) (by norm_num), Real.log_div (by positivity) (by norm_num),
            Real.log_div (by positivity) (by norm_num), Real.log_div (by positivity) (by norm_num)]
          rw [Real.log_div (by linarith) hmpos.ne'] at h4
          push_cast
          have h34 : (3 : ℝ) * ((m : ℝ) + 1) + 1 = 3 * (m : ℝ) + 4 := by ring
          rw [h34]
          have h33 : (1 : ℝ) / (3 * (m : ℝ) + 3) = (1 / 3 : ℝ) * (1 / ((m : ℝ) + 1)) := by field_simp
          linarith
        linarith
      · simp only [mem_filter, mem_Icc]; omega
      · simp only [mem_insert, mem_filter, mem_Icc]; omega

private theorem Gval_3pow52_lower : (387 / 10 : ℝ) ≤ Gval (3 ^ 52) := by
  have h1 := Gval_ge_harmonic (3 ^ 52)
  have h2 := harmonic_coprime3_lower (M := 3 ^ 51) (by norm_num)
  rw [show 3 * 3 ^ 51 = 3 ^ 52 by ring] at h2
  have hlog1 : Real.log ((3 : ℝ) ^ 52) - Real.log 10 ≤ Real.log ((3 * ((3 ^ 51 : ℕ) : ℝ) + 1) / 10) := by
    rw [Real.log_div (by positivity) (by norm_num)]
    have hle : Real.log ((3 : ℝ) ^ 52) ≤ Real.log (3 * ((3 ^ 51 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by push_cast; linarith [show (3 : ℝ) * (3 : ℝ) ^ 51 = (3 : ℝ) ^ 52 by ring])
    linarith
  have hlog2 : Real.log (((3 ^ 51 : ℕ) : ℝ) / 3) = 50 * Real.log 3 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_div (by positivity) (by norm_num), Real.log_pow]
    push_cast; ring
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog52 : Real.log ((3 : ℝ) ^ 52) = 52 * Real.log 3 := by rw [Real.log_pow]; norm_num
  rw [hlog2] at h2
  rw [hlog52, hlog10] at hlog1
  linarith [h1, h2, hlog1, log2_bounds.2, log3_bounds.1, log5_bounds.2]

private theorem harmonic_upper (D : ℕ) (hD : 1 ≤ D) :
    ∑ n ∈ Icc 1 D, (1 : ℝ) / (n : ℝ) ≤ Real.log (D : ℝ) + 1 := by
  induction D with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have hih := ih hm
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      have hstep : 1 / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / (m + 1) by positivity)
        rw [Real.log_div hmpos.ne' (by linarith)] at this
        have hsub : (m : ℝ) / (m + 1) - 1 = -(1 / (m + 1)) := by field_simp; ring
        linarith
      push_cast; linarith

private theorem sum_inv_lcm_le {D : ℕ} (hD : 1 ≤ D) :
    ∑ d1 ∈ Sset D, ∑ d2 ∈ Sset D, (1 : ℝ) / (Nat.lcm d1 d2 : ℝ) ≤ (Real.log (D : ℝ) + 1) ^ 3 := by
  -- Inject (d1, d2) -> (gcd, d1/gcd, d2/gcd) in (Icc 1 D)^3, where lcm(d1, d2) = g * a * b!
  let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun p => (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
  have hmaps : ∀ p ∈ Sset D ×ˢ Sset D, f p ∈ Icc 1 D ×ˢ (Icc 1 D ×ˢ Icc 1 D) := by
    intro p hp
    simp only [mem_product, Sset, mem_filter, mem_Icc, f] at hp ⊢
    obtain ⟨⟨⟨h11, h1D⟩, _⟩, ⟨⟨h21, h2D⟩, _⟩⟩ := hp
    have hg1 : 1 ≤ Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 h11
    have hgD : Nat.gcd p.1 p.2 ≤ D := (Nat.gcd_le_left p.2 h11).trans h1D
    have ha1 : 1 ≤ p.1 / Nat.gcd p.1 p.2 := Nat.div_pos (Nat.gcd_le_left p.2 h11) hg1
    have haD : p.1 / Nat.gcd p.1 p.2 ≤ D := (Nat.div_le_self _ _).trans h1D
    have hb1 : 1 ≤ p.2 / Nat.gcd p.1 p.2 := Nat.div_pos (Nat.gcd_le_right p.1 h21) hg1
    have hbD : p.2 / Nat.gcd p.1 p.2 ≤ D := (Nat.div_le_self _ _).trans h2D
    exact ⟨⟨hg1, hgD⟩, ⟨ha1, haD⟩, ⟨hb1, hbD⟩⟩
  have hinj : ∀ p1 ∈ Sset D ×ˢ Sset D, ∀ p2 ∈ Sset D ×ˢ Sset D, f p1 = f p2 → p1 = p2 := by
    intro p1 _ p2 _ heq
    dsimp [f] at heq
    have hg : Nat.gcd p1.1 p1.2 = Nat.gcd p2.1 p2.2 := congrArg Prod.fst heq
    have ha : p1.1 / Nat.gcd p1.1 p1.2 = p2.1 / Nat.gcd p2.1 p2.2 := congrArg (fun x => x.2.1) heq
    have hb : p1.2 / Nat.gcd p1.1 p1.2 = p2.2 / Nat.gcd p2.1 p2.2 := congrArg (fun x => x.2.2) heq
    have h1 : p1.1 = p2.1 := by
      calc p1.1 = Nat.gcd p1.1 p1.2 * (p1.1 / Nat.gcd p1.1 p1.2) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
        _ = Nat.gcd p2.1 p2.2 * (p2.1 / Nat.gcd p2.1 p2.2) := by rw [ha, hg]
        _ = p2.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h2 : p1.2 = p2.2 := by
      calc p1.2 = Nat.gcd p1.1 p1.2 * (p1.2 / Nat.gcd p1.1 p1.2) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
        _ = Nat.gcd p2.1 p2.2 * (p2.2 / Nat.gcd p2.1 p2.2) := by rw [hb, hg]
        _ = p2.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    exact Prod.ext h1 h2
  have hlcm_eq : ∀ p ∈ Sset D ×ˢ Sset D,
      Nat.lcm p.1 p.2 = (f p).1 * (f p).2.1 * (f p).2.2 := by
    intro p hp
    simp only [mem_product, Sset, mem_filter, mem_Icc] at hp
    have hg0 : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 hp.1.1.1
    apply Nat.eq_of_mul_eq_mul_left hg0
    calc Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 = p.1 * p.2 := Nat.gcd_mul_lcm p.1 p.2
      _ = (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2)) * (Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2)) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
      _ = Nat.gcd p.1 p.2 * ((f p).1 * (f p).2.1 * (f p).2.2) := by dsimp [f]; ring
  calc ∑ d1 ∈ Sset D, ∑ d2 ∈ Sset D, (1 : ℝ) / (Nat.lcm d1 d2 : ℝ)
      = ∑ p ∈ Sset D ×ˢ Sset D, (1 : ℝ) / (((f p).1 * (f p).2.1 * (f p).2.2 : ℕ) : ℝ) := by
        rw [← Finset.sum_product']
        refine sum_congr rfl fun p hp => by rw [hlcm_eq p hp]
    _ = ∑ t ∈ (Sset D ×ˢ Sset D).image f, (1 : ℝ) / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) :=
        (Finset.sum_image (f := fun t : ℕ × ℕ × ℕ => (1 : ℝ) / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)) hinj).symm
    _ ≤ ∑ t ∈ Icc 1 D ×ˢ (Icc 1 D ×ˢ Icc 1 D), (1 : ℝ) / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
    _ = (∑ n ∈ Icc 1 D, (1 : ℝ) / (n : ℝ)) ^ 3 := by
        rw [Finset.sum_product, pow_three]
        simp_rw [Finset.sum_product]
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
        refine sum_congr rfl fun g _ => sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun b _ => ?_
        push_cast; ring
    _ ≤ (Real.log (D : ℝ) + 1) ^ 3 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (harmonic_upper D hD) 3

/-- Selberg sieve + Fourier moment bound on primes `D < p < N` for `w ≥ 1120`. -/
private theorem prime_exp_moment_bound {number width : ℕ} (hw : 1120 ≤ width)
    (hlo : 3 ^ (width - 1) ≤ number) (hhi : number ≤ 3 ^ width) :
    let D := 3 ^ 52
    let u : ℝ := 12 / 11
    ∑ p ∈ (range number).filter (fun p => p.Prime ∧ D < p), u ^ (Nat.digits 3 p).sum ≤
      (181 / 10000 : ℝ) * (number : ℝ) * ((1 + u + u ^ 2) / 3) ^ width := by
  intro D u
  have hD1 : 1 ≤ D := Nat.one_le_pow 52 3 (by decide)
  set L0 := width - 9
  have hL0 : 1111 ≤ L0 := by dsimp [L0]; omega
  set L := L0 - 1
  have hL : 1110 ≤ L := by dsimp [L]; omega
  have hL_succ : L + 1 = L0 := by dsimp [L]; omega
  have hw_eq : width = 9 + L0 := by dsimp [L0]; omega
  set B := 3 ^ L0
  set Mtop := (number + B - 1) / B
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hN_le_N' : number ≤ Mtop * 3 ^ L0 := by
    change number ≤ Mtop * B
    have hdiv := Nat.div_add_mod (number + B - 1) B
    have hmod := Nat.mod_lt (number + B - 1) hB_pos
    have h1 : B * Mtop = Mtop * B := mul_comm B Mtop
    dsimp [Mtop] at h1 ⊢
    omega
  have hMtop_le : Mtop ≤ 3 ^ 9 := by
    dsimp [Mtop]
    have h3w : 3 ^ width = 19683 * B := by
      dsimp [B]; rw [hw_eq, pow_add]; norm_num
    rw [Nat.div_le_iff_le_mul_add_pred hB_pos]
    omega
  have hN'_le : ((Mtop * 3 ^ L0 : ℕ) : ℝ) ≤ (1 + (1 : ℝ) / 3 ^ 8) * (number : ℝ) := by
    have h1 : Mtop * 3 ^ L0 < number + 3 ^ L0 := by
      change Mtop * B < number + B
      have hdm : Mtop * B ≤ number + B - 1 := Nat.div_mul_le_self (number + B - 1) B
      omega
    have h2 : 3 ^ 8 * 3 ^ L0 = 3 ^ (width - 1) := by
      rw [← pow_add]; congr 1; dsimp [L0]; omega
    have h3 : (3 : ℝ) ^ L0 ≤ (number : ℝ) / 3 ^ 8 := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (by rw [mul_comm, h2]; exact hlo)
    have h1R : ((Mtop * 3 ^ L0 : ℕ) : ℝ) ≤ (number : ℝ) + (3 : ℝ) ^ L0 := by exact_mod_cast h1.le
    linarith
  -- Step 1: Selberg sieve majorant on primes D < p < Mtop * 3^L0!
  have hsieve_pt : ∀ p ∈ (range number).filter (fun p => p.Prime ∧ D < p),
      ¬ 3 ∣ p ∧ (∑ d ∈ (Sset D).filter (· ∣ p), lam D d) ^ 2 = 1 := by
    intro p hp
    simp only [mem_filter, mem_range] at hp
    obtain ⟨_, hp_prime, hpD⟩ := hp
    have h3p : ¬ 3 ∣ p := by
      intro h3
      have hpeq : p = 3 := (hp_prime.dvd_iff_eq (by decide : 3 ≠ 1)).mp h3
      have : 3 ≤ D := by dsimp [D]; norm_num
      omega
    have hfilt : (Sset D).filter (· ∣ p) = {1} := by
      ext d
      simp only [Sset, mem_filter, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨⟨⟨hd1, hdD⟩, _⟩, hdp⟩
        rcases hp_prime.eq_one_or_self_of_dvd d hdp with rfl | rfl
        · rfl
        · omega
      · rintro rfl
        exact ⟨⟨⟨le_rfl, hD1⟩, squarefree_one, by decide⟩, one_dvd p⟩
    rw [hfilt, Finset.sum_singleton, lam_one hD1, one_pow]
    exact ⟨h3p, rfl⟩
  have hsieve_le :
      ∑ p ∈ (range number).filter (fun p => p.Prime ∧ D < p), u ^ (Nat.digits 3 p).sum ≤
      ∑ m ∈ (range (Mtop * 3 ^ L0)).filter (fun m => ¬ 3 ∣ m),
        u ^ (Nat.digits 3 m).sum * (∑ d ∈ (Sset D).filter (· ∣ m), lam D d) ^ 2 := by
    have hsub : (range number).filter (fun p => p.Prime ∧ D < p) ⊆
        (range (Mtop * 3 ^ L0)).filter (fun m => ¬ 3 ∣ m) := by
      intro p hp
      have h3p := (hsieve_pt p hp).1
      simp only [mem_filter, mem_range] at hp ⊢
      exact ⟨lt_of_lt_of_le hp.1 hN_le_N', h3p⟩
    calc ∑ p ∈ (range number).filter (fun p => p.Prime ∧ D < p), u ^ (Nat.digits 3 p).sum
        = ∑ p ∈ (range number).filter (fun p => p.Prime ∧ D < p),
            u ^ (Nat.digits 3 p).sum * (∑ d ∈ (Sset D).filter (· ∣ p), lam D d) ^ 2 := by
          refine sum_congr rfl fun p hp => by rw [(hsieve_pt p hp).2, mul_one]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [u]; positivity)
  -- Step 2: Expand the Selberg square and sum over blocks a ∈ range Mtop!
  let W : ℕ → ℝ := fun q =>
    ∑ m ∈ (range (Mtop * 3 ^ L0)).filter (fun m => ¬ 3 ∣ m ∧ q ∣ m), u ^ (Nat.digits 3 m).sum
  have hexpand :
      ∑ m ∈ (range (Mtop * 3 ^ L0)).filter (fun m => ¬ 3 ∣ m),
        u ^ (Nat.digits 3 m).sum * (∑ d ∈ (Sset D).filter (· ∣ m), lam D d) ^ 2 =
      ∑ d1 ∈ Sset D, ∑ d2 ∈ Sset D, lam D d1 * lam D d2 * W (Nat.lcm d1 d2) := by
    have hinner : ∀ m ∈ (range (Mtop * 3 ^ L0)).filter (fun m => ¬ 3 ∣ m),
        u ^ (Nat.digits 3 m).sum * (∑ d ∈ (Sset D).filter (· ∣ m), lam D d) ^ 2 =
        ∑ d1 ∈ Sset D, ∑ d2 ∈ Sset D,
          if Nat.lcm d1 d2 ∣ m then lam D d1 * lam D d2 * u ^ (Nat.digits 3 m).sum else 0 := by
      intro m _
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      rw [Finset.sum_filter]
      refine sum_congr rfl fun d1 _ => ?_
      by_cases h1 : d1 ∣ m
      · rw [if_pos h1, Finset.mul_sum, Finset.sum_filter]
        refine sum_congr rfl fun d2 _ => ?_
        have hiff : Nat.lcm d1 d2 ∣ m ↔ d2 ∣ m := by
          rw [Nat.lcm_dvd_iff]; simp [h1]
        simp only [hiff]
        split_ifs <;> ring
      · rw [if_neg h1]
        symm
        refine Finset.sum_eq_zero fun d2 _ => ?_
        rw [if_neg (fun hlcm => h1 ((Nat.dvd_lcm_left d1 d2).trans hlcm))]
    rw [sum_congr rfl hinner, Finset.sum_comm]
    refine sum_congr rfl fun d1 _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun d2 _ => ?_
    dsimp [W]
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    refine sum_congr rfl fun m _ => ?_
    split_ifs <;> simp_all
  -- Step 3: Estimate W(q) using sum_div_q_block on each block a ∈ range Mtop!
  set S_top : ℝ := ∑ a ∈ range Mtop, u ^ (Nat.digits 3 a).sum
  set B_const : ℝ := (u + u ^ 2) * (397 / 121 : ℝ) ^ L * S_top
  set E_fac : ℝ := 3 * (399 / 397 : ℝ) ^ 103 * (7 / 125 : ℝ) ^ 8
  have hW_bound : ∀ q : ℕ, 1 ≤ q → ¬ 3 ∣ q → q ≤ 3 ^ 104 →
      |W q - (1 / (q : ℝ)) * B_const| ≤ (1 / (q : ℝ)) * E_fac * B_const := by
    intro q hq1 h3q hq_le
    -- Decompose range (Mtop * 3^L0) into blocks m = m' + a * 3^L0 for a ∈ range Mtop, m' ∈ range (3^L0)!
    have hW_blocks : W q = ∑ a ∈ range Mtop, u ^ (Nat.digits 3 a).sum *
        (∑ m ∈ range (3 ^ (L + 1)),
          if ¬ 3 ∣ m ∧ q ∣ (m + a * 3 ^ (L + 1)) then u ^ (Nat.digits 3 m).sum else 0) := by
      dsimp [W]
      rw [Finset.sum_filter]
      have hsplit : ∀ k : ℕ,
          ∑ m ∈ range (k * 3 ^ L0), (if ¬ 3 ∣ m ∧ q ∣ m then u ^ (Nat.digits 3 m).sum else 0) =
          ∑ a ∈ range k, u ^ (Nat.digits 3 a).sum *
            (∑ m ∈ range (3 ^ (L + 1)),
              if ¬ 3 ∣ m ∧ q ∣ (m + a * 3 ^ (L + 1)) then u ^ (Nat.digits 3 m).sum else 0) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
          congr 1
          rw [Finset.mul_sum, hL_succ]
          refine sum_congr rfl fun m hm => ?_
          have hm' : m < 3 ^ L0 := mem_range.mp hm
          have h3div : 3 ∣ k * 3 ^ L0 := dvd_mul_of_dvd_right (dvd_pow_self 3 (by dsimp [L0]; omega)) k
          have h3iff : ¬ 3 ∣ (k * 3 ^ L0 + m) ↔ ¬ 3 ∣ m := by
            rw [Nat.dvd_add_right h3div]
          rw [show k * 3 ^ L0 + m = m + k * 3 ^ L0 by omega] at h3iff ⊢
          rw [digits_sum_add_mul_pow k L0 m hm', pow_add]
          simp only [h3iff]
          split_ifs <;> ring
      exact hsplit Mtop
    rw [hW_blocks]
    have hdiff : (∑ a ∈ range Mtop, u ^ (Nat.digits 3 a).sum *
          (∑ m ∈ range (3 ^ (L + 1)),
            if ¬ 3 ∣ m ∧ q ∣ (m + a * 3 ^ (L + 1)) then u ^ (Nat.digits 3 m).sum else 0)) -
        (1 / (q : ℝ)) * B_const =
        ∑ a ∈ range Mtop, u ^ (Nat.digits 3 a).sum *
          ((∑ m ∈ range (3 ^ (L + 1)),
            if ¬ 3 ∣ m ∧ q ∣ (m + a * 3 ^ (L + 1)) then u ^ (Nat.digits 3 m).sum else 0) -
            (1 / (q : ℝ)) * (u + u ^ 2) * (397 / 121 : ℝ) ^ L) := by
      dsimp [B_const, S_top]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun a _ => by ring
    rw [hdiff]
    calc |∑ a ∈ range Mtop, u ^ (Nat.digits 3 a).sum *
            ((∑ m ∈ range (3 ^ (L + 1)),
              if ¬ 3 ∣ m ∧ q ∣ (m + a * 3 ^ (L + 1)) then u ^ (Nat.digits 3 m).sum else 0) -
              (1 / (q : ℝ)) * (u + u ^ 2) * (397 / 121 : ℝ) ^ L)|
        ≤ ∑ a ∈ range Mtop, |u ^ (Nat.digits 3 a).sum *
            ((∑ m ∈ range (3 ^ (L + 1)),
              if ¬ 3 ∣ m ∧ q ∣ (m + a * 3 ^ (L + 1)) then u ^ (Nat.digits 3 m).sum else 0) -
              (1 / (q : ℝ)) * (u + u ^ 2) * (397 / 121 : ℝ) ^ L)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a ∈ range Mtop, u ^ (Nat.digits 3 a).sum *
            |(∑ m ∈ range (3 ^ (L + 1)),
              if ¬ 3 ∣ m ∧ q ∣ (m + a * 3 ^ (L + 1)) then u ^ (Nat.digits 3 m).sum else 0) -
              (1 / (q : ℝ)) * (u + u ^ 2) * (397 / 121 : ℝ) ^ L| := by
          refine sum_congr rfl fun a _ => by
            rw [abs_mul, abs_of_nonneg (by dsimp [u]; positivity)]
      _ ≤ ∑ a ∈ range Mtop, u ^ (Nat.digits 3 a).sum *
            ((u + u ^ 2) * (397 / 121 : ℝ) ^ L * (3 / (q : ℝ)) * (399 / 397 : ℝ) ^ 103 * (7 / 125 : ℝ) ^ 8) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (sum_div_q_block hq1 h3q hq_le hL) (by dsimp [u]; positivity)
      _ = (1 / (q : ℝ)) * E_fac * B_const := by
          rw [← Finset.sum_mul]; dsimp [E_fac, B_const, S_top]; ring
  -- Step 4: Combine main term + error term across all (d1, d2) ∈ Sset D × Sset D!
  have hB_nn : 0 ≤ B_const := by
    dsimp [B_const, S_top, u]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hmain_plus_err :
      ∑ d1 ∈ Sset D, ∑ d2 ∈ Sset D, lam D d1 * lam D d2 * W (Nat.lcm d1 d2) ≤
      (1 / Gval D + E_fac * (Real.log (D : ℝ) + 1) ^ 3) * B_const := by
    have hsplit : ∑ d1 ∈ Sset D, ∑ d2 ∈ Sset D, lam D d1 * lam D d2 * W (Nat.lcm d1 d2) =
        (∑ d1 ∈ Sset D, ∑ d2 ∈ Sset D, lam D d1 * lam D d2 / (Nat.lcm d1 d2 : ℝ)) * B_const +
        ∑ d1 ∈ Sset D, ∑ d2 ∈ Sset D,
          lam D d1 * lam D d2 * (W (Nat.lcm d1 d2) - (1 / (Nat.lcm d1 d2 : ℝ)) * B_const) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun d1 _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun d2 _ => by ring
    rw [hsplit, selberg_main_quad hD1]
    have herr_sum : ∑ d1 ∈ Sset D, ∑ d2 ∈ Sset D,
          lam D d1 * lam D d2 * (W (Nat.lcm d1 d2) - (1 / (Nat.lcm d1 d2 : ℝ)) * B_const) ≤
        E_fac * B_const * ∑ d1 ∈ Sset D, ∑ d2 ∈ Sset D, (1 : ℝ) / (Nat.lcm d1 d2 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d1 hd1 => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d2 hd2 => ?_
      have hd1m := hd1; have hd2m := hd2
      simp only [Sset, mem_filter, mem_Icc] at hd1m hd2m
      have hlcm1 : 1 ≤ Nat.lcm d1 d2 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hlcm_n3 : ¬ 3 ∣ Nat.lcm d1 d2 := by
        intro h3
        have h3mul : 3 ∣ d1 * d2 := h3.trans (Nat.lcm_dvd (dvd_mul_right d1 d2) (dvd_mul_left d2 d1))
        rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h3mul with h | h
        · exact hd1m.2.2 h
        · exact hd2m.2.2 h
      have hlcm_le : Nat.lcm d1 d2 ≤ 3 ^ 104 := by
        calc Nat.lcm d1 d2 ≤ d1 * d2 := Nat.le_of_dvd (Nat.mul_pos hd1m.1.1 hd2m.1.1)
              (Nat.lcm_dvd (dvd_mul_right d1 d2) (dvd_mul_left d2 d1))
          _ ≤ D * D := Nat.mul_le_mul hd1m.1.2 hd2m.1.2
          _ = 3 ^ 104 := by change 3 ^ 52 * 3 ^ 52 = 3 ^ 104; rw [← pow_add]
      have hlam1 : |lam D d1| ≤ 1 := abs_lam_le_one hD1 hd1
      have hlam2 : |lam D d2| ≤ 1 := abs_lam_le_one hD1 hd2
      have hWq := hW_bound (Nat.lcm d1 d2) hlcm1 hlcm_n3 hlcm_le
      calc lam D d1 * lam D d2 * (W (Nat.lcm d1 d2) - (1 / (Nat.lcm d1 d2 : ℝ)) * B_const)
          ≤ |lam D d1 * lam D d2 * (W (Nat.lcm d1 d2) - (1 / (Nat.lcm d1 d2 : ℝ)) * B_const)| :=
            le_abs_self _
        _ = |lam D d1| * |lam D d2| * |W (Nat.lcm d1 d2) - (1 / (Nat.lcm d1 d2 : ℝ)) * B_const| := by
            rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 * ((1 / (Nat.lcm d1 d2 : ℝ)) * E_fac * B_const) := by
            have h12 : |lam D d1| * |lam D d2| ≤ 1 * 1 :=
              mul_le_mul hlam1 hlam2 (abs_nonneg _) (by norm_num)
            exact mul_le_mul h12 hWq (abs_nonneg _) (by norm_num)
        _ = E_fac * B_const * ((1 : ℝ) / (Nat.lcm d1 d2 : ℝ)) := by ring
    have hinv := sum_inv_lcm_le hD1
    have hE_fac_nn : 0 ≤ E_fac :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 103)) (pow_nonneg (by norm_num) 8)
    have hE_nn : 0 ≤ E_fac * B_const := mul_nonneg hE_fac_nn hB_nn
    have hmul_err : E_fac * B_const * ∑ d1 ∈ Sset D, ∑ d2 ∈ Sset D, (1 : ℝ) / (Nat.lcm d1 d2 : ℝ) ≤
        E_fac * B_const * (Real.log (D : ℝ) + 1) ^ 3 :=
      mul_le_mul_of_nonneg_left hinv hE_nn
    linarith [show (1 / Gval D) * B_const + E_fac * B_const * (Real.log (D : ℝ) + 1) ^ 3 =
      (1 / Gval D + E_fac * (Real.log (D : ℝ) + 1) ^ 3) * B_const by ring]
  -- Step 5: Bound B_const via constrained moment on Mtop <= 3^9!
  have hB_le : B_const ≤ ((u + u ^ 2) / (397 / 121 : ℝ)) * (1 + (1 : ℝ) / 3 ^ 8) *
      (number : ℝ) * ((1 + u + u ^ 2) / 3) ^ width := by
    have hS_top : S_top ≤ (Mtop : ℝ) * ((1 + u + u ^ 2) / 3) ^ 9 :=
      sum_u_digits_constrained (by dsimp [u]; norm_num) 9 Mtop hMtop_le
    have h397 : 1 + u + u ^ 2 = 397 / 121 := by dsimp [u]; norm_num
    have hpow_w : (397 / 121 : ℝ) ^ L * ((Mtop : ℝ) * ((1 + u + u ^ 2) / 3) ^ 9) =
        (1 / (397 / 121 : ℝ)) * ((Mtop * 3 ^ L0 : ℕ) : ℝ) * ((1 + u + u ^ 2) / 3) ^ width := by
      rw [h397, hw_eq, pow_add, div_pow (397 / 121 : ℝ) 3 L0, ← hL_succ, pow_succ (397 / 121 : ℝ) L]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h3_ne : (3 : ℝ) ^ (L + 1) ≠ 0 := by positivity
      have h397_ne : (397 / 121 : ℝ) ≠ 0 := by norm_num
      calc (397 / 121 : ℝ) ^ L * ((Mtop : ℝ) * ((397 / 121 : ℝ) / 3) ^ 9)
          = ((397 / 121 : ℝ) ^ L * ((397 / 121 : ℝ) / (397 / 121 : ℝ))) *
              ((Mtop : ℝ) * ((3 : ℝ) ^ (L + 1) / (3 : ℝ) ^ (L + 1))) *
              ((397 / 121 : ℝ) / 3) ^ 9 := by
            rw [div_self h397_ne, div_self h3_ne]; ring
        _ = (1 / (397 / 121 : ℝ)) * ((Mtop : ℝ) * (3 : ℝ) ^ (L + 1)) *
              (((397 / 121 : ℝ) / 3) ^ 9 * ((397 / 121 : ℝ) ^ L * (397 / 121 : ℝ) / (3 : ℝ) ^ (L + 1))) := by ring
    have hB1 : B_const ≤ (u + u ^ 2) * ((397 / 121 : ℝ) ^ L * ((Mtop : ℝ) * ((1 + u + u ^ 2) / 3) ^ 9)) := by
      dsimp [B_const]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_top (by positivity)) (by dsimp [u]; positivity)
    rw [hpow_w] at hB1
    have hfac1 : 0 ≤ (u + u ^ 2) / (397 / 121 : ℝ) := by dsimp [u]; positivity
    have hfac2 : 0 ≤ ((1 + u + u ^ 2) / 3) ^ width := by dsimp [u]; positivity
    calc B_const ≤ ((u + u ^ 2) / (397 / 121 : ℝ)) * ((Mtop * 3 ^ L0 : ℕ) : ℝ) *
            ((1 + u + u ^ 2) / 3) ^ width := by
          linarith [show (u + u ^ 2) * ((1 / (397 / 121 : ℝ)) * ((Mtop * 3 ^ L0 : ℕ) : ℝ) * ((1 + u + u ^ 2) / 3) ^ width) =
            ((u + u ^ 2) / (397 / 121 : ℝ)) * ((Mtop * 3 ^ L0 : ℕ) : ℝ) * ((1 + u + u ^ 2) / 3) ^ width by ring]
      _ ≤ ((u + u ^ 2) / (397 / 121 : ℝ)) * ((1 + (1 : ℝ) / 3 ^ 8) * (number : ℝ)) *
            ((1 + u + u ^ 2) / 3) ^ width :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN'_le hfac1) hfac2
      _ = _ := by ring
  -- Step 6: Numerical constant assembly!
  have hD_real : (D : ℝ) = (3 : ℝ) ^ 52 := by
    change ((3 ^ 52 : ℕ) : ℝ) = (3 : ℝ) ^ 52
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have hlogD_le : Real.log (D : ℝ) + 1 ≤ 582 / 10 := by
    rw [hD_real, Real.log_pow]; push_cast; linarith [log3_bounds.2]
  have hG_inv : 1 / Gval D ≤ 10 / 387 := by
    have hG : (387 / 10 : ℝ) ≤ Gval D := Gval_3pow52_lower
    have h1 : (1 : ℝ) / Gval D ≤ 1 / (387 / 10 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hG
    exact h1.trans (by norm_num)
  have hE_nn : 0 ≤ E_fac :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 103)) (pow_nonneg (by norm_num) 8)
  have hlog_nn : 0 ≤ Real.log (D : ℝ) + 1 := by
    have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    have : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD1R
    linarith
  have hE_bound : E_fac * (Real.log (D : ℝ) + 1) ^ 3 ≤ 1 / 10000 := by
    have hpow3 : (Real.log (D : ℝ) + 1) ^ 3 ≤ (582 / 10 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hlog_nn hlogD_le 3
    have hE_num : E_fac * (582 / 10 : ℝ) ^ 3 ≤ 1 / 10000 := by
      dsimp [E_fac]
      have h103 : (399 / 397 : ℝ) ^ 103 ≤ 168 / 100 := by norm_num
      have h8 : (7 / 125 : ℝ) ^ 8 ≤ 97 / 10 ^ 12 := by norm_num
      have hmul : (399 / 397 : ℝ) ^ 103 * (7 / 125 : ℝ) ^ 8 ≤ (168 / 100 : ℝ) * (97 / 10 ^ 12) :=
        mul_le_mul h103 h8 (by positivity) (by norm_num)
      have hmul2 : 3 * ((399 / 397 : ℝ) ^ 103 * (7 / 125 : ℝ) ^ 8) * (582 / 10 : ℝ) ^ 3 ≤
          3 * ((168 / 100 : ℝ) * (97 / 10 ^ 12)) * (582 / 10 : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num)) (by positivity)
      have hnum : 3 * ((168 / 100 : ℝ) * (97 / 10 ^ 12)) * (582 / 10 : ℝ) ^ 3 ≤ 1 / 10000 := by norm_num
      have hre : 3 * (399 / 397 : ℝ) ^ 103 * (7 / 125 : ℝ) ^ 8 * (582 / 10 : ℝ) ^ 3 =
          3 * ((399 / 397 : ℝ) ^ 103 * (7 / 125 : ℝ) ^ 8) * (582 / 10 : ℝ) ^ 3 := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left hpow3 hE_nn).trans hE_num
  have halpha_num : (10 / 387 + 1 / 10000 : ℝ) * (((u + u ^ 2) / (397 / 121 : ℝ)) * (1 + (1 : ℝ) / 3 ^ 8)) ≤
      181 / 10000 := by
    dsimp [u]; norm_num
  have hfinal_coeff : (1 / Gval D + E_fac * (Real.log (D : ℝ) + 1) ^ 3) *
      (((u + u ^ 2) / (397 / 121 : ℝ)) * (1 + (1 : ℝ) / 3 ^ 8)) ≤ 181 / 10000 := by
    have hnn : 0 ≤ ((u + u ^ 2) / (397 / 121 : ℝ)) * (1 + (1 : ℝ) / 3 ^ 8) := by dsimp [u]; positivity
    exact (mul_le_mul_of_nonneg_right (add_le_add hG_inv hE_bound) hnn).trans halpha_num
  have h1 := hsieve_le.trans (hexpand.le.trans hmain_plus_err)
  have h2 : (1 / Gval D + E_fac * (Real.log (D : ℝ) + 1) ^ 3) * B_const ≤
      (181 / 10000 : ℝ) * (number : ℝ) * ((1 + u + u ^ 2) / 3) ^ width := by
    have hpos1 : 0 ≤ 1 / Gval D + E_fac * (Real.log (D : ℝ) + 1) ^ 3 :=
      add_nonneg (div_nonneg zero_le_one (Gval_pos hD1).le) (mul_nonneg hE_nn (pow_nonneg hlog_nn 3))
    have hpos2 : 0 ≤ (number : ℝ) * ((1 + u + u ^ 2) / 3) ^ width := by dsimp [u]; positivity
    calc (1 / Gval D + E_fac * (Real.log (D : ℝ) + 1) ^ 3) * B_const
        ≤ (1 / Gval D + E_fac * (Real.log (D : ℝ) + 1) ^ 3) *
            (((u + u ^ 2) / (397 / 121 : ℝ)) * (1 + (1 : ℝ) / 3 ^ 8) *
              (number : ℝ) * ((1 + u + u ^ 2) / 3) ^ width) :=
          mul_le_mul_of_nonneg_left hB_le hpos1
      _ = ((1 / Gval D + E_fac * (Real.log (D : ℝ) + 1) ^ 3) *
            (((u + u ^ 2) / (397 / 121 : ℝ)) * (1 + (1 : ℝ) / 3 ^ 8))) *
            ((number : ℝ) * ((1 + u + u ^ 2) / 3) ^ width) := by ring
      _ ≤ (181 / 10000 : ℝ) * ((number : ℝ) * ((1 + u + u ^ 2) / 3) ^ width) :=
          mul_le_mul_of_nonneg_right hfinal_coeff hpos2
      _ = _ := by ring
  exact h1.trans h2

/-! ## Section 7: Linear exponential bound and final assembly -/

private theorem linear_exp_bound {u : ℝ} (hu : 1 < u) (s : ℕ) (T : ℝ) :
    (s : ℝ) ≤ T + (1 / (Real.exp 1 * Real.log u)) * u ^ (-T) * u ^ s := by
  have hlog_pos : 0 < Real.log u := Real.log_pos hu
  have hu_pos : 0 < u := by linarith
  have hexp := Real.add_one_le_exp (((s : ℝ) - T) * Real.log u - 1)
  have hrhs : Real.exp (((s : ℝ) - T) * Real.log u - 1) = u ^ (-T) * u ^ s / Real.exp 1 := by
    rw [Real.exp_sub, Real.rpow_def_of_pos hu_pos, ← Real.rpow_natCast u s,
      Real.rpow_def_of_pos hu_pos, ← Real.exp_add]
    congr 2; ring
  rw [hrhs] at hexp
  have hdiv : (s : ℝ) - T ≤ (u ^ (-T) * u ^ s / Real.exp 1) / Real.log u := by
    rw [le_div_iff₀ hlog_pos]; linarith
  have hrew : (u ^ (-T) * u ^ s / Real.exp 1) / Real.log u =
      (1 / (Real.exp 1 * Real.log u)) * u ^ (-T) * u ^ s := by ring
  linarith

private theorem uniform_tail_main :
    ∀ (number width : ℕ), 1120 ≤ width → 3 ^ (width - 1) ≤ number → number ≤ 3 ^ width →
      257 * digitSumPrimesBelow number < 256 * number := by
  intro number width hw hlo hhi
  have hw1_ge : 1119 ≤ width - 1 := Nat.le_sub_of_add_le hw
  have hw_ge1 : 1 ≤ width := le_trans (by decide) hw
  have hw1_pos_nat : 0 < width - 1 := lt_of_lt_of_le (by decide) hw1_ge
  set D := 3 ^ 52
  set u : ℝ := 12 / 11
  set T : ℝ := (21 / 20 : ℝ) * (width : ℝ)
  have hu1 : 1 < u := by dsimp [u]; norm_num
  have hu_pos : 0 < u := by linarith
  have hN_ge_31119 : 3 ^ 1119 ≤ number :=
    (Nat.pow_le_pow_right (by decide : 0 < 3) hw1_ge).trans hlo
  have hN_pos : (0 : ℝ) < number := by
    have : 0 < 3 ^ 1119 := by positivity
    exact_mod_cast (this.trans_le hN_ge_31119)
  -- Split primes < number into p <= D and D < p!
  let P := (range number).filter Nat.Prime
  let P_lo := P.filter (· ≤ D)
  let P_hi := P.filter (D < ·)
  have hsplit_P : (digitSumPrimesBelow number : ℝ) =
      (∑ p ∈ P_lo, ((Nat.digits 3 p).sum : ℝ)) + (∑ p ∈ P_hi, ((Nat.digits 3 p).sum : ℝ)) := by
    unfold digitSumPrimesBelow
    rw [Nat.cast_sum]
    have hdisj : Disjoint P_lo P_hi := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [P_lo, P_hi, mem_filter] at hp1 hp2
      exact not_lt_of_ge hp1.2 hp2.2
    have hunion : P = P_lo ∪ P_hi := by
      ext p; simp only [P_lo, P_hi, mem_union, mem_filter]
      rcases le_or_gt p D with h | h <;> simp [h, not_lt.mpr, not_le.mpr]
    conv_lhs => rw [show (range number).filter Nat.Prime = P from rfl, hunion, Finset.sum_union hdisj]
  -- Bound P_lo: every p <= 3^52 < 3^53 has digit sum <= 106, and card <= 3^52 + 1!
  have hPlo_le : ∑ p ∈ P_lo, ((Nat.digits 3 p).sum : ℝ) ≤ (1 / 10 ^ 6 : ℝ) * (number : ℝ) := by
    have hcard : P_lo.card ≤ D + 1 := by
      have hsub : P_lo ⊆ range (D + 1) := by
        intro p hp; simp only [P_lo, mem_filter, mem_range] at hp ⊢
        exact Nat.lt_succ_of_le hp.2
      exact (Finset.card_le_card hsub).trans (by rw [card_range])
    have hsum : ∑ p ∈ P_lo, ((Nat.digits 3 p).sum : ℝ) ≤ (D + 1 : ℝ) * 106 := by
      calc ∑ p ∈ P_lo, ((Nat.digits 3 p).sum : ℝ)
          ≤ ∑ _p ∈ P_lo, (106 : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpD : p ≤ D := (mem_filter.mp hp).2
            have hp53 : p < 3 ^ 53 := lt_of_le_of_lt hpD (by dsimp [D]; norm_num)
            exact_mod_cast digits_sum_le_two_mul 53 p hp53
        _ = (P_lo.card : ℝ) * 106 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (D + 1 : ℝ) * 106 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    have htiny : ((D + 1 : ℝ) * 106) ≤ (1 / 10 ^ 6 : ℝ) * (3 : ℝ) ^ 1119 := by
      have h1 : ((D + 1 : ℝ) * 106) ≤ (1 / 10 ^ 6 : ℝ) * (3 : ℝ) ^ 75 := by dsimp [D]; norm_num
      have h2 : (1 / 10 ^ 6 : ℝ) * (3 : ℝ) ^ 75 ≤ (1 / 10 ^ 6 : ℝ) * (3 : ℝ) ^ 1119 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by positivity)
      exact h1.trans h2
    have hN3 : (3 : ℝ) ^ 1119 ≤ (number : ℝ) := by exact_mod_cast hN_ge_31119
    have hN3' : (1 / 10 ^ 6 : ℝ) * (3 : ℝ) ^ 1119 ≤ (1 / 10 ^ 6 : ℝ) * (number : ℝ) :=
      mul_le_mul_of_nonneg_left hN3 (by positivity)
    exact hsum.trans (htiny.trans hN3')
  -- Bound P_hi via linear_exp_bound!
  have hPhi_eq : P_hi = (range number).filter (fun p => p.Prime ∧ D < p) := by
    ext p; simp only [P_hi, P, mem_filter, mem_range]; tauto
  have hPhi_le : ∑ p ∈ P_hi, ((Nat.digits 3 p).sum : ℝ) ≤
      (P.card : ℝ) * T +
      (1 / (Real.exp 1 * Real.log u)) * u ^ (-T) *
        (∑ p ∈ (range number).filter (fun p => p.Prime ∧ D < p), u ^ (Nat.digits 3 p).sum) := by
    have hcard_hi : (P_hi.card : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset (D < ·) P)
    have hT_nn : 0 ≤ T := by dsimp [T]; positivity
    calc ∑ p ∈ P_hi, ((Nat.digits 3 p).sum : ℝ)
        ≤ ∑ p ∈ P_hi, (T + (1 / (Real.exp 1 * Real.log u)) * u ^ (-T) * u ^ (Nat.digits 3 p).sum) :=
          Finset.sum_le_sum fun p _ => linear_exp_bound hu1 (Nat.digits 3 p).sum T
      _ = (P_hi.card : ℝ) * T +
          (1 / (Real.exp 1 * Real.log u)) * u ^ (-T) *
            ∑ p ∈ P_hi, u ^ (Nat.digits 3 p).sum := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      _ ≤ (P.card : ℝ) * T +
          (1 / (Real.exp 1 * Real.log u)) * u ^ (-T) *
            ∑ p ∈ (range number).filter (fun p => p.Prime ∧ D < p), u ^ (Nat.digits 3 p).sum := by
          rw [hPhi_eq] at hcard_hi ⊢
          exact add_le_add (mul_le_mul_of_nonneg_right hcard_hi hT_nn) le_rfl
  -- Bulk term: P.card * T <= 0.98301 * number!
  have hP_card_le : (P.card : ℝ) ≤ (10276 / 10000 : ℝ) * (number : ℝ) / Real.log (number : ℝ) := by
    have hcard : P.card ≤ number.primeCounting := by
      change number.primesBelow.card ≤ number.primeCounting
      rw [Nat.primesBelow_card_eq_primeCounting']
      exact Nat.monotone_primeCounting' (Nat.le_succ number)
    exact (by exact_mod_cast hcard : (P.card : ℝ) ≤ number.primeCounting).trans
      (primeCounting_sharp_upper hN_ge_31119)
  have hlogN_ge : ((width - 1 : ℕ) : ℝ) * Real.log 3 ≤ Real.log (number : ℝ) := by
    have hloR : (3 : ℝ) ^ (width - 1) ≤ (number : ℝ) := by exact_mod_cast hlo
    have h := Real.log_le_log (by positivity : (0 : ℝ) < 3 ^ (width - 1)) hloR
    rwa [Real.log_pow] at h
  have hw_ratio : (width : ℝ) / ((width - 1 : ℕ) : ℝ) ≤ 1120 / 1119 := by
    have hw1 : (1119 : ℝ) ≤ ((width - 1 : ℕ) : ℝ) := by exact_mod_cast hw1_ge
    have hsub : ((width - 1 : ℕ) : ℝ) = (width : ℝ) - 1 := by rw [Nat.cast_sub hw_ge1, Nat.cast_one]
    rw [div_le_div_iff₀ (by linarith) (by norm_num), hsub]
    linarith
  have hbulk_le : (P.card : ℝ) * T ≤ (9831 / 10000 : ℝ) * (number : ℝ) := by
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hw1_pos : (0 : ℝ) < ((width - 1 : ℕ) : ℝ) := by exact_mod_cast hw1_pos_nat
    have hlogN_pos : 0 < Real.log (number : ℝ) := lt_of_lt_of_le (mul_pos hw1_pos hlog3_pos) hlogN_ge
    calc (P.card : ℝ) * T
        ≤ ((10276 / 10000 : ℝ) * (number : ℝ) / Real.log (number : ℝ)) * T :=
          mul_le_mul_of_nonneg_right hP_card_le (by dsimp [T]; positivity)
      _ ≤ ((10276 / 10000 : ℝ) * (number : ℝ) / (((width - 1 : ℕ) : ℝ) * Real.log 3)) * T := by
          gcongr
      _ = (10276 / 10000 : ℝ) * (21 / 20 : ℝ) * ((width : ℝ) / ((width - 1 : ℕ) : ℝ)) /
            Real.log 3 * (number : ℝ) := by dsimp [T]; ring
      _ ≤ (10276 / 10000 : ℝ) * (21 / 20 : ℝ) * (1120 / 1119 : ℝ) /
            (1098612288 / 10 ^ 9 : ℝ) * (number : ℝ) := by
          gcongr
          exact log3_bounds.1
      _ ≤ (9831 / 10000 : ℝ) * (number : ℝ) :=
          mul_le_mul_of_nonneg_right (by norm_num) hN_pos.le
  -- Tail term: <= 0.0099 * number!
  have hlog_u_ge : (2 / 23 : ℝ) ≤ Real.log u := by
    have h := (atanh_bounds (t := 1 / 23) (by norm_num) (by norm_num)).1
    have hr : (1 + (1 / 23 : ℝ)) / (1 - (1 / 23 : ℝ)) = u := by dsimp [u]; norm_num
    rw [hr] at h
    norm_num at h
    linarith
  have hbase_le : (((1 + u + u ^ 2) / 3) * u ^ (-(21 / 20 : ℝ))) ^ width ≤ (1291 / 10000 : ℝ) := by
    set R : ℝ := ((1 + u + u ^ 2) / 3) * u ^ (-(21 / 20 : ℝ))
    have hRpos : 0 < R := by dsimp [R, u]; positivity
    have hR20 : R ^ 20 = ((397 / 363 : ℝ) ^ 20) / (12 / 11 : ℝ) ^ 21 := by
      dsimp [R, u]
      rw [mul_pow, show (1 + (12 / 11 : ℝ) + (12 / 11 : ℝ) ^ 2) / 3 = 397 / 363 by norm_num]
      rw [← Real.rpow_natCast ((12 / 11 : ℝ) ^ (-(21 / 20 : ℝ))) 20,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12 / 11)]
      rw [show -(21 / 20 : ℝ) * (20 : ℕ) = -((21 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 12 / 11), Real.rpow_natCast]
      ring
    have hR20_le : R ^ 20 ≤ 9641 / 10000 := by rw [hR20]; norm_num
    have hR_le1 : R ≤ 1 := by
      by_contra hgt; push_neg at hgt
      have : (1 : ℝ) < R ^ 20 := one_lt_pow₀ hgt (by norm_num)
      linarith
    calc R ^ width ≤ R ^ 1120 := pow_le_pow_of_le_one hRpos.le hR_le1 hw
      _ = (R ^ 20) ^ 56 := by rw [← pow_mul]
      _ ≤ (9641 / 10000 : ℝ) ^ 56 := pow_le_pow_left₀ (by positivity) hR20_le 56
      _ ≤ 1291 / 10000 := by norm_num
  have htail_le :
      (1 / (Real.exp 1 * Real.log u)) * u ^ (-T) *
        (∑ p ∈ (range number).filter (fun p => p.Prime ∧ D < p), u ^ (Nat.digits 3 p).sum) ≤
      (99 / 10000 : ℝ) * (number : ℝ) := by
    have hmom := prime_exp_moment_bound hw hlo hhi
    have hfactor_nn : 0 ≤ (1 / (Real.exp 1 * Real.log u)) * u ^ (-T) := by
      have : 0 < Real.log u := Real.log_pos hu1
      positivity
    have hpow_comb : u ^ (-T) * ((1 + u + u ^ 2) / 3) ^ width =
        (((1 + u + u ^ 2) / 3) * u ^ (-(21 / 20 : ℝ))) ^ width := by
      dsimp [T]
      rw [mul_pow, ← Real.rpow_natCast (u ^ (-(21 / 20 : ℝ))) width,
        ← Real.rpow_mul hu_pos.le, mul_comm]
      congr 2; ring
    have hinv_el : 1 / (Real.exp 1 * Real.log u) ≤ 1 / ((27182818 / 10 ^ 7 : ℝ) * (2 / 23)) := by
      have hexp1 : (27182818 / 10 ^ 7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      gcongr
    calc _ ≤ (1 / (Real.exp 1 * Real.log u)) * u ^ (-T) *
            ((181 / 10000 : ℝ) * (number : ℝ) * ((1 + u + u ^ 2) / 3) ^ width) :=
          mul_le_mul_of_nonneg_left hmom hfactor_nn
      _ = (1 / (Real.exp 1 * Real.log u)) * (181 / 10000 : ℝ) *
            (u ^ (-T) * ((1 + u + u ^ 2) / 3) ^ width) * (number : ℝ) := by ring
      _ = (1 / (Real.exp 1 * Real.log u)) * (181 / 10000 : ℝ) *
            ((((1 + u + u ^ 2) / 3) * u ^ (-(21 / 20 : ℝ))) ^ width) * (number : ℝ) := by
          rw [hpow_comb]
      _ ≤ (1 / ((27182818 / 10 ^ 7 : ℝ) * (2 / 23))) * (181 / 10000 : ℝ) *
            (1291 / 10000 : ℝ) * (number : ℝ) := by
          have hnn1 : 0 ≤ (((1 + u + u ^ 2) / 3) * u ^ (-(21 / 20 : ℝ))) ^ width := by
            dsimp [u]; positivity
          have hnn2 : 0 ≤ 1 / (Real.exp 1 * Real.log u) := by
            have : 0 < Real.log u := Real.log_pos hu1; positivity
          gcongr
      _ ≤ (99 / 10000 : ℝ) * (number : ℝ) :=
          mul_le_mul_of_nonneg_right (by norm_num) hN_pos.le
  have hreal : (digitSumPrimesBelow number : ℝ) < (256 / 257 : ℝ) * (number : ℝ) := by
    have hsum_le : (digitSumPrimesBelow number : ℝ) ≤
        ((1 / 10 ^ 6 : ℝ) + (9831 / 10000 : ℝ) + (99 / 10000 : ℝ)) * (number : ℝ) := by
      have h1 : (digitSumPrimesBelow number : ℝ) ≤
          (1 / 10 ^ 6 : ℝ) * (number : ℝ) + (9831 / 10000 : ℝ) * (number : ℝ) + (99 / 10000 : ℝ) * (number : ℝ) := by
        linarith [hsplit_P, hPlo_le, hPhi_le, hbulk_le, htail_le]
      linarith [show (1 / 10 ^ 6 : ℝ) * (number : ℝ) + (9831 / 10000 : ℝ) * (number : ℝ) + (99 / 10000 : ℝ) * (number : ℝ) =
        ((1 / 10 ^ 6 : ℝ) + (9831 / 10000 : ℝ) + (99 / 10000 : ℝ)) * (number : ℝ) by ring]
    have hcoeff_lt : ((1 / 10 ^ 6 : ℝ) + (9831 / 10000 : ℝ) + (99 / 10000 : ℝ)) < 256 / 257 := by
      norm_num
    exact lt_of_le_of_lt hsum_le (mul_lt_mul_of_pos_right hcoeff_lt hN_pos)
  have hnat_R : ((257 * digitSumPrimesBelow number : ℕ) : ℝ) < ((256 * number : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hnat_R

end A240886Tail

theorem OMA.solution : OMA.R_oeis_a240886_R1_H2_R2.H2 :=
  A240886Tail.uniform_tail_main
