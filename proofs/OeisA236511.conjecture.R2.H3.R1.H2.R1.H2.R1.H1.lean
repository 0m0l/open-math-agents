import OMAReductions.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA236511.conjecture.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean (via LTS Wiki)

/-! Explicit Chebyshev upper bound psi(N) <= 1.12 N for N >= 2^24.
The 30-identity T(x)-T(x/2)-T(x/3)-T(x/5)+T(x/30) gives
psi(x) <= 0.9214 x + 5 (log x + 1) + psi(x/6). Starting from psi(y) <= 1.5 y for y >= 2^16
(Mathlib's Chebyshev.psi_le), two iterations give 1.1717 and then 1.12. -/

namespace OeisA236511PsiUpper

open Real Finset BigOperators
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_sum)

/-! ### Elementary `log` bounds via `artanh` -/

lemma hasDerivAt_log_artanh (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun v => log ((1 + v) / (1 - v))) (2 / (1 - u ^ 2)) u := by
  have h1 : 1 - u ≠ 0 := by linarith
  have h2 : 1 + u ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun v => log (1 + v)) (1 / (1 + u)) u := by
    have h := ((hasDerivAt_id u).const_add 1).log h2
    exact h
  have hd2 : HasDerivAt (fun v => log (1 - v)) (-1 / (1 - u)) u := by
    have h := ((hasDerivAt_id u).const_sub 1).log h1
    exact h
  have heq : (fun v => log ((1 + v) / (1 - v))) =ᶠ[nhds u]
      (fun v => log (1 + v) - log (1 - v)) := by
    filter_upwards [Ioo_mem_nhds hu0 hu1] with v hv
    exact log_div (by linarith [hv.1]) (by linarith [hv.2])
  have hsub := (hd1.sub hd2).congr_of_eventuallyEq heq
  have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hval : 1 / (1 + u) - -1 / (1 - u) = 2 / (1 - u ^ 2) := by
    field_simp [h1, h2, hsq]
    ring
  exact hval ▸ hsub

lemma artanh_ge (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3) ≤ log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun u => log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3)
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (2 * u ^ 4 / (1 - u ^ 2)) u := by
    intro u hu
    have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hdlog := hasDerivAt_log_artanh u hu.1 hu.2
    have h3 : HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
      simpa [mul_div_assoc] using (hasDerivAt_pow 3 u).div_const (3 : ℝ)
    have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
    have hdp : HasDerivAt (fun v : ℝ => 2 * (v + v ^ 3 / 3)) (2 * (1 + u ^ 2)) u :=
      (hid.add h3).const_mul (2 : ℝ)
    have hval : 2 / (1 - u ^ 2) - 2 * (1 + u ^ 2) = 2 * u ^ 4 / (1 - u ^ 2) := by
      field_simp [hsq]; ring
    exact hval ▸ hdlog.sub hdp
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro u hu
      have hpos : (0 : ℝ) < (1 + u) / (1 - u) := div_pos (by linarith [hu.1]) (by linarith [hu.2])
      have h1 : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
      have hc1 : ContinuousAt (fun v : ℝ => log ((1 + v) / (1 - v))) u :=
        ((continuousAt_const.add continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) h1).log hpos.ne'
      have hc2 : ContinuousAt (fun v : ℝ => 2 * (v + v ^ 3 / 3)) u := by fun_prop
      exact (hc1.sub hc2).continuousWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      exact (hderiv u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      rw [(hderiv u hu).deriv]
      exact div_nonneg (by positivity) (by nlinarith [hu.1, hu.2])
  have h := hmono (Set.left_mem_Ico.mpr zero_lt_one) ⟨ht0, ht1⟩ ht0
  simp only [g, add_zero, sub_zero, div_one, log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, mul_zero] at h
  linarith

lemma artanh_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - t ^ 2))) := by
  let g : ℝ → ℝ := fun u =>
    2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2))) - log ((1 + u) / (1 - u))
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (4 * u ^ 6 / (5 * (1 - u ^ 2) ^ 2)) u := by
    intro u hu
    have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have h5sq : 5 * (1 - u ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hsq
    have hdlog := hasDerivAt_log_artanh u hu.1 hu.2
    have h3 : HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
      simpa [mul_div_assoc] using (hasDerivAt_pow 3 u).div_const (3 : ℝ)
    have hdden : HasDerivAt (fun v : ℝ => 5 * (1 - v ^ 2)) (5 * (-(2 * u))) u := by
      simpa using ((hasDerivAt_pow 2 u).const_sub (1 : ℝ)).const_mul (5 : ℝ)
    have hdtail := (hasDerivAt_pow 5 u).div hdden h5sq
    have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
    have hdp := ((hid.add h3).add hdtail).const_mul (2 : ℝ)
    have hval : 2 * (1 + u ^ 2 +
        (5 * u ^ 4 * (5 * (1 - u ^ 2)) - u ^ 5 * (5 * -(2 * u))) / (5 * (1 - u ^ 2)) ^ 2) -
        2 / (1 - u ^ 2) = 4 * u ^ 6 / (5 * (1 - u ^ 2) ^ 2) := by
      field_simp [hsq]; ring
    exact hval ▸ hdp.sub hdlog
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro u hu
      have hpos : (0 : ℝ) < (1 + u) / (1 - u) := div_pos (by linarith [hu.1]) (by linarith [hu.2])
      have h1 : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
      have h5sq : (5 : ℝ) * (1 - u ^ 2) ≠ 0 := by nlinarith [hu.1, hu.2]
      have hc1 : ContinuousAt (fun v : ℝ => log ((1 + v) / (1 - v))) u :=
        ((continuousAt_const.add continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) h1).log hpos.ne'
      have hc_tail : ContinuousAt (fun v : ℝ => v ^ 5 / (5 * (1 - v ^ 2))) u :=
        (continuous_pow 5).continuousAt.div
          (continuousAt_const.mul (continuousAt_const.sub (continuous_pow 2).continuousAt)) h5sq
      have hc2 : ContinuousAt (fun v : ℝ => 2 * (v + v ^ 3 / 3 + v ^ 5 / (5 * (1 - v ^ 2)))) u :=
        continuousAt_const.mul
          ((continuousAt_id.add ((continuous_pow 3).continuousAt.div_const 3)).add hc_tail)
      exact (hc2.sub hc1).continuousWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      exact (hderiv u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      rw [(hderiv u hu).deriv]
      exact div_nonneg (by positivity) (by positivity)
  have h := hmono (Set.left_mem_Ico.mpr zero_lt_one) ⟨ht0, ht1⟩ ht0
  simp only [g, add_zero, sub_zero, div_one, log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, mul_zero] at h
  linarith

lemma artanh_ge4 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun u => log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3 + u ^ 5 / 5)
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (2 * u ^ 6 / (1 - u ^ 2)) u := by
    intro u hu
    have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hdlog := hasDerivAt_log_artanh u hu.1 hu.2
    have h3 : HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
      simpa [mul_div_assoc] using (hasDerivAt_pow 3 u).div_const (3 : ℝ)
    have h5 : HasDerivAt (fun v : ℝ => v ^ 5 / 5) (u ^ 4) u := by
      simpa [mul_div_assoc] using (hasDerivAt_pow 5 u).div_const (5 : ℝ)
    have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
    have hdp := ((hid.add h3).add h5).const_mul (2 : ℝ)
    have hval : 2 / (1 - u ^ 2) - 2 * (1 + u ^ 2 + u ^ 4) = 2 * u ^ 6 / (1 - u ^ 2) := by
      field_simp [hsq]; ring
    exact hval ▸ hdlog.sub hdp
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro u hu
      have hpos : (0 : ℝ) < (1 + u) / (1 - u) := div_pos (by linarith [hu.1]) (by linarith [hu.2])
      have h1 : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
      have hc1 : ContinuousAt (fun v : ℝ => log ((1 + v) / (1 - v))) u :=
        ((continuousAt_const.add continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) h1).log hpos.ne'
      have hc2 : ContinuousAt (fun v : ℝ => 2 * (v + v ^ 3 / 3 + v ^ 5 / 5)) u :=
        continuousAt_const.mul ((continuousAt_id.add ((continuous_pow 3).continuousAt.div_const 3)).add
          ((continuous_pow 5).continuousAt.div_const 5))
      exact (hc1.sub hc2).continuousWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      exact (hderiv u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      rw [(hderiv u hu).deriv]
      exact div_nonneg (by positivity) (by nlinarith [hu.1, hu.2])
  have h := hmono (Set.left_mem_Ico.mpr zero_lt_one) ⟨ht0, ht1⟩ ht0
  simp only [g, add_zero, sub_zero, div_one, log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, mul_zero] at h
  linarith

lemma log_two_bounds : (0.6931 : ℝ) < log 2 ∧ log 2 < (0.6932 : ℝ) := by
  have hsplit : log (2 : ℝ) =
      log ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) +
      log ((1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ))) := by
    rw [← log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  rw [hsplit]
  constructor
  · have h1 := artanh_ge4 (1 / 5) (by norm_num) (by norm_num)
    have h2 := artanh_ge4 (1 / 7) (by norm_num) (by norm_num)
    linarith
  · have h1 := artanh_le (1 / 5) (by norm_num) (by norm_num)
    have h2 := artanh_le (1 / 7) (by norm_num) (by norm_num)
    linarith

lemma log_three_bounds : (1.0984 : ℝ) < log 3 ∧ log 3 < (1.0987 : ℝ) := by
  have ⟨h2lo, h2hi⟩ := log_two_bounds
  have hsplit : log (3 : ℝ) = log 2 + log ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) := by
    rw [show (1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ)) = 3 / 2 by norm_num,
      log_div (by norm_num) (by norm_num)]
    ring
  constructor
  · have := artanh_ge (1 / 5) (by norm_num) (by norm_num)
    linarith
  · have := artanh_le (1 / 5) (by norm_num) (by norm_num)
    linarith

lemma log_five_bounds : (1.6093 : ℝ) < log 5 ∧ log 5 < (1.6096 : ℝ) := by
  have ⟨h2lo, h2hi⟩ := log_two_bounds
  have hsplit : log (5 : ℝ) = 2 * log 2 + log ((1 + (1 / 9 : ℝ)) / (1 - (1 / 9 : ℝ))) := by
    rw [show (1 + (1 / 9 : ℝ)) / (1 - (1 / 9 : ℝ)) = 5 / 4 by norm_num,
      log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast; ring
  constructor
  · have := artanh_ge (1 / 9) (by norm_num) (by norm_num)
    linarith
  · have := artanh_le (1 / 9) (by norm_num) (by norm_num)
    linarith

lemma A_bounds :
    (0.9211 : ℝ) < 7 / 15 * log 2 + 3 / 10 * log 3 + 1 / 6 * log 5 ∧
    7 / 15 * log 2 + 3 / 10 * log 3 + 1 / 6 * log 5 < (0.9214 : ℝ) := by
  have ⟨h2lo, h2hi⟩ := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  constructor <;> linarith

/-! ### Stirling-free elementary bounds for `log (n!)` -/

lemma step_log_lower (n : ℕ) (hn : 1 ≤ n) :
    log (n : ℝ) ≤ (n + 1 : ℝ) * log (n + 1 : ℝ) - (n + 1 : ℝ) - ((n : ℝ) * log (n : ℝ) - n) := by
  have hpos : (0 : ℝ) < n := by positivity
  have hlow : log ((n : ℝ) / (n + 1 : ℝ)) ≤ -1 / (n + 1 : ℝ) := by
    have h := log_le_sub_one_of_pos (div_pos hpos (by positivity : (0 : ℝ) < n + 1))
    have : (n : ℝ) / (n + 1 : ℝ) - 1 = -1 / (n + 1 : ℝ) := by field_simp; ring
    linarith
  have hlow' : -log (1 + 1 / (n : ℝ)) ≤ -1 / (n + 1 : ℝ) := by
    rw [show (1 : ℝ) + 1 / n = ((n : ℝ) / (n + 1))⁻¹ by field_simp, log_inv, neg_neg]
    exact hlow
  have hmul' : 1 ≤ ((n : ℝ) + 1) * log (1 + 1 / (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left (neg_le_neg hlow') (by positivity : (0 : ℝ) ≤ n + 1)
    simp only [neg_neg] at this
    calc (1 : ℝ) = (n + 1 : ℝ) * (1 / (n + 1)) := by field_simp
      _ ≤ (n + 1 : ℝ) * log (1 + 1 / (n : ℝ)) := by
        simpa [neg_div] using this
  have hdiff : ((n : ℝ) + 1) * log (n + 1 : ℝ) - (n : ℝ) * log (n : ℝ) =
      log (n : ℝ) + ((n : ℝ) + 1) * log (1 + 1 / (n : ℝ)) := by
    have h : log (n + 1 : ℝ) = log (n : ℝ) + log (1 + 1 / (n : ℝ)) := by
      rw [← log_mul hpos.ne' (by positivity)]
      congr 1; field_simp
    rw [h]; ring
  linarith

lemma step_log_upper (n : ℕ) (hn : 1 ≤ n) :
    (n + 1 : ℝ) * log (n + 1 : ℝ) - (n + 1 : ℝ) - ((n : ℝ) * log (n : ℝ) - n) ≤
      log (n + 1 : ℝ) := by
  have hpos : (0 : ℝ) < n := by positivity
  have hle : log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
    have h := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / n)
    linarith
  have hmul : (n : ℝ) * log (1 + 1 / (n : ℝ)) ≤ 1 := by
    calc (n : ℝ) * log (1 + 1 / (n : ℝ)) ≤ (n : ℝ) * (1 / n) := by gcongr
      _ = 1 := by field_simp
  have hdiff : (n : ℝ) * (log (n + 1 : ℝ) - log (n : ℝ)) = (n : ℝ) * log (1 + 1 / (n : ℝ)) := by
    rw [← log_div (by positivity) hpos.ne']
    congr 2; field_simp
  linarith

lemma log_fact_lower (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * log n - n + 1 ≤ log (n.factorial : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hih := ih hm
      have hstep := step_log_upper (m + 1) hm
      rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
      push_cast at hstep hih ⊢
      linarith

lemma log_fact_upper (n : ℕ) (hn : 1 ≤ n) :
    log (n.factorial : ℝ) ≤ (n : ℝ) * log n - n + log n + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hih := ih hm
      have hstep := step_log_lower (m + 1) hm
      rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
      push_cast at hstep hih ⊢
      have hlm : log ((m : ℝ) + 1) ≤ log ((m : ℝ) + 1 + 1) :=
        log_le_log (by positivity) (by linarith)
      linarith

lemma f_floor_bounds (t : ℝ) (ht : 2 ≤ t) :
    t * log t - t - log t ≤ (⌊t⌋₊ : ℝ) * log (⌊t⌋₊ : ℝ) - ⌊t⌋₊ ∧
    (⌊t⌋₊ : ℝ) * log (⌊t⌋₊ : ℝ) - ⌊t⌋₊ ≤ t * log t - t := by
  set n : ℕ := ⌊t⌋₊
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
    exact_mod_cast this
  have hnt : (n : ℝ) ≤ t := Nat.floor_le (by linarith)
  have htn : t - 1 ≤ n := by
    have := Nat.lt_floor_add_one t
    linarith
  have hlog_mono : log (n : ℝ) ≤ log t := log_le_log (by linarith) hnt
  have hlog_nn : 0 ≤ log (n : ℝ) := log_nonneg hn1
  constructor
  · have hlog_diff : log t - log (n : ℝ) ≤ (t - n) / n := by
      rw [← log_div (by linarith) (by linarith)]
      have h := log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < t) (by linarith : (0 : ℝ) < n))
      have heq : t / n - 1 = (t - n) / n := by field_simp
      linarith
    have hmean : (t * log t - t) - ((n : ℝ) * log n - n) ≤ (t - n) * log t := by
      have : (n : ℝ) * (log t - log n) ≤ t - n := by
        calc (n : ℝ) * (log t - log n) ≤ (n : ℝ) * ((t - n) / n) := by gcongr
          _ = t - n := by field_simp
      linarith
    have : (t - n) * log t ≤ 1 * log t :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have hlog_low : (t - n) / t ≤ log t - log (n : ℝ) := by
      have h := log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < n) (by linarith : (0 : ℝ) < t))
      rw [log_div (by linarith) (by linarith)] at h
      have heq : (n : ℝ) / t - 1 = -(t - n) / t := by field_simp; ring
      have h2 : log (n : ℝ) - log t ≤ -(t - n) / t := by linarith
      rw [neg_div] at h2
      linarith
    have : t - n ≤ t * (log t - log n) := by
      calc t - n = t * ((t - n) / t) := by field_simp
        _ ≤ t * (log t - log n) := by gcongr
    have : 0 ≤ (t - n) * log n := mul_nonneg (by linarith) hlog_nn
    linarith

lemma T_bounds (t : ℝ) (ht : 2 ≤ t) :
    t * log t - t - log t + 1 ≤ log (⌊t⌋₊.factorial : ℝ) ∧
    log (⌊t⌋₊.factorial : ℝ) ≤ t * log t - t + log t + 1 := by
  have hn1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfl := f_floor_bounds t ht
  have hlo := log_fact_lower ⌊t⌋₊ hn1
  have hhi := log_fact_upper ⌊t⌋₊ hn1
  have hlog_le : log (⌊t⌋₊ : ℝ) ≤ log t :=
    log_le_log (by exact_mod_cast hn1) (Nat.floor_le (by linarith))
  constructor <;> linarith

/-! ### Exact identity `log (n!) = ∑_{k ≤ n} Λ(k) * ⌊n/k⌋` -/

lemma prod_Icc_eq_factorial (n : ℕ) : (∏ m ∈ Icc 1 n, m) = n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
      ext m; simp only [mem_Icc, mem_insert]; omega]
    rw [prod_insert (by simp), ih, Nat.factorial_succ]

lemma log_fact_eq_sum_vonMangoldt (n : ℕ) :
    log (n.factorial : ℝ) = ∑ k ∈ Icc 1 n, vonMangoldt k * (n / k : ℕ) := by
  have h1 : log (n.factorial : ℝ) = ∑ m ∈ Icc 1 n, log (m : ℝ) := by
    rw [← prod_Icc_eq_factorial n, Nat.cast_prod,
      log_prod (fun m hm => by have := (mem_Icc.mp hm).1; positivity)]
  rw [h1]
  trans ∑ m ∈ Icc 1 n, ∑ k ∈ m.divisors, vonMangoldt k
  · refine sum_congr rfl fun m _ => (vonMangoldt_sum (n := m)).symm
  · have hswap : ∑ m ∈ Icc 1 n, ∑ k ∈ m.divisors, vonMangoldt k =
        ∑ k ∈ Icc 1 n, ∑ m ∈ (Icc 1 n).filter (fun m => k ∣ m), vonMangoldt k := by
      trans ∑ m ∈ Icc 1 n, ∑ k ∈ Icc 1 n, if k ∣ m then vonMangoldt k else 0
      · refine sum_congr rfl fun m hm => ?_
        rw [← sum_filter]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext k
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        have hm' := mem_Icc.mp hm
        constructor
        · rintro ⟨hd, _⟩
          have hkpos := Nat.pos_of_dvd_of_pos hd (by omega)
          have hkle := Nat.le_of_dvd (by omega) hd
          exact ⟨⟨hkpos, by omega⟩, hd⟩
        · rintro ⟨_, hd⟩
          exact ⟨hd, by omega⟩
      · rw [sum_comm]
        refine sum_congr rfl fun k _ => by rw [sum_filter]
    rw [hswap]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hk' := mem_Icc.mp hk
    have hcard : ((Icc 1 n).filter (fun m => k ∣ m)).card = n / k := by
      have heq : (Icc 1 n).filter (fun m => k ∣ m) = (Icc 1 (n / k)).image (fun q => k * q) := by
        ext m
        simp only [mem_filter, mem_Icc, mem_image]
        constructor
        · rintro ⟨⟨hm1, hmn⟩, q, rfl⟩
          have hq1 : 1 ≤ q := by nlinarith
          have hq2 : q ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          exact ⟨q, ⟨hq1, hq2⟩, rfl⟩
        · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
          have hmul : k * q ≤ n := by
            have := (Nat.le_div_iff_mul_le (by omega)).mp hq2; linarith
          exact ⟨⟨by nlinarith, hmul⟩, q, rfl⟩
      rw [heq, card_image_of_injective _ (mul_right_injective₀ (by omega))]
      simp
    exact_mod_cast hcard

/-! ### Chebyshev 30-identity bounds on `Chebyshev.psi` -/

lemma cheb_v_props (m : ℕ) :
    ((m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 30 : ℕ) = 0 ∨
     (m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 30 : ℕ) = 1) ∧
    (1 ≤ m ∧ m ≤ 5 → (m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 30 : ℕ) = 1) ∧
    (7 ≤ m ∧ m ≤ 9 → (m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 30 : ℕ) = 1) := by
  have h : (m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 30 : ℕ) =
      ((m % 30 : ℕ) : ℤ) - ((m % 30) / 2 : ℕ) - ((m % 30) / 3 : ℕ) -
        ((m % 30) / 5 : ℕ) := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [h]
    have hlt : m % 30 < 30 := Nat.mod_lt m (by decide)
    interval_cases (m % 30) <;> decide
  · intro ⟨h1, h2⟩; interval_cases m <;> decide
  · intro ⟨h1, h2⟩; interval_cases m <;> decide

lemma floor_div_nat (x : ℝ) (hx : 0 ≤ x) (d : ℕ) :
    ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hd' : 0 < d := Nat.pos_of_ne_zero hd
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd'
    refine (Nat.floor_eq_iff (div_nonneg hx hdr.le)).mpr ⟨?_, ?_⟩
    · have h1 : (⌊x⌋₊ / d : ℕ) * d ≤ ⌊x⌋₊ := Nat.div_mul_le_self _ _
      have h2 : (((⌊x⌋₊ / d : ℕ) : ℝ)) * d ≤ x :=
        (by exact_mod_cast h1 : (((⌊x⌋₊ / d : ℕ) : ℝ)) * d ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx)
      exact (le_div_iff₀ hdr).mpr h2
    · have h1 : ⌊x⌋₊ < ((⌊x⌋₊ / d) + 1) * d := by
        have := Nat.div_add_mod ⌊x⌋₊ d
        have := Nat.mod_lt ⌊x⌋₊ hd'
        nlinarith
      have h2 : x < (((⌊x⌋₊ / d : ℕ) : ℝ) + 1) * d := by
        calc x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
          _ ≤ ((((⌊x⌋₊ / d) + 1) * d : ℕ) : ℝ) := by exact_mod_cast h1
          _ = (((⌊x⌋₊ / d : ℕ) : ℝ) + 1) * d := by push_cast; ring
      exact (div_lt_iff₀ hdr).mpr h2

lemma Tf_eq_sum (x : ℝ) (hx : 0 ≤ x) :
    log (⌊x⌋₊.factorial : ℝ) - log (⌊x / 2⌋₊.factorial : ℝ) - log (⌊x / 3⌋₊.factorial : ℝ) -
      log (⌊x / 5⌋₊.factorial : ℝ) + log (⌊x / 30⌋₊.factorial : ℝ) =
      ∑ k ∈ Icc 1 ⌊x⌋₊, vonMangoldt k *
        (((⌊x⌋₊ / k : ℕ) : ℝ) - (⌊x / 2⌋₊ / k : ℕ) - (⌊x / 3⌋₊ / k : ℕ) -
          (⌊x / 5⌋₊ / k : ℕ) + (⌊x / 30⌋₊ / k : ℕ)) := by
  have hext (d : ℕ) (hd : 1 ≤ d) :
      log (⌊x / (d : ℝ)⌋₊.factorial : ℝ) =
        ∑ k ∈ Icc 1 ⌊x⌋₊, vonMangoldt k * (⌊x / (d : ℝ)⌋₊ / k : ℕ) := by
    rw [log_fact_eq_sum_vonMangoldt]
    refine sum_subset (Icc_subset_Icc_right (Nat.floor_mono ?_)) ?_
    · exact div_le_self hx (by exact_mod_cast hd)
    · intro k hk1 hk2
      have h1 : 1 ≤ k := (mem_Icc.mp hk1).1
      have hgt : ⌊x / (d : ℝ)⌋₊ < k := by
        simp only [mem_Icc, not_and_or, not_le] at hk2
        omega
      rw [Nat.div_eq_of_lt hgt]
      simp
  have h1 := log_fact_eq_sum_vonMangoldt ⌊x⌋₊
  have h2 := hext 2 (by decide)
  have h3 := hext 3 (by decide)
  have h5 := hext 5 (by decide)
  have h30 := hext 30 (by decide)
  norm_num at h2 h3 h5 h30
  rw [h1, h2, h3, h5, h30]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => by ring

lemma Tf_approx (x : ℝ) (hx : 60 ≤ x) :
    let A := 7 / 15 * log 2 + 3 / 10 * log 3 + 1 / 6 * log 5
    A * x - 5 * (log x + 1) ≤
      log (⌊x⌋₊.factorial : ℝ) - log (⌊x / 2⌋₊.factorial : ℝ) - log (⌊x / 3⌋₊.factorial : ℝ) -
        log (⌊x / 5⌋₊.factorial : ℝ) + log (⌊x / 30⌋₊.factorial : ℝ) ∧
    log (⌊x⌋₊.factorial : ℝ) - log (⌊x / 2⌋₊.factorial : ℝ) - log (⌊x / 3⌋₊.factorial : ℝ) -
      log (⌊x / 5⌋₊.factorial : ℝ) + log (⌊x / 30⌋₊.factorial : ℝ) ≤
      A * x + 5 * (log x + 1) := by
  have h1 := T_bounds x (by linarith)
  have h2 := T_bounds (x / 2) (by linarith)
  have h3 := T_bounds (x / 3) (by linarith)
  have h5 := T_bounds (x / 5) (by linarith)
  have h30 := T_bounds (x / 30) (by linarith)
  have hl2 : log (x / 2) = log x - log 2 := log_div (by linarith) (by norm_num)
  have hl3 : log (x / 3) = log x - log 3 := log_div (by linarith) (by norm_num)
  have hl5 : log (x / 5) = log x - log 5 := log_div (by linarith) (by norm_num)
  have hl30 : log (x / 30) = log x - (log 2 + log 3 + log 5) := by
    rw [log_div (by linarith) (by norm_num),
      show (30 : ℝ) = 2 * 3 * 5 by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
  have hln2 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have hln3 : 0 ≤ log (3 : ℝ) := log_nonneg (by norm_num)
  have hln5 : 0 ≤ log (5 : ℝ) := log_nonneg (by norm_num)
  have hlnx : 0 ≤ log x := log_nonneg (by linarith)
  rw [hl2] at h2; rw [hl3] at h3; rw [hl5] at h5; rw [hl30] at h30
  dsimp only
  constructor <;> linarith

lemma psi_eq_sum_Icc1 (y : ℝ) :
    Chebyshev.psi y = ∑ k ∈ Icc 1 ⌊y⌋₊, vonMangoldt k := by
  rw [Chebyshev.psi_eq_sum_Icc]
  symm
  refine sum_subset (Icc_subset_Icc_left (by decide)) ?_
  intro k hk1 hk2
  have hk0 : k = 0 := by
    simp only [mem_Icc] at hk1 hk2
    omega
  subst hk0
  simp

lemma psi_cheb_bounds (x : ℝ) (hx : 60 ≤ x) :
    (7 / 15 * log 2 + 3 / 10 * log 3 + 1 / 6 * log 5) * x - 5 * (log x + 1) ≤ Chebyshev.psi x ∧
    Chebyshev.psi x - Chebyshev.psi (x / 6) + Chebyshev.psi (x / 7) - Chebyshev.psi (x / 10) ≤
      (7 / 15 * log 2 + 3 / 10 * log 3 + 1 / 6 * log 5) * x + 5 * (log x + 1) := by
  have hTf := Tf_approx x hx
  have hEq := Tf_eq_sum x (by linarith)
  have hdiv (d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
      ⌊x / (d : ℝ)⌋₊ / k = (⌊x⌋₊ / k) / d := by
    rw [floor_div_nat x (by linarith) d, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d k]
  have hcoef (k : ℕ) (hk : k ∈ Icc 1 ⌊x⌋₊) :
      (((⌊x⌋₊ / k : ℕ) : ℝ) - (⌊x / 2⌋₊ / k : ℕ) - (⌊x / 3⌋₊ / k : ℕ) -
        (⌊x / 5⌋₊ / k : ℕ) + (⌊x / 30⌋₊ / k : ℕ)) =
      (((⌊x⌋₊ / k : ℕ) : ℝ) - (((⌊x⌋₊ / k) / 2 : ℕ) : ℝ) - (((⌊x⌋₊ / k) / 3 : ℕ) : ℝ) -
        (((⌊x⌋₊ / k) / 5 : ℕ) : ℝ) + (((⌊x⌋₊ / k) / 30 : ℕ) : ℝ)) := by
    have hkpos : 0 < k := (mem_Icc.mp hk).1
    have d2 := hdiv 2 k (by decide) hkpos
    have d3 := hdiv 3 k (by decide) hkpos
    have d5 := hdiv 5 k (by decide) hkpos
    have d30 := hdiv 30 k (by decide) hkpos
    norm_num at d2 d3 d5 d30
    rw [d2, d3, d5, d30]
  have hcast_v (m : ℕ) :
      (((m : ℕ) : ℝ) - (((m / 2 : ℕ) : ℝ)) - (((m / 3 : ℕ) : ℝ)) -
        (((m / 5 : ℕ) : ℝ)) + (((m / 30 : ℕ) : ℝ))) =
      ((((m : ℤ) - ((m / 2 : ℕ) : ℤ) - ((m / 3 : ℕ) : ℤ) - ((m / 5 : ℕ) : ℤ) + ((m / 30 : ℕ) : ℤ)) : ℤ) : ℝ) := by
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  have hcast_vk (k : ℕ) :
      (((⌊x⌋₊ / k : ℕ) : ℝ) - ((((⌊x⌋₊ / k) / 2 : ℕ) : ℝ)) - ((((⌊x⌋₊ / k) / 3 : ℕ) : ℝ)) -
        ((((⌊x⌋₊ / k) / 5 : ℕ) : ℝ)) + ((((⌊x⌋₊ / k) / 30 : ℕ) : ℝ))) =
      ((((((⌊x⌋₊ / k : ℕ) : ℤ) - (((⌊x⌋₊ / k) / 2 : ℕ) : ℤ) - (((⌊x⌋₊ / k) / 3 : ℕ) : ℤ) -
        (((⌊x⌋₊ / k) / 5 : ℕ) : ℤ) + (((⌊x⌋₊ / k) / 30 : ℕ) : ℤ)) : ℤ) : ℝ)) :=
    hcast_v (⌊x⌋₊ / k)
  constructor
  · have hle : ∑ k ∈ Icc 1 ⌊x⌋₊, vonMangoldt k *
        (((⌊x⌋₊ / k : ℕ) : ℝ) - (⌊x / 2⌋₊ / k : ℕ) - (⌊x / 3⌋₊ / k : ℕ) -
          (⌊x / 5⌋₊ / k : ℕ) + (⌊x / 30⌋₊ / k : ℕ)) ≤ Chebyshev.psi x := by
      rw [psi_eq_sum_Icc1 x]
      refine sum_le_sum fun k hk => ?_
      rw [hcoef k hk, hcast_vk]
      have hv := (cheb_v_props (⌊x⌋₊ / k)).1
      have hle1 : (((((⌊x⌋₊ / k : ℕ) : ℤ) - (((⌊x⌋₊ / k) / 2 : ℕ) : ℤ) -
          ((⌊x⌋₊ / k) / 3 : ℕ) - (((⌊x⌋₊ / k) / 5 : ℕ) : ℤ) +
          ((⌊x⌋₊ / k) / 30 : ℕ)) : ℤ) : ℝ) ≤ 1 := by
        rcases hv with h | h <;> rw [h] <;> norm_num
      calc vonMangoldt k * _ ≤ vonMangoldt k * 1 :=
          mul_le_mul_of_nonneg_left hle1 vonMangoldt_nonneg
        _ = vonMangoldt k := mul_one _
    linarith [hTf.1, hEq]
  · have hle : Chebyshev.psi x - Chebyshev.psi (x / 6) + Chebyshev.psi (x / 7) -
        Chebyshev.psi (x / 10) ≤
        ∑ k ∈ Icc 1 ⌊x⌋₊, vonMangoldt k *
          (((⌊x⌋₊ / k : ℕ) : ℝ) - (⌊x / 2⌋₊ / k : ℕ) - (⌊x / 3⌋₊ / k : ℕ) -
            (⌊x / 5⌋₊ / k : ℕ) + (⌊x / 30⌋₊ / k : ℕ)) := by
      have hsub (y : ℝ) (hyl : y ≤ x) :
          Chebyshev.psi y = ∑ k ∈ Icc 1 ⌊x⌋₊, if k ≤ ⌊y⌋₊ then vonMangoldt k else 0 := by
        rw [psi_eq_sum_Icc1 y, ← sum_filter]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext k; simp only [mem_filter, mem_Icc]
        have hf : ⌊y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hyl
        omega
      rw [hsub x le_rfl,
        hsub (x / 6) (by linarith),
        hsub (x / 7) (by linarith),
        hsub (x / 10) (by linarith)]
      simp only [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_le_sum fun k hk => ?_
      rw [hcoef k hk, hcast_vk]
      have hk' := mem_Icc.mp hk
      have hvp := cheb_v_props (⌊x⌋₊ / k)
      have hm_ge (d : ℕ) (hd : 0 < d) (h : k ≤ ⌊x / (d : ℝ)⌋₊) : d ≤ ⌊x⌋₊ / k := by
        rw [floor_div_nat x (by linarith) d] at h
        have h1 : k * d ≤ ⌊x⌋₊ := (Nat.le_div_iff_mul_le hd).mp h
        exact (Nat.le_div_iff_mul_le hk'.1).mpr (by linarith)
      have hm_lt (d : ℕ) (hd : 0 < d) (h : ⌊x / (d : ℝ)⌋₊ < k) : ⌊x⌋₊ / k < d := by
        rw [floor_div_nat x (by linarith) d] at h
        by_contra hge; push Not at hge
        have h1 : d * k ≤ ⌊x⌋₊ := (Nat.le_div_iff_mul_le hk'.1).mp hge
        have := (Nat.le_div_iff_mul_le hd).mpr (by linarith : k * d ≤ ⌊x⌋₊)
        omega
      have hv_nn : (0 : ℝ) ≤
          (((((⌊x⌋₊ / k : ℕ) : ℤ) - (((⌊x⌋₊ / k) / 2 : ℕ) : ℤ) - (((⌊x⌋₊ / k) / 3 : ℕ) : ℤ) -
            ((⌊x⌋₊ / k) / 5 : ℕ) + (((⌊x⌋₊ / k) / 30 : ℕ) : ℤ)) : ℤ) : ℝ) := by
        rcases hvp.1 with h | h <;> rw [h] <;> norm_num
      have hkx : k ≤ ⌊x⌋₊ := hk'.2
      have h10_7 : ⌊x / 10⌋₊ ≤ ⌊x / 7⌋₊ := Nat.floor_mono (by linarith)
      have h7_6 : ⌊x / 7⌋₊ ≤ ⌊x / 6⌋₊ := Nat.floor_mono (by linarith)
      by_cases c6 : k ≤ ⌊x / 6⌋₊
      · by_cases c7 : k ≤ ⌊x / 7⌋₊
        · by_cases c10 : k ≤ ⌊x / 10⌋₊
          · simp only [hkx, c6, c7, c10, ↓reduceIte]
            linarith [mul_nonneg (vonMangoldt_nonneg (n := k)) hv_nn]
          · simp only [hkx, c6, c7, c10, ↓reduceIte]
            have hm7 : 7 ≤ ⌊x⌋₊ / k := hm_ge 7 (by decide) (by norm_num; exact c7)
            have hm10 : ⌊x⌋₊ / k < 10 := hm_lt 10 (by decide) (by norm_num; omega)
            have hv1 : (((((⌊x⌋₊ / k : ℕ) : ℤ) - (((⌊x⌋₊ / k) / 2 : ℕ) : ℤ) -
                ((⌊x⌋₊ / k) / 3 : ℕ) - (((⌊x⌋₊ / k) / 5 : ℕ) : ℤ) +
                ((⌊x⌋₊ / k) / 30 : ℕ)) : ℤ) : ℝ) = 1 := by
              rw [hvp.2.2 ⟨hm7, by omega⟩]; norm_num
            rw [hv1]; linarith
        · have c10 : ¬ k ≤ ⌊x / 10⌋₊ := by omega
          simp only [hkx, c6, c7, c10, ↓reduceIte]
          linarith [mul_nonneg (vonMangoldt_nonneg (n := k)) hv_nn]
      · have c7 : ¬ k ≤ ⌊x / 7⌋₊ := by omega
        have c10 : ¬ k ≤ ⌊x / 10⌋₊ := by omega
        simp only [hkx, c6, c7, c10, ↓reduceIte]
        have hm1 : 1 ≤ ⌊x⌋₊ / k := Nat.div_pos hkx hk'.1
        have hm6 : ⌊x⌋₊ / k < 6 := hm_lt 6 (by decide) (by norm_num; omega)
        have hv1 : (((((⌊x⌋₊ / k : ℕ) : ℤ) - (((⌊x⌋₊ / k) / 2 : ℕ) : ℤ) -
            ((⌊x⌋₊ / k) / 3 : ℕ) - (((⌊x⌋₊ / k) / 5 : ℕ) : ℤ) +
            ((⌊x⌋₊ / k) / 30 : ℕ)) : ℤ) : ℝ) = 1 := by
          rw [hvp.2.1 ⟨hm1, by omega⟩]; norm_num
        rw [hv1]; linarith
    linarith [hTf.2, hEq]

/-- One step of the iteration: the error terms are below 0.0003 x from 2^18 on. -/
lemma psi_step (x : ℝ) (hx : (2 : ℝ) ^ 18 ≤ x) :
    Chebyshev.psi x ≤ 0.9217 * x + Chebyshev.psi (x / 6) := by
  norm_num at hx
  have hpos : (0 : ℝ) < x := by linarith
  have hb := (psi_cheb_bounds x (by linarith)).2
  have hmono : Chebyshev.psi (x / 10) ≤ Chebyshev.psi (x / 7) :=
    Chebyshev.psi_mono (by linarith)
  have hA : (7 / 15 * log 2 + 3 / 10 * log 3 + 1 / 6 * log 5) * x ≤ 0.9214 * x :=
    mul_le_mul_of_nonneg_right A_bounds.2.le hpos.le
  have hlog : log (x / 2 ^ 18) ≤ x / 2 ^ 18 - 1 := log_le_sub_one_of_pos (by positivity)
  rw [log_div hpos.ne' (by norm_num), log_pow] at hlog
  norm_num at hlog
  have h2 := log_two_bounds.2
  have herr : 5 * (log x + 1) ≤ 0.0003 * x := by linarith
  linarith

/-- Crude start from Mathlib. -/
lemma psi_base (y : ℝ) (hy : (2 : ℝ) ^ 16 ≤ y) : Chebyshev.psi y ≤ 1.5 * y := by
  norm_num at hy
  have h1 := Chebyshev.psi_le (by linarith : (1 : ℝ) ≤ y)
  have hlog4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
  have h2 := log_two_bounds.2
  have hs : (256 : ℝ) ≤ sqrt y := le_sqrt_of_sq_le (by norm_num; linarith)
  have hl : log y = 2 * log (sqrt y) := by
    have := log_pow (sqrt y) 2
    rw [sq_sqrt (by linarith)] at this
    simpa using this
  have hls : log (sqrt y / 2 ^ 8) ≤ sqrt y / 2 ^ 8 - 1 :=
    log_le_sub_one_of_pos (by positivity)
  rw [log_div (by linarith) (by norm_num), log_pow] at hls
  norm_num at hls
  have hls' : log (sqrt y) ≤ sqrt y / 256 + 4.5456 := by linarith
  have hsq : sqrt y * sqrt y = y := mul_self_sqrt (by linarith)
  have hm : sqrt y * log (sqrt y) ≤ sqrt y * (sqrt y / 256 + 4.5456) :=
    mul_le_mul_of_nonneg_left hls' (by linarith)
  have hm2 : 256 * sqrt y ≤ sqrt y * sqrt y := mul_le_mul_of_nonneg_right hs (by linarith)
  have h4y : log 4 * y ≤ 1.3864 * y :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have he : 2 * sqrt y * log y = 4 * (sqrt y * log (sqrt y)) := by rw [hl]; ring
  have hm3 : sqrt y * (sqrt y / 256 + 4.5456) = y / 256 + 4.5456 * sqrt y := by
    rw [mul_add, ← mul_div_assoc, hsq]; ring
  rw [he] at h1
  rw [hm3] at hm
  rw [hsq] at hm2
  linarith

lemma psi_upper (x : ℝ) (hx : (2 : ℝ) ^ 24 ≤ x) : Chebyshev.psi x ≤ 1.12 * x := by
  norm_num at hx
  have h1 := psi_step x (by norm_num; linarith)
  have h2 := psi_step (x / 6) (by norm_num; linarith)
  have h3 := psi_base (x / 6 / 6) (by norm_num; linarith)
  linarith

theorem psi_nat_upper : ∀ N : ℕ, 2 ^ 24 ≤ N →
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ≤ (112 / 100 : ℝ) * N := by
  intro N hN
  have h := psi_upper (N : ℝ) (by exact_mod_cast hN)
  rw [psi_eq_sum_Icc1, Nat.floor_natCast] at h
  linarith

end OeisA236511PsiUpper

theorem OMA.solution : OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1.H1 :=
  OeisA236511PsiUpper.psi_nat_upper
