import OMAStatements.S_mo_453908
import Mathlib

/-! Expand the cutoff using the binomial theorem. For the norm estimate expand the
twist about the right endpoint, so each coefficient is a beta integral. This
uses the series approach of H. A. Helfgott in MathOverflow question 453908. -/

open Complex Finset MeasureTheory Set
open OMA.S_mo_453908
open scoped Interval

private theorem baseInt {s : ℂ} (hs : 0 < s.re) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1)) volume 0 1 := by
  apply intervalIntegral.intervalIntegrable_cpow'
  simpa using hs

private theorem finite_identity (s : ℂ) (a : ℝ) (k : ℕ) (hs : 0 < s.re) :
    transform s a k = ∑ j ∈ range (k+1), (-1 : ℂ)^j * k.choose j * scaledLower (s+j) a := by
  let term (j : ℕ) (x : ℝ) := (-1 : ℂ)^j * k.choose j *
    ((x : ℂ) ^ (s+j-1) * exp (I*a*x))
  have ht (j : ℕ) : IntervalIntegrable (term j) volume 0 1 := by
    apply IntervalIntegrable.const_mul
    apply IntervalIntegrable.mul_continuousOn (baseInt (s := s+j) (by simp; positivity))
    fun_prop
  unfold transform
  calc
    _ = ∫ x : ℝ in 0..1, ∑ j ∈ range (k+1), term j x := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro x hx
      have hpow (j : ℕ) : (x : ℂ) ^ (s+j-1) = (x : ℂ) ^ (s-1) * (x : ℂ)^j := by
        rw [show s+j-1 = (s-1)+j by ring, cpow_add _ _ (by exact_mod_cast hx.1.ne'), cpow_natCast]
      change (x : ℂ) ^ (s-1) * (1-(x : ℂ))^k * exp (I*a*x) = _
      rw [show 1-(x : ℂ) = -x+1 by ring, add_pow, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [show -(x : ℂ) = (-1 : ℂ) * x by ring, mul_pow]
      simp only [term, hpow, one_pow, mul_one]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun j _ => ht j)]
      simp only [term, intervalIntegral.integral_const_mul, scaledLower]

private noncomputable def coeff (a : ℝ) (n : ℕ) : ℂ :=
  exp (I*a) * ((-I*a)^n / n.factorial)

private noncomputable def betaTerm (s : ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ)^(s-1) * (1-(x : ℂ))^k

private theorem betaInt {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    IntervalIntegrable (betaTerm s k) volume 0 1 := by
  apply (baseInt hs).mul_continuousOn
  fun_prop

private theorem betaVal {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    (∫ x : ℝ in 0..1, betaTerm s k x) =
      k.factorial / ∏ j ∈ range (k+1), (s+j) := by
  simpa [betaIntegral, betaTerm] using betaIntegral_eval_nat_add_one_right hs k

private theorem series (s : ℂ) (a : ℝ) (k : ℕ) (hs : 0 < s.re) :
    HasSum (fun n : ℕ => coeff a n *
      ((k+n).factorial / ∏ j ∈ range (k+n+1), (s+j))) (transform s a k) := by
  let F (n : ℕ) (x : ℝ) := coeff a n * betaTerm s (k+n) x
  let W (n : ℕ) := |a|^n / (n.factorial : ℝ)
  have hW : HasSum W (Real.exp |a|) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hc (n : ℕ) : ‖coeff a n‖ = W n := by
    simp [coeff, W, norm_pow, Complex.norm_exp_I_mul_ofReal]
  have hi := intervalIntegral.hasSum_integral_of_dominated_convergence (F := F)
    (μ := volume) (a := (0:ℝ)) (b := 1) (f := fun x : ℝ =>
      (x : ℂ)^(s-1) * (1-(x : ℂ))^k * exp (I*a*x))
    (fun n x => W n * ‖(x : ℂ)^(s-1)‖)
    (fun n => by simpa [F] using ((betaInt hs (k+n)).const_mul (coeff a n)).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun x hx => by
      change ‖coeff a n * ((x : ℂ)^(s-1) * (1-(x : ℂ))^(k+n))‖ ≤ _
      rw [norm_mul, hc, norm_mul, norm_pow]
      have hx' : x ∈ Ioc (0:ℝ) 1 := by simpa using hx
      have hnorm : ‖1-(x : ℂ)‖ ≤ 1 := by
        rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx'.2])]
        linarith [hx'.1]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hnorm)) (by dsimp [W]; positivity))
    (Filter.Eventually.of_forall fun x _ => (hW.mul_right _).summable)
    (by simp_rw [(hW.mul_right _).tsum_eq]; exact (baseInt hs).norm.const_mul _)
    (Filter.Eventually.of_forall fun x _ => by
      have he := (NormedSpace.expSeries_div_hasSum_exp ((-I*a)*(1-(x : ℂ)))).mul_left
        (betaTerm s k x * exp (I*a))
      rw [← Complex.exp_eq_exp_ℂ, mul_assoc (betaTerm s k x) (exp (I*a)) (exp _), ← Complex.exp_add,
        show I*(a:ℂ) + (-I*a)*(1-(x:ℂ)) = I*a*x by ring] at he
      apply he.congr_fun
      intro n
      dsimp only [F, coeff, betaTerm]
      rw [pow_add, mul_pow (-I*(a:ℂ)) (1-(x:ℂ))]
      ring)
  simpa only [F, intervalIntegral.integral_const_mul, betaVal hs, transform] using hi

private noncomputable def denom (s : ℂ) (k : ℕ) : ℝ :=
  ∏ j ∈ range (k+1), ‖s+(j : ℂ)‖

private theorem denom_pos {s : ℂ} (hs : 0 < s.re) (k : ℕ) : 0 < denom s k := by
  apply Finset.prod_pos
  intro j _
  apply norm_pos_iff.mpr
  intro hz
  have := congrArg Complex.re hz
  simp at this
  linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem tail_product {s : ℂ} (hs : 0 < s.re) (k n : ℕ) :
    denom s k * ‖s + (k : ℂ) + 1‖ ^ n ≤ denom s (k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : ‖s+(k : ℂ)+1‖ ≤ ‖s+((k+n+1 : ℕ) : ℂ)‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, natCast_re,
        natCast_im, one_re, one_im, add_zero, Nat.cast_add, Nat.cast_one]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n,
        mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) n),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) n),
        sq_nonneg (n : ℝ)]
    rw [pow_succ, ← mul_assoc]
    simpa only [denom, Nat.add_succ, Finset.prod_range_succ _ (k+n+1)] using
      mul_le_mul ih hle (norm_nonneg _) (denom_pos hs _).le

private theorem coefficient_bound {s : ℂ} (hs : 0 < s.re) (a : ℝ) (k n : ℕ)
    (hd : 0 < ‖s+(k : ℂ)+1‖) :
    ‖coeff a n * ((k+n).factorial / ∏ j ∈ range (k+n+1), (s+j))‖ ≤
      (k.factorial / denom s k) * ((n+k).choose k * (|a| / ‖s+(k : ℂ)+1‖)^n) := by
  have hfac : ((n+k).choose k : ℝ) * k.factorial * n.factorial = (k+n).factorial := by
    exact_mod_cast (by simpa [Nat.add_comm] using
      (Nat.choose_mul_factorial_mul_factorial (show k ≤ n+k by omega)) :
        (n+k).choose k * k.factorial * n.factorial = (k+n).factorial)
  simp only [coeff, norm_mul, norm_exp_I_mul_ofReal, one_mul, norm_div,
    norm_pow, norm_neg, norm_I, norm_real, Real.norm_eq_abs, Complex.norm_natCast,
    norm_prod]
  change |a|^n / n.factorial * ((k+n).factorial / denom s (k+n)) ≤ _
  calc
    _ ≤ |a|^n / n.factorial * ((k+n).factorial / (denom s k * ‖s+(k:ℂ)+1‖^n)) := by
      gcongr
      · exact mul_pos (denom_pos hs _) (pow_pos hd _)
      · exact tail_product hs k n
    _ = _ := by
      rw [← hfac, div_pow]
      field_simp

theorem OMA.solution : type_of% @OMA.S_mo_453908.main := by
  intro s a k hs
  refine ⟨finite_identity s a k hs, fun ha => ?_⟩
  have hd := lt_of_le_of_lt (abs_nonneg a) ha
  have hr : ‖|a| / ‖s+(k:ℂ)+1‖‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one hd]
    exact ha
  have major := (hasSum_choose_mul_geometric_of_norm_lt_one k hr).mul_left
    ((k.factorial : ℝ) / denom s k)
  have H := series s a k hs
  simpa only [denom, mul_one_div] using
    H.norm_le_of_bounded major (coefficient_bound hs a k · hd)
