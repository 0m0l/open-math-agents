import OMAStatements.S_mo_424363
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory OMA.S_mo_424363

private lemma integrable_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpos : Integrable (fun x : ℝ => x ^ (k : ℝ) * Real.exp (-1 * x ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq one_pos hk
  have hneg : Integrable (fun x : ℝ => (-x) ^ (k : ℝ) * Real.exp (-1 * (-x) ^ 2)) :=
    hpos.comp_neg
  refine (hpos.norm.add hneg.norm).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  rcases le_or_gt 0 x with hx | hx
  · have h1 : |x| ^ k * Real.exp (-x ^ 2) = |x ^ (k : ℝ)| * Real.exp (-1 * x ^ 2) := by
      rw [abs_of_nonneg hx, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hx k), neg_one_mul]
    rw [h1]
    exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  · have hnx : 0 ≤ -x := by linarith
    have h2 : |x| ^ k * Real.exp (-x ^ 2) = |(-x) ^ (k : ℝ)| * Real.exp (-1 * (-x) ^ 2) := by
      rw [← abs_neg x, abs_of_nonneg hnx, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hnx k),
        neg_one_mul, neg_sq]
    rw [h2]
    exact le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

private lemma integrable_shift_pow_mul_exp_neg_sq (b : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => (x + b) ^ n * Real.exp (-x ^ 2)) := by
  have heq : (fun x : ℝ => (x + b) ^ n * Real.exp (-x ^ 2)) =
      fun x : ℝ => ∑ k ∈ Finset.range (n + 1),
        (b ^ (n - k) * (n.choose k : ℝ)) * (x ^ k * Real.exp (-x ^ 2)) := by
    funext x
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [heq]
  exact integrable_finsetSum _ fun k _ => (integrable_pow_mul_exp_neg_sq k).const_mul _

private lemma integrable_shift_pow_mul_x_exp_neg_sq (b : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => (x + b) ^ n * (x * Real.exp (-x ^ 2))) := by
  have heq : (fun x : ℝ => (x + b) ^ n * (x * Real.exp (-x ^ 2))) =
      fun x : ℝ => ∑ k ∈ Finset.range (n + 1),
        (b ^ (n - k) * (n.choose k : ℝ)) * (x ^ (k + 1) * Real.exp (-x ^ 2)) := by
    funext x
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [heq]
  exact integrable_finsetSum _ fun k _ => (integrable_pow_mul_exp_neg_sq (k + 1)).const_mul _

private lemma hasDerivAt_neg_half_exp (x : ℝ) :
    HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * Real.exp (-t ^ 2)) (x * Real.exp (-x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => -t ^ 2) (-(2 * x)) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    exact hsq.neg
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) (Real.exp (-x ^ 2) * -(2 * x)) x :=
    (Real.hasDerivAt_exp _).comp x h1
  have h3 := h2.const_mul (-(1 / 2 : ℝ))
  exact h3.congr_deriv (by ring)

private lemma hasDerivAt_add_pow (b : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t + b) ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * (x + b) ^ m) x := by
  have h1 : HasDerivAt (fun t : ℝ => t + b) 1 x := (hasDerivAt_id x).add_const b
  have h2 := (hasDerivAt_pow (m + 1) (x + b)).comp x h1
  exact h2.congr_deriv (by simp)

private lemma real_moment_recurrence (b : ℝ) (n : ℕ) :
    (∫ x : ℝ, (x + b) ^ (n + 2) * Real.exp (-x ^ 2)) =
      b * (∫ x : ℝ, (x + b) ^ (n + 1) * Real.exp (-x ^ 2)) +
      (((n + 1 : ℕ) : ℝ) / 2) * (∫ x : ℝ, (x + b) ^ n * Real.exp (-x ^ 2)) := by
  have hibp :
      ∫ x : ℝ, (x + b) ^ (n + 1) * (x * Real.exp (-x ^ 2)) =
      - ∫ x : ℝ, (((n + 1 : ℕ) : ℝ) * (x + b) ^ n) * (-(1 / 2 : ℝ) * Real.exp (-x ^ 2)) :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => hasDerivAt_add_pow b n x)
      (fun x _ => hasDerivAt_neg_half_exp x)
      (integrable_shift_pow_mul_x_exp_neg_sq b (n + 1))
      (by
        show Integrable (fun x : ℝ => (((n + 1 : ℕ) : ℝ) * (x + b) ^ n) *
          (-(1 / 2 : ℝ) * Real.exp (-x ^ 2))) volume
        have h : (fun x : ℝ => (((n + 1 : ℕ) : ℝ) * (x + b) ^ n) * (-(1 / 2 : ℝ) * Real.exp (-x ^ 2))) =
            fun x : ℝ => (-(1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ)) * ((x + b) ^ n * Real.exp (-x ^ 2)) := by
          funext x; ring
        rw [h]
        exact (integrable_shift_pow_mul_exp_neg_sq b n).const_mul _)
      (by
        show Integrable (fun x : ℝ => (x + b) ^ (n + 1) * (-(1 / 2 : ℝ) * Real.exp (-x ^ 2))) volume
        have h : (fun x : ℝ => (x + b) ^ (n + 1) * (-(1 / 2 : ℝ) * Real.exp (-x ^ 2))) =
            fun x : ℝ => -(1 / 2 : ℝ) * ((x + b) ^ (n + 1) * Real.exp (-x ^ 2)) := by
          funext x; ring
        rw [h]
        exact (integrable_shift_pow_mul_exp_neg_sq b (n + 1)).const_mul _)
  have hsplit : (fun x : ℝ => (x + b) ^ (n + 2) * Real.exp (-x ^ 2)) =
      fun x : ℝ => b * ((x + b) ^ (n + 1) * Real.exp (-x ^ 2)) +
        (x + b) ^ (n + 1) * (x * Real.exp (-x ^ 2)) := by
    funext x; ring
  rw [hsplit, integral_add ((integrable_shift_pow_mul_exp_neg_sq b (n + 1)).const_mul b)
    (integrable_shift_pow_mul_x_exp_neg_sq b (n + 1)), integral_const_mul, hibp]
  have hfac : (fun x : ℝ => (((n + 1 : ℕ) : ℝ) * (x + b) ^ n) * (-(1 / 2 : ℝ) * Real.exp (-x ^ 2))) =
      fun x : ℝ => -(((n + 1 : ℕ) : ℝ) / 2) * ((x + b) ^ n * Real.exp (-x ^ 2)) := by
    funext x; ring
  rw [hfac, integral_const_mul]
  ring

private lemma real_moment_zero (b : ℝ) :
    (∫ x : ℝ, (x + b) ^ 0 * Real.exp (-x ^ 2)) = Real.sqrt Real.pi := by
  simpa using integral_gaussian (1 : ℝ)

private lemma real_moment_one (b : ℝ) :
    (∫ x : ℝ, (x + b) ^ 1 * Real.exp (-x ^ 2)) = b * Real.sqrt Real.pi := by
  have hodd : ∫ x : ℝ, x * Real.exp (-x ^ 2) = 0 := by
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun _ : ℝ => (1 : ℝ)) (u' := fun _ : ℝ => (0 : ℝ))
      (v := fun x : ℝ => -(1 / 2 : ℝ) * Real.exp (-x ^ 2))
      (v' := fun x : ℝ => x * Real.exp (-x ^ 2))
      (fun x _ => hasDerivAt_const x (1 : ℝ))
      (fun x _ => hasDerivAt_neg_half_exp x)
      (by
        show Integrable (fun x : ℝ => (1 : ℝ) * (x * Real.exp (-x ^ 2))) volume
        simpa using integrable_pow_mul_exp_neg_sq 1)
      (by
        show Integrable (fun x : ℝ => (0 : ℝ) * (-(1 / 2 : ℝ) * Real.exp (-x ^ 2))) volume
        simp)
      (by
        show Integrable (fun x : ℝ => (1 : ℝ) * (-(1 / 2 : ℝ) * Real.exp (-x ^ 2))) volume
        have : (fun x : ℝ => (1 : ℝ) * (-(1 / 2 : ℝ) * Real.exp (-x ^ 2))) =
            fun x : ℝ => -(1 / 2 : ℝ) * Real.exp (-1 * x ^ 2) := by
          funext x; ring
        rw [this]
        exact (integrable_exp_neg_mul_sq one_pos).const_mul _)
    simpa using h
  have hsplit : (fun x : ℝ => (x + b) ^ 1 * Real.exp (-x ^ 2)) =
      fun x : ℝ => x * Real.exp (-x ^ 2) + b * Real.exp (-x ^ 2) := by
    funext x; ring
  rw [hsplit, integral_add (by simpa using integrable_pow_mul_exp_neg_sq 1)
    (by simpa using (integrable_exp_neg_mul_sq one_pos).const_mul b),
    hodd, zero_add, integral_const_mul]
  simpa using congrArg (b * ·) (integral_gaussian (1 : ℝ))

private lemma scaled_moment (b : ℝ) :
    ∀ n : ℕ, (2 * Complex.I) ^ n * ((∫ x : ℝ, (x + b) ^ n * Real.exp (-x ^ 2) : ℝ) : ℂ) =
      (Real.sqrt Real.pi : ℂ) * physHermite n (Complex.I * (b : ℂ)) := by
  intro n
  induction n using Nat.strongRec with
  | ind n ih =>
    match n with
    | 0 =>
      rw [real_moment_zero]
      simp [physHermite]
    | 1 =>
      rw [real_moment_one]
      simp [physHermite]
      ring
    | m + 2 =>
      rw [real_moment_recurrence]
      push_cast
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have h1 : (2 * Complex.I) ^ (m + 2) *
          ((b : ℂ) * ((∫ x : ℝ, (x + b) ^ (m + 1) * Real.exp (-x ^ 2) : ℝ) : ℂ)) =
          2 * (Complex.I * (b : ℂ)) *
            ((2 * Complex.I) ^ (m + 1) *
              ((∫ x : ℝ, (x + b) ^ (m + 1) * Real.exp (-x ^ 2) : ℝ) : ℂ)) := by
        rw [pow_succ]; ring
      have h0 : (2 * Complex.I) ^ (m + 2) *
          ((((m : ℂ) + 1) / 2) *
            ((∫ x : ℝ, (x + b) ^ m * Real.exp (-x ^ 2) : ℝ) : ℂ)) =
          -(2 * ((m : ℂ) + 1)) *
            ((2 * Complex.I) ^ m *
              ((∫ x : ℝ, (x + b) ^ m * Real.exp (-x ^ 2) : ℝ) : ℂ)) := by
        have hI2 : (2 * Complex.I) ^ 2 = -4 := by
          rw [mul_pow, Complex.I_sq]; norm_num
        rw [pow_add, hI2]
        ring
      rw [mul_add, h1, h0, ih1, ih0]
      simp only [physHermite]
      push_cast
      ring

theorem OMA.solution : type_of% @OMA.S_mo_424363.main := by
  intro n b
  have hcast :
      (∫ x : ℝ, (x : ℂ) ^ n * Complex.exp (-((x - b : ℂ) ^ 2))) =
      ((∫ x : ℝ, x ^ n * Real.exp (-(x - b) ^ 2) : ℝ) : ℂ) := by
    have hfun : (fun x : ℝ => (x : ℂ) ^ n * Complex.exp (-((x - b : ℂ) ^ 2))) =
        fun x : ℝ => ((x ^ n * Real.exp (-(x - b) ^ 2) : ℝ) : ℂ) := by
      funext x
      push_cast
      rfl
    rw [hfun]
    exact integral_ofReal
  rw [hcast]
  have hshift :
      (∫ x : ℝ, x ^ n * Real.exp (-(x - b) ^ 2)) =
      (∫ x : ℝ, (x + b) ^ n * Real.exp (-x ^ 2)) := by
    rw [← integral_add_right_eq_self (fun x : ℝ => x ^ n * Real.exp (-(x - b) ^ 2)) b]
    congr 1
    funext x
    simp
  rw [hshift]
  have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hsc := scaled_moment b n
  rw [zpow_neg, zpow_natCast]
  calc ((∫ x : ℝ, (x + b) ^ n * Real.exp (-x ^ 2) : ℝ) : ℂ)
      = ((2 * Complex.I) ^ n)⁻¹ *
          ((2 * Complex.I) ^ n * ((∫ x : ℝ, (x + b) ^ n * Real.exp (-x ^ 2) : ℝ) : ℂ)) := by
        rw [inv_mul_cancel_left₀ (pow_ne_zero n hne)]
    _ = ((2 * Complex.I) ^ n)⁻¹ * ((Real.sqrt Real.pi : ℂ) * physHermite n (Complex.I * (b : ℂ))) := by
        rw [hsc]
    _ = ((2 * Complex.I) ^ n)⁻¹ * (Real.sqrt Real.pi : ℂ) * physHermite n (Complex.I * (b : ℂ)) := by
        ring
