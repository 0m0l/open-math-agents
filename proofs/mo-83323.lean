import OMAStatements.S_mo_83323
import Mathlib

/-!
# Proof of MO 83323

We compute `E[(Xᵀ A X)(Xᵀ B X) / ‖X‖²]` for `X ~ N(0, I_d)` and symmetric `A, B`.
For `d = 0`, both sides vanish. For `d ≥ 1`, we use the Schwinger identity
`1 / r = ∫_{t > 0} exp(-t * r) dt` for `r = x ⬝ᵥ x > 0`, justify Fubini's theorem via
the bound `|x ⬝ᵥ M *ᵥ x| ≤ (∑ i j, |M i j|) * (x ⬝ᵥ x)`, factor the Gaussian integral
for fixed `t > 0` across coordinates into 1D Gaussian moments scaled by `(1 + 2*t)^(-1/2)`,
collect the fourth-moment Wick pairing identity `tr(A)*tr(B) + 2*tr(A*B)`, and integrate
`(1 + 2*t)^(-(d+4)/2)` over `(0, ∞)` to get `1 / (d + 2)`.
-/

namespace OMA.P_mo_83323

open OMA.S_mo_83323
open MeasureTheory ProbabilityTheory Matrix Filter

noncomputable section

abbrev γ₁ : Measure ℝ := gaussianReal 0 1

lemma exp_neg_quad_tendsto_zero (n : ℕ) :
    Tendsto (fun y : ℝ => y ^ n * Real.exp (-y ^ 2 / 2)) atTop (nhds 0) := by
  have h1 : Tendsto (fun u : ℝ => u ^ n * Real.exp (-u)) atTop (nhds 0) := by
    simpa [Real.exp_neg] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have hsq : Tendsto (fun y : ℝ => y ^ 2 / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hcomp := h1.comp hsq
  have hle : ∀ᶠ y : ℝ in atTop, ‖y ^ n * Real.exp (-y ^ 2 / 2)‖ ≤
      (2 ^ n : ℝ) * ((y ^ 2 / 2) ^ n * Real.exp (-(y ^ 2 / 2))) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy0 : 0 ≤ y := by linarith
    have hexp : 0 ≤ Real.exp (-(y ^ 2 / 2)) := (Real.exp_pos _).le
    rw [show -y ^ 2 / 2 = -(y ^ 2 / 2) by ring]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hy0 n) hexp)]
    have hpow : y ^ n ≤ (2 * (y ^ 2 / 2)) ^ n := by
      refine pow_le_pow_left₀ hy0 ?_ n
      nlinarith
    calc y ^ n * Real.exp (-(y ^ 2 / 2))
        ≤ (2 * (y ^ 2 / 2)) ^ n * Real.exp (-(y ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hpow hexp
      _ = (2 ^ n : ℝ) * ((y ^ 2 / 2) ^ n * Real.exp (-(y ^ 2 / 2))) := by
          rw [mul_pow]; ring
  have h0 : Tendsto (fun y : ℝ => (2 ^ n : ℝ) * ((y ^ 2 / 2) ^ n * Real.exp (-(y ^ 2 / 2))))
      atTop (nhds 0) := by
    simpa using hcomp.const_mul (2 ^ n : ℝ)
  exact squeeze_zero_norm' hle h0

lemma exp_neg_quad_tendsto_zero_atBot (n : ℕ) :
    Tendsto (fun y : ℝ => y ^ n * Real.exp (-y ^ 2 / 2)) atBot (nhds 0) := by
  have h := ((exp_neg_quad_tendsto_zero n).comp tendsto_neg_atBot_atTop).const_mul ((-1 : ℝ) ^ n)
  have heq : (fun y : ℝ => (-1 : ℝ) ^ n * ((-y) ^ n * Real.exp (-(-y) ^ 2 / 2))) =
      (fun y : ℝ => y ^ n * Real.exp (-y ^ 2 / 2)) := by
    ext y
    rw [← mul_assoc, ← mul_pow]
    simp
  rw [← heq]
  simpa using h

lemma integrable_pow_mul_exp_neg_quad (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => y ^ n * Real.exp (-c * y ^ 2)) := by
  have hbase : Integrable (fun y : ℝ => Real.exp (-(c / 2) * y ^ 2)) :=
    integrable_exp_neg_mul_sq (by linarith)
  let C : ℝ := 1 + (2 / c) ^ n * (n.factorial : ℝ)
  refine (hbase.const_mul C).mono' ?_ ?_
  · exact (continuous_pow n |>.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
  · filter_upwards with y
    have hexp0 : 0 ≤ Real.exp (-c * y ^ 2) := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hexp0]
    have hy_le : |y| ^ n ≤ 1 + (y ^ 2) ^ n := by
      by_cases hy1 : |y| ≤ 1
      · have : |y| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg y) hy1
        linarith [pow_nonneg (sq_nonneg y) n]
      · have hgt : 1 ≤ |y| := by linarith
        have h1 : |y| ^ n ≤ (|y| ^ 2) ^ n := by
          refine pow_le_pow_left₀ (abs_nonneg y) ?_ n
          nlinarith
        rw [sq_abs] at h1
        linarith
    have hu_nonneg : 0 ≤ (c / 2) * y ^ 2 := mul_nonneg (by linarith) (sq_nonneg y)
    have hpow_exp : ((c / 2) * y ^ 2) ^ n ≤ (n.factorial : ℝ) * Real.exp ((c / 2) * y ^ 2) := by
      have hle := Real.pow_div_factorial_le_exp ((c / 2) * y ^ 2) hu_nonneg n
      have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
      exact (div_le_iff₀ hfac).mp hle |>.trans_eq (mul_comm _ _)
    have hy2_le : (y ^ 2) ^ n ≤ (2 / c) ^ n * (n.factorial : ℝ) * Real.exp ((c / 2) * y ^ 2) := by
      calc (y ^ 2) ^ n
          = (2 / c) ^ n * ((c / 2) * y ^ 2) ^ n := by
            rw [← mul_pow]; congr 1; field_simp
        _ ≤ (2 / c) ^ n * ((n.factorial : ℝ) * Real.exp ((c / 2) * y ^ 2)) :=
            mul_le_mul_of_nonneg_left hpow_exp (pow_nonneg (by positivity) n)
        _ = (2 / c) ^ n * (n.factorial : ℝ) * Real.exp ((c / 2) * y ^ 2) := by ring
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((c / 2) * y ^ 2) := Real.one_le_exp hu_nonneg
    have hyn_le : |y| ^ n ≤ C * Real.exp ((c / 2) * y ^ 2) := by
      calc |y| ^ n ≤ 1 + (y ^ 2) ^ n := hy_le
        _ ≤ 1 * Real.exp ((c / 2) * y ^ 2) +
              (2 / c) ^ n * (n.factorial : ℝ) * Real.exp ((c / 2) * y ^ 2) := by
            linarith
        _ = C * Real.exp ((c / 2) * y ^ 2) := by simp only [C]; ring
    calc |y| ^ n * Real.exp (-c * y ^ 2)
        ≤ (C * Real.exp ((c / 2) * y ^ 2)) * Real.exp (-c * y ^ 2) :=
          mul_le_mul_of_nonneg_right hyn_le hexp0
      _ = C * Real.exp (-(c / 2) * y ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma gaussianPDF_toReal_std (y : ℝ) :
    (gaussianPDF 0 1 y).toReal = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := by
  rw [gaussianPDF_def]
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 y)]
  simp [gaussianPDFReal_def]

lemma integral_gaussianReal_eq_lebesgue {f : ℝ → ℝ} :
    ∫ y, f y ∂γ₁ = ∫ y : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * f y := by
  have hmeas : γ₁ = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)
  rw [hmeas, integral_withDensity_eq_integral_toReal_smul]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [smul_eq_mul, gaussianPDF_toReal_std]
  · exact measurable_gaussianPDF 0 1
  · exact Eventually.of_forall fun y => gaussianPDF_lt_top

lemma integrable_gaussianReal_pow_exp (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun y : ℝ => y ^ n * Real.exp (-t * y ^ 2)) γ₁ := by
  have hmeas : γ₁ = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)
  rw [hmeas, integrable_withDensity_iff (measurable_gaussianPDF 0 1)
    (Eventually.of_forall fun y => gaussianPDF_lt_top)]
  have heq : (fun y : ℝ => (y ^ n * Real.exp (-t * y ^ 2)) * (gaussianPDF 0 1 y).toReal) =
      (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
        (y ^ n * Real.exp (-(t + 1 / 2) * y ^ 2))) := by
    ext y
    rw [gaussianPDF_toReal_std]
    calc (y ^ n * Real.exp (-t * y ^ 2)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (y ^ n * (Real.exp (-t * y ^ 2) * Real.exp (-y ^ 2 / 2))) := by
          ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (y ^ n * Real.exp (-(t + 1 / 2) * y ^ 2)) := by
          rw [← Real.exp_add]; congr 3; ring
  have hcon : Integrable (fun y : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * (y ^ n * Real.exp (-(t + 1 / 2) * y ^ 2))) :=
    (integrable_pow_mul_exp_neg_quad n (by linarith)).const_mul _
  rw [heq]
  exact hcon

lemma integrable_gaussianReal_pow (n : ℕ) :
    Integrable (fun y : ℝ => y ^ n) γ₁ := by
  simpa using integrable_gaussianReal_pow_exp n le_rfl

lemma moment_zero : ∫ _ : ℝ, (1 : ℝ) ∂γ₁ = 1 := by
  simp

lemma moment_odd {n : ℕ} (hn : Odd n) : ∫ y : ℝ, y ^ n ∂γ₁ = 0 := by
  rw [integral_gaussianReal_eq_lebesgue]
  have heq : ∀ y : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(-y) ^ 2 / 2) * (-y) ^ n =
      -((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * y ^ n) := by
    intro y
    rw [neg_sq, hn.neg_pow]
    ring
  have hneg : ∫ y : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * y ^ n =
      -∫ y : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * y ^ n := by
    calc ∫ y : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * y ^ n
        = ∫ y : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(-y) ^ 2 / 2) * (-y) ^ n :=
          (integral_neg_eq_self
            (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * y ^ n)
            volume).symm
      _ = ∫ y : ℝ, -((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * y ^ n) := by
          simp_rw [heq]
      _ = -∫ y : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * y ^ n :=
          integral_neg _
  linarith

lemma moment_two : ∫ y : ℝ, y ^ 2 ∂γ₁ = 1 := by
  have hint0 : Integrable (fun y : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * (y ^ 2 - 1)) := by
    have heq : (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * (y ^ 2 - 1)) =
        (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) -
          (Real.sqrt (2 * Real.pi))⁻¹ * (y ^ 0 * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) := by
      ext y
      rw [show (-y ^ 2 / 2 : ℝ) = -(1 / 2 : ℝ) * y ^ 2 by ring, pow_zero, one_mul]
      ring
    rw [heq]
    exact ((integrable_pow_mul_exp_neg_quad 2 (by norm_num)).const_mul _).sub
      ((integrable_pow_mul_exp_neg_quad 0 (by norm_num)).const_mul _)
  have hderiv : ∀ y : ℝ, HasDerivAt
      (fun u : ℝ => -(Real.sqrt (2 * Real.pi))⁻¹ * u * Real.exp (-u ^ 2 / 2))
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * (y ^ 2 - 1)) y := by
    intro y
    have h1 : HasDerivAt (fun u : ℝ => -(Real.sqrt (2 * Real.pi))⁻¹ * u)
        (-(Real.sqrt (2 * Real.pi))⁻¹) y := by
      simpa using (hasDerivAt_id y).const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2 / 2))
        (Real.exp (-y ^ 2 / 2) * (-y)) y := by
      have hsq : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-y) y := by
        exact (((hasDerivAt_pow 2 y).neg).div_const 2).congr_deriv (by norm_num; ring)
      exact hsq.exp
    exact (h1.mul h2).congr_deriv (by ring)
  have htop : Tendsto (fun u : ℝ => -(Real.sqrt (2 * Real.pi))⁻¹ * u * Real.exp (-u ^ 2 / 2))
      atTop (nhds 0) := by
    simpa [mul_assoc] using (exp_neg_quad_tendsto_zero 1).const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)
  have hbot : Tendsto (fun u : ℝ => -(Real.sqrt (2 * Real.pi))⁻¹ * u * Real.exp (-u ^ 2 / 2))
      atBot (nhds 0) := by
    simpa [mul_assoc] using
      (exp_neg_quad_tendsto_zero_atBot 1).const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)
  have hzero : ∫ y : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * (y ^ 2 - 1) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hint0 hbot htop
  have hsub : (∫ y : ℝ, y ^ 2 ∂γ₁) - (∫ _ : ℝ, (1 : ℝ) ∂γ₁) = 0 := by
    rw [← integral_sub (integrable_gaussianReal_pow 2) (integrable_const 1)]
    rw [integral_gaussianReal_eq_lebesgue]
    exact hzero
  rw [moment_zero] at hsub
  linarith

lemma moment_four : ∫ y : ℝ, y ^ 4 ∂γ₁ = 3 := by
  have hint0 : Integrable (fun y : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * (y ^ 4 - 3 * y ^ 2)) := by
    have heq : (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * (y ^ 4 - 3 * y ^ 2)) =
        (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (y ^ 4 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) -
          3 * (Real.sqrt (2 * Real.pi))⁻¹ * (y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) := by
      ext y
      rw [show (-y ^ 2 / 2 : ℝ) = -(1 / 2 : ℝ) * y ^ 2 by ring]
      ring
    rw [heq]
    exact ((integrable_pow_mul_exp_neg_quad 4 (by norm_num)).const_mul _).sub
      ((integrable_pow_mul_exp_neg_quad 2 (by norm_num)).const_mul _)
  have hderiv : ∀ y : ℝ, HasDerivAt
      (fun u : ℝ => -(Real.sqrt (2 * Real.pi))⁻¹ * u ^ 3 * Real.exp (-u ^ 2 / 2))
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * (y ^ 4 - 3 * y ^ 2)) y := by
    intro y
    have h1 : HasDerivAt (fun u : ℝ => -(Real.sqrt (2 * Real.pi))⁻¹ * u ^ 3)
        (-(Real.sqrt (2 * Real.pi))⁻¹ * (3 * y ^ 2)) y := by
      simpa using (hasDerivAt_pow 3 y).const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2 / 2))
        (Real.exp (-y ^ 2 / 2) * (-y)) y := by
      have hsq : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-y) y := by
        exact (((hasDerivAt_pow 2 y).neg).div_const 2).congr_deriv (by norm_num; ring)
      exact hsq.exp
    exact (h1.mul h2).congr_deriv (by norm_num; ring)
  have htop : Tendsto (fun u : ℝ => -(Real.sqrt (2 * Real.pi))⁻¹ * u ^ 3 * Real.exp (-u ^ 2 / 2))
      atTop (nhds 0) := by
    simpa [mul_assoc] using (exp_neg_quad_tendsto_zero 3).const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)
  have hbot : Tendsto (fun u : ℝ => -(Real.sqrt (2 * Real.pi))⁻¹ * u ^ 3 * Real.exp (-u ^ 2 / 2))
      atBot (nhds 0) := by
    simpa [mul_assoc] using
      (exp_neg_quad_tendsto_zero_atBot 3).const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)
  have hzero : ∫ y : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * (y ^ 4 - 3 * y ^ 2) =
      0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hint0 hbot htop
  have hsub : (∫ y : ℝ, y ^ 4 ∂γ₁) - 3 * (∫ y : ℝ, y ^ 2 ∂γ₁) = 0 := by
    rw [← integral_const_mul, ← integral_sub (integrable_gaussianReal_pow 4)
      ((integrable_gaussianReal_pow 2).const_mul 3)]
    rw [integral_gaussianReal_eq_lebesgue]
    refine Eq.trans ?_ hzero
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [moment_two] at hsub
  linarith

def momVal : ℕ → ℝ
  | 0 => 1
  | 2 => 1
  | 4 => 3
  | _ => 0

lemma moment_eval (n : ℕ) (hn : n ≤ 4) : ∫ y : ℝ, y ^ n ∂γ₁ = momVal n := by
  interval_cases n
  · simp [momVal]
  · exact moment_odd (by decide : Odd 1)
  · exact moment_two
  · exact moment_odd (by decide : Odd 3)
  · exact moment_four

lemma weighted_moment_1d (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y : ℝ, y ^ n * Real.exp (-t * y ^ 2) ∂γ₁ =
      (1 + 2 * t) ^ (-((n : ℝ) + 1) / 2) * ∫ y : ℝ, y ^ n ∂γ₁ := by
  rw [integral_gaussianReal_eq_lebesgue, integral_gaussianReal_eq_lebesgue]
  let s : ℝ := Real.sqrt (1 + 2 * t)
  have h12t : 0 < 1 + 2 * t := by linarith
  have hs : 0 < s := Real.sqrt_pos.mpr h12t
  have hs2 : s ^ 2 = 1 + 2 * t := Real.sq_sqrt h12t.le
  have hscale : ∫ y : ℝ,
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * (y ^ n * Real.exp (-t * y ^ 2)) =
      s⁻¹ * ∫ u : ℝ,
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s⁻¹ * u) ^ 2 / 2) *
          ((s⁻¹ * u) ^ n * Real.exp (-t * (s⁻¹ * u) ^ 2)) := by
    have heq := Measure.integral_comp_mul_left (fun y : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * (y ^ n * Real.exp (-t * y ^ 2)))
      s⁻¹
    rw [inv_inv, abs_of_pos hs, smul_eq_mul] at heq
    rw [heq, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hintegrand : ∀ u : ℝ,
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s⁻¹ * u) ^ 2 / 2) *
        ((s⁻¹ * u) ^ n * Real.exp (-t * (s⁻¹ * u) ^ 2)) =
      (s⁻¹) ^ n * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) * u ^ n) := by
    intro u
    have hexp : Real.exp (-(s⁻¹ * u) ^ 2 / 2) * Real.exp (-t * (s⁻¹ * u) ^ 2) =
        Real.exp (-u ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      have : (s⁻¹ * u) ^ 2 = u ^ 2 / (1 + 2 * t) := by
        rw [mul_pow, inv_pow, hs2]; ring
      rw [this]
      field_simp
      ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s⁻¹ * u) ^ 2 / 2) *
          ((s⁻¹ * u) ^ n * Real.exp (-t * (s⁻¹ * u) ^ 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (s⁻¹ * u) ^ n *
            (Real.exp (-(s⁻¹ * u) ^ 2 / 2) * Real.exp (-t * (s⁻¹ * u) ^ 2)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * ((s⁻¹) ^ n * u ^ n) * Real.exp (-u ^ 2 / 2) := by
          rw [hexp, mul_pow]
      _ = (s⁻¹) ^ n * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) * u ^ n) := by ring
  rw [hscale]
  simp_rw [hintegrand]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  have hrpow : (1 + 2 * t) ^ (-((n : ℝ) + 1) / 2) = s⁻¹ * (s⁻¹) ^ n := by
    have hinv : s⁻¹ = (1 + 2 * t) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [s]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h12t.le]
    rw [hinv, ← Real.rpow_natCast ((1 + 2 * t) ^ (-(1 / 2 : ℝ))) n,
      ← Real.rpow_mul h12t.le, ← Real.rpow_add h12t]
    congr 1
    ring
  exact hrpow.symm

def degCount {d : ℕ} (i j k l m : Fin d) : ℕ :=
  (if m = i then 1 else 0) + (if m = j then 1 else 0) +
    (if m = k then 1 else 0) + (if m = l then 1 else 0)

lemma degCount_le_four {d : ℕ} (i j k l m : Fin d) : degCount i j k l m ≤ 4 := by
  unfold degCount
  split_ifs <;> omega

lemma sum_degCount {d : ℕ} (i j k l : Fin d) :
    ∑ m : Fin d, degCount i j k l m = 4 := by
  simp only [degCount, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma degCount_eq_one_iff {d : ℕ} (u a b c : Fin d) (ha : u ≠ a) (hb : u ≠ b) (hc : u ≠ c) :
    degCount u a b c u = 1 := by
  simp [degCount, ha, hb, hc]

lemma prod_momVal_eq_zero_of_unique {d : ℕ} (i j k l u : Fin d)
    (hdeg : degCount i j k l u = 1) :
    (∏ m : Fin d, momVal (degCount i j k l m)) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
  rw [hdeg]
  rfl

lemma prod_momVal_two_pairs {d : ℕ} (i j k l u v : Fin d) (huv : u ≠ v)
    (hother : ∀ m : Fin d, m ≠ u → m ≠ v → degCount i j k l m = 0)
    (hu : degCount i j k l u = 2) (hv : degCount i j k l v = 2) :
    (∏ m : Fin d, momVal (degCount i j k l m)) = 1 := by
  have hsub : (∏ m : Fin d, momVal (degCount i j k l m)) =
      ∏ m ∈ ({u, v} : Finset (Fin d)), momVal (degCount i j k l m) := by
    refine (Finset.prod_subset (Finset.subset_univ _) ?_).symm
    intro m _ hm
    have hmu : m ≠ u := fun h => hm (by simp [h])
    have hmv : m ≠ v := fun h => hm (by simp [h])
    rw [hother m hmu hmv]
    rfl
  rw [hsub, Finset.prod_pair huv, hu, hv]
  norm_num [momVal]

lemma prod_momVal_eq_wick {d : ℕ} (i j k l : Fin d) :
    (∏ m : Fin d, momVal (degCount i j k l m)) =
      (if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
      (if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) +
      (if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) := by
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      by_cases hil : i = l
      · subst hil
        have hsub : (∏ m : Fin d, momVal (degCount i i i i m)) =
            ∏ m ∈ ({i} : Finset (Fin d)), momVal (degCount i i i i m) := by
          refine (Finset.prod_subset (Finset.subset_univ _) ?_).symm
          intro m _ hm
          have hmi : m ≠ i := fun h => hm (by simp [h])
          simp [degCount, hmi, momVal]
        rw [hsub, Finset.prod_singleton]
        simp [degCount, momVal]
        norm_num
      · have h0 := prod_momVal_eq_zero_of_unique i i i l l (by simp [degCount, Ne.symm hil])
        rw [h0]
        simp [hil]
    · by_cases hkl : k = l
      · subst hkl
        have h1 := prod_momVal_two_pairs i i k k i k hik
          (fun m h1 h2 => by simp [degCount, h1, h2])
          (by simp [degCount, hik]) (by simp [degCount, Ne.symm hik])
        rw [h1]
        simp [hik]
      · by_cases hil : i = l
        · subst hil
          have h0 := prod_momVal_eq_zero_of_unique i i k i k (by simp [degCount, Ne.symm hik])
          rw [h0]
          simp [hik, Ne.symm hik]
        · have h0 := prod_momVal_eq_zero_of_unique i i k l k
            (by simp [degCount, Ne.symm hik, hkl])
          rw [h0]
          simp [hik, hil, hkl]
  · by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        have h1 := prod_momVal_two_pairs i j i j i j hij
          (fun m h1 h2 => by simp [degCount, h1, h2])
          (by simp [degCount, hij]) (by simp [degCount, Ne.symm hij])
        rw [h1]
        simp [hij]
      · have h0 : (∏ m : Fin d, momVal (degCount i j i l m)) = 0 := by
          by_cases hil : i = l
          · subst hil
            exact prod_momVal_eq_zero_of_unique i j i i j (by simp [degCount, Ne.symm hij])
          · exact prod_momVal_eq_zero_of_unique i j i l j
              (by simp [degCount, Ne.symm hij, hjl])
        rw [h0]
        simp [hij, Ne.symm hij, hjl]
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk
          have h1 := prod_momVal_two_pairs i j j i i j hij
            (fun m h1 h2 => by simp [degCount, h1, h2])
            (by simp [degCount, hij]) (by simp [degCount, Ne.symm hij])
          rw [h1]
          simp [hij]
        · have h0 := prod_momVal_eq_zero_of_unique i j k i j
            (by simp [degCount, Ne.symm hij, hjk])
          rw [h0]
          simp [hij, hik, hjk]
      · have h0 := prod_momVal_eq_zero_of_unique i j k l i (by simp [degCount, hij, hik, hil])
        rw [h0]
        simp [hij, hik, hil]

lemma schwinger_1d {r : ℝ} (hr : 0 < r) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t * r) = r⁻¹ := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t * r)) (Set.Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ => Real.exp (-r * t)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith : -r < 0) 0
    simpa [mul_comm] using h
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun u : ℝ => -r⁻¹ * Real.exp (-u * r))
      (Real.exp (-t * r)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -u * r) (-r) t := by
      simpa using ((hasDerivAt_id t).neg).mul_const r
    exact ((h1.exp).const_mul (-r⁻¹)).congr_deriv (by
      field_simp [hr.ne'])
  have htop : Tendsto (fun u : ℝ => -r⁻¹ * Real.exp (-u * r)) atTop (nhds 0) := by
    have hmul : Tendsto (fun u : ℝ => -u * r) atTop atBot := by
      have h1 : Tendsto (fun u : ℝ => u * r) atTop atTop :=
        Tendsto.atTop_mul_const hr tendsto_id
      simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp h1
    simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul (-r⁻¹)
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop

lemma integral_one_add_two_mul_rpow (d : ℕ) (hd : 1 ≤ d) :
    ∫ t in Set.Ioi (0 : ℝ), (1 + 2 * t) ^ (-(((d : ℝ) + 4) / 2)) =
      ((d : ℝ) + 2)⁻¹ := by
  let p : ℝ := ((d : ℝ) + 2) / 2
  have hp : 0 < p := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ => -((d : ℝ) + 2)⁻¹ * (1 + 2 * u) ^ (-p))
        ((1 + 2 * t) ^ (-(((d : ℝ) + 4) / 2))) t := by
    intro t ht
    have hpos : 0 < 1 + 2 * t := by have := Set.mem_Ici.mp ht; linarith
    have hlin : HasDerivAt (fun u : ℝ => 1 + 2 * u) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_add 1
    have hrpow := HasDerivAt.rpow_const (f := fun u : ℝ => 1 + 2 * u) (p := -p)
      hlin (Or.inl hpos.ne')
    refine (hrpow.const_mul (-((d : ℝ) + 2)⁻¹)).congr_deriv ?_
    have hexp : -p - 1 = -(((d : ℝ) + 4) / 2) := by simp only [p]; ring
    rw [hexp]
    simp only [p]
    field_simp
  have htop : Tendsto (fun u : ℝ => -((d : ℝ) + 2)⁻¹ * (1 + 2 * u) ^ (-p)) atTop (nhds 0) := by
    have hlin : Tendsto (fun u : ℝ => 1 + 2 * u) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop (by norm_num) tendsto_id)
    have hr : Tendsto (fun u : ℝ => (1 + 2 * u) ^ (-p)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hp).comp hlin
    simpa using hr.const_mul (-((d : ℝ) + 2)⁻¹)
  have hint : IntegrableOn (fun t : ℝ => (1 + 2 * t) ^ (-(((d : ℝ) + 4) / 2))) (Set.Ioi 0) := by
    have hIoc : IntegrableOn (fun t : ℝ => (1 + 2 * t) ^ (-(((d : ℝ) + 4) / 2))) (Set.Ioc 0 1) := by
      have hIcc : IntegrableOn (fun t : ℝ => (1 + 2 * t) ^ (-(((d : ℝ) + 4) / 2))) (Set.Icc 0 1) := by
        refine ContinuousOn.integrableOn_Icc ?_
        intro t ht
        refine ContinuousAt.continuousWithinAt ?_
        refine ContinuousAt.rpow_const (by fun_prop) (Or.inl ?_)
        linarith [ht.1]
      exact hIcc.mono_set Set.Ioc_subset_Icc_self
    have hIoi1 : IntegrableOn (fun t : ℝ => (1 + 2 * t) ^ (-(((d : ℝ) + 4) / 2))) (Set.Ioi 1) := by
      have hbase : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
      refine hbase.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro t ht
        refine ContinuousAt.continuousWithinAt ?_
        refine ContinuousAt.rpow_const (by fun_prop) (Or.inl ?_)
        linarith [Set.mem_Ioi.mp ht]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht1 : (1 : ℝ) < t := Set.mem_Ioi.mp ht
        have hpos : 0 < 1 + 2 * t := by linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
        have hexp : -(((d : ℝ) + 4) / 2) ≤ -2 := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast hd
          linarith
        calc (1 + 2 * t) ^ (-(((d : ℝ) + 4) / 2))
            ≤ t ^ (-(((d : ℝ) + 4) / 2)) := by
              rw [Real.rpow_neg hpos.le, Real.rpow_neg (by linarith : 0 ≤ t)]
              refine inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) ?_
              exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
          _ ≤ t ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le hexp
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact hIoc.union hIoi1
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop

lemma dotProduct_mulVec_abs_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    |x ⬝ᵥ M *ᵥ x| ≤ (∑ i : Fin d, ∑ j : Fin d, |M i j|) * (x ⬝ᵥ x) := by
  have hexp : x ⬝ᵥ M *ᵥ x = ∑ i : Fin d, ∑ j : Fin d, M i j * x i * x j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hexp]
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hpair : ∀ i j : Fin d, |x i * x j| ≤ x ⬝ᵥ x := by
    intro i j
    have hi : x i ^ 2 ≤ x ⬝ᵥ x := by
      dsimp only [dotProduct]
      simpa [sq] using Finset.single_le_sum (f := fun m => x m * x m)
        (fun m _ => mul_self_nonneg (x m)) (Finset.mem_univ i)
    have hj : x j ^ 2 ≤ x ⬝ᵥ x := by
      dsimp only [dotProduct]
      simpa [sq] using Finset.single_le_sum (f := fun m => x m * x m)
        (fun m _ => mul_self_nonneg (x m)) (Finset.mem_univ j)
    linarith [abs_mul (x i) (x j), two_mul_le_add_sq |x i| |x j|, sq_abs (x i), sq_abs (x j)]
  calc |∑ i : Fin d, ∑ j : Fin d, M i j * x i * x j|
      ≤ ∑ i : Fin d, |∑ j : Fin d, M i j * x i * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |M i j * x i * x j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |M i j| * (x ⬝ᵥ x) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_left (hpair i j) (abs_nonneg _)
    _ = (∑ i : Fin d, ∑ j : Fin d, |M i j|) * (x ⬝ᵥ x) := by
        simp only [← Finset.sum_mul]

lemma pi_gaussian_singleton_zero {d : ℕ} (hd : 1 ≤ d) :
    (Measure.pi (fun _ : Fin d => γ₁)) ({0} : Set (Fin d → ℝ)) = 0 := by
  have hset : ({0} : Set (Fin d → ℝ)) = Set.pi Set.univ (fun _ => ({0} : Set ℝ)) := by
    ext x
    simp [funext_iff]
  rw [hset, Measure.pi_pi]
  have h0 : γ₁ ({0} : Set ℝ) = 0 := by
    have hmeas : γ₁ = volume.withDensity (gaussianPDF 0 1) :=
      gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)
    rw [hmeas]
    exact withDensity_absolutelyContinuous (volume : Measure ℝ) (gaussianPDF 0 1)
      Real.volume_singleton
  have hi : Fin.mk 0 hd ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
  exact Finset.prod_eq_zero hi h0

lemma integrable_pi_fin_prod : ∀ (d : ℕ) (f : Fin d → ℝ → ℝ),
    (∀ m : Fin d, Integrable (f m) γ₁) →
    Integrable (fun x : Fin d → ℝ => ∏ m : Fin d, f m (x m)) (Measure.pi fun _ : Fin d => γ₁)
  | 0, f, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact integrable_const 1
  | d + 1, f, hf => by
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => γ₁) 0
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
    have heq : (fun y : ℝ × (Fin d → ℝ) => ∏ m : Fin (d + 1), f m (e y m)) =
        (fun y : ℝ × (Fin d → ℝ) => f 0 y.1 * ∏ m : Fin d, f m.succ (y.2 m)) := by
      ext y
      rw [Fin.prod_univ_succ]
      have h0 : e y 0 = y.1 := by
        change @Fin.insertNth d (fun _ => ℝ) 0 y.1 y.2 0 = y.1
        exact Fin.insertNth_apply_same (α := fun _ => ℝ) 0 y.1 y.2
      have hs : ∀ m : Fin d, e y m.succ = y.2 m := fun m => by
        change @Fin.insertNth d (fun _ => ℝ) 0 y.1 y.2 (Fin.succAbove 0 m) = y.2 m
        exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 y.1 y.2 m
      simp only [h0, hs]
    have hprod : Integrable (fun y : ℝ × (Fin d → ℝ) =>
        f 0 y.1 * ∏ m : Fin d, f m.succ (y.2 m))
        (γ₁.prod (Measure.pi fun _ : Fin d => γ₁)) :=
      (hf 0).mul_prod (integrable_pi_fin_prod d (fun m => f m.succ) (fun m => hf m.succ))
    rw [← heq] at hprod
    exact (hmp.symm.integrable_comp_emb (g := fun x : Fin (d + 1) → ℝ => ∏ m, f m (x m))
      e.measurableEmbedding).mp hprod

lemma fixed_t_gaussian_integral (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ)
    (hB : B.IsSymm) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : Fin d → ℝ,
        (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) * Real.exp (-t * (x ⬝ᵥ x))
          ∂(Measure.pi fun _ : Fin d => γ₁) =
      (1 + 2 * t) ^ (-(((d : ℝ) + 4) / 2)) * (A.trace * B.trace + 2 * (A * B).trace) := by
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d => γ₁
  have hexp_prod : ∀ x : Fin d → ℝ,
      (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) * Real.exp (-t * (x ⬝ᵥ x)) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (A i j * B k l) * ∏ m : Fin d, (x m ^ degCount i j k l m * Real.exp (-t * x m ^ 2)) := by
    intro x
    have hdotA : x ⬝ᵥ A *ᵥ x = ∑ i : Fin d, ∑ j : Fin d, A i j * x i * x j := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hdotB : x ⬝ᵥ B *ᵥ x = ∑ k : Fin d, ∑ l : Fin d, B k l * x k * x l := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hexp_split : Real.exp (-t * (x ⬝ᵥ x)) = ∏ m : Fin d, Real.exp (-t * x m ^ 2) := by
      have : -t * (x ⬝ᵥ x) = ∑ m : Fin d, (-t * x m ^ 2) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [this, Real.exp_sum]
    rw [hdotA, hdotB, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hpow_prod : x i * x j * x k * x l = ∏ m : Fin d, x m ^ degCount i j k l m := by
      simp only [degCount, pow_add, Finset.prod_mul_distrib]
      have h1 : ∀ u : Fin d, (∏ m : Fin d, x m ^ (if m = u then 1 else 0)) = x u := by
        intro u
        rw [Finset.prod_eq_single u]
        · simp
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ u) h
      rw [h1 i, h1 j, h1 k, h1 l]
    rw [Finset.prod_mul_distrib, ← hpow_prod, ← hexp_split]
    ring
  simp_rw [hexp_prod]
  have hint_term : ∀ i j k l : Fin d,
      Integrable (fun x : Fin d → ℝ =>
        (A i j * B k l) * ∏ m : Fin d, (x m ^ degCount i j k l m * Real.exp (-t * x m ^ 2))) μ := by
    intro i j k l
    refine Integrable.const_mul ?_ _
    exact integrable_pi_fin_prod d _
      (fun m => integrable_gaussianReal_pow_exp (degCount i j k l m) ht)
  have hint_l : ∀ i j k : Fin d,
      Integrable (fun x : Fin d → ℝ => ∑ l : Fin d,
        (A i j * B k l) * ∏ m : Fin d, (x m ^ degCount i j k l m * Real.exp (-t * x m ^ 2))) μ :=
    fun i j k => integrable_finsetSum _ fun l _ => hint_term i j k l
  have hint_kl : ∀ i j : Fin d,
      Integrable (fun x : Fin d → ℝ => ∑ k : Fin d, ∑ l : Fin d,
        (A i j * B k l) * ∏ m : Fin d, (x m ^ degCount i j k l m * Real.exp (-t * x m ^ 2))) μ :=
    fun i j => integrable_finsetSum _ fun k _ => hint_l i j k
  have hint_jkl : ∀ i : Fin d,
      Integrable (fun x : Fin d → ℝ => ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (A i j * B k l) * ∏ m : Fin d, (x m ^ degCount i j k l m * Real.exp (-t * x m ^ 2))) μ :=
    fun i => integrable_finsetSum _ fun j _ => hint_kl i j
  rw [integral_finsetSum _ fun i _ => hint_jkl i]
  have hsum_step : ∀ i : Fin d,
      ∫ x : Fin d → ℝ, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (A i j * B k l) * ∏ m : Fin d, (x m ^ degCount i j k l m * Real.exp (-t * x m ^ 2)) ∂μ =
      ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (A i j * B k l) *
          ((1 + 2 * t) ^ (-(((d : ℝ) + 4) / 2)) *
            ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
             (if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) +
             (if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0))) := by
    intro i
    rw [integral_finsetSum _ fun j _ => hint_kl i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hint_l i j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => hint_term i j k l]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul]
    congr 1
    rw [integral_fintype_prod_eq_prod (f := fun m y => y ^ degCount i j k l m * Real.exp (-t * y ^ 2))]
    have hfactor : ∀ m : Fin d,
        ∫ y : ℝ, y ^ degCount i j k l m * Real.exp (-t * y ^ 2) ∂γ₁ =
        (1 + 2 * t) ^ (-((degCount i j k l m : ℝ) + 1) / 2) * momVal (degCount i j k l m) := by
      intro m
      rw [weighted_moment_1d _ ht, moment_eval _ (degCount_le_four i j k l m)]
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, prod_momVal_eq_wick]
    congr 1
    have h12t : 0 < 1 + 2 * t := by linarith
    rw [← Real.rpow_sum_of_pos h12t]
    congr 1
    have hsum_deg : (∑ m : Fin d, -((degCount i j k l m : ℝ) + 1) / 2) = -(((d : ℝ) + 4) / 2) := by
      have h4 : (∑ m : Fin d, (degCount i j k l m : ℝ)) = 4 := by
        exact_mod_cast sum_degCount i j k l
      rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib, h4]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    exact hsum_deg
  simp_rw [hsum_step]
  have hwick : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      (A i j * B k l) *
        ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
         (if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) +
         (if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0))) =
      A.trace * B.trace + 2 * (A * B).trace := by
    have h1 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        A i j * B k l * ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0))) =
        A.trace * B.trace := by
      have hfac : ∀ i j k l : Fin d,
          A i j * B k l * ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0)) =
          (A i j * (if i = j then 1 else 0)) * (B k l * (if k = l then 1 else 0)) := by
        intro i j k l; ring
      simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rfl
    have h2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        A i j * B k l * ((if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0))) =
        (A * B).trace := by
      have hBsym : ∀ j k : Fin d, B k j = B j k := fun j k => hB.apply j k
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hBsym]
    have h3 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        A i j * B k l * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0))) =
        (A * B).trace := by
      have h3_inner : ∀ i j k : Fin d,
          (∑ l : Fin d,
            A i j * B k l * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0))) =
          if j = k then A i j * B k i else 0 := by
        intro i j k
        by_cases hjk : j = k
        · simp [hjk]
        · simp [hjk]
      simp_rw [h3_inner]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rfl
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h1, h2, h3]
    ring
  have hpull : ∀ i j k l : Fin d,
      (A i j * B k l) * ((1 + 2 * t) ^ (-(((d : ℝ) + 4) / 2)) *
        ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
         (if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) +
         (if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0))) =
      (1 + 2 * t) ^ (-(((d : ℝ) + 4) / 2)) * ((A i j * B k l) *
        ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
         (if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) +
         (if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0))) := by
    intro i j k l; ring
  simp_rw [hpull, ← Finset.mul_sum, hwick]

theorem solution : type_of% @OMA.S_mo_83323.main := by
  intro d A B hA hB
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Matrix.trace]
  · let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d => γ₁
    let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
    let F : (Fin d → ℝ) × ℝ → ℝ := fun p =>
      (p.1 ⬝ᵥ A *ᵥ p.1) * (p.1 ⬝ᵥ B *ᵥ p.1) * Real.exp (-p.2 * (p.1 ⬝ᵥ p.1))
    have hdot_pos : ∀ x : Fin d → ℝ, x ≠ 0 → 0 < x ⬝ᵥ x := by
      intro x hx
      have hne : ∃ i : Fin d, x i ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hx (funext hnone)
      rcases hne with ⟨i, hi⟩
      have hsq : 0 < x i * x i := mul_self_pos.mpr hi
      have hle : x i * x i ≤ x ⬝ᵥ x := by
        dsimp only [dotProduct]
        exact Finset.single_le_sum (f := fun m => x m * x m)
          (fun m _ => mul_self_nonneg (x m)) (Finset.mem_univ i)
      linarith
    have hne0 : ∀ᵐ x ∂μ, x ≠ 0 := by
      have hzero_set : {x : Fin d → ℝ | ¬ x ≠ 0} = ({0} : Set (Fin d → ℝ)) := by
        ext x; simp
      rw [ae_iff, hzero_set]
      exact pi_gaussian_singleton_zero hd
    have hae_eq : (fun x : Fin d → ℝ => (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) / (x ⬝ᵥ x)) =ᵐ[μ]
        (fun x : Fin d → ℝ => ∫ t in Set.Ioi (0 : ℝ), F (x, t)) := by
      filter_upwards [hne0] with x hx
      rw [div_eq_mul_inv, ← schwinger_1d (hdot_pos x hx), ← integral_const_mul]
    rw [integral_congr_ae hae_eq]
    have hF_meas : AEStronglyMeasurable F (μ.prod ν) := by
      have hcont : Continuous F := by
        unfold F dotProduct mulVec
        fun_prop
      exact hcont.aestronglyMeasurable
    let CA : ℝ := ∑ i : Fin d, ∑ j : Fin d, |A i j|
    let CB : ℝ := ∑ i : Fin d, ∑ j : Fin d, |B i j|
    have hCA_nonneg : 0 ≤ CA := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => abs_nonneg _
    have hCB_nonneg : 0 ≤ CB := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => abs_nonneg _
    have hint_norm_x : Integrable (fun x : Fin d → ℝ => CA * CB * (x ⬝ᵥ x)) μ := by
      refine Integrable.const_mul ?_ _
      have hsum : (fun x : Fin d → ℝ => x ⬝ᵥ x) =
          (fun x : Fin d → ℝ => ∑ m : Fin d, ∏ k : Fin d, (if k = m then x k ^ 2 else 1)) := by
        ext x
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.prod_eq_single m]
        · simp [sq]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ m) h
      rw [hsum]
      refine integrable_finsetSum _ fun m _ => ?_
      refine integrable_pi_fin_prod d (fun k y => if k = m then y ^ 2 else 1) fun k => ?_
      by_cases hk : k = m
      · subst hk; simp only [if_true]; exact integrable_gaussianReal_pow 2
      · simp [hk]
    have hF_int : Integrable F (μ.prod ν) := by
      rw [integrable_prod_iff hF_meas]
      constructor
      · filter_upwards [hne0] with x hx
        have hr := hdot_pos x hx
        have hint : IntegrableOn (fun t : ℝ => Real.exp (-t * (x ⬝ᵥ x))) (Set.Ioi 0) := by
          have h : IntegrableOn (fun t : ℝ => Real.exp (-(x ⬝ᵥ x) * t)) (Set.Ioi 0) :=
            integrableOn_exp_mul_Ioi (by linarith) 0
          simpa [mul_comm] using h
        simpa [F] using hint.const_mul ((x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x))
      · refine hint_norm_x.mono' ?_ ?_
        · have hmeas_g : Measurable (fun x : Fin d → ℝ =>
              |(x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x)| * (x ⬝ᵥ x)⁻¹) := by
            unfold dotProduct mulVec
            fun_prop
          have hae_g : (fun x : Fin d → ℝ =>
              |(x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x)| * (x ⬝ᵥ x)⁻¹) =ᵐ[μ]
              (fun x : Fin d → ℝ => ∫ t : ℝ, ‖F (x, t)‖ ∂ν) := by
            filter_upwards [hne0] with x hx
            have hr := hdot_pos x hx
            have hpt : ∀ t : ℝ, ‖F (x, t)‖ =
                |(x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x)| * Real.exp (-t * (x ⬝ᵥ x)) := by
              intro t
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul]
            dsimp only [ν]
            simp_rw [hpt]
            rw [integral_const_mul, schwinger_1d hr]
          exact hmeas_g.aestronglyMeasurable.congr hae_g
        · filter_upwards [hne0] with x hx
          have hr := hdot_pos x hx
          have hnorm_eq : ∫ t : ℝ, ‖F (x, t)‖ ∂ν =
              |(x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x)| * (x ⬝ᵥ x)⁻¹ := by
            have hpt : ∀ t : ℝ, ‖F (x, t)‖ =
                |(x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x)| * Real.exp (-t * (x ⬝ᵥ x)) := by
              intro t
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul]
            dsimp only [ν]
            simp_rw [hpt]
            rw [integral_const_mul, schwinger_1d hr]
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hnorm_eq]
          have hbound : |(x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x)| ≤ CA * CB * (x ⬝ᵥ x) ^ 2 := by
            rw [abs_mul]
            have h1 := dotProduct_mulVec_abs_le A x
            have h2 := dotProduct_mulVec_abs_le B x
            calc |x ⬝ᵥ A *ᵥ x| * |x ⬝ᵥ B *ᵥ x|
                ≤ (CA * (x ⬝ᵥ x)) * (CB * (x ⬝ᵥ x)) :=
                  mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hCA_nonneg hr.le)
              _ = CA * CB * (x ⬝ᵥ x) ^ 2 := by ring
          calc |(x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x)| * (x ⬝ᵥ x)⁻¹
              ≤ (CA * CB * (x ⬝ᵥ x) ^ 2) * (x ⬝ᵥ x)⁻¹ :=
                mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr hr.le)
            _ = CA * CB * (x ⬝ᵥ x) := by field_simp
    rw [integral_integral_swap hF_int]
    have hinner : ∀ᵐ t ∂ν,
        (∫ x : Fin d → ℝ, F (x, t) ∂μ) =
          (1 + 2 * t) ^ (-(((d : ℝ) + 4) / 2)) * (A.trace * B.trace + 2 * (A * B).trace) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact fixed_t_gaussian_integral d A B hB (Set.mem_Ioi.mp ht).le
    rw [integral_congr_ae hinner, integral_mul_const, integral_one_add_two_mul_rpow d hd,
      div_eq_inv_mul, mul_comm]

end

end OMA.P_mo_83323

theorem OMA.solution : type_of% @OMA.S_mo_83323.main := OMA.P_mo_83323.solution
