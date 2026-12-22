import OMAStatements.S_mo_463464
import Mathlib

/-!
(1 - t^2)^2 exp(-t^2) = (3/4) exp(-t^2) + G'(t) with G(t) = (t/4 - t^3/2) exp(-t^2). The integral
of G' over the line vanishes (G and G' are integrable), and the Gaussian integral is sqrt(pi), so
the integral of psi^2 is (3/4) sqrt(pi); the constant squared is 4/(3 sqrt(pi)).
-/

theorem OMA.solution : type_of% @OMA.S_mo_463464.main := by
  have hI : ∀ n : ℕ, MeasureTheory.Integrable (fun x : ℝ => x ^ n * Real.exp (-1 * x ^ 2)) := by
    intro n
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (n : ℝ))
      (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
    rw [show (fun x : ℝ => x ^ n * Real.exp (-1 * x ^ 2)) =
        fun x : ℝ => x ^ (n : ℝ) * Real.exp (-1 * x ^ 2) from
          funext fun x => by rw [Real.rpow_natCast]]
    exact h
  have I1 : MeasureTheory.Integrable (fun t : ℝ => 3 / 4 * Real.exp (-1 * t ^ 2)) :=
    (integrable_exp_neg_mul_sq one_pos).const_mul (3 / 4)
  have I2 : MeasureTheory.Integrable
      (fun t : ℝ => (1 / 4 - 2 * t ^ 2 + t ^ 4) * Real.exp (-1 * t ^ 2)) :=
    ((((hI 0).const_mul (1 / 4)).sub ((hI 2).const_mul 2)).add (hI 4)).congr
      (Filter.Eventually.of_forall fun t => by
        simp only [Pi.add_apply, Pi.sub_apply]
        ring)
  have IG : MeasureTheory.Integrable
      (fun t : ℝ => (t / 4 - t ^ 3 / 2) * Real.exp (-1 * t ^ 2)) :=
    (((hI 1).const_mul (1 / 4)).sub ((hI 3).const_mul (1 / 2))).congr
      (Filter.Eventually.of_forall fun t => by
        simp only [Pi.sub_apply]
        ring)
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (t / 4 - t ^ 3 / 2) * Real.exp (-1 * t ^ 2))
      ((1 / 4 - 2 * x ^ 2 + x ^ 4) * Real.exp (-1 * x ^ 2)) x := by
    intro x
    have hq : HasDerivAt (fun t : ℝ => -1 * t ^ 2) (-1 * (2 * x)) x := by
      refine ((hasDerivAt_pow 2 x).const_mul (-1)).congr_deriv ?_
      rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    have hp : HasDerivAt (fun t : ℝ => t / 4 - t ^ 3 / 2) (1 / 4 - 3 * x ^ 2 / 2) x := by
      refine (((hasDerivAt_id' x).div_const 4).sub ((hasDerivAt_pow 3 x).div_const 2)).congr_deriv ?_
      rw [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl]
    refine (hp.mul hq.exp).congr_deriv ?_
    ring
  have hG : ∫ t : ℝ, (1 / 4 - 2 * t ^ 2 + t ^ 4) * Real.exp (-1 * t ^ 2) = 0 :=
    MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv I2 IG
  have hpt : ∀ t : ℝ, (OMA.S_mo_463464.normConst * OMA.S_mo_463464.mexicanHat t) ^ 2 =
      OMA.S_mo_463464.normConst ^ 2 * (3 / 4 * Real.exp (-1 * t ^ 2) +
        (1 / 4 - 2 * t ^ 2 + t ^ 4) * Real.exp (-1 * t ^ 2)) := by
    intro t
    have he : Real.exp (-t ^ 2 / 2) ^ 2 = Real.exp (-1 * t ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [OMA.S_mo_463464.mexicanHat, mul_pow, mul_pow, he]
    ring
  have hpi : (Real.pi ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, Real.sqrt_eq_rpow]
    norm_num
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_add I1 I2,
    MeasureTheory.integral_const_mul, integral_gaussian, hG, OMA.S_mo_463464.normConst,
    div_one, add_zero, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hpi,
    div_mul_eq_mul_div, div_eq_one_iff_eq (ne_of_gt (mul_pos (by norm_num) hs))]
  ring
