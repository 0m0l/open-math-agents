import OMAStatements.S_mo_427058
import Mathlib

namespace OMA_H_S
open MeasureTheory ProbabilityTheory

lemma cov (d : ℕ) (s : ℝ) (hs : 0 < s) (G : (Fin d → ℝ) → ℂ) :
    ∫ x, G x = ((s ^ d : ℝ) : ℂ) * ∫ x, G (s • x) := by
  rw [Measure.integral_comp_smul, Module.finrank_fin_fun, abs_of_pos (by positivity),
    ← Complex.real_smul, smul_inv_smul₀ (by positivity)]

lemma P (h δ : ℝ) (hh : 0 < h) : h ^ (1 - 2 * δ) = h / (h ^ δ) ^ 2 := by
  rw [Real.rpow_sub hh, Real.rpow_one, mul_comm, Real.rpow_mul hh.le, Real.rpow_two]

lemma gi (h x : ℝ) (hh : 0 < h) :
    ∫ u, (x + u) ^ 2 * Real.exp (-u ^ 2 / h) = Real.sqrt (Real.pi * h) * (x ^ 2 + h / 2) := by
  let v : NNReal := ⟨h / 2, by positivity⟩
  have e : (v : ℝ) = h / 2 := rfl
  have hv : v ≠ 0 := by
    intro hc
    have : h / 2 = 0 := congrArg NNReal.toReal hc
    linarith
  have hX : MemLp (fun u => x + u) 2 (gaussianReal 0 v) :=
    (memLp_const x).add (memLp_id_gaussianReal 2)
  have h1 := variance_eq_sub hX
  have h3 : ∫ u, x + u ∂(gaussianReal 0 v) = x := by
    rw [integral_add (integrable_const _)]
    · simp
    · exact (memLp_id_gaussianReal 1).integrable le_rfl
  rw [variance_const_add (by fun_prop), variance_fun_id_gaussianReal, h3] at h1
  have h4 : ∫ u, (x + u) ^ 2 ∂(gaussianReal 0 v) = x ^ 2 + h / 2 := by
    simp only [Pi.pow_apply] at h1
    linarith
  rw [← h4, integral_gaussianReal_eq_integral_smul hv, ← integral_const_mul]
  congr 1
  funext u
  simp only [gaussianPDFReal, e, show 2 * Real.pi * (h / 2) = Real.pi * h by ring,
    show 2 * (h / 2) = h by ring, sub_zero, smul_eq_mul]
  field_simp

lemma g0 (h : ℝ) :
    ∫ u, Real.exp (-u ^ 2 / h) = Real.sqrt (Real.pi * h) := by
  rw [← div_inv_eq_mul, ← integral_gaussian]
  congr 1
  funext u
  congr 1
  ring

end OMA_H_S

open MeasureTheory OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_427058.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro d h δ hh dot Op U Uinv
    constructor
    · intro u
      simp only [U, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [integral_const_mul, Measure.integral_comp_smul _ (fun y => ‖u y‖ ^ 2),
        Module.finrank_fin_fun, smul_eq_mul, abs_of_pos (by positivity), ← mul_assoc,
        (show (h ^ (-(d : ℝ) * δ / 2)) ^ 2 * ((h ^ (-δ)) ^ d)⁻¹ = 1 by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hh.le,
            ← Real.rpow_mul hh.le, ← Real.rpow_neg hh.le, ← Real.rpow_add hh]
          convert Real.rpow_zero h using 2
          push_cast; ring), one_mul]
    · intro a u x b
      have hs : 0 < h ^ δ := by positivity
      have e3 : ∀ y ξ : Fin d → ℝ, dot (h ^ δ • x - h ^ δ • y) (h ^ δ • ξ) / h =
          dot (x - y) ξ / (h / (h ^ δ) ^ 2) := fun y ξ => by
        simp only [dot, Finset.sum_div, Finset.sum_mul, div_div_eq_mul_div, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [Uinv, Op, U, b, P h δ hh, neg_mul, neg_div, Real.rpow_neg hh.le]
      rw [cov d _ hs]
      conv_lhs => enter [2, 2, 2, 2, ξ]; rw [cov d _ hs]
      simp only [e3, inv_smul_smul₀ hs.ne', ← smul_add, smul_comm (2 : ℝ)⁻¹,
        mul_left_comm _ (((h ^ ((d : ℝ) * δ / 2))⁻¹ : ℝ) : ℂ), integral_const_mul]
      simp only [← mul_assoc]
      congr 1
      norm_cast
      rw [mul_div_assoc', div_pow]
      field_simp
      ring
  · intro d h δ C a hh _ _ _ hx hξ b
    have key : ∀ (f : ℝ → ℂ) (t : ℝ), ‖deriv f (h ^ δ * t)‖ ≤ C * h ^ (-δ) →
        ‖deriv (fun s => f (h ^ δ * s)) t‖ ≤ C := fun f t hf => by
      rwa [deriv_comp_mul_left, norm_smul, Real.norm_of_nonneg (by positivity),
        ← le_mul_inv_iff₀' (by positivity), ← Real.rpow_neg hh.le]
    constructor <;> intro x ξ i <;> simp only [b, ← Function.update_smul]
    exacts [key _ _ (hx (h ^ δ • x) _ i), key _ _ (hξ _ (h ^ δ • ξ) i)]
  · intro h δ hh h1 _ h2
    refine ⟨Real.rpow_le_one hh.le h1 (by linarith), ?_, ?_⟩ <;> rw [← Real.rpow_mul hh.le] <;>
      congr 1 <;> ring
  · intro d h a x y dot K
    simp only [K, map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj, dot, ← neg_sub x y,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← Complex.exp_conj, Complex.conj_I,
      add_comm y x, neg_div, Complex.ofReal_neg, mul_neg]
  · intro d h δ a x ξ hh _ _ lapX lapXi b
    have key : ∀ (f : ℝ → ℂ) (c t : ℝ),
        deriv (deriv (fun s => f (c * s))) t = (c : ℂ) ^ 2 * deriv (deriv f) (c * t) := by
      intro f c t
      rw [show deriv (fun s => f (c * s)) = _ from funext (deriv_comp_mul_left c f),
        deriv_fun_const_smul_field, deriv_comp_mul_left, smul_smul, Complex.real_smul]
      push_cast; ring
    have e1 : lapX b x ξ = ((h ^ δ : ℝ) : ℂ) ^ 2 * lapX a (h ^ δ • x) (h ^ δ • ξ) := by
      simp only [lapX, b, Finset.mul_sum, ← Function.update_smul]
      exact Finset.sum_congr rfl fun i _ =>
        key (fun s => a (Function.update (h ^ δ • x) i s) (h ^ δ • ξ)) _ _
    have e2 : lapXi b x ξ = ((h ^ δ : ℝ) : ℂ) ^ 2 * lapXi a (h ^ δ • x) (h ^ δ • ξ) := by
      simp only [lapXi, b, Finset.mul_sum, ← Function.update_smul]
      exact Finset.sum_congr rfl fun i _ =>
        key (fun s => a (h ^ δ • x) (Function.update (h ^ δ • ξ) i s)) _ _
    rw [e1, e2, ← mul_add, ← mul_assoc]
    congr 1
    norm_cast
    rw [P h δ hh]
    field_simp
  · intro h x ξ hh
    have I0 : Integrable (fun u => Real.exp (-u ^ 2 / h)) :=
      Integrable.of_integral_ne_zero (by rw [g0 h]; positivity)
    have I2 : ∀ y, Integrable (fun u => (y + u) ^ 2 * Real.exp (-u ^ 2 / h)) := fun y =>
      Integrable.of_integral_ne_zero (by rw [gi h y hh]; positivity)
    have inner : ∀ u, (∫ v, ((x + u) ^ 2 + (ξ + v) ^ 2) * Real.exp (-(u ^ 2 + v ^ 2) / h))
        = Real.sqrt (Real.pi * h) * ((x + u) ^ 2 * Real.exp (-u ^ 2 / h))
          + Real.sqrt (Real.pi * h) * (ξ ^ 2 + h / 2) * Real.exp (-u ^ 2 / h) := by
      intro u
      rw [← gi h ξ hh, ← g0 h, ← integral_mul_const, ← integral_mul_const,
        ← integral_add (I0.mul_const _) ((I2 ξ).mul_const _)]
      congr 1
      funext v
      rw [neg_add, add_div, Real.exp_add]; ring
    simp only [inner]
    rw [integral_add ((I2 x).const_mul _) (I0.const_mul _), integral_const_mul,
      integral_const_mul, g0 h, gi h x hh, inv_mul_eq_iff_eq_mul₀ (by positivity)]
    linear_combination (x ^ 2 + ξ ^ 2 + h) * Real.sq_sqrt (mul_pos Real.pi_pos hh).le
