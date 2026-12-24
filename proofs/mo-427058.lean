import OMAStatements.S_mo_427058
import Mathlib

namespace OMA_H_S
open MeasureTheory ProbabilityTheory

lemma cov (d : ℕ) (s : ℝ) (hs : 0 < s) (G : (Fin d → ℝ) → ℂ) :
    ∫ x, G x = ((s ^ d : ℝ) : ℂ) * ∫ x, G (s • x) := by
  rw [Measure.integral_comp_smul]
  simp only [Module.finrank_fin_fun]
  rw [abs_of_pos (by positivity), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity)]
  simp

lemma upd (d : ℕ) (c s : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    c • Function.update x i s = Function.update (c • x) i (c * s) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma gi (h x : ℝ) (hh : 0 < h) :
    ∫ u : ℝ, (x + u) ^ 2 * Real.exp (-u ^ 2 / h) = Real.sqrt (Real.pi * h) * (x ^ 2 + h / 2) := by
  let v : NNReal := ⟨h / 2, by positivity⟩
  have hv : v ≠ 0 := by
    intro hc
    have : h / 2 = 0 := congrArg NNReal.toReal hc
    linarith
  have hX : MemLp (fun u => x + u) 2 (gaussianReal 0 v) :=
    (memLp_const x).add (memLp_id_gaussianReal 2)
  have h1 := variance_eq_sub hX
  have h2 : Var[fun u => x + u; gaussianReal 0 v] = v := by
    rw [variance_const_add (by fun_prop)]
    exact variance_id_gaussianReal
  have h3 : ∫ u, x + u ∂(gaussianReal 0 v) = x := by
    rw [integral_add (integrable_const _)]
    · simp
    · exact (memLp_id_gaussianReal 1).integrable le_rfl
  rw [h2, h3] at h1
  have h4 : ∫ u, (x + u) ^ 2 ∂(gaussianReal 0 v) = x ^ 2 + h / 2 := by
    have : (v : ℝ) = h / 2 := rfl
    simp only [Pi.pow_apply] at h1
    linarith
  rw [integral_gaussianReal_eq_integral_smul hv] at h4
  rw [← h4, ← integral_const_mul]
  congr 1
  funext u
  have e : (v : ℝ) = h / 2 := rfl
  have e1 : 2 * Real.pi * (h / 2) = Real.pi * h := by ring
  have e2 : 2 * (h / 2) = h := by ring
  have : Real.sqrt (Real.pi * h) ≠ 0 := by
    have := Real.pi_pos
    positivity
  simp only [gaussianPDFReal, e, e1, e2, sub_zero, smul_eq_mul]
  field_simp

lemma g0 (h : ℝ) (hh : 0 < h) :
    ∫ u : ℝ, Real.exp (-u ^ 2 / h) = Real.sqrt (Real.pi * h) := by
  have := integral_gaussian h⁻¹
  rw [div_inv_eq_mul] at this
  rw [← this]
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
      have e : ∀ x, ‖U u x‖ ^ 2 = (h ^ (-(d : ℝ) * δ / 2)) ^ 2 * ‖u (h ^ (-δ) • x)‖ ^ 2 := by
        intro x
        simp only [U, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [e]
      rw [integral_const_mul, Measure.integral_comp_smul volume (fun y => ‖u y‖ ^ 2) (h ^ (-δ))]
      simp only [Module.finrank_fin_fun, smul_eq_mul]
      rw [abs_of_pos (by positivity), ← mul_assoc]
      have : (h ^ (-(d : ℝ) * δ / 2)) ^ 2 * ((h ^ (-δ)) ^ d)⁻¹ = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_mul hh.le,
          ← Real.rpow_neg hh.le, ← Real.rpow_add hh]
        convert Real.rpow_zero h using 2
        push_cast; ring
      rw [this, one_mul]
    · intro a u x b
      have hs : 0 < h ^ δ := by positivity
      simp only [Uinv, Op, U]
      rw [cov d (h ^ δ) hs]
      have inner : ∀ ξ : Fin d → ℝ,
          (∫ y : Fin d → ℝ, Complex.exp (Complex.I * ((dot (h ^ δ • x - y) (h ^ δ • ξ) / h : ℝ) : ℂ)) *
              a ((2 : ℝ)⁻¹ • (h ^ δ • x + y)) (h ^ δ • ξ) *
              (((h ^ (-(d : ℝ) * δ / 2) : ℝ) : ℂ) * u (h ^ (-δ) • y)))
          = (((h ^ δ) ^ d : ℝ) : ℂ) * ((h ^ (-(d : ℝ) * δ / 2) : ℝ) : ℂ) *
            ∫ y : Fin d → ℝ, Complex.exp (Complex.I * ((dot (x - y) ξ / h ^ (1 - 2 * δ) : ℝ) : ℂ)) *
              b ((2 : ℝ)⁻¹ • (x + y)) ξ * u y := by
        intro ξ
        rw [cov d (h ^ δ) hs, mul_assoc, ← integral_const_mul (((h ^ (-(d : ℝ) * δ / 2) : ℝ) : ℂ))]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        have e1 : h ^ (-δ) • (h ^ δ • y) = y := by
          rw [smul_smul, ← Real.rpow_add hh, neg_add_cancel, Real.rpow_zero, one_smul]
        have e2 : (2 : ℝ)⁻¹ • (h ^ δ • x + h ^ δ • y) = h ^ δ • ((2 : ℝ)⁻¹ • (x + y)) := by
          rw [← smul_add, smul_comm]
        have e3 : dot (h ^ δ • x - h ^ δ • y) (h ^ δ • ξ) / h = dot (x - y) ξ / h ^ (1 - 2 * δ) := by
          have : dot (h ^ δ • x - h ^ δ • y) (h ^ δ • ξ) = (h ^ δ) ^ 2 * dot (x - y) ξ := by
            simp only [dot, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          have h5 : h ^ (1 - 2 * δ) = h / (h ^ δ) ^ 2 := by
            rw [Real.rpow_sub hh, Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hh.le]
            congr 2
            push_cast; ring
          rw [this, h5]
          field_simp
        simp only [e1, e2, e3, b]
        ring
      simp only [inner]
      rw [integral_const_mul]
      have k : ((h ^ ((d : ℝ) * δ / 2) : ℝ) : ℂ) * ((((2 * Real.pi * h) ^ d : ℝ) : ℂ)⁻¹ *
          ((((h ^ δ) ^ d : ℝ) : ℂ) * ((((h ^ δ) ^ d : ℝ) : ℂ) * ((h ^ (-(d : ℝ) * δ / 2) : ℝ) : ℂ))))
          = (((2 * Real.pi * h ^ (1 - 2 * δ)) ^ d : ℝ) : ℂ)⁻¹ := by
        have r : h ^ ((d : ℝ) * δ / 2) * (((2 * Real.pi * h) ^ d)⁻¹ *
            ((h ^ δ) ^ d * ((h ^ δ) ^ d * h ^ (-(d : ℝ) * δ / 2))))
            = ((2 * Real.pi * h ^ (1 - 2 * δ)) ^ d)⁻¹ := by
          have q : h ^ ((d : ℝ) * δ / 2) * h ^ (-(d : ℝ) * δ / 2) = 1 := by
            rw [← Real.rpow_add hh]
            convert Real.rpow_zero h using 2; ring
          have h5 : h ^ (1 - 2 * δ) = h / (h ^ δ) ^ 2 := by
            rw [Real.rpow_sub hh, Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hh.le]
            congr 2
            push_cast; ring
          have p : (2 * Real.pi * (h / (h ^ δ) ^ 2)) ^ d = (2 * Real.pi * h) ^ d / ((h ^ δ) ^ d * (h ^ δ) ^ d) := by
            rw [← mul_pow, ← div_pow]; congr 1; ring
          rw [h5, p, inv_div, div_eq_mul_inv]
          ring_nf at q ⊢
          linear_combination (Real.pi⁻¹ ^ d * h⁻¹ ^ d * (1 / 2 : ℝ) ^ d * (h ^ δ) ^ (d * 2)) * q
        have := congrArg (fun t : ℝ => (t : ℂ)) r
        simpa only [Complex.ofReal_mul, Complex.ofReal_inv] using this
      rw [← k]
      ring
  · intro d h δ C a hh hC _ _ hx hξ b
    have key : ∀ (f : ℝ → ℂ) (t : ℝ), ‖deriv f (h ^ δ * t)‖ ≤ C * h ^ (-δ) →
        ‖deriv (fun s => f (h ^ δ * s)) t‖ ≤ C := by
      intro f t hf
      rw [deriv_comp_mul_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ h ^ δ * (C * h ^ (-δ)) := mul_le_mul_of_nonneg_left hf (by positivity)
        _ = C := by
          rw [Real.rpow_neg hh.le]
          have : h ^ δ ≠ 0 := by positivity
          field_simp
    constructor
    · intro x ξ i
      simp only [b, upd]
      exact key (fun s => a (Function.update (h ^ δ • x) i s) (h ^ δ • ξ)) (x i)
        (hx (h ^ δ • x) (h ^ δ • ξ) i)
    · intro x ξ i
      simp only [b, upd]
      exact key (fun s => a (h ^ δ • x) (Function.update (h ^ δ • ξ) i s)) (ξ i)
        (hξ (h ^ δ • x) (h ^ δ • ξ) i)
  · intro h δ hh h1 h0 h2
    refine ⟨Real.rpow_le_one hh.le h1 (by linarith), ?_, ?_⟩
    · rw [← Real.rpow_mul hh.le]; congr 1; ring
    · rw [← Real.rpow_mul hh.le]; congr 1; ring
  · intro d h a x y dot K
    simp only [K]
    rw [map_mul, ← integral_conj]
    congr 1
    · rw [map_inv₀, Complex.conj_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have e : dot (y - x) ξ = -dot (x - y) ξ := by
      simp only [dot, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply]; ring
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, e, add_comm y x]
    congr 2
    push_cast; ring
  · intro d h δ a x ξ hh _ _ lapX lapXi b
    have key : ∀ (f : ℝ → ℂ) (c t : ℝ),
        deriv (deriv (fun s => f (c * s))) t = (c : ℂ) ^ 2 * deriv (deriv f) (c * t) := by
      intro f c t
      have : deriv (fun s => f (c * s)) = fun s => c • deriv f (c * s) := by
        funext s; exact deriv_comp_mul_left c f s
      rw [this, deriv_fun_const_smul_field, deriv_comp_mul_left, smul_smul, Complex.real_smul]
      push_cast; ring
    have e1 : lapX b x ξ = ((h ^ δ : ℝ) : ℂ) ^ 2 * lapX a (h ^ δ • x) (h ^ δ • ξ) := by
      simp only [lapX, b, Finset.mul_sum, upd]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact key (fun s => a (Function.update (h ^ δ • x) i s) (h ^ δ • ξ)) (h ^ δ) (x i)
    have e2 : lapXi b x ξ = ((h ^ δ : ℝ) : ℂ) ^ 2 * lapXi a (h ^ δ • x) (h ^ δ • ξ) := by
      simp only [lapXi, b, Finset.mul_sum, upd]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact key (fun s => a (h ^ δ • x) (Function.update (h ^ δ • ξ) i s)) (h ^ δ) (ξ i)
    have r : h ^ (1 - 2 * δ) * (h ^ δ) ^ 2 = h := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
      conv_rhs => rw [← Real.rpow_one h]
      congr 1
      push_cast; ring
    have r' := congrArg (fun t : ℝ => (t : ℂ)) r
    simp only [Complex.ofReal_mul, Complex.ofReal_pow] at r'
    rw [e1, e2, ← mul_add, ← mul_assoc, r']
  · intro h x ξ hh
    have hS : 0 < Real.sqrt (Real.pi * h) := by
      have := Real.pi_pos
      positivity
    have I0 : Integrable (fun u : ℝ => Real.exp (-u ^ 2 / h)) :=
      Integrable.of_integral_ne_zero (by rw [g0 h hh]; exact hS.ne')
    have I2 : ∀ y : ℝ, Integrable (fun u : ℝ => (y + u) ^ 2 * Real.exp (-u ^ 2 / h)) := fun y =>
      Integrable.of_integral_ne_zero (by rw [gi h y hh]; positivity)
    have inner : ∀ u : ℝ, (∫ v : ℝ, ((x + u) ^ 2 + (ξ + v) ^ 2) * Real.exp (-(u ^ 2 + v ^ 2) / h))
        = Real.sqrt (Real.pi * h) * ((x + u) ^ 2 * Real.exp (-u ^ 2 / h))
          + Real.sqrt (Real.pi * h) * (ξ ^ 2 + h / 2) * Real.exp (-u ^ 2 / h) := by
      intro u
      have : (fun v : ℝ => ((x + u) ^ 2 + (ξ + v) ^ 2) * Real.exp (-(u ^ 2 + v ^ 2) / h))
          = fun v => ((x + u) ^ 2 * Real.exp (-u ^ 2 / h)) * Real.exp (-v ^ 2 / h)
            + Real.exp (-u ^ 2 / h) * ((ξ + v) ^ 2 * Real.exp (-v ^ 2 / h)) := by
        funext v
        rw [neg_add, add_div, Real.exp_add]; ring
      rw [this, integral_add (I0.const_mul _) ((I2 ξ).const_mul _), integral_const_mul,
        integral_const_mul, g0 h hh, gi h ξ hh]
      ring
    simp only [inner]
    rw [integral_add ((I2 x).const_mul _) (I0.const_mul _), integral_const_mul,
      integral_const_mul, g0 h hh, gi h x hh]
    have s2 := Real.sq_sqrt (show 0 ≤ Real.pi * h by positivity)
    have : Real.pi * h ≠ 0 := by positivity
    rw [inv_mul_eq_iff_eq_mul₀ this]
    linear_combination (x ^ 2 + ξ ^ 2 + h) * s2
