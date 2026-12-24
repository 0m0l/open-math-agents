import OMAStatements.S_mo_418650
import Mathlib

namespace OMA_Helpers
open Real MeasureTheory OMA.S_mo_418650

lemma int2 {a : ℝ} (ha : 0 < a) : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq ha (s := 2) (by norm_num)
  simpa using h

lemma moment {a : ℝ} (ha : 0 < a) :
    2 * a * ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = ∫ x : ℝ, Real.exp (-a * x ^ 2) := by
  have h0 := integrable_exp_neg_mul_sq ha
  have h2 := int2 ha
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x * Real.exp (-a * x ^ 2))
      (Real.exp (-a * x ^ 2) - 2 * a * (x ^ 2 * Real.exp (-a * x ^ 2))) x := by
    intro x
    have h := (hasDerivAt_id' x).mul ((((hasDerivAt_id' x).pow 2).const_mul (-a)).exp)
    refine h.congr_deriv ?_
    simp
    ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (h0.sub (h2.const_mul (2 * a)))
    (integrable_mul_exp_neg_mul_sq ha)
  rw [integral_sub h0 (h2.const_mul _), integral_const_mul] at h
  linarith

lemma norm_const {a τ : ℝ} (ha : 0 < a) (ht : 0 < τ) :
    (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * √(4 * a * τ) * ∫ x : ℝ, Real.exp (-a * x ^ 2) = 1 := by
  have hp := Real.pi_pos
  rw [integral_gaussian, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, mul_assoc,
    ← Real.sqrt_mul (by positivity)]
  have : 4 * a * τ * (Real.pi / a) = 4 * Real.pi * τ := by field_simp
  rw [this]
  exact inv_mul_cancel₀ (by positivity)

lemma exp_fa {s : ℝ} (hs : 0 < s) (y : ℝ) :
    Real.exp (-(y - (1 / 2 : ℝ) * Real.log s)) = √s * Real.exp (-y) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs, ← Real.exp_add]
  congr 1
  ring

lemma normalized {a τ : ℝ} (ha : 0 < a) (ht : 0 < τ) :
    (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) *
      ∫ x : ℝ, Real.exp (-(a * x ^ 2 - (1 / 2 : ℝ) * Real.log (4 * a * τ))) = 1 := by
  have hs : 0 < 4 * a * τ := by positivity
  simp_rw [exp_fa hs]
  rw [integral_const_mul, ← mul_assoc]
  simpa only [neg_mul] using norm_const ha ht

lemma entropy {a τ : ℝ} (ha : 0 < a) (ht : 0 < τ) :
    wEntropy1D 0 τ (fun x => a * x ^ 2 - (1 / 2 : ℝ) * Real.log (4 * a * τ)) =
      (1 / 2 : ℝ) * (4 * a * τ - 1 - Real.log (4 * a * τ)) := by
  have hs : 0 < 4 * a * τ := by positivity
  have hn := norm_const ha ht
  have hm := moment ha
  have hd : ∀ x : ℝ, deriv (fun x => a * x ^ 2 - (1 / 2 : ℝ) * Real.log (4 * a * τ)) x
      = 2 * a * x := by
    intro x
    have h := (((hasDerivAt_id' x).pow 2).const_mul a).sub_const
      ((1 / 2 : ℝ) * Real.log (4 * a * τ))
    refine (h.congr_deriv ?_).deriv
    simp
    ring
  unfold wEntropy1D wIntegrand1D
  simp_rw [hd, exp_fa hs]
  set K := (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * √(4 * a * τ) with hK
  set L := Real.log (4 * a * τ)
  have e : ∀ x : ℝ, (τ * (0 + (2 * a * x) ^ 2) + (a * x ^ 2 - 1 / 2 * L) - 1) *
      ((4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * (√(4 * a * τ) * Real.exp (-(a * x ^ 2)))) =
      (K * (4 * a ^ 2 * τ + a)) * (x ^ 2 * Real.exp (-a * x ^ 2)) +
      (K * (- (1 / 2) * L - 1)) * Real.exp (-a * x ^ 2) := by
    intro x
    rw [hK, neg_mul a]
    ring
  simp_rw [e]
  rw [integral_add ((int2 ha).const_mul _) ((integrable_exp_neg_mul_sq ha).const_mul _),
    integral_const_mul, integral_const_mul]
  rw [← hm] at hn ⊢
  linear_combination (2 * a * τ + 1 / 2 - 1 / 2 * L - 1) * hn

end OMA_Helpers

open Real MeasureTheory OMA.S_mo_418650 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_418650.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n τ ht f1
    have ha : 0 < 1 / (4 * τ) := by positivity
    have h1 : 4 * (1 / (4 * τ)) * τ = 1 := by field_simp
    have hf : f1 = fun x => 1 / (4 * τ) * x ^ 2 -
        (1 / 2 : ℝ) * Real.log (4 * (1 / (4 * τ)) * τ) := by
      funext x
      rw [h1, Real.log_one]
      simp only [f1]
      ring
    have hE : wEntropy1D 0 τ f1 = 0 := by
      rw [hf, entropy ha ht, h1, Real.log_one]
      norm_num
    refine ⟨?_, hE, by simp [hE]⟩
    rw [hf]
    exact normalized ha ht
  · intro n c τ R gSq f hc ht
    have hp := Real.pi_pos
    have h1 : 4 * Real.pi * (c * τ) = c * (4 * Real.pi * τ) := by ring
    have h2 : c * τ * (c⁻¹ * R + c⁻¹ * gSq) = τ * (R + gSq) := by field_simp
    have h3 : c ^ (-((n : ℝ) / 2)) * c ^ ((n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hc]
      simp
    rw [h1, h2, Real.mul_rpow hc.le (by positivity)]
    linear_combination ((τ * (R + gSq) + f - (n : ℝ)) *
        (4 * Real.pi * τ) ^ (-((n : ℝ) / 2)) * Real.exp (-f)) * h3
  · intro a τ ha ht fa
    have hs : 0 < 4 * a * τ := by positivity
    have hE : wEntropy1D 0 τ fa = _ := entropy ha ht
    refine ⟨normalized ha ht, hE, ?_, ?_⟩
    · rw [hE]
      linarith [Real.log_le_sub_one_of_pos hs]
    · rw [hE]
      constructor
      · intro h
        by_contra hne
        have h1 : 4 * a * τ ≠ 1 := by
          intro h1
          apply hne
          field_simp
          linarith
        linarith [Real.log_lt_sub_one_of_pos hs h1]
      · intro h
        have h1 : 4 * a * τ = 1 := by
          rw [h]
          field_simp
        rw [h1, Real.log_one]
        norm_num
  · intro Rmin C τ0 _ h0
    refine ⟨?_, ?_⟩
    · intro τ ht s hs
      have h1 := Real.log_le_sub_one_of_pos hs
      have h2 := mul_le_mul_of_nonneg_left (min_le_left (Rmin - C) 0) ht.1.le
      have h3 := mul_le_mul_of_nonpos_right ht.2 (min_le_right (Rmin - C) 0)
      linarith
    · intro hR B
      refine ⟨(|B| + 1) / (-Rmin), div_pos (by positivity) (by linarith), ?_⟩
      have h : (|B| + 1) / (-Rmin) * Rmin = -(|B| + 1) := by
        have := hR.ne
        field_simp
      rw [h, Real.log_one]
      linarith [neg_abs_le B]
  · intro R τ f x ht hf u
    have hp := Real.pi_pos
    have hP : 0 < 4 * Real.pi * τ := by positivity
    have hu : (u x) ^ 2 = (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(f x)) := by
      simp only [u]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hP.le, ← Real.exp_nat_mul]
      congr 2
      · norm_num
      · push_cast
        ring
    have hd : deriv u x = u x * (-(deriv f x / 2)) := by
      have h := ((hf.hasDerivAt.div_const 2).neg.exp).const_mul
        ((4 * Real.pi * τ) ^ (-(1 / 4 : ℝ)))
      refine h.deriv.trans ?_
      simp only [u, Pi.neg_apply]
      ring
    have hl : Real.log ((u x) ^ 2) = -(1 / 2) * Real.log (4 * Real.pi * τ) - f x := by
      rw [hu, Real.log_mul (Real.rpow_pos_of_pos hP _).ne' (Real.exp_pos _).ne',
        Real.log_rpow hP, Real.log_exp]
      ring
    refine ⟨hu, ?_⟩
    unfold wIntegrand1D
    rw [hl, hd, ← hu]
    ring
