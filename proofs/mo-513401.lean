import OMAStatements.S_mo_513401
import Mathlib

namespace OMA_H_O
open OMA.S_mo_513401

lemma n1 (s μ ν : ℂ) : grGammaRatio s (-μ) ν = grGammaRatio s μ ν := by
  unfold grGammaRatio
  rw [show s + -μ + ν = s - μ + ν by ring, show s + -μ - ν = s - μ - ν by ring,
    show s - -μ + ν = s + μ + ν by ring, show s - -μ - ν = s + μ - ν by ring]
  ring

lemma n2 (s μ ν : ℂ) : grGammaRatio s μ (-ν) = grGammaRatio s μ ν := by
  unfold grGammaRatio
  rw [show s + μ + -ν = s + μ - ν by ring, show s + μ - -ν = s + μ + ν by ring,
    show s - μ + -ν = s - μ - ν by ring, show s - μ - -ν = s - μ + ν by ring]
  ring

lemma n3 (s μ ν : ℂ) : grGammaRatio s ν μ = grGammaRatio s μ ν := by
  unfold grGammaRatio
  rw [show s + ν + μ = s + μ + ν by ring, show s + ν - μ = s - μ + ν by ring,
    show s - ν + μ = s + μ - ν by ring, show s - ν - μ = s - μ - ν by ring]
  ring

lemma two_conj (z : ℂ) : starRingEnd ℂ ((2:ℂ) ^ z) = (2:ℂ) ^ (starRingEnd ℂ z) := by
  have h : (2:ℂ).arg ≠ Real.pi := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.arg_ofReal_of_nonneg (by norm_num)]
    exact Real.pi_ne_zero.symm
  rw [Complex.cpow_conj _ _ h, Complex.conj_ofNat]

lemma n4 (s μ ν : ℂ) : starRingEnd ℂ (grGammaRatio s μ ν) =
    grGammaRatio (starRingEnd ℂ s) (starRingEnd ℂ μ) (starRingEnd ℂ ν) := by
  unfold grGammaRatio
  simp only [map_mul, map_div₀, two_conj, ← Complex.Gamma_conj, map_add, map_sub, Complex.conj_ofNat]

lemma dg (z : ℂ) (h : 0 < z.re) : DifferentiableAt ℂ Complex.Gamma z := by
  apply Complex.differentiableAt_Gamma
  intro m hm
  rw [hm] at h
  simp at h
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma n5 (s μ ν : ℂ) (h : |μ.re| + |ν.re| < s.re) :
    DifferentiableAt ℂ (fun z ↦ grGammaRatio z μ ν) s ∧ grGammaRatio s μ ν ≠ 0 := by
  have a1 := le_abs_self μ.re
  have a2 := neg_abs_le μ.re
  have a3 := le_abs_self ν.re
  have a4 := neg_abs_le ν.re
  have h0 : 0 < s.re := by linarith [abs_nonneg μ.re, abs_nonneg ν.re]
  have h1 : 0 < ((s + μ + ν) / 2).re := by simp; linarith
  have h2 : 0 < ((s + μ - ν) / 2).re := by simp; linarith
  have h3 : 0 < ((s - μ + ν) / 2).re := by simp; linarith
  have h4 : 0 < ((s - μ - ν) / 2).re := by simp; linarith
  have g0 := Complex.Gamma_ne_zero_of_re_pos h0
  constructor
  · unfold grGammaRatio
    have e0 : DifferentiableAt ℂ (fun z : ℂ => (2:ℂ) ^ (z - 3)) s :=
      DifferentiableAt.const_cpow (by fun_prop) (Or.inl two_ne_zero)
    have e1 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma ((z + μ + ν) / 2)) s :=
      DifferentiableAt.comp s (dg _ h1) (f := fun z : ℂ => (z + μ + ν) / 2) (by fun_prop)
    have e2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma ((z + μ - ν) / 2)) s :=
      DifferentiableAt.comp s (dg _ h2) (f := fun z : ℂ => (z + μ - ν) / 2) (by fun_prop)
    have e3 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma ((z - μ + ν) / 2)) s :=
      DifferentiableAt.comp s (dg _ h3) (f := fun z : ℂ => (z - μ + ν) / 2) (by fun_prop)
    have e4 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma ((z - μ - ν) / 2)) s :=
      DifferentiableAt.comp s (dg _ h4) (f := fun z : ℂ => (z - μ - ν) / 2) (by fun_prop)
    exact ((((e0.div (dg _ h0) g0).mul e1).mul e2).mul e3).mul e4
  · unfold grGammaRatio
    have p : (2:ℂ) ^ (s - 3) ≠ 0 := by simp [Complex.cpow_eq_zero_iff]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero p g0)
      (Complex.Gamma_ne_zero_of_re_pos h1)) (Complex.Gamma_ne_zero_of_re_pos h2))
      (Complex.Gamma_ne_zero_of_re_pos h3)) (Complex.Gamma_ne_zero_of_re_pos h4)

lemma sqpi : ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]

lemma n6 (s : ℂ) (h : 1 < s.re) : grGammaRatio s (1 / 2) (1 / 2) =
    (Real.pi : ℂ) * (2 : ℂ) ^ (-s) * Complex.Gamma (s - 1) := by
  have g0 := Complex.Gamma_ne_zero_of_re_pos (show 0 < s.re by linarith)
  have d1 := Complex.Gamma_mul_Gamma_add_half (s / 2)
  have d2 := Complex.Gamma_mul_Gamma_add_half ((s - 1) / 2)
  rw [show 2 * (s / 2) = s by ring, show s / 2 + 1 / 2 = (s + 1) / 2 by ring] at d1
  rw [show 2 * ((s - 1) / 2) = s - 1 by ring, show (s - 1) / 2 + 1 / 2 = s / 2 by ring] at d2
  have p : (2:ℂ) ^ (-s) = (2:ℂ) ^ (s - 3) * (2:ℂ) ^ (1 - s) * (2:ℂ) ^ (1 - (s - 1)) := by
    rw [← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_add _ _ two_ne_zero]
    congr 1; ring
  unfold grGammaRatio
  rw [show s + 1 / 2 + 1 / 2 = s + 1 by ring, show s + 1 / 2 - 1 / 2 = s by ring,
    show s - 1 / 2 + 1 / 2 = s by ring, show s - 1 / 2 - 1 / 2 = s - 1 by ring, p, ← sqpi]
  calc _ = (2:ℂ) ^ (s - 3) / Complex.Gamma s *
        (Complex.Gamma (s / 2) * Complex.Gamma ((s + 1) / 2)) *
        (Complex.Gamma ((s - 1) / 2) * Complex.Gamma (s / 2)) := by ring
    _ = _ := by rw [d1, d2]; field_simp

lemma n7 (s : ℂ) (h : 1 < s.re) :
    (∫ x in Set.Ioi (0 : ℝ), ((besselKHalf x : ℂ) ^ 2) * (x : ℂ) ^ (s - 1)) =
      (Real.pi : ℂ) * (2 : ℂ) ^ (-s) * Complex.Gamma (s - 1) := by
  have e : ∀ x ∈ Set.Ioi (0:ℝ), ((besselKHalf x : ℂ) ^ 2) * (x : ℂ) ^ (s - 1) =
      ((Real.pi : ℂ) / 2) * ((x:ℂ) ^ ((s - 1) - 1) * Complex.exp (-(2 * x))) := by
    intro x hx
    have hx : 0 < x := hx
    have hc : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have q : besselKHalf x ^ 2 = Real.pi / (2 * x) * Real.exp (-(2 * x)) := by
      unfold besselKHalf
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have w : (x:ℂ) ^ (s - 1) = (x:ℂ) ^ (s - 1 - 1) * x := by
      rw [Complex.cpow_sub (s - 1) 1 hc, Complex.cpow_one, div_mul_cancel₀ _ hc]
    rw [← Complex.ofReal_pow, q, w]
    push_cast
    field_simp
  have k := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s - 1) (r := 2)
    (by simp; linarith) (by norm_num)
  push_cast at k
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi e,
    MeasureTheory.integral_const_mul, k]
  have p : (1 / 2 : ℂ) ^ (s - 1) = 2 * (2:ℂ) ^ (-s) := by
    rw [one_div, Complex.inv_cpow _ _ (by
      rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.arg_ofReal_of_nonneg (by norm_num)]
      exact Real.pi_ne_zero.symm), ← Complex.cpow_neg, show -(s - 1) = 1 + -s by ring,
      Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  rw [p]; ring

lemma n8 (f g : ℝ → ℂ) (s : ℂ) :
    (∫ x in Set.Ioi (0 : ℝ), whittakerZero f x * whittakerZero g x * (x : ℂ) ^ (s - 1)) =
      ((2 : ℂ) ^ (s + 1) / (Real.pi : ℂ)) *
        (∫ u in Set.Ioi (0 : ℝ), f u * g u * (u : ℂ) ^ s) := by
  have c := MeasureTheory.integral_comp_mul_left_Ioi
    (fun x : ℝ => whittakerZero f x * whittakerZero g x * (x : ℂ) ^ (s - 1)) 0
    (show (0:ℝ) < 2 by norm_num)
  rw [mul_zero] at c
  have e : ∀ x ∈ Set.Ioi (0:ℝ), (fun x : ℝ => whittakerZero f x * whittakerZero g x *
      (x : ℂ) ^ (s - 1)) (2 * x) = ((2:ℂ) ^ s / Real.pi) * (f x * g x * (x:ℂ) ^ s) := by
    intro x hx
    have hx : 0 < x := hx
    have hc : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have q : ((Real.sqrt (2 * x / Real.pi) : ℝ):ℂ) * ((Real.sqrt (2 * x / Real.pi) : ℝ):ℂ)
        = 2 * x / Real.pi := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
    have w : ((2 * x : ℝ) : ℂ) ^ (s - 1) = (2:ℂ) ^ s * (x:ℂ) ^ s / (2 * x) := by
      rw [Complex.cpow_sub _ _ (by exact_mod_cast (by positivity : (2 * x) ≠ 0)), Complex.cpow_one,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) hx.le]
      push_cast; rfl
    simp only [whittakerZero]
    rw [show 2 * x / 2 = x by ring, w]
    calc _ = (((Real.sqrt (2 * x / Real.pi) : ℝ):ℂ) * ((Real.sqrt (2 * x / Real.pi) : ℝ):ℂ)) *
          (f x * g x) * ((2:ℂ) ^ s * (x:ℂ) ^ s / (2 * x)) := by ring
      _ = _ := by rw [q]; field_simp
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi e,
    MeasureTheory.integral_const_mul, Complex.real_smul] at c
  rw [Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  push_cast at c
  linear_combination (-2 : ℂ) * c

lemma n9 (x : ℝ) (hx : 0 < x) :
    whittakerZero (fun u ↦ (besselKHalf u : ℂ)) x = Complex.exp (-(x : ℂ) / 2) := by
  have hp := Real.pi_pos
  have q : Real.sqrt (x / Real.pi) * besselKHalf (x / 2) = Real.exp (-x / 2) := by
    unfold besselKHalf
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity),
      show x / Real.pi * (Real.pi / (2 * (x / 2))) = 1 by field_simp, Real.sqrt_one, one_mul]
    congr 1; ring
  simp only [whittakerZero]
  rw [← Complex.ofReal_mul, q]; push_cast; rfl

lemma n10 (s : ℂ) (h : 0 < s.re) : (∫ x in Set.Ioi (0 : ℝ),
    whittakerZero (fun u ↦ (besselKHalf u : ℂ)) x *
      whittakerZero (fun u ↦ (besselKHalf u : ℂ)) x * (x : ℂ) ^ (s - 1)) = Complex.Gamma s := by
  have e : ∀ x ∈ Set.Ioi (0:ℝ), whittakerZero (fun u ↦ (besselKHalf u : ℂ)) x *
      whittakerZero (fun u ↦ (besselKHalf u : ℂ)) x * (x : ℂ) ^ (s - 1) =
      (x:ℂ) ^ (s - 1) * Complex.exp (-(1 * x)) := by
    intro x hx
    rw [n9 x hx, ← Complex.exp_add, mul_comm]
    congr 2; ring
  have k := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s) (r := 1) h (by norm_num)
  rw [Complex.ofReal_one] at k
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi e, k]
  simp

lemma n11 : grGammaRatio (1 / 2) 0 0 =
    (2 : ℂ) ^ (-(5 / 2 : ℂ)) * Complex.Gamma (1 / 4) ^ 4 / (Real.sqrt Real.pi : ℂ) := by
  have q : Complex.Gamma (1 / 2) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [← Real.Gamma_one_half_eq, ← Complex.Gamma_ofReal]; norm_num
  unfold grGammaRatio
  simp only [add_zero, sub_zero]
  rw [q, show (1 / 2 : ℂ) / 2 = 1 / 4 by norm_num, show (1 / 2 : ℂ) - 3 = -(5 / 2) by norm_num]
  ring

end OMA_H_O

open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_513401.main := by
  refine ⟨fun s μ ν => ⟨n1 s μ ν, n2 s μ ν, n3 s μ ν, n4 s μ ν⟩, fun t r₁ r₂ => ⟨?_, ?_, n3 _ _ _ ▸ rfl, ?_⟩,
    n5, fun s h => ⟨n6 s h, (n7 s h).trans (n6 s h).symm⟩, n8, fun s h => ⟨n9, n10 s h⟩, n11⟩
  · rw [neg_mul, n1]
  · rw [neg_mul, n2]
  · rw [← Complex.conj_eq_iff_im, n4]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, n1, n2, map_div₀, map_one,
      Complex.conj_ofNat]
