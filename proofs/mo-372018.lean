import OMAStatements.S_mo_372018

open OMA.S_mo_372018

namespace OMA.P_mo_372018

open MeasureTheory ProbabilityTheory

lemma part1 (ψ : Space → ℂ) (ξ : Space) (t b : ℝ) :
    Complex.exp ((t * radius ξ : ℝ) * Complex.I) *
        transform (fun x => ψ (x - (b, 0, t))) ξ = phase ξ t b * transform ψ ξ := by
  have key : (fun x : Space => Complex.exp (-(x.1 * ξ.1 + x.2.1 * ξ.2.1 + x.2.2 * ξ.2.2 : ℝ) *
      Complex.I) * ψ (x - (b, 0, t))) = fun x => Complex.exp (-((b * ξ.1 + t * ξ.2.2 : ℝ) : ℂ) *
      Complex.I) * (fun y : Space => Complex.exp (-(y.1 * ξ.1 + y.2.1 * ξ.2.1 + y.2.2 * ξ.2.2 : ℝ) *
      Complex.I) * ψ y) (-((b, 0, t) : Space) + x) := by
    funext x
    rw [sub_eq_neg_add]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  haveI : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := inferInstance
  haveI : (volume : Measure Space).IsAddLeftInvariant := Measure.prod.instIsAddLeftInvariant
  unfold transform
  rw [key, integral_const_mul, integral_add_left_eq_self (μ := volume)
    (fun y : Space => Complex.exp (-(y.1 * ξ.1 + y.2.1 * ξ.2.1 + y.2.2 * ξ.2.2 : ℝ) *
      Complex.I) * ψ y) (-((b, 0, t) : Space))]
  rw [← mul_assoc, ← Complex.exp_add]
  unfold phase
  congr 1
  congr 1
  push_cast; ring

lemma re_formula (s A : ℝ) (hs : 0 < s) :
    (-Complex.exp (((A : ℂ) * Complex.I - s) * ((0 : ℝ) : ℂ)) / ((A : ℂ) * Complex.I - s)).re
      = s / (s ^ 2 + A ^ 2) := by
  have hd : s ^ 2 + A ^ 2 ≠ 0 := by positivity
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [Complex.div_re]
  simp [Complex.normSq_apply]
  field_simp

lemma kernel_eq (ξ : Space) (h1 : ξ.1 ≠ 0) :
    kernel ξ = (ξ.1 ^ 2 / 2) / ((ξ.1 ^ 2 / 2) ^ 2 + (radius ξ - ξ.2.2) ^ 2) := by
  have hs : 0 < ξ.1 ^ 2 / 2 := by positivity
  have hin : ∀ t ∈ Set.Ioi (0 : ℝ), (∫ b : ℝ, phase ξ t b ∂gaussianReal 0 t.toNNReal) =
      Complex.exp ((((radius ξ - ξ.2.2 : ℝ) : ℂ) * Complex.I - ((ξ.1 ^ 2 / 2 : ℝ) : ℂ)) * t) := by
    intro t ht
    have h2 : ∀ b : ℝ, phase ξ t b = Complex.exp ((t * (radius ξ - ξ.2.2) : ℝ) * Complex.I) *
        Complex.exp (((-ξ.1 : ℝ) : ℂ) * b * Complex.I) := by
      intro b; unfold phase; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [h2]
    rw [integral_const_mul, ← charFun_apply_real, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    have ht' : (0 : ℝ) ≤ t := le_of_lt ht
    simp [Real.coe_toNNReal _ ht']
    ring
  unfold kernel
  rw [setIntegral_congr_fun measurableSet_Ioi hin]
  have hre : ((((radius ξ - ξ.2.2 : ℝ) : ℂ) * Complex.I - ((ξ.1 ^ 2 / 2 : ℝ) : ℂ))).re < 0 := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linarith
  rw [integral_exp_mul_complex_Ioi hre 0]
  exact re_formula _ _ hs

lemma det_eq (ε : ℝ) (ξ : Space) (hε : 0 < ε) :
    deterministic ε ξ = ε / (ε ^ 2 + (radius ξ - ξ.2.2) ^ 2) := by
  have h : ∀ t : ℝ, Complex.exp (-(ε : ℂ) * t) * phase ξ t 0 =
      Complex.exp ((((radius ξ - ξ.2.2 : ℝ) : ℂ) * Complex.I - (ε : ℂ)) * t) := by
    intro t; unfold phase; rw [← Complex.exp_add]; congr 1; push_cast; ring
  unfold deterministic
  simp_rw [h]
  have hre : ((((radius ξ - ξ.2.2 : ℝ) : ℂ) * Complex.I - (ε : ℂ))).re < 0 := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linarith
  rw [integral_exp_mul_complex_Ioi hre 0]
  exact re_formula _ _ hε

lemma part3 (a z δ : ℝ) (ha : |a| ≤ 1) (hz : 1 ≤ z) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (2 / 5) * Real.log (1 / δ) ≤ ∫ r in δ..1, r * kernel (r, a * r, z) := by
  have ha2 : a ^ 2 ≤ 1 := by
    have := abs_le.mp ha; nlinarith
  have hcongr : ∫ r in δ..1, r * kernel (r, a * r, z) = ∫ r in δ..1, r * ((r ^ 2 / 2) /
      ((r ^ 2 / 2) ^ 2 + (Real.sqrt (r ^ 2 + (a * r) ^ 2 + z ^ 2) - z) ^ 2)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hδ1] at hr
    have hr0 : r ≠ 0 := by have := hr.1; intro h; rw [h] at this; linarith
    simp only
    rw [kernel_eq (r, a * r, z) hr0]
    rfl
  rw [hcongr]
  have hlog : ∫ r in δ..1, (2 / 5 : ℝ) * r⁻¹ = (2 / 5) * Real.log (1 / δ) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hδ one_pos]
  rw [← hlog]
  apply intervalIntegral.integral_mono_on hδ1
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx
    rw [Set.uIcc_of_le hδ1] at hx
    have := hx.1
    simp only [id]
    intro h; rw [h] at this; linarith
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_id
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    rw [Set.uIcc_of_le hδ1] at hx
    have : 0 < x := lt_of_lt_of_le hδ hx.1
    positivity
  · intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hδ hr.1
    have hr1 : r ≤ 1 := hr.2
    set S := Real.sqrt (r ^ 2 + (a * r) ^ 2 + z ^ 2) with hS
    have hSge : z ≤ S := by
      rw [hS]
      calc z = Real.sqrt (z ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
    have hSle : S ≤ z + r ^ 2 := by
      rw [hS]
      calc Real.sqrt (r ^ 2 + (a * r) ^ 2 + z ^ 2) ≤ Real.sqrt ((z + r ^ 2) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r, mul_le_mul_of_nonneg_left ha2 (sq_nonneg r)])
        _ = z + r ^ 2 := Real.sqrt_sq (by positivity)
    have hA2 : (S - z) ^ 2 ≤ r ^ 4 := by nlinarith
    rw [show (2 / 5 : ℝ) * r⁻¹ = r * ((r ^ 2 / 2) / ((r ^ 2 / 2) ^ 2 + r ^ 4)) by
      field_simp; ring]
    gcongr

lemma part4 (a z δ ε : ℝ) (ha : |a| ≤ 1) (hz : 1 ≤ z) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    (∫ r in δ..1, r * deterministic ε (r, a * r, z)) ≤ 2 * z + 1 := by
  have ha2 : a ^ 2 ≤ 1 := by
    have := abs_le.mp ha; nlinarith
  set K := 2 * z + 1 with hK
  have hKpos : 0 < K := by linarith
  have hcongr : ∫ r in δ..1, r * deterministic ε (r, a * r, z) = ∫ r in δ..1, r * (ε /
      (ε ^ 2 + (Real.sqrt (r ^ 2 + (a * r) ^ 2 + z ^ 2) - z) ^ 2)) := by
    apply intervalIntegral.integral_congr
    intro r _
    simp only
    rw [det_eq ε (r, a * r, z) hε]
    rfl
  rw [hcongr]
  have hF : ∫ r in δ..1, r * (ε / (ε ^ 2 + (r ^ 2 / K) ^ 2)) =
      K / 2 * Real.arctan (1 ^ 2 / (K * ε)) - K / 2 * Real.arctan (δ ^ 2 / (K * ε)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => K / 2 * Real.arctan (x ^ 2 / (K * ε)))
      (f' := fun r => r * (ε / (ε ^ 2 + (r ^ 2 / K) ^ 2))) ?_ ?_
    · intro x _
      have := (((hasDerivAt_pow 2 x).div_const (K * ε)).arctan).const_mul (K / 2)
      refine this.congr_deriv ?_
      have hKe : K * ε ≠ 0 := by positivity
      norm_num
      field_simp
    · apply Continuous.intervalIntegrable
      apply Continuous.mul continuous_id
      apply Continuous.div continuous_const (by fun_prop)
      intro x; positivity
  have hle : ∫ r in δ..1, r * (ε / (ε ^ 2 + (Real.sqrt (r ^ 2 + (a * r) ^ 2 + z ^ 2) - z) ^ 2)) ≤
      ∫ r in δ..1, r * (ε / (ε ^ 2 + (r ^ 2 / K) ^ 2)) := by
    apply intervalIntegral.integral_mono_on hδ1
    · apply Continuous.intervalIntegrable
      apply Continuous.mul continuous_id
      apply Continuous.div continuous_const (by fun_prop)
      intro x; positivity
    · apply Continuous.intervalIntegrable
      apply Continuous.mul continuous_id
      apply Continuous.div continuous_const (by fun_prop)
      intro x; positivity
    · intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le hδ hr.1
      have hr1 : r ≤ 1 := hr.2
      set S := Real.sqrt (r ^ 2 + (a * r) ^ 2 + z ^ 2) with hS
      have hS2 : S ^ 2 = r ^ 2 + (a * r) ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
      have hSge : z ≤ S := by
        rw [hS]
        calc z = Real.sqrt (z ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
      have hSle : S ≤ z + 1 := by
        rw [hS]
        calc Real.sqrt (r ^ 2 + (a * r) ^ 2 + z ^ 2) ≤ Real.sqrt ((z + 1) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r, mul_le_mul_of_nonneg_left ha2 (sq_nonneg r)])
          _ = z + 1 := Real.sqrt_sq (by positivity)
      have hlow : r ^ 2 / K ≤ S - z := by
        rw [div_le_iff₀ hKpos]
        nlinarith [mul_le_mul_of_nonneg_right hSle (sub_nonneg.mpr hSge), sq_nonneg (a * r)]
      have hsq : (r ^ 2 / K) ^ 2 ≤ (S - z) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) hlow
      gcongr
  rw [hF] at hle
  have h1 : Real.arctan (1 ^ 2 / (K * ε)) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have h2 : 0 ≤ Real.arctan (δ ^ 2 / (K * ε)) := Real.arctan_nonneg.mpr (by positivity)
  have h3 := Real.pi_le_four
  nlinarith

end OMA.P_mo_372018

theorem OMA.solution : type_of% @OMA.S_mo_372018.main :=
  ⟨OMA.P_mo_372018.part1, OMA.P_mo_372018.kernel_eq, OMA.P_mo_372018.part3,
    OMA.P_mo_372018.part4⟩
