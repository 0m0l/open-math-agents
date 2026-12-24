import OMAStatements.S_mo_453861
import Mathlib

namespace H453861
open MeasureTheory intervalIntegral OMA.S_mo_453861

noncomputable def W (l x y : ℝ) : ℝ := ((1 + l * |x - y|) ^ 2)⁻¹ * Real.cos (l * |x - y|)

lemma K_re (l x y : ℝ) : (K l x y).re = W l x y := by
  unfold K W
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma K_cont (l : ℝ) (hl : 0 < l) : Continuous (fun p : ℝ × ℝ => K l p.1 p.2) := by
  unfold K
  refine Continuous.mul (Continuous.inv₀ (by fun_prop) (fun p => ?_)) (by fun_prop)
  exact Complex.ofReal_ne_zero.2 (by positivity)

lemma W_cont (l : ℝ) (hl : 0 < l) (x : ℝ) : Continuous (fun y => W l x y) := by
  unfold W
  refine Continuous.mul (Continuous.inv₀ (by fun_prop) (fun y => by positivity)) (by fun_prop)

lemma inner_lb (l : ℝ) (hl : 1 < l) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    1 / (6 * l) ≤ ∫ y in (0:ℝ)..1, W l x y * Real.cos (l * (x - y)) := by
  have hl0 : 0 < l := by linarith
  have hGc : Continuous (fun y => W l x y * Real.cos (l * (x - y))) :=
    (W_cont l hl0 x).mul (by fun_prop)
  have hcos : ∀ y, Real.cos (l * |x - y|) = Real.cos (l * (x - y)) := fun y => by
    rw [← Real.cos_abs (l * (x - y)), abs_mul, abs_of_pos hl0]
  have hG0 : ∀ y, 0 ≤ W l x y * Real.cos (l * (x - y)) := fun y => by
    unfold W
    rw [hcos, mul_assoc]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  have hGlb : ∀ y, |x - y| ≤ 1 / (2 * l) → 1 / 3 ≤ W l x y * Real.cos (l * (x - y)) := by
    intro y hy
    have h1 : l * |x - y| ≤ 1 / 2 := by
      calc l * |x - y| ≤ l * (1 / (2 * l)) := by gcongr
        _ = 1 / 2 := by field_simp
    have h0 : 0 ≤ l * |x - y| := by positivity
    have hc : 7 / 8 ≤ Real.cos (l * (x - y)) := by
      rw [← hcos]
      have := Real.one_sub_sq_div_two_le_cos (x := l * |x - y|)
      nlinarith
    have hi : (4 / 9 : ℝ) ≤ ((1 + l * |x - y|) ^ 2)⁻¹ := by
      rw [show (4 / 9 : ℝ) = (9 / 4)⁻¹ by norm_num]
      exact inv_anti₀ (by positivity) (by nlinarith)
    unfold W
    rw [hcos, mul_assoc]
    calc (1 / 3 : ℝ) ≤ 4 / 9 * (7 / 8 * (7 / 8)) := by norm_num
      _ ≤ _ := by gcongr
  have hd : 1 / (2 * l) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hd0 : 0 < 1 / (2 * l) := by positivity
  obtain ⟨a, ha0, hb1, hy⟩ : ∃ a : ℝ, 0 ≤ a ∧ a + 1 / (2 * l) ≤ 1 ∧
      ∀ y ∈ Set.Icc a (a + 1 / (2 * l)), |x - y| ≤ 1 / (2 * l) := by
    by_cases h : x ≤ 1 / 2
    · refine ⟨x, hx.1, by linarith, ?_⟩
      intro y hy
      have h1 := hy.1
      have h2 := hy.2
      rw [abs_le]; constructor <;> linarith
    · refine ⟨x - 1 / (2 * l), by linarith, by linarith [hx.2], ?_⟩
      intro y hy
      have h1 := hy.1
      have h2 := hy.2
      rw [abs_le]; constructor <;> linarith
  have hint : (∫ y in a..(a + 1 / (2 * l)), (1 / 3 : ℝ)) = 1 / (6 * l) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  have hi1 : IntervalIntegrable (fun y => W l x y * Real.cos (l * (x - y))) volume a
      (a + 1 / (2 * l)) := hGc.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y => W l x y * Real.cos (l * (x - y))) volume 0 1 :=
    hGc.intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun _ : ℝ => (1 / 3 : ℝ)) volume a (a + 1 / (2 * l)) :=
    intervalIntegrable_const
  have s1 : (∫ y in a..(a + 1 / (2 * l)), (1 / 3 : ℝ)) ≤
      ∫ y in a..(a + 1 / (2 * l)), W l x y * Real.cos (l * (x - y)) :=
    intervalIntegral.integral_mono_on (by linarith) hi3 hi1 (fun y hy' => hGlb y (hy y hy'))
  have s2 : (∫ y in a..(a + 1 / (2 * l)), W l x y * Real.cos (l * (x - y))) ≤
      ∫ y in (0:ℝ)..1, W l x y * Real.cos (l * (x - y)) :=
    intervalIntegral.integral_mono_interval ha0 (by linarith) hb1
      (Filter.Eventually.of_forall hG0) hi2
  linarith

lemma re_T (l : ℝ) (hl : 0 < l) (x : ℝ) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ y in (0:ℝ)..1, K l x y * (g y : ℂ)).re = ∫ y in (0:ℝ)..1, W l x y * g y := by
  have h1 : Continuous (fun y : ℝ => K l x y) := by
    unfold K
    refine Continuous.mul (Continuous.inv₀ (by fun_prop) (fun p => ?_)) (by fun_prop)
    exact Complex.ofReal_ne_zero.2 (by positivity)
  have hc : Continuous (fun y => K l x y * (g y : ℂ)) :=
    h1.mul (Complex.continuous_ofReal.comp hg)
  have hi : IntervalIntegrable (fun y => K l x y * (g y : ℂ)) volume 0 1 :=
    hc.intervalIntegrable 0 1
  have h : (∫ y in (0:ℝ)..1, (K l x y * (g y : ℂ)).re) =
      (∫ y in (0:ℝ)..1, K l x y * (g y : ℂ)).re :=
    Complex.reCLM.intervalIntegral_comp_comm hi
  rw [← h]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [Complex.re_mul_ofReal, K_re]

lemma T_cont (l : ℝ) (hl : 0 < l) (g : ℝ → ℝ) (hg : Continuous g) :
    Continuous (fun x => ‖∫ y in (0:ℝ)..1, K l x y * (g y : ℂ)‖) := by
  have h : Continuous (Function.uncurry fun x y : ℝ => K l x y * (g y : ℂ)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => K l p.1 p.2 * (g p.2 : ℂ)) :=
      (K_cont l hl).mul (Complex.continuous_ofReal.comp (hg.comp continuous_snd))
    exact h1
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 1).norm

lemma pointwise (l : ℝ) (hl : 1 < l) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    1 / (6 * l) ≤ ‖∫ y in (0:ℝ)..1, K l x y * ((Real.cos (l * y) : ℝ) : ℂ)‖ +
      ‖∫ y in (0:ℝ)..1, K l x y * ((Real.sin (l * y) : ℝ) : ℂ)‖ := by
  have hl0 : 0 < l := by linarith
  have hcc : Continuous (fun y : ℝ => Real.cos (l * y)) := by fun_prop
  have hsc : Continuous (fun y : ℝ => Real.sin (l * y)) := by fun_prop
  have h1 := re_T l hl0 x _ hcc
  have h2 := re_T l hl0 x _ hsc
  have hW := W_cont l hl0 x
  have key : Real.cos (l * x) * (∫ y in (0:ℝ)..1, W l x y * Real.cos (l * y)) +
      Real.sin (l * x) * (∫ y in (0:ℝ)..1, W l x y * Real.sin (l * y)) =
      ∫ y in (0:ℝ)..1, W l x y * Real.cos (l * (x - y)) := by
    have i1 : IntervalIntegrable (fun y => Real.cos (l * x) * (W l x y * Real.cos (l * y)))
        volume 0 1 := (continuous_const.mul (hW.mul hcc)).intervalIntegrable 0 1
    have i2 : IntervalIntegrable (fun y => Real.sin (l * x) * (W l x y * Real.sin (l * y)))
        volume 0 1 := (continuous_const.mul (hW.mul hsc)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add i1 i2]
    refine intervalIntegral.integral_congr fun y _ => ?_
    show Real.cos (l * x) * (W l x y * Real.cos (l * y)) +
      Real.sin (l * x) * (W l x y * Real.sin (l * y)) = W l x y * Real.cos (l * (x - y))
    rw [mul_sub, Real.cos_sub]
    ring
  have b1 : Real.cos (l * x) * (∫ y in (0:ℝ)..1, W l x y * Real.cos (l * y)) ≤
      ‖∫ y in (0:ℝ)..1, K l x y * ((Real.cos (l * y) : ℝ) : ℂ)‖ := by
    rw [← h1]
    calc _ ≤ |Real.cos (l * x) * (∫ y in (0:ℝ)..1, K l x y * ((Real.cos (l * y) : ℝ) : ℂ)).re| :=
          le_abs_self _
      _ = |Real.cos (l * x)| * |(∫ y in (0:ℝ)..1, K l x y * ((Real.cos (l * y) : ℝ) : ℂ)).re| :=
          abs_mul _ _
      _ ≤ 1 * ‖∫ y in (0:ℝ)..1, K l x y * ((Real.cos (l * y) : ℝ) : ℂ)‖ :=
          mul_le_mul (Real.abs_cos_le_one _) (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have b2 : Real.sin (l * x) * (∫ y in (0:ℝ)..1, W l x y * Real.sin (l * y)) ≤
      ‖∫ y in (0:ℝ)..1, K l x y * ((Real.sin (l * y) : ℝ) : ℂ)‖ := by
    rw [← h2]
    calc _ ≤ |Real.sin (l * x) * (∫ y in (0:ℝ)..1, K l x y * ((Real.sin (l * y) : ℝ) : ℂ)).re| :=
          le_abs_self _
      _ = |Real.sin (l * x)| * |(∫ y in (0:ℝ)..1, K l x y * ((Real.sin (l * y) : ℝ) : ℂ)).re| :=
          abs_mul _ _
      _ ≤ 1 * ‖∫ y in (0:ℝ)..1, K l x y * ((Real.sin (l * y) : ℝ) : ℂ)‖ :=
          mul_le_mul (Real.abs_sin_le_one _) (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have := inner_lb l hl x hx
  linarith

theorem sol : ∃ c : ℝ, 0 < c ∧ ∀ l : ℝ, 1 < l → ∃ f : ℝ → ℂ, Measurable f ∧
    (∀ y, ‖f y‖ ≤ 1) ∧
    c / l ≤ ∫ x in (0:ℝ)..1, ‖∫ y in (0:ℝ)..1, K l x y * f y‖ := by
  refine ⟨1 / 12, by norm_num, fun l hl => ?_⟩
  have hl0 : 0 < l := by linarith
  have hcc : Continuous (fun y : ℝ => Real.cos (l * y)) := by fun_prop
  have hsc : Continuous (fun y : ℝ => Real.sin (l * y)) := by fun_prop
  have c1 := T_cont l hl0 _ hcc
  have c2 := T_cont l hl0 _ hsc
  have hsum : 1 / (6 * l) ≤ (∫ x in (0:ℝ)..1,
      ‖∫ y in (0:ℝ)..1, K l x y * ((Real.cos (l * y) : ℝ) : ℂ)‖) +
      ∫ x in (0:ℝ)..1, ‖∫ y in (0:ℝ)..1, K l x y * ((Real.sin (l * y) : ℝ) : ℂ)‖ := by
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable 0 1) (c2.intervalIntegrable 0 1)]
    calc 1 / (6 * l) = ∫ x in (0:ℝ)..1, 1 / (6 * l) := by simp
      _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          ((c1.add c2).intervalIntegrable 0 1) (fun x hx => pointwise l hl x hx)
  have he : 1 / (6 * l) = 1 / 12 / l + 1 / 12 / l := by field_simp; ring
  by_cases h : 1 / 12 / l ≤ ∫ x in (0:ℝ)..1,
      ‖∫ y in (0:ℝ)..1, K l x y * ((Real.cos (l * y) : ℝ) : ℂ)‖
  · refine ⟨fun y => ((Real.cos (l * y) : ℝ) : ℂ),
      (Complex.continuous_ofReal.comp hcc).measurable, fun y => ?_, h⟩
    rw [Complex.norm_real]
    exact Real.abs_cos_le_one _
  · refine ⟨fun y => ((Real.sin (l * y) : ℝ) : ℂ),
      (Complex.continuous_ofReal.comp hsc).measurable, fun y => ?_, ?_⟩
    · rw [Complex.norm_real]
      exact Real.abs_sin_le_one _
    · linarith

end H453861

theorem OMA.solution : type_of% @OMA.S_mo_453861.main := H453861.sol
