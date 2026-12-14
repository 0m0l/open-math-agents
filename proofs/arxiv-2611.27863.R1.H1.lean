import OMAReductions.R_arxiv_2611_27863_R1

-- Step arxiv-2611.27863.R1.H1: hypothesis H1 of reduction arxiv-2611.27863.R1
-- Credit: @aren209

open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal NNReal

namespace H1Proof

/-! ### Section 1: Elementary Gamma and Beta-prime identities -/

private lemma gamma_gt_one_of_le_half {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) :
    1 < Real.Gamma p := by
  have hp1_pos : 0 < p + 1 := by linarith only [hp₀]
  have hGamma_eq : Real.Gamma (p + 1) = ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ p := by
    rw [Real.Gamma_eq_integral hp1_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [add_sub_cancel_right]
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ p) (Ioi 0) := by
    refine (OMA.R_arxiv_2611_27863_R1.integrableOn_exp_neg_mul_rpow one_pos hp1_pos).congr_fun
      (fun t _ => ?_) measurableSet_Ioi
    dsimp only
    rw [show (-1 : ℝ) * t = -t by ring, add_sub_cancel_right, mul_comm]
  have hsplit : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ p) =
      (∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ p) +
        ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ p := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono Ioc_subset_Ioi_self le_rfl)
        (hint.mono (Ioi_subset_Ioi zero_le_one) le_rfl)]
  have hint_left : IntegrableOn (fun t : ℝ => t ^ (1 / 2 : ℝ) - t ^ (3 / 2 : ℝ)) (Ioc 0 1) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    refine ContinuousOn.sub ?_ ?_
    · exact Continuous.continuousOn (Real.continuous_rpow_const (by norm_num))
    · exact Continuous.continuousOn (Real.continuous_rpow_const (by norm_num))
  have hleft_val : (∫ t in Ioc (0 : ℝ) 1, t ^ (1 / 2 : ℝ) - t ^ (3 / 2 : ℝ)) = 4 / 15 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * x ^ (3 / 2 : ℝ) - (2 / 5 : ℝ) * x ^ (5 / 2 : ℝ))
          (t ^ (1 / 2 : ℝ) - t ^ (3 / 2 : ℝ)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) (t ^ (1 / 2 : ℝ)) t := by
        have hd1 := (Real.hasDerivAt_rpow_const (x := t) (p := (3 / 2 : ℝ))
          (Or.inr (by norm_num : (1 : ℝ) ≤ 3 / 2))).const_mul (2 / 3 : ℝ)
        refine hd1.congr_deriv ?_
        rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
        ring
      have h2 : HasDerivAt (fun x : ℝ => (2 / 5 : ℝ) * x ^ (5 / 2 : ℝ)) (t ^ (3 / 2 : ℝ)) t := by
        have hd2 := (Real.hasDerivAt_rpow_const (x := t) (p := (5 / 2 : ℝ))
          (Or.inr (by norm_num : (1 : ℝ) ≤ 5 / 2))).const_mul (2 / 5 : ℝ)
        refine hd2.congr_deriv ?_
        rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]
        ring
      exact h1.sub h2
    have hint_iv : IntervalIntegrable (fun t : ℝ => t ^ (1 / 2 : ℝ) - t ^ (3 / 2 : ℝ)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.sub ?_ ?_)
      · exact Continuous.continuousOn (Real.continuous_rpow_const (by norm_num))
      · exact Continuous.continuousOn (Real.continuous_rpow_const (by norm_num))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_iv]
    simp only [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0), Real.one_rpow]
    norm_num
  have hleft_le : (4 / 15 : ℝ) ≤ ∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ p := by
    rw [← hleft_val]
    refine setIntegral_mono_on hint_left (hint.mono Ioc_subset_Ioi_self le_rfl)
      measurableSet_Ioc fun t ht => ?_
    have ht₀ : 0 < t := ht.1
    have ht₁ : t ≤ 1 := ht.2
    have hexp : 1 - t ≤ Real.exp (-t) := by linarith only [Real.add_one_le_exp (-t)]
    have hrpow : t ^ (1 / 2 : ℝ) ≤ t ^ p :=
      Real.rpow_le_rpow_of_exponent_ge ht₀ ht₁ hp₁
    have hmul_sub : t ^ (1 / 2 : ℝ) - t ^ (3 / 2 : ℝ) = (1 - t) * t ^ (1 / 2 : ℝ) := by
      have h32 : t ^ (3 / 2 : ℝ) = t * t ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add ht₀, Real.rpow_one]
      rw [h32]
      ring
    rw [hmul_sub]
    exact mul_le_mul hexp hrpow (Real.rpow_nonneg ht₀.le _) (Real.exp_pos _).le
  have hint_exp1 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 1) := by
    simpa [one_mul, neg_mul] using
      (OMA.R_arxiv_2611_27863_R1.integrableOn_exp_neg_mul_rpow one_pos one_pos).mono
        (Ioi_subset_Ioi zero_le_one) le_rfl
  have hright_val : (∫ t in Ioi (1 : ℝ), Real.exp (-t)) = Real.exp (-1) := by
    have hd : ∀ t ∈ Ici (1 : ℝ), HasDerivAt (fun s => -Real.exp (-s)) (Real.exp (-t)) t := by
      intro t _
      have h := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg
      exact h.congr_deriv (by ring)
    have ht : Tendsto (fun s : ℝ => -Real.exp (-s)) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
      simpa using h
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_exp1 ht, zero_sub, neg_neg]
  have hright_le : Real.exp (-1) ≤ ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ p := by
    rw [← hright_val]
    refine setIntegral_mono_on hint_exp1 (hint.mono (Ioi_subset_Ioi zero_le_one) le_rfl)
      measurableSet_Ioi fun t ht => ?_
    have ht₁ : 1 ≤ t := ht.out.le
    have h1tp : 1 ≤ t ^ p := Real.one_le_rpow ht₁ hp₀.le
    calc Real.exp (-t) = Real.exp (-t) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-t) * t ^ p := mul_le_mul_of_nonneg_left h1tp (Real.exp_pos _).le
  have hexp1_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
    have he3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos 1)]
    linarith only [he3]
  have hGp1_gt : (3 / 5 : ℝ) < Real.Gamma (p + 1) := by
    rw [hGamma_eq, hsplit]
    linarith only [hleft_le, hright_le, hexp1_gt]
  have hGp_pos : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp₀
  have hmul : Real.Gamma (p + 1) = p * Real.Gamma p := Real.Gamma_add_one hp₀.ne'
  have hp_le : p * Real.Gamma p ≤ (1 / 2) * Real.Gamma p :=
    mul_le_mul_of_nonneg_right hp₁ hGp_pos.le
  linarith only [hGp1_gt, hmul, hp_le]

private lemma beta_integral_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ => x ^ (α - 1) * (1 - x) ^ (β - 1)) (Ioo 0 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, x ^ (α - 1) * (1 - x) ^ (β - 1)) =
        Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) := by
  have hb_pos : 0 < ProbabilityTheory.beta α β := ProbabilityTheory.beta_pos hα hβ
  have hlin : ∫⁻ x in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 / ProbabilityTheory.beta α β * x ^ (α - 1) * (1 - x) ^ (β - 1)) = 1 := by
    rw [← ProbabilityTheory.lintegral_betaPDF]
    exact ProbabilityTheory.lintegral_betaPDF_eq_one hα hβ
  let F : ℝ → ℝ := fun x => 1 / ProbabilityTheory.beta α β * x ^ (α - 1) * (1 - x) ^ (β - 1)
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Ioo 0 1)) := by
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  have hF_nn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ F x := fun x hx =>
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx.1.le _))
      (Real.rpow_nonneg (by linarith only [hx.2]) _)
  have hF_fin : HasFiniteIntegral F (volume.restrict (Ioo 0 1)) := by
    rw [hasFiniteIntegral_iff_enorm]
    have heq : ∫⁻ x in Ioo (0 : ℝ) 1, ‖F x‖ₑ =
        ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (F x) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hF_nn x hx)]
    rw [heq, hlin]
    exact ENNReal.one_lt_top
  have hF_int : IntegrableOn F (Ioo 0 1) := ⟨hF_meas, hF_fin⟩
  have hF_val : (∫ x in Ioo (0 : ℝ) 1, F x) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx => hF_nn x hx)) hF_meas,
      hlin, ENNReal.toReal_one]
  have hG_eq : (fun x : ℝ => x ^ (α - 1) * (1 - x) ^ (β - 1)) =
      fun x => ProbabilityTheory.beta α β * F x := by
    ext x
    dsimp only [F]
    field_simp [hb_pos.ne']
  refine ⟨?_, ?_⟩
  · rw [hG_eq]
    exact hF_int.const_mul _
  · rw [hG_eq, integral_const_mul, hF_val, mul_one]
    rfl

private lemma beta_prime_integral_Ioi {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun u : ℝ => u ^ (α - 1) * (1 + u) ^ (-(α + β))) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), u ^ (α - 1) * (1 + u) ^ (-(α + β))) =
        Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) := by
  obtain ⟨hIoo_int, hIoo_val⟩ := beta_integral_Ioo hβ hα
  let f : ℝ → ℝ := fun u => (1 + u)⁻¹
  let f' : ℝ → ℝ := fun u => -(1 + u) ^ (-2 : ℤ)
  have himg : f '' Ioi 0 = Ioo 0 1 := by
    ext x
    simp only [mem_image, mem_Ioi, mem_Ioo, f]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨inv_pos.mpr (by linarith only [hu]), ?_⟩
      rw [inv_lt_one_iff₀]
      right
      linarith only [hu]
    · rintro ⟨hx0, hx1⟩
      refine ⟨x⁻¹ - 1, ?_, ?_⟩
      · have h : 1 < x⁻¹ := (one_lt_inv₀ hx0).mpr hx1
        linarith only [h]
      · simp only [add_sub_cancel, inv_inv]
  have hf' : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' u) (Ioi 0) u := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := by linarith only [mem_Ioi.mp hu]
    have hd : HasDerivAt f (-1 / (1 + u) ^ 2) u := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
      exact (h1.inv hu1).congr_deriv (by ring)
    have hd' : HasDerivAt f (f' u) u :=
      hd.congr_deriv (by dsimp only [f']; rw [zpow_neg, zpow_two]; ring)
    exact hd'.hasDerivWithinAt
  have hinj : InjOn f (Ioi 0) := by
    intro u hu v hv huv
    have hu1 : 0 < 1 + u := by linarith only [mem_Ioi.mp hu]
    have hv1 : 0 < 1 + v := by linarith only [mem_Ioi.mp hv]
    have h1 := inv_inj.mp huv
    linarith only [h1]
  have hcongr_fun : ∀ u ∈ Ioi (0 : ℝ),
      |f' u| • (fun x => x ^ (β - 1) * (1 - x) ^ (α - 1)) (f u) =
        u ^ (α - 1) * (1 + u) ^ (-(α + β)) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hu1 : 0 < 1 + u := by linarith only [hu0]
    have habs : |f' u| = (1 + u) ^ (-2 : ℝ) := by
      dsimp only [f']
      rw [abs_neg, abs_of_pos (zpow_pos hu1 _)]
      norm_cast
    have h1sub : 1 - (1 + u)⁻¹ = u * (1 + u)⁻¹ := by
      field_simp [hu1.ne']
      ring
    rw [smul_eq_mul, habs]
    dsimp only [f]
    rw [h1sub, Real.mul_rpow hu0.le (inv_pos.mpr hu1).le,
      Real.inv_rpow hu1.le, Real.inv_rpow hu1.le,
      ← Real.rpow_neg hu1.le, ← Real.rpow_neg hu1.le]
    calc (1 + u) ^ (-2 : ℝ) * ((1 + u) ^ (-(β - 1)) * (u ^ (α - 1) * (1 + u) ^ (-(α - 1))))
        = u ^ (α - 1) * ((1 + u) ^ (-2 : ℝ) * (1 + u) ^ (-(β - 1)) * (1 + u) ^ (-(α - 1))) := by ring
      _ = u ^ (α - 1) * (1 + u) ^ (-(α + β)) := by
          rw [← Real.rpow_add hu1, ← Real.rpow_add hu1]
          congr 2
          ring
  have h_int_iff := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hf' hinj (fun x => x ^ (β - 1) * (1 - x) ^ (α - 1))
  rw [himg] at h_int_iff
  have hint_res : IntegrableOn (fun u : ℝ => u ^ (α - 1) * (1 + u) ^ (-(α + β))) (Ioi 0) :=
    (h_int_iff.mp hIoo_int).congr_fun (fun u hu => hcongr_fun u hu) measurableSet_Ioi
  have hval := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hf' hinj (fun x => x ^ (β - 1) * (1 - x) ^ (α - 1))
  rw [himg] at hval
  have hval2 : (∫ u in Ioi (0 : ℝ), |f' u| • (fun x => x ^ (β - 1) * (1 - x) ^ (α - 1)) (f u)) =
      ∫ u in Ioi (0 : ℝ), u ^ (α - 1) * (1 + u) ^ (-(α + β)) :=
    setIntegral_congr_fun measurableSet_Ioi hcongr_fun
  refine ⟨hint_res, ?_⟩
  rw [← hval2, ← hval, hIoo_val]
  ring

private lemma rpow_neg_eq_beta_prime {p A : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hA : 0 < A) :
    IntegrableOn (fun u : ℝ => u ^ (-p) / (A + u)) (Ioi 0) ∧
      A ^ (-p) = (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
        ∫ u in Ioi (0 : ℝ), u ^ (-p) / (A + u) := by
  have h1p : 0 < 1 - p := by linarith only [hp₁]
  obtain ⟨hbp_int, hbp_val⟩ := beta_prime_integral_Ioi h1p hp₀
  have hsimp : (fun s : ℝ => s ^ ((1 - p) - 1) * (1 + s) ^ (-((1 - p) + p))) =
      fun s : ℝ => s ^ (-p) / (1 + s) := by
    ext s
    rw [show (1 - p) - 1 = -p by ring, show -((1 - p) + p) = (-1 : ℝ) by ring,
      Real.rpow_neg_one, div_eq_mul_inv]
  rw [hsimp] at hbp_int hbp_val
  rw [show (1 - p) + p = 1 by ring, Real.Gamma_one, div_one] at hbp_val
  have hint_scaled : IntegrableOn (fun u : ℝ => A ^ (-p - 1) * ((A⁻¹ * u) ^ (-p) / (1 + A⁻¹ * u))) (Ioi 0) := by
    have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun s : ℝ => s ^ (-p) / (1 + s)) 0 (inv_pos.mpr hA)).mpr
      (by simpa only [mul_zero] using hbp_int)
    exact hcomp.const_mul (A ^ (-p - 1))
  have hcongr_int : EqOn (fun u : ℝ => A ^ (-p - 1) * ((A⁻¹ * u) ^ (-p) / (1 + A⁻¹ * u)))
      (fun u : ℝ => u ^ (-p) / (A + u)) (Ioi 0) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    dsimp only
    rw [Real.mul_rpow (inv_pos.mpr hA).le hu0.le, Real.inv_rpow hA.le,
      show -p - 1 = -p + -1 by ring, Real.rpow_add hA, Real.rpow_neg_one]
    have hAA : A ^ (-p) * (A ^ (-p))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hA (-p)).ne'
    have hinv : (A ^ (-p) * A⁻¹) * ((A ^ (-p))⁻¹ * u ^ (-p) / (1 + A⁻¹ * u)) =
        (A ^ (-p) * (A ^ (-p))⁻¹) * (A⁻¹ * u ^ (-p) / (1 + A⁻¹ * u)) := by ring
    rw [hinv, hAA, one_mul]
    have h1 : 1 + A⁻¹ * u ≠ 0 := by positivity
    have h2 : A + u ≠ 0 := by positivity
    rw [div_eq_div_iff h1 h2]
    calc A⁻¹ * u ^ (-p) * (A + u)
        = (A⁻¹ * A) * u ^ (-p) + A⁻¹ * u * u ^ (-p) := by ring
      _ = 1 * u ^ (-p) + A⁻¹ * u * u ^ (-p) := by rw [inv_mul_cancel₀ hA.ne']
      _ = u ^ (-p) * (1 + A⁻¹ * u) := by ring
  have hint_res : IntegrableOn (fun u : ℝ => u ^ (-p) / (A + u)) (Ioi 0) :=
    hint_scaled.congr_fun hcongr_int measurableSet_Ioi
  have hval_sub := MeasureTheory.integral_comp_mul_left_Ioi (fun s : ℝ => s ^ (-p) / (1 + s)) 0 hA
  rw [mul_zero, smul_eq_mul, hbp_val] at hval_sub
  have hcongr_val : EqOn (fun s : ℝ => (A * s) ^ (-p) / (A + A * s))
      (fun s : ℝ => A ^ (-p - 1) * (s ^ (-p) / (1 + s))) (Ioi 0) := by
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    dsimp only
    rw [Real.mul_rpow hA.le hs0.le, show -p - 1 = -p + -1 by ring, Real.rpow_add hA,
      Real.rpow_neg_one]
    have : A + A * s = A * (1 + s) := by ring
    rw [this, div_eq_mul_inv, mul_inv]
    ring
  have hint_eval : (∫ u in Ioi (0 : ℝ), u ^ (-p) / (A + u)) =
      A ^ (-p) * (Real.Gamma (1 - p) * Real.Gamma p) := by
    calc (∫ u in Ioi (0 : ℝ), u ^ (-p) / (A + u))
        = A * ∫ s in Ioi (0 : ℝ), (A * s) ^ (-p) / (A + A * s) := by
          rw [MeasureTheory.integral_comp_mul_left_Ioi (fun u => u ^ (-p) / (A + u)) 0 hA,
            mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
      _ = A * ∫ s in Ioi (0 : ℝ), A ^ (-p - 1) * (s ^ (-p) / (1 + s)) := by
          congr 1
          exact setIntegral_congr_fun measurableSet_Ioi hcongr_val
      _ = A * (A ^ (-p - 1) * (Real.Gamma (1 - p) * Real.Gamma p)) := by
          rw [integral_const_mul, ← hbp_val]
      _ = A ^ (-p) * (Real.Gamma (1 - p) * Real.Gamma p) := by
          rw [show -p - 1 = -p + -1 by ring, Real.rpow_add hA, Real.rpow_neg_one]
          have : A * (A ^ (-p) * A⁻¹) = A ^ (-p) := by field_simp [hA.ne']
          rw [← mul_assoc, this]
  refine ⟨hint_res, ?_⟩
  have hG_pos : 0 < Real.Gamma (1 - p) * Real.Gamma p :=
    mul_pos (Real.Gamma_pos_of_pos h1p) (Real.Gamma_pos_of_pos hp₀)
  rw [hint_eval]
  field_simp [hG_pos.ne']

/-! ### Section 2: Shared Tonelli helper for nonnegative measurable functions -/

private lemma tonelli_swap_of_outer_right (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (F : ℝ → ℝ → ℝ) (hF_meas : Measurable (Function.uncurry F))
    (hF_nn : ∀ x y, 0 ≤ F x y)
    (hF_int_y : ∀ᵐ y ∂ν, Integrable (fun x => F x y) μ)
    (h_outer_y : Integrable (fun y => ∫ x, F x y ∂μ) ν) :
    Integrable (fun x => ∫ y, F x y ∂ν) μ ∧
      (∫ x, ∫ y, F x y ∂ν ∂μ) = ∫ y, ∫ x, F x y ∂μ ∂ν := by
  have hF_aem : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν) :=
    hF_meas.stronglyMeasurable.aestronglyMeasurable
  have h_fin : HasFiniteIntegral (Function.uncurry F) (μ.prod ν) := by
    rw [hasFiniteIntegral_iff_enorm]
    have h_enorm : (∫⁻ z : ℝ × ℝ, ‖Function.uncurry F z‖ₑ ∂(μ.prod ν)) =
        ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (Function.uncurry F z) ∂(μ.prod ν) := by
      refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
      have hnn : 0 ≤ Function.uncurry F z := hF_nn z.1 z.2
      dsimp only
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hnn]
    rw [h_enorm, lintegral_prod_symm (fun z => ENNReal.ofReal (Function.uncurry F z))
      (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable]
    have h_inner : (fun y => ∫⁻ x, ENNReal.ofReal (F x y) ∂μ) =ᵐ[ν]
        (fun y => ENNReal.ofReal (∫ x, F x y ∂μ)) := by
      refine hF_int_y.mono fun y hy => ?_
      exact (ofReal_integral_eq_lintegral_ofReal hy (ae_of_all _ fun x => hF_nn x y)).symm
    simp_rw [Function.uncurry_apply_pair]
    rw [lintegral_congr_ae h_inner, ← ofReal_integral_eq_lintegral_ofReal h_outer_y
      (ae_of_all _ fun y => integral_nonneg fun x => hF_nn x y)]
    exact ENNReal.ofReal_lt_top
  have hf_prod : Integrable (Function.uncurry F) (μ.prod ν) := ⟨hF_aem, h_fin⟩
  have hint_norm : Integrable (fun x => ∫ y, ‖Function.uncurry F (x, y)‖ ∂ν) μ :=
    ((integrable_prod_iff hf_prod.aestronglyMeasurable).mp hf_prod).2
  have hint_x : Integrable (fun x => ∫ y, F x y ∂ν) μ := by
    refine hint_norm.congr (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
    dsimp only
    rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (hF_nn x y)]
  exact ⟨hint_x, integral_integral_swap hf_prod⟩

/-! ### Section 3: Cauchy convolution and Step 1 (Cauchy integral -> Beta-prime) -/

private lemma cauchy_conv_integral (a : ℝ) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    Integrable (fun v : ℝ => ((a + v) ^ 2 + δ ^ 2)⁻¹ * (Real.pi⁻¹ * γ * (v ^ 2 + γ ^ 2)⁻¹)) ∧
      (∫ v : ℝ, ((a + v) ^ 2 + δ ^ 2)⁻¹ * (Real.pi⁻¹ * γ * (v ^ 2 + γ ^ 2)⁻¹)) =
        (δ + γ) / (δ * (a ^ 2 + (δ + γ) ^ 2)) := by
  have hint_base : Integrable (fun v : ℝ => (v ^ 2 + γ ^ 2)⁻¹) := by
    let γNN : ℝ≥0 := ⟨γ, hγ.le⟩
    have hγNN : (γNN : ℝ) = γ := rfl
    have hpdf := ProbabilityTheory.integrable_cauchyPDFReal 0 (γ := γNN)
    have heq : (fun v : ℝ => (v ^ 2 + γ ^ 2)⁻¹) =
        fun v => (Real.pi / γ) * ProbabilityTheory.cauchyPDFReal 0 γNN v := by
      ext v
      rw [ProbabilityTheory.cauchyPDFReal_def, sub_zero, hγNN]
      field_simp [Real.pi_pos.ne', hγ.ne']
    rw [heq]
    exact hpdf.const_mul _
  have hint_prod : Integrable (fun v : ℝ => ((a + v) ^ 2 + δ ^ 2)⁻¹ * (v ^ 2 + γ ^ 2)⁻¹) := by
    refine Integrable.mono (hint_base.const_mul (δ ^ 2)⁻¹) ?_ ?_
    · refine Measurable.aestronglyMeasurable (by fun_prop)
    · refine ae_of_all _ fun v => ?_
      have hden : δ ^ 2 ≤ (a + v) ^ 2 + δ ^ 2 := by nlinarith only [sq_nonneg (a + v)]
      have hinv : ((a + v) ^ 2 + δ ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr hden
      have hnn1 : 0 ≤ ((a + v) ^ 2 + δ ^ 2)⁻¹ * (v ^ 2 + γ ^ 2)⁻¹ := by positivity
      have hnn2 : 0 ≤ (δ ^ 2)⁻¹ * (v ^ 2 + γ ^ 2)⁻¹ := by positivity
      rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
      exact mul_le_mul_of_nonneg_right hinv (by positivity)
  have hint_full :
      Integrable (fun v : ℝ => ((a + v) ^ 2 + δ ^ 2)⁻¹ * (Real.pi⁻¹ * γ * (v ^ 2 + γ ^ 2)⁻¹)) := by
    have heq : (fun v : ℝ => ((a + v) ^ 2 + δ ^ 2)⁻¹ * (Real.pi⁻¹ * γ * (v ^ 2 + γ ^ 2)⁻¹)) =
        fun v => (Real.pi⁻¹ * γ) * (((a + v) ^ 2 + δ ^ 2)⁻¹ * (v ^ 2 + γ ^ 2)⁻¹) := by
      ext v; ring
    rw [heq]
    exact hint_prod.const_mul _
  refine ⟨hint_full, ?_⟩
  have hval_prod :
      (∫ v : ℝ, ((a + v) ^ 2 + δ ^ 2)⁻¹ * (v ^ 2 + γ ^ 2)⁻¹) =
        Real.pi * (δ + γ) / (δ * γ * (a ^ 2 + (δ + γ) ^ 2)) := by
    by_cases hdeg : a = 0 ∧ δ = γ
    · rcases hdeg with ⟨ha0, hdg⟩
      subst ha0
      rw [hdg]
      have hint_deg : Integrable (fun v : ℝ => ((0 + v) ^ 2 + γ ^ 2)⁻¹ * (v ^ 2 + γ ^ 2)⁻¹) := by
        simpa [hdg] using hint_prod
      let F : ℝ → ℝ := fun v =>
        v / (2 * γ ^ 2 * (v ^ 2 + γ ^ 2)) + (2 * γ ^ 3)⁻¹ * Real.arctan (v / γ)
      have hderiv : ∀ v : ℝ, HasDerivAt F (((0 + v) ^ 2 + γ ^ 2)⁻¹ * (v ^ 2 + γ ^ 2)⁻¹) v := by
        intro v
        have hvg : 0 < v ^ 2 + γ ^ 2 := by positivity
        have hd1 : HasDerivAt (fun x : ℝ => x / (2 * γ ^ 2 * (x ^ 2 + γ ^ 2)))
            ((2 * γ ^ 2 * (v ^ 2 + γ ^ 2) - v * (2 * γ ^ 2 * (2 * v))) /
              (2 * γ ^ 2 * (v ^ 2 + γ ^ 2)) ^ 2) v := by
          have hnum : HasDerivAt (fun x : ℝ => x) 1 v := hasDerivAt_id v
          have hsq : HasDerivAt (fun x : ℝ => x ^ 2 + γ ^ 2) (2 * v) v :=
            ((hasDerivAt_pow 2 v).add_const (γ ^ 2)).congr_deriv (by ring)
          have hden : HasDerivAt (fun x : ℝ => 2 * γ ^ 2 * (x ^ 2 + γ ^ 2)) (2 * γ ^ 2 * (2 * v)) v :=
            hsq.const_mul (2 * γ ^ 2)
          exact (hnum.div hden (by positivity)).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun x : ℝ => (2 * γ ^ 3)⁻¹ * Real.arctan (x / γ))
            ((2 * γ ^ 3)⁻¹ * ((1 + (v / γ) ^ 2)⁻¹ * γ⁻¹)) v :=
          (((Real.hasDerivAt_arctan' (v / γ)).comp v
            ((hasDerivAt_id v).div_const γ)).const_mul (2 * γ ^ 3)⁻¹).congr_deriv (by ring)
        exact (hd1.add hd2).congr_deriv (by
          field_simp [hγ.ne', hvg.ne']
          ring)
      have hlim1 : Tendsto (fun v : ℝ => v / (2 * γ ^ 2 * (v ^ 2 + γ ^ 2))) atTop (𝓝 0) := by
        have hle : ∀ v ≥ 1, |v / (2 * γ ^ 2 * (v ^ 2 + γ ^ 2))| ≤ (2 * γ ^ 2)⁻¹ * v⁻¹ := by
          intro v hv
          have hv0 : 0 < v := by linarith only [hv]
          rw [abs_of_nonneg (by positivity)]
          have h1 : v ^ 2 ≤ v ^ 2 + γ ^ 2 := by nlinarith only [sq_nonneg γ]
          rw [div_le_iff₀ (by positivity)]
          calc v ≤ (2 * γ ^ 2)⁻¹ * v⁻¹ * (2 * γ ^ 2 * v ^ 2) := by
                field_simp [hγ.ne', hv0.ne']
                exact le_rfl
            _ ≤ (2 * γ ^ 2)⁻¹ * v⁻¹ * (2 * γ ^ 2 * (v ^ 2 + γ ^ 2)) := by
                gcongr
        have hlim_rhs : Tendsto (fun v : ℝ => (2 * γ ^ 2)⁻¹ * v⁻¹) atTop (𝓝 0) := by
          have h := tendsto_inv_atTop_zero.const_mul (2 * γ ^ 2)⁻¹
          rw [mul_zero] at h
          exact h
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
        · exact Eventually.of_forall fun _ => norm_nonneg _
        · filter_upwards [Ici_mem_atTop (1 : ℝ)] with v hv
          simpa only [Real.norm_eq_abs, mul_zero] using hle v hv
      have hlim1_bot : Tendsto (fun v : ℝ => v / (2 * γ ^ 2 * (v ^ 2 + γ ^ 2))) atBot (𝓝 0) := by
        have hcomp : Tendsto (fun v : ℝ => -((-v) / (2 * γ ^ 2 * ((-v) ^ 2 + γ ^ 2)))) atBot (𝓝 (-0)) :=
          (hlim1.comp tendsto_neg_atBot_atTop).neg
        have heq : (fun v : ℝ => -((-v) / (2 * γ ^ 2 * ((-v) ^ 2 + γ ^ 2)))) =
            fun v => v / (2 * γ ^ 2 * (v ^ 2 + γ ^ 2)) := by
          ext v; ring
        rwa [heq, neg_zero] at hcomp
      have hlim_atan_top : Tendsto (fun v : ℝ => Real.arctan (v / γ)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (tendsto_id.atTop_div_const hγ)
      have hlim_atan_bot : Tendsto (fun v : ℝ => Real.arctan (v / γ)) atBot (𝓝 (-(Real.pi / 2))) := by
        have hcomp : Tendsto (fun v : ℝ => v / γ) atBot atBot := by
          have : (fun v : ℝ => v / γ) = fun v => γ⁻¹ * v := by ext v; ring
          rw [this]
          exact Tendsto.const_mul_atBot (inv_pos.mpr hγ) tendsto_id
        exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hcomp
      have hbot : Tendsto F atBot (𝓝 (0 + (2 * γ ^ 3)⁻¹ * (-(Real.pi / 2)))) :=
        hlim1_bot.add (hlim_atan_bot.const_mul _)
      have htop : Tendsto F atTop (𝓝 (0 + (2 * γ ^ 3)⁻¹ * (Real.pi / 2))) :=
        hlim1.add (hlim_atan_top.const_mul _)
      rw [integral_of_hasDerivAt_of_tendsto hderiv hint_deg hbot htop]
      field_simp [hγ.ne']
      ring
    · have hD1 : 0 < a ^ 2 + (δ - γ) ^ 2 := by
        rcases not_and_or.mp hdeg with ha | hdg
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hdg))
      have hD2 : 0 < a ^ 2 + (δ + γ) ^ 2 := by positivity
      let D0 : ℝ := (a ^ 2 + (δ - γ) ^ 2) * (a ^ 2 + (δ + γ) ^ 2)
      have hD0_pos : 0 < D0 := mul_pos hD1 hD2
      let A : ℝ := 2 * a / D0
      let B : ℝ := (a ^ 2 - δ ^ 2 + γ ^ 2) / D0
      let E : ℝ := (a ^ 2 + δ ^ 2 - γ ^ 2) / D0
      let F : ℝ → ℝ := fun v =>
        (A / 2) * Real.log (((a + v) ^ 2 + δ ^ 2) / (v ^ 2 + γ ^ 2)) +
          (B / δ) * Real.arctan ((a + v) / δ) + (E / γ) * Real.arctan (v / γ)
      have hderiv : ∀ v : ℝ, HasDerivAt F (((a + v) ^ 2 + δ ^ 2)⁻¹ * (v ^ 2 + γ ^ 2)⁻¹) v := by
        intro v
        have h1 : 0 < (a + v) ^ 2 + δ ^ 2 := by positivity
        have h2 : 0 < v ^ 2 + γ ^ 2 := by positivity
        have hq : HasDerivAt (fun x : ℝ => ((a + x) ^ 2 + δ ^ 2) / (x ^ 2 + γ ^ 2))
            ((2 * (a + v) * (v ^ 2 + γ ^ 2) - ((a + v) ^ 2 + δ ^ 2) * (2 * v)) /
              (v ^ 2 + γ ^ 2) ^ 2) v := by
          refine HasDerivAt.div ?_ ?_ h2.ne'
          · simpa using (((hasDerivAt_id v).const_add a).pow 2).add_const (δ ^ 2)
          · simpa using (hasDerivAt_pow 2 v).add_const (γ ^ 2)
        have hlog : HasDerivAt (fun x : ℝ => (A / 2) * Real.log (((a + x) ^ 2 + δ ^ 2) / (x ^ 2 + γ ^ 2)))
            ((A / 2) * (((2 * (a + v) * (v ^ 2 + γ ^ 2) - ((a + v) ^ 2 + δ ^ 2) * (2 * v)) /
              (v ^ 2 + γ ^ 2) ^ 2) / (((a + v) ^ 2 + δ ^ 2) / (v ^ 2 + γ ^ 2)))) v :=
          (hq.log (div_pos h1 h2).ne').const_mul _
        have hat1 : HasDerivAt (fun x : ℝ => (B / δ) * Real.arctan ((a + x) / δ))
            ((B / δ) * ((1 + ((a + v) / δ) ^ 2)⁻¹ * δ⁻¹)) v := by
          have hin : HasDerivAt (fun x : ℝ => (a + x) / δ) (1 / δ) v :=
            (((hasDerivAt_id v).const_add a).div_const δ).congr_deriv (by ring)
          exact (((Real.hasDerivAt_arctan' ((a + v) / δ)).comp v hin).const_mul (B / δ)).congr_deriv
            (by rw [one_div])
        have hat2 : HasDerivAt (fun x : ℝ => (E / γ) * Real.arctan (x / γ))
            ((E / γ) * ((1 + (v / γ) ^ 2)⁻¹ * γ⁻¹)) v :=
          (((Real.hasDerivAt_arctan' (v / γ)).comp v ((hasDerivAt_id v).div_const γ)).const_mul
            (E / γ)).congr_deriv (by ring)
        exact ((hlog.add hat1).add hat2).congr_deriv (by
          dsimp only [A, B, E, D0]
          field_simp [hδ.ne', hγ.ne', h1.ne', h2.ne', hD0_pos.ne']
          ring)
      have hratio_top : Tendsto (fun v : ℝ => ((a + v) ^ 2 + δ ^ 2) / (v ^ 2 + γ ^ 2)) atTop (𝓝 1) := by
        have heq : ∀ᶠ v : ℝ in atTop,
            ((a + v) ^ 2 + δ ^ 2) / (v ^ 2 + γ ^ 2) =
              ((a * v⁻¹ + 1) ^ 2 + δ ^ 2 * (v⁻¹) ^ 2) / (1 + γ ^ 2 * (v⁻¹) ^ 2) := by
          filter_upwards [Ioi_mem_atTop (0 : ℝ)] with v hv
          field_simp [(mem_Ioi.mp hv).ne', (by positivity : 0 < 1 + γ ^ 2 * (v⁻¹) ^ 2).ne',
            (by positivity : 0 < v ^ 2 + γ ^ 2).ne']
        refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
        have hlim : Tendsto (fun v : ℝ => ((a * v⁻¹ + 1) ^ 2 + δ ^ 2 * (v⁻¹) ^ 2) /
            (1 + γ ^ 2 * (v⁻¹) ^ 2)) atTop
            (𝓝 (((a * 0 + 1) ^ 2 + δ ^ 2 * 0 ^ 2) / (1 + γ ^ 2 * 0 ^ 2))) := by
          refine Tendsto.div ?_ ?_ (by norm_num)
          · exact (((tendsto_inv_atTop_zero.const_mul a).add tendsto_const_nhds).pow 2).add
              ((tendsto_inv_atTop_zero.pow 2).const_mul _)
          · exact tendsto_const_nhds.add ((tendsto_inv_atTop_zero.pow 2).const_mul _)
        simpa only [mul_zero, zero_add, one_pow, zero_pow two_ne_zero, add_zero, div_one] using hlim
      have hratio_bot : Tendsto (fun v : ℝ => ((a + v) ^ 2 + δ ^ 2) / (v ^ 2 + γ ^ 2)) atBot (𝓝 1) := by
        have heq : ∀ᶠ v : ℝ in atBot,
            ((a + v) ^ 2 + δ ^ 2) / (v ^ 2 + γ ^ 2) =
              ((a * v⁻¹ + 1) ^ 2 + δ ^ 2 * (v⁻¹) ^ 2) / (1 + γ ^ 2 * (v⁻¹) ^ 2) := by
          filter_upwards [Iio_mem_atBot (0 : ℝ)] with v hv
          field_simp [(mem_Iio.mp hv).ne, (by positivity : 0 < 1 + γ ^ 2 * (v⁻¹) ^ 2).ne',
            (by positivity : 0 < v ^ 2 + γ ^ 2).ne']
        refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
        have hlim : Tendsto (fun v : ℝ => ((a * v⁻¹ + 1) ^ 2 + δ ^ 2 * (v⁻¹) ^ 2) /
            (1 + γ ^ 2 * (v⁻¹) ^ 2)) atBot
            (𝓝 (((a * 0 + 1) ^ 2 + δ ^ 2 * 0 ^ 2) / (1 + γ ^ 2 * 0 ^ 2))) := by
          refine Tendsto.div ?_ ?_ (by norm_num)
          · exact (((tendsto_inv_atBot_zero.const_mul a).add tendsto_const_nhds).pow 2).add
              ((tendsto_inv_atBot_zero.pow 2).const_mul _)
          · exact tendsto_const_nhds.add ((tendsto_inv_atBot_zero.pow 2).const_mul _)
        simpa only [mul_zero, zero_add, one_pow, zero_pow two_ne_zero, add_zero, div_one] using hlim
      have hlog_top : Tendsto (fun v : ℝ => (A / 2) * Real.log (((a + v) ^ 2 + δ ^ 2) / (v ^ 2 + γ ^ 2)))
          atTop (𝓝 0) := by
        have h := ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio_top).const_mul (A / 2)
        rw [Real.log_one, mul_zero] at h
        exact h
      have hlog_bot : Tendsto (fun v : ℝ => (A / 2) * Real.log (((a + v) ^ 2 + δ ^ 2) / (v ^ 2 + γ ^ 2)))
          atBot (𝓝 0) := by
        have h := ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio_bot).const_mul (A / 2)
        rw [Real.log_one, mul_zero] at h
        exact h
      have hat1_top : Tendsto (fun v : ℝ => Real.arctan ((a + v) / δ)) atTop (𝓝 (Real.pi / 2)) := by
        refine (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ?_
        have h_add : Tendsto (fun v : ℝ => a + v) atTop atTop :=
          tendsto_atTop.mpr fun b => (eventually_ge_atTop (b - a)).mono fun v hv => by linarith only [hv]
        exact h_add.atTop_div_const hδ
      have hat1_bot : Tendsto (fun v : ℝ => Real.arctan ((a + v) / δ)) atBot (𝓝 (-(Real.pi / 2))) := by
        refine (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ?_
        have : (fun v : ℝ => (a + v) / δ) = fun v => δ⁻¹ * (a + v) := by ext v; ring
        rw [this]
        have h_add : Tendsto (fun v : ℝ => a + v) atBot atBot :=
          tendsto_atBot.mpr fun b => (eventually_le_atBot (b - a)).mono fun v hv => by linarith only [hv]
        exact Tendsto.const_mul_atBot (inv_pos.mpr hδ) h_add
      have hat2_top : Tendsto (fun v : ℝ => Real.arctan (v / γ)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hγ)
      have hat2_bot : Tendsto (fun v : ℝ => Real.arctan (v / γ)) atBot (𝓝 (-(Real.pi / 2))) := by
        refine (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ?_
        have : (fun v : ℝ => v / γ) = fun v => γ⁻¹ * v := by ext v; ring
        rw [this]
        exact Tendsto.const_mul_atBot (inv_pos.mpr hγ) tendsto_id
      have hbot : Tendsto F atBot (𝓝 (0 + (B / δ) * (-(Real.pi / 2)) + (E / γ) * (-(Real.pi / 2)))) :=
        (hlog_bot.add (hat1_bot.const_mul _)).add (hat2_bot.const_mul _)
      have htop : Tendsto F atTop (𝓝 (0 + (B / δ) * (Real.pi / 2) + (E / γ) * (Real.pi / 2))) :=
        (hlog_top.add (hat1_top.const_mul _)).add (hat2_top.const_mul _)
      rw [integral_of_hasDerivAt_of_tendsto hderiv hint_prod hbot htop]
      dsimp only [B, E, D0]
      field_simp [hδ.ne', hγ.ne', hD0_pos.ne', hD2.ne']
      ring
  have heq : (fun v : ℝ => ((a + v) ^ 2 + δ ^ 2)⁻¹ * (Real.pi⁻¹ * γ * (v ^ 2 + γ ^ 2)⁻¹)) =
      fun v => (Real.pi⁻¹ * γ) * (((a + v) ^ 2 + δ ^ 2)⁻¹ * (v ^ 2 + γ ^ 2)⁻¹) := by
    ext v; ring
  rw [heq, integral_const_mul, hval_prod]
  field_simp [Real.pi_pos.ne', hδ.ne', hγ.ne', (by positivity : a ^ 2 + (δ + γ) ^ 2 ≠ 0)]

private noncomputable def chi (u : ℝ) : ℝ :=
  2 / (Real.sqrt (1 + u) + 1)

private lemma chi_pos {u : ℝ} (hu : 0 ≤ u) : 0 < chi u := by
  dsimp only [chi]
  positivity

private lemma chi_lt_one {u : ℝ} (hu : 0 < u) : chi u < 1 := by
  dsimp only [chi]
  have h1 : 1 < Real.sqrt (1 + u) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith only [hu]
  rw [div_lt_one (by positivity)]
  linarith only [h1]

private lemma chi_le_one {u : ℝ} (hu : 0 ≤ u) : chi u ≤ 1 := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · norm_num [chi]
  · exact (chi_lt_one hpos).le

private lemma strictAntiOn_chi : StrictAntiOn chi (Ici 0) := by
  intro u1 hu1 u2 hu2 hlt
  dsimp only [chi]
  have h1 : Real.sqrt (1 + u1) < Real.sqrt (1 + u2) :=
    Real.sqrt_lt_sqrt (by linarith only [mem_Ici.mp hu1]) (by linarith only [hlt])
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith only [h1])

private lemma chi_eq_sub {u : ℝ} (hu : 0 < u) :
    chi u = 2 * (Real.sqrt (1 + u) - 1) / u := by
  dsimp only [chi]
  have h1 : 0 < 1 + u := by linarith only [hu]
  have hsq : Real.sqrt (1 + u) ^ 2 = 1 + u := Real.sq_sqrt h1.le
  rw [div_eq_div_iff (by positivity) hu.ne']
  nlinarith only [hsq]

private lemma cauchy_moment_eq_beta_prime {p a ε : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hε : 0 < ε) :
    let w : ℝ := (a ^ 2 + (1 + ε) ^ 2 / 2)⁻¹
    let x : ℝ := (1 + ε)⁻¹
    let R : ℝ := 2 / (w * (1 + ε) ^ 2)
    let μ := ProbabilityTheory.cauchyMeasure 0 (Real.toNNReal (1 / Real.sqrt 2))
    (∫ v : ℝ, (ε / ((a + v) ^ 2 + ε ^ 2 / 2)) ^ p ∂μ) =
      (ε * w) ^ p * (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
        ∫ s in Ioi (0 : ℝ), s ^ (-p) / (1 + s) * (1 - x * chi (R * s)) ^ (-p) := by
  intro w x R μ
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hx_lt : x < 1 := by
    dsimp only [x]
    rw [inv_lt_one_iff₀]
    right
    linarith only [hε]
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have h1p : 0 < 1 - p := by linarith only [hp₁]
  have hGp_pos : 0 < Real.Gamma (1 - p) * Real.Gamma p :=
    mul_pos (Real.Gamma_pos_of_pos h1p) (Real.Gamma_pos_of_pos hp₀)
  let γ : ℝ := 1 / Real.sqrt 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  let γNN : ℝ≥0 := Real.toNNReal γ
  have hγNN_coe : (γNN : ℝ) = γ := Real.coe_toNNReal γ hγ_pos.le
  have hγNN_ne : γNN ≠ 0 := by
    intro h0
    have : (γNN : ℝ) = 0 := congrArg NNReal.toReal h0
    linarith only [this, hγ_pos, hγNN_coe]
  have hμ_eq : μ = volume.withDensity (ProbabilityTheory.cauchyPDF 0 γNN) :=
    ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 hγNN_ne
  have h_dens : (∫ v : ℝ, (ε / ((a + v) ^ 2 + ε ^ 2 / 2)) ^ p ∂μ) =
      ∫ v : ℝ, ProbabilityTheory.cauchyPDFReal 0 γNN v * (ε / ((a + v) ^ 2 + ε ^ 2 / 2)) ^ p := by
    rw [hμ_eq, integral_withDensity_eq_integral_toReal_smul
      (ProbabilityTheory.measurable_cauchyPDF 0 γNN)]
    · refine integral_congr_ae (ae_of_all _ fun v => ?_)
      dsimp only
      rw [ProbabilityTheory.cauchyPDF_def, ENNReal.toReal_ofReal
        (ProbabilityTheory.cauchyPDF_pos 0 hγNN_ne v).le, smul_eq_mul]
    · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [h_dens]
  let F : ℝ → ℝ → ℝ := fun v u =>
    if 0 < u then
      ε ^ p * (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
        ProbabilityTheory.cauchyPDFReal 0 γNN v * (u ^ (-p) / ((a + v) ^ 2 + ε ^ 2 / 2 + u))
    else 0
  have hF_meas2 : Measurable (Function.uncurry F) := by
    refine Measurable.ite (measurableSet_Ioi.preimage measurable_snd) ?_ measurable_const
    have m1 : Measurable (fun z : ℝ × ℝ => ε ^ p * (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
        ProbabilityTheory.cauchyPDFReal 0 γNN z.1) :=
      ((ProbabilityTheory.measurable_cauchyPDFReal 0 γNN).comp measurable_fst).const_mul _
    have m2 : Measurable (fun z : ℝ × ℝ => z.2 ^ (-p) / ((a + z.1) ^ 2 + ε ^ 2 / 2 + z.2)) :=
      (measurable_snd.pow_const (-p)).div
        ((((measurable_fst.const_add a).pow_const 2).add_const (ε ^ 2 / 2)).add measurable_snd)
    exact m1.mul m2
  have hF_nn : ∀ v u, 0 ≤ F v u := by
    intro v u
    dsimp only [F]
    split_ifs with hu
    · have hpdf := (ProbabilityTheory.cauchyPDF_pos 0 hγNN_ne v).le
      have hden : 0 < (a + v) ^ 2 + ε ^ 2 / 2 + u := by positivity
      positivity
    · exact le_rfl
  have h_inner_v : ∀ v : ℝ,
      (∫ u in Ioi (0 : ℝ), F v u) =
        ProbabilityTheory.cauchyPDFReal 0 γNN v * (ε / ((a + v) ^ 2 + ε ^ 2 / 2)) ^ p := by
    intro v
    have hA : 0 < (a + v) ^ 2 + ε ^ 2 / 2 := by positivity
    obtain ⟨_, hbp⟩ := rpow_neg_eq_beta_prime hp₀ hp₁ hA
    have hcongr : EqOn (F v) (fun u => ε ^ p * (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
        ProbabilityTheory.cauchyPDFReal 0 γNN v * (u ^ (-p) / ((a + v) ^ 2 + ε ^ 2 / 2 + u)))
        (Ioi 0) := by
      intro u hu
      dsimp only [F]
      rw [if_pos (mem_Ioi.mp hu)]
    have hrpow : (ε / ((a + v) ^ 2 + ε ^ 2 / 2)) ^ p =
        ε ^ p * ((a + v) ^ 2 + ε ^ 2 / 2) ^ (-p) := by
      rw [Real.div_rpow hε.le hA.le, div_eq_mul_inv, ← Real.rpow_neg hA.le]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hrpow, hbp]
    ring
  have h_outer_s_int : IntegrableOn
      (fun s : ℝ => s ^ (-p) / (1 + s) * (1 - x * chi (R * s)) ^ (-p)) (Ioi 0) := by
    obtain ⟨hbp_int, _⟩ := beta_prime_integral_Ioi h1p hp₀
    have hbp_int' : IntegrableOn (fun s : ℝ => s ^ (-p) / (1 + s)) (Ioi 0) := by
      refine hbp_int.congr_fun (fun s hs => ?_) measurableSet_Ioi
      dsimp only
      rw [show (1 - p) - 1 = -p by ring, show -((1 - p) + p) = (-1 : ℝ) by ring,
        Real.rpow_neg (by linarith only [mem_Ioi.mp hs] : 0 ≤ 1 + s), Real.rpow_one, div_eq_mul_inv]
    refine Integrable.mono (hbp_int'.const_mul ((1 - x) ^ (-p))) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      have mchi : Measurable (fun s : ℝ => chi (R * s)) := by
        dsimp only [chi]
        fun_prop
      exact ((measurable_id.pow_const (-p)).div (measurable_const.add measurable_id)).mul
        ((measurable_const.sub (mchi.const_mul x)).pow_const (-p))
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
      have hs0 : 0 < s := mem_Ioi.mp hs
      have hchi_bd : chi (R * s) ≤ 1 := chi_le_one (mul_pos hR_pos hs0).le
      have hchi_nn : 0 ≤ chi (R * s) := (chi_pos (mul_pos hR_pos hs0).le).le
      have h1x : 0 < 1 - x := by linarith only [hx_lt]
      have h1xc_le : 1 - x ≤ 1 - x * chi (R * s) := by nlinarith only [hx_pos, hchi_bd]
      have h1xc_lt : 1 - x * chi (R * s) ≤ 1 := by nlinarith only [hx_pos, hchi_nn]
      have hpow_le : (1 - x * chi (R * s)) ^ (-p) ≤ (1 - x) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos h1x h1xc_le (by linarith only [hp₀])
      have hbase_nn : 0 ≤ s ^ (-p) / (1 + s) := by positivity
      have hval_nn : 0 ≤ s ^ (-p) / (1 + s) * (1 - x * chi (R * s)) ^ (-p) :=
        mul_nonneg hbase_nn (Real.rpow_nonneg (by linarith only [h1x, h1xc_le]) _)
      rw [Real.norm_of_nonneg hval_nn, Real.norm_of_nonneg (mul_nonneg (by positivity) hbase_nn)]
      calc s ^ (-p) / (1 + s) * (1 - x * chi (R * s)) ^ (-p)
          ≤ s ^ (-p) / (1 + s) * (1 - x) ^ (-p) := mul_le_mul_of_nonneg_left hpow_le hbase_nn
        _ = (1 - x) ^ (-p) * (s ^ (-p) / (1 + s)) := mul_comm _ _
  have hF_int_u : ∀ᵐ u ∂(volume.restrict (Ioi 0)), Integrable (fun v => F v u) volume := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hδ : 0 < Real.sqrt (ε ^ 2 / 2 + u) := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨hc_int, _⟩ := cauchy_conv_integral a hδ hγ_pos
    have hpdf_eq : ∀ v, ProbabilityTheory.cauchyPDFReal 0 γNN v =
        Real.pi⁻¹ * γ * (v ^ 2 + γ ^ 2)⁻¹ := by
      intro v
      rw [ProbabilityTheory.cauchyPDFReal_def, sub_zero, hγNN_coe]
    have hcongr : (fun v => F v u) = fun v =>
        (ε ^ p * (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ * u ^ (-p)) *
          (((a + v) ^ 2 + (Real.sqrt (ε ^ 2 / 2 + u)) ^ 2)⁻¹ *
            (Real.pi⁻¹ * γ * (v ^ 2 + γ ^ 2)⁻¹)) := by
      ext v
      dsimp only [F]
      rw [if_pos hu0, hpdf_eq v, Real.sq_sqrt (by positivity)]
      ring
    rw [hcongr]
    exact hc_int.const_mul _
  have h_outer_u_eval : ∀ u ∈ Ioi (0 : ℝ),
      (∫ v : ℝ, F v u) =
        ε ^ p * (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
          u ^ (-p) * ((Real.sqrt (ε ^ 2 / 2 + u) + γ) /
            (Real.sqrt (ε ^ 2 / 2 + u) * (a ^ 2 + (Real.sqrt (ε ^ 2 / 2 + u) + γ) ^ 2))) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hδ : 0 < Real.sqrt (ε ^ 2 / 2 + u) := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨_, hc_val⟩ := cauchy_conv_integral a hδ hγ_pos
    have hpdf_eq : ∀ v, ProbabilityTheory.cauchyPDFReal 0 γNN v =
        Real.pi⁻¹ * γ * (v ^ 2 + γ ^ 2)⁻¹ := by
      intro v
      rw [ProbabilityTheory.cauchyPDFReal_def, sub_zero, hγNN_coe]
    have hcongr : (fun v => F v u) = fun v =>
        (ε ^ p * (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ * u ^ (-p)) *
          (((a + v) ^ 2 + (Real.sqrt (ε ^ 2 / 2 + u)) ^ 2)⁻¹ *
            (Real.pi⁻¹ * γ * (v ^ 2 + γ ^ 2)⁻¹)) := by
      ext v
      dsimp only [F]
      rw [if_pos hu0, hpdf_eq v, Real.sq_sqrt (by positivity)]
      ring
    rw [hcongr, integral_const_mul, hc_val]
  let g_u : ℝ → ℝ := fun u =>
    u ^ (-p) * ((Real.sqrt (ε ^ 2 / 2 + u) + γ) /
      (Real.sqrt (ε ^ 2 / 2 + u) * (a ^ 2 + (Real.sqrt (ε ^ 2 / 2 + u) + γ) ^ 2)))
  let sub : ℝ → ℝ := fun u => w * (u + Real.sqrt (ε ^ 2 + 2 * u) - ε)
  let sub' : ℝ → ℝ := fun u => w * (1 + 1 / Real.sqrt (ε ^ 2 + 2 * u))
  have hsub_img : sub '' Ioi 0 = Ioi 0 := by
    have hcont : ContinuousOn sub (Ici 0) := by
      dsimp only [sub]
      refine Continuous.continuousOn ?_
      fun_prop
    have hmono : StrictMonoOn sub (Ici 0) := by
      intro u1 hu1 u2 hu2 hlt
      dsimp only [sub]
      have hsq : Real.sqrt (ε ^ 2 + 2 * u1) < Real.sqrt (ε ^ 2 + 2 * u2) :=
        Real.sqrt_lt_sqrt (by linarith only [mem_Ici.mp hu1, sq_nonneg ε]) (by linarith only [hlt])
      nlinarith only [hw_pos, hlt, hsq]
    have htend : Tendsto sub atTop atTop := by
      refine tendsto_atTop.mpr fun B => ?_
      refine eventually_atTop.mpr ⟨max 0 (B / w + ε), fun u hu => ?_⟩
      have h1 : 0 ≤ Real.sqrt (ε ^ 2 + 2 * u) := Real.sqrt_nonneg _
      have h2 : B / w + ε ≤ u := (le_max_right _ _).trans hu
      have h3 : B ≤ w * (u - ε) := by
        calc B = w * (B / w) := by field_simp [hw_pos.ne']
          _ ≤ w * (u - ε) := mul_le_mul_of_nonneg_left (by linarith only [h2]) hw_pos.le
      dsimp only [sub]
      nlinarith only [h1, h3, hw_pos]
    have hsub0 : sub 0 = 0 := by
      dsimp only [sub]
      rw [mul_zero, add_zero, Real.sqrt_sq hε.le]
      ring
    rw [hcont.image_Ioi_of_strictMonoOn hmono htend, hsub0]
  have hsub' : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt sub (sub' u) (Ioi 0) u := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have harg : ε ^ 2 + 2 * u ≠ 0 := by positivity
    have hd_in : HasDerivAt (fun t => ε ^ 2 + 2 * t) 2 u := by
      simpa using ((hasDerivAt_id u).const_mul 2).const_add (ε ^ 2)
    have hd_sq : HasDerivAt (fun t => Real.sqrt (ε ^ 2 + 2 * t))
        (2 / (2 * Real.sqrt (ε ^ 2 + 2 * u))) u :=
      hd_in.sqrt harg
    have hd_full : HasDerivAt sub (w * (1 + 2 / (2 * Real.sqrt (ε ^ 2 + 2 * u)))) u :=
      (((hasDerivAt_id u).add hd_sq).sub_const ε).const_mul w
    have hsimp_d : w * (1 + 2 / (2 * Real.sqrt (ε ^ 2 + 2 * u))) = sub' u := by
      dsimp only [sub']
      ring
    rw [hsimp_d] at hd_full
    exact hd_full.hasDerivWithinAt
  have hsub_inj : InjOn sub (Ioi 0) := by
    intro u1 hu1 u2 hu2 heq
    have hmono : StrictMonoOn sub (Ioi 0) := by
      intro a1 ha1 a2 ha2 hlt
      dsimp only [sub]
      have hsq : Real.sqrt (ε ^ 2 + 2 * a1) < Real.sqrt (ε ^ 2 + 2 * a2) :=
        Real.sqrt_lt_sqrt (by linarith only [mem_Ioi.mp ha1, sq_nonneg ε]) (by linarith only [hlt])
      nlinarith only [hw_pos, hlt, hsq]
    exact hmono.injOn hu1 hu2 heq
  have hsub_id : ∀ u ∈ Ioi (0 : ℝ),
      |sub' u| • (fun s => s ^ (-p) / (1 + s) * (1 - x * chi (R * s)) ^ (-p)) (sub u) =
        w ^ (-p) * g_u u := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hsub_pos : 0 < sub u := by
      have hsq : ε < Real.sqrt (ε ^ 2 + 2 * u) := by
        rw [Real.lt_sqrt hε.le]
        linarith only [hu0]
      dsimp only [sub]
      nlinarith only [hw_pos, hu0, hsq]
    have hs'_pos : 0 < sub' u := by dsimp only [sub']; positivity
    have hsqrt2 : Real.sqrt (ε ^ 2 + 2 * u) = Real.sqrt 2 * Real.sqrt (ε ^ 2 / 2 + u) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have h1plus : 1 + sub u = w * (a ^ 2 + (Real.sqrt (ε ^ 2 / 2 + u) + γ) ^ 2) := by
      dsimp only [sub, γ]
      have hw_eq : w * (a ^ 2 + (1 + ε) ^ 2 / 2) = 1 := by
        dsimp only [w]
        exact inv_mul_cancel₀ (by positivity)
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hsq_u : Real.sqrt (ε ^ 2 + 2 * u) = Real.sqrt 2 * Real.sqrt (ε ^ 2 / 2 + u) := hsqrt2
      have hsq_v : Real.sqrt (ε ^ 2 / 2 + u) ^ 2 = ε ^ 2 / 2 + u := Real.sq_sqrt (by positivity)
      have h2inv : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, hsq2]
      have hcross : 2 * Real.sqrt (ε ^ 2 / 2 + u) * (1 / Real.sqrt 2) = Real.sqrt (ε ^ 2 + 2 * u) := by
        rw [hsq_u]
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        nlinarith only [hsq2]
      have h_num : a ^ 2 + (1 + ε) ^ 2 / 2 + (u + Real.sqrt (ε ^ 2 + 2 * u) - ε) =
          a ^ 2 + (Real.sqrt (ε ^ 2 / 2 + u) + 1 / Real.sqrt 2) ^ 2 := by
        nlinarith only [h2inv, hcross, hsq_v]
      calc 1 + w * (u + Real.sqrt (ε ^ 2 + 2 * u) - ε)
          = w * (a ^ 2 + (1 + ε) ^ 2 / 2) + w * (u + Real.sqrt (ε ^ 2 + 2 * u) - ε) := by
            rw [hw_eq]
        _ = w * (a ^ 2 + (1 + ε) ^ 2 / 2 + (u + Real.sqrt (ε ^ 2 + 2 * u) - ε)) := by ring
        _ = w * (a ^ 2 + (Real.sqrt (ε ^ 2 / 2 + u) + 1 / Real.sqrt 2) ^ 2) := by rw [h_num]
    have hs_chi : sub u * (1 - x * chi (R * sub u)) = w * u := by
      have hRs_pos : 0 < R * sub u := mul_pos hR_pos hsub_pos
      rw [chi_eq_sub hRs_pos]
      have h_den : u + Real.sqrt (ε ^ 2 + 2 * u) - ε ≠ 0 := by
        have hsub_def : sub u = w * (u + Real.sqrt (ε ^ 2 + 2 * u) - ε) := rfl
        intro hz
        rw [hz, mul_zero] at hsub_def
        linarith only [hsub_pos, hsub_def]
      have hRsub : R * sub u = 2 * (u + Real.sqrt (ε ^ 2 + 2 * u) - ε) / (1 + ε) ^ 2 := by
        dsimp only [R, sub]
        field_simp [hw_pos.ne', (by linarith only [hε] : (1 + ε) ≠ 0)]
      have h1Rs : 1 + R * sub u = ((Real.sqrt (ε ^ 2 + 2 * u) + 1) / (1 + ε)) ^ 2 := by
        rw [hRsub]
        have hsq_u : Real.sqrt (ε ^ 2 + 2 * u) ^ 2 = ε ^ 2 + 2 * u := Real.sq_sqrt (by positivity)
        field_simp [(by linarith only [hε] : (1 + ε) ≠ 0)]
        nlinarith only [hsq_u]
      have hsqrt_Rs : Real.sqrt (1 + R * sub u) = (Real.sqrt (ε ^ 2 + 2 * u) + 1) / (1 + ε) := by
        rw [h1Rs, Real.sqrt_sq (by positivity)]
      rw [hsqrt_Rs, hRsub]
      have h1e : (1 + ε) ≠ 0 := by positivity
      have hS_sub : (Real.sqrt (ε ^ 2 + 2 * u) + 1) / (1 + ε) - 1 =
          (Real.sqrt (ε ^ 2 + 2 * u) - ε) / (1 + ε) := by
        rw [div_sub_one h1e]
        congr 1
        ring
      have hchi_val : 2 * ((Real.sqrt (ε ^ 2 + 2 * u) + 1) / (1 + ε) - 1) /
          (2 * (u + Real.sqrt (ε ^ 2 + 2 * u) - ε) / (1 + ε) ^ 2) =
          (1 + ε) * (Real.sqrt (ε ^ 2 + 2 * u) - ε) / (u + Real.sqrt (ε ^ 2 + 2 * u) - ε) := by
        rw [hS_sub]
        have hden2 : 2 * (u + Real.sqrt (ε ^ 2 + 2 * u) - ε) / (1 + ε) ^ 2 ≠ 0 :=
          div_ne_zero (mul_ne_zero two_ne_zero h_den) (pow_ne_zero 2 h1e)
        rw [div_eq_div_iff hden2 h_den]
        calc 2 * ((Real.sqrt (ε ^ 2 + 2 * u) - ε) / (1 + ε)) * (u + Real.sqrt (ε ^ 2 + 2 * u) - ε)
            = (2 * (Real.sqrt (ε ^ 2 + 2 * u) - ε) * (u + Real.sqrt (ε ^ 2 + 2 * u) - ε)) / (1 + ε) := by ring
          _ = ((1 + ε) * (2 * (Real.sqrt (ε ^ 2 + 2 * u) - ε) *
                (u + Real.sqrt (ε ^ 2 + 2 * u) - ε))) / ((1 + ε) * (1 + ε)) := by
              rw [mul_div_mul_left _ _ h1e]
          _ = (1 + ε) * (Real.sqrt (ε ^ 2 + 2 * u) - ε) *
                (2 * (u + Real.sqrt (ε ^ 2 + 2 * u) - ε) / (1 + ε) ^ 2) := by
              rw [pow_two]; ring
      have hx_cancel : x * ((1 + ε) * (Real.sqrt (ε ^ 2 + 2 * u) - ε) /
          (u + Real.sqrt (ε ^ 2 + 2 * u) - ε)) =
          (Real.sqrt (ε ^ 2 + 2 * u) - ε) / (u + Real.sqrt (ε ^ 2 + 2 * u) - ε) := by
        dsimp only [x]
        rw [mul_div_assoc', ← mul_assoc, inv_mul_cancel₀ h1e, one_mul]
      rw [hchi_val, hx_cancel, one_sub_div h_den]
      have hsub_u : sub u = w * (u + Real.sqrt (ε ^ 2 + 2 * u) - ε) := rfl
      rw [hsub_u, show u + Real.sqrt (ε ^ 2 + 2 * u) - ε - (Real.sqrt (ε ^ 2 + 2 * u) - ε) = u by ring]
      calc w * (u + Real.sqrt (ε ^ 2 + 2 * u) - ε) * (u / (u + Real.sqrt (ε ^ 2 + 2 * u) - ε))
          = (w * u) * ((u + Real.sqrt (ε ^ 2 + 2 * u) - ε) / (u + Real.sqrt (ε ^ 2 + 2 * u) - ε)) := by ring
        _ = (w * u) * 1 := by rw [div_self h_den]
        _ = w * u := mul_one _
    have hder_ratio : sub' u / (1 + sub u) =
        (Real.sqrt (ε ^ 2 / 2 + u) + γ) /
          (Real.sqrt (ε ^ 2 / 2 + u) * (a ^ 2 + (Real.sqrt (ε ^ 2 / 2 + u) + γ) ^ 2)) := by
      rw [h1plus]
      dsimp only [sub', γ]
      rw [hsqrt2]
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsqd : 0 < Real.sqrt (ε ^ 2 / 2 + u) := Real.sqrt_pos.mpr (by positivity)
      have hden : 0 < a ^ 2 + (Real.sqrt (ε ^ 2 / 2 + u) + 1 / Real.sqrt 2) ^ 2 := by positivity
      field_simp [hw_pos.ne', hsq2.ne', hsqd.ne', hden.ne']
    rw [smul_eq_mul, abs_of_pos hs'_pos]
    dsimp only [g_u]
    have hpow : (sub u) ^ (-p) * (1 - x * chi (R * sub u)) ^ (-p) = w ^ (-p) * u ^ (-p) := by
      have h1xc_pos : 0 < 1 - x * chi (R * sub u) := by
        have hlt := chi_lt_one (mul_pos hR_pos hsub_pos)
        have hle : x * chi (R * sub u) ≤ x * 1 := mul_le_mul_of_nonneg_left hlt.le hx_pos.le
        linarith only [hx_lt, hle]
      rw [← Real.mul_rpow hsub_pos.le h1xc_pos.le, hs_chi, Real.mul_rpow hw_pos.le hu0.le]
    calc sub' u * ((sub u) ^ (-p) / (1 + sub u) * (1 - x * chi (R * sub u)) ^ (-p))
        = (sub' u / (1 + sub u)) * ((sub u) ^ (-p) * (1 - x * chi (R * sub u)) ^ (-p)) := by ring
      _ = ((Real.sqrt (ε ^ 2 / 2 + u) + γ) /
            (Real.sqrt (ε ^ 2 / 2 + u) * (a ^ 2 + (Real.sqrt (ε ^ 2 / 2 + u) + γ) ^ 2))) *
            (w ^ (-p) * u ^ (-p)) := by rw [hder_ratio, hpow]
      _ = w ^ (-p) * (u ^ (-p) * ((Real.sqrt (ε ^ 2 / 2 + u) + γ) /
            (Real.sqrt (ε ^ 2 / 2 + u) * (a ^ 2 + (Real.sqrt (ε ^ 2 / 2 + u) + γ) ^ 2)))) := by ring
  have hg_u_int : IntegrableOn g_u (Ioi 0) := by
    have h_iff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hsub' hsub_inj
      (fun s => s ^ (-p) / (1 + s) * (1 - x * chi (R * s)) ^ (-p))
    rw [hsub_img] at h_iff
    have h_wgu := (h_iff.mp h_outer_s_int).congr_fun hsub_id measurableSet_Ioi
    have heq : g_u = fun u => w ^ p * (w ^ (-p) * g_u u) := by
      ext u
      have hw_inv : w ^ p * w ^ (-p) = 1 := by
        rw [← Real.rpow_add hw_pos, add_neg_cancel, Real.rpow_zero]
      rw [← mul_assoc, hw_inv, one_mul]
    rw [heq]
    exact h_wgu.const_mul _
  have hg_u_val : (∫ u in Ioi (0 : ℝ), g_u u) =
      w ^ p * ∫ s in Ioi (0 : ℝ), s ^ (-p) / (1 + s) * (1 - x * chi (R * s)) ^ (-p) := by
    have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hsub' hsub_inj
      (fun s => s ^ (-p) / (1 + s) * (1 - x * chi (R * s)) ^ (-p))
    rw [hsub_img] at hch
    rw [setIntegral_congr_fun measurableSet_Ioi hsub_id, integral_const_mul] at hch
    have hw_inv : w ^ p * w ^ (-p) = 1 := by
      rw [← Real.rpow_add hw_pos, add_neg_cancel, Real.rpow_zero]
    calc (∫ u in Ioi (0 : ℝ), g_u u)
        = w ^ p * (w ^ (-p) * ∫ u in Ioi (0 : ℝ), g_u u) := by
          rw [← mul_assoc, hw_inv, one_mul]
      _ = w ^ p * ∫ s in Ioi (0 : ℝ), s ^ (-p) / (1 + s) * (1 - x * chi (R * s)) ^ (-p) := by
          rw [hch]
  have h_outer_u : Integrable (fun u => ∫ v, F v u) (volume.restrict (Ioi 0)) := by
    have heq : EqOn (fun u => ∫ v, F v u)
        (fun u => (ε ^ p * (Real.Gamma (1 - p) * Real.Gamma p)⁻¹) * g_u u) (Ioi 0) := by
      intro u hu
      dsimp only
      rw [h_outer_u_eval u hu]
      dsimp only [g_u]
      ring
    exact IntegrableOn.congr_fun (hg_u_int.const_mul _) heq.symm measurableSet_Ioi
  have hton := tonelli_swap_of_outer_right volume (volume.restrict (Ioi 0)) F hF_meas2 hF_nn
    hF_int_u h_outer_u
  calc (∫ v : ℝ, ProbabilityTheory.cauchyPDFReal 0 γNN v * (ε / ((a + v) ^ 2 + ε ^ 2 / 2)) ^ p)
      = ∫ v : ℝ, ∫ u in Ioi (0 : ℝ), F v u :=
        integral_congr_ae (ae_of_all _ fun v => (h_inner_v v).symm)
    _ = ∫ u in Ioi (0 : ℝ), ∫ v : ℝ, F v u := hton.2
    _ = ∫ u in Ioi (0 : ℝ), (ε ^ p * (Real.Gamma (1 - p) * Real.Gamma p)⁻¹) * g_u u := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        rw [h_outer_u_eval u hu]
        dsimp only [g_u]
        ring
    _ = (ε ^ p * (Real.Gamma (1 - p) * Real.Gamma p)⁻¹) * ∫ u in Ioi (0 : ℝ), g_u u :=
        integral_const_mul _ _
    _ = (ε * w) ^ p * (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
          ∫ s in Ioi (0 : ℝ), s ^ (-p) / (1 + s) * (1 - x * chi (R * s)) ^ (-p) := by
        rw [hg_u_val, Real.mul_rpow hε.le hw_pos.le]
        ring

/-! ### Section 4: Glasser inverse-Gaussian identity and Step 2 (L(q) -> Gamma(1-p)) -/

private lemma glasser_inv_sqrt_integral {K : ℝ} (hK : 0 < K) :
    IntegrableOn (fun x : ℝ => Real.exp (-x / 2 - K ^ 2 / (2 * x)) / Real.sqrt x) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-x / 2 - K ^ 2 / (2 * x)) / Real.sqrt x) =
        Real.sqrt (2 * Real.pi) * Real.exp (-K) := by
  have hint_gauss : IntegrableOn (fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y ^ 2)) (Ioi 0) :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2))
  have hint_y : IntegrableOn (fun y : ℝ => Real.exp (-y ^ 2 / 2 - K ^ 2 / (2 * y ^ 2))) (Ioi 0) := by
    refine Integrable.mono hint_gauss ?_ ?_
    · refine Measurable.aestronglyMeasurable (by fun_prop)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
      have hy0 : 0 < y := mem_Ioi.mp hy
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ K ^ 2 / (2 * y ^ 2) := by positivity
      linarith only [hnn]
  have hstep1 : IntegrableOn (fun x : ℝ => Real.exp (-x / 2 - K ^ 2 / (2 * x)) / Real.sqrt x) (Ioi 0) := by
    have h_iff := integrableOn_image_iff_integrableOn_abs_deriv_smul
      (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
      (fun y _ => (hasDerivAt_pow 2 y).hasDerivWithinAt)
      (fun y1 hy1 y2 hy2 heq => by dsimp only at heq; nlinarith only [mem_Ioi.mp hy1, mem_Ioi.mp hy2, heq])
      (fun x => Real.exp (-x / 2 - K ^ 2 / (2 * x)) / Real.sqrt x)
    have himg : (fun y : ℝ => y ^ 2) '' Ioi 0 = Ioi 0 := by
      ext x
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact sq_pos_of_pos hy
      · intro hx; exact ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, Real.sq_sqrt hx.le⟩
    rw [himg] at h_iff
    refine h_iff.mpr ?_
    refine IntegrableOn.congr_fun (hint_y.const_mul 2) (fun y hy => ?_) measurableSet_Ioi
    have hy0 : 0 < y := mem_Ioi.mp hy
    rw [smul_eq_mul, abs_of_pos (by positivity), Real.sqrt_sq hy0.le]
    field_simp [hy0.ne']
    ring
  have hval1 : (∫ x in Ioi (0 : ℝ), Real.exp (-x / 2 - K ^ 2 / (2 * x)) / Real.sqrt x) =
      2 * ∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2 / 2 - K ^ 2 / (2 * y ^ 2)) := by
    have h := integral_image_eq_integral_abs_deriv_smul
      (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
      (fun y _ => (hasDerivAt_pow 2 y).hasDerivWithinAt)
      (fun y1 hy1 y2 hy2 heq => by dsimp only at heq; nlinarith only [mem_Ioi.mp hy1, mem_Ioi.mp hy2, heq])
      (fun x => Real.exp (-x / 2 - K ^ 2 / (2 * x)) / Real.sqrt x)
    have himg : (fun y : ℝ => y ^ 2) '' Ioi 0 = Ioi 0 := by
      ext x
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact sq_pos_of_pos hy
      · intro hx; exact ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, Real.sq_sqrt hx.le⟩
    rw [himg] at h
    rw [h, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 < y := mem_Ioi.mp hy
    rw [smul_eq_mul, abs_of_pos (by positivity), Real.sqrt_sq hy0.le]
    field_simp [hy0.ne']
    ring
  let g_inv : ℝ → ℝ := fun y => K / y
  have himg_inv : g_inv '' Ioi 0 = Ioi 0 := by
    ext z
    simp only [mem_image, mem_Ioi, g_inv]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact div_pos hK hy
    · intro hz; exact ⟨K / z, div_pos hK hz, by field_simp [hz.ne']⟩
  have hg_inv_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt g_inv (-K / y ^ 2) (Ioi 0) y := by
    intro y hy
    have hy0 : y ≠ 0 := (mem_Ioi.mp hy).ne'
    have hd : HasDerivAt (fun x : ℝ => K * x⁻¹) (K * (-(y ^ 2)⁻¹)) y :=
      ((hasDerivAt_inv hy0).const_mul K)
    have hf_eq : g_inv = fun x : ℝ => K * x⁻¹ := by ext x; dsimp only [g_inv]; rw [div_eq_mul_inv]
    rw [hf_eq]
    exact hd.hasDerivWithinAt.congr_deriv (by ring)
  have hg_inv_inj : InjOn g_inv (Ioi 0) := by
    intro y1 hy1 y2 hy2 heq
    dsimp only [g_inv] at heq
    field_simp [(mem_Ioi.mp hy1).ne', (mem_Ioi.mp hy2).ne'] at heq
    nlinarith only [hK, heq]
  have hI_sym : (∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2 / 2 - K ^ 2 / (2 * y ^ 2))) =
      ∫ y in Ioi (0 : ℝ), (K / y ^ 2) * Real.exp (-y ^ 2 / 2 - K ^ 2 / (2 * y ^ 2)) := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_inv_deriv hg_inv_inj
      (fun y => Real.exp (-y ^ 2 / 2 - K ^ 2 / (2 * y ^ 2)))
    rw [himg_inv] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 < y := mem_Ioi.mp hy
    dsimp only [g_inv]
    rw [smul_eq_mul, abs_of_neg (by rw [neg_div]; exact neg_lt_zero.mpr (div_pos hK (sq_pos_of_pos hy0))),
      neg_div, neg_neg]
    congr 2
    field_simp [hy0.ne']
    ring
  have hint_y_inv : IntegrableOn (fun y : ℝ => (K / y ^ 2) * Real.exp (-y ^ 2 / 2 - K ^ 2 / (2 * y ^ 2))) (Ioi 0) := by
    have h_iff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hg_inv_deriv
      hg_inv_inj (fun y => Real.exp (-y ^ 2 / 2 - K ^ 2 / (2 * y ^ 2)))
    rw [himg_inv] at h_iff
    refine (h_iff.mp hint_y).congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : 0 < y := mem_Ioi.mp hy
    dsimp only [g_inv]
    rw [smul_eq_mul, abs_of_neg (by rw [neg_div]; exact neg_lt_zero.mpr (div_pos hK (sq_pos_of_pos hy0))),
      neg_div, neg_neg]
    congr 2
    field_simp [hy0.ne']
    ring
  let sch : ℝ → ℝ := fun y => y - K / y
  have himg_sch : sch '' Ioi 0 = univ := by
    ext z
    simp only [mem_image, mem_Ioi, mem_univ, iff_true, sch]
    let y : ℝ := (z + Real.sqrt (z ^ 2 + 4 * K)) / 2
    have hsqrt_gt : |z| < Real.sqrt (z ^ 2 + 4 * K) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg z) (by linarith only [hK])
    have hy0 : 0 < y := by
      dsimp only [y]
      linarith only [neg_abs_le z, hsqrt_gt]
    refine ⟨y, hy0, ?_⟩
    have hsq : Real.sqrt (z ^ 2 + 4 * K) ^ 2 = z ^ 2 + 4 * K := Real.sq_sqrt (by positivity)
    have hden : z + Real.sqrt (z ^ 2 + 4 * K) ≠ 0 := by
      have : y * 2 = z + Real.sqrt (z ^ 2 + 4 * K) := by dsimp only [y]; ring
      linarith only [hy0, this]
    change (z + Real.sqrt (z ^ 2 + 4 * K)) / 2 - K / ((z + Real.sqrt (z ^ 2 + 4 * K)) / 2) = z
    field_simp [hden]
    nlinarith only [hsq]
  have hsch_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt sch (1 + K / y ^ 2) (Ioi 0) y := by
    intro y hy
    have hy0 : y ≠ 0 := (mem_Ioi.mp hy).ne'
    have hd1 : HasDerivAt (fun x : ℝ => x - K * x⁻¹) (1 - K * (-(y ^ 2)⁻¹)) y :=
      (hasDerivAt_id y).sub ((hasDerivAt_inv hy0).const_mul K)
    have hf_eq : sch = fun x : ℝ => x - K * x⁻¹ := by ext x; dsimp only [sch]; rw [div_eq_mul_inv]
    rw [hf_eq]
    exact hd1.hasDerivWithinAt.congr_deriv (by ring)
  have hsch_inj : InjOn sch (Ioi 0) := by
    intro y1 hy1 y2 hy2 heq
    have h1 : 0 < y1 := mem_Ioi.mp hy1
    have h2 : 0 < y2 := mem_Ioi.mp hy2
    dsimp only [sch] at heq
    have hdiff : (y1 - y2) * (1 + K / (y1 * y2)) = 0 := by
      field_simp [h1.ne', h2.ne'] at heq ⊢
      linarith only [heq]
    have hpos : 0 < 1 + K / (y1 * y2) := by positivity
    linarith only [(mul_eq_zero.mp hdiff).resolve_right hpos.ne']
  have h_gauss_sub :
      (∫ y in Ioi (0 : ℝ), (1 + K / y ^ 2) * Real.exp (-1 / 2 * (y - K / y) ^ 2)) =
        Real.sqrt (2 * Real.pi) := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hsch_deriv hsch_inj
      (fun u : ℝ => Real.exp (-1 / 2 * u ^ 2))
    rw [himg_sch, setIntegral_univ] at h
    have hg := integral_gaussian (1 / 2 : ℝ)
    have heq_g : (fun u : ℝ => Real.exp (-1 / 2 * u ^ 2)) = fun u => Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
      ext u; ring_nf
    rw [heq_g, hg, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring] at h
    have h_lhs : (∫ y in Ioi (0 : ℝ), |1 + K / y ^ 2| • Real.exp (-1 / 2 * sch y ^ 2)) =
        ∫ y in Ioi (0 : ℝ), (1 + K / y ^ 2) * Real.exp (-1 / 2 * (y - K / y) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hy0 : 0 < y := mem_Ioi.mp hy
      dsimp only [sch]
      rw [smul_eq_mul, abs_of_pos (by positivity)]
    rw [← h_lhs, h]
  have h_sum_y :
      2 * (∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2 / 2 - K ^ 2 / (2 * y ^ 2))) =
        Real.sqrt (2 * Real.pi) * Real.exp (-K) := by
    have hadd : (∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2 / 2 - K ^ 2 / (2 * y ^ 2))) +
        ∫ y in Ioi (0 : ℝ), (K / y ^ 2) * Real.exp (-y ^ 2 / 2 - K ^ 2 / (2 * y ^ 2)) =
        Real.exp (-K) * ∫ y in Ioi (0 : ℝ), (1 + K / y ^ 2) * Real.exp (-1 / 2 * (y - K / y) ^ 2) := by
      rw [← integral_add hint_y hint_y_inv, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hy0 : 0 < y := mem_Ioi.mp hy
      have hexp : Real.exp (-K) * Real.exp (-1 / 2 * (y - K / y) ^ 2) =
          Real.exp (-y ^ 2 / 2 - K ^ 2 / (2 * y ^ 2)) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [hy0.ne']
        ring
      calc Real.exp (-y ^ 2 / 2 - K ^ 2 / (2 * y ^ 2)) +
            K / y ^ 2 * Real.exp (-y ^ 2 / 2 - K ^ 2 / (2 * y ^ 2))
          = (1 + K / y ^ 2) * Real.exp (-y ^ 2 / 2 - K ^ 2 / (2 * y ^ 2)) := by ring
        _ = (1 + K / y ^ 2) * (Real.exp (-K) * Real.exp (-1 / 2 * (y - K / y) ^ 2)) := by rw [hexp]
        _ = Real.exp (-K) * ((1 + K / y ^ 2) * Real.exp (-1 / 2 * (y - K / y) ^ 2)) := by ring
    rw [two_mul]
    nth_rw 2 [hI_sym]
    rw [hadd, h_gauss_sub, mul_comm]
  refine ⟨hstep1, ?_⟩
  rw [hval1, h_sum_y]

private lemma glasser_inv_three_halves_integral {K : ℝ} (hK : 0 < K) :
    IntegrableOn (fun x : ℝ => Real.exp (-x / 2 - K ^ 2 / (2 * x)) / x ^ (3 / 2 : ℝ)) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-x / 2 - K ^ 2 / (2 * x)) / x ^ (3 / 2 : ℝ)) =
        Real.sqrt (2 * Real.pi) / K * Real.exp (-K) := by
  obtain ⟨hint_sqrt, hval_sqrt⟩ := glasser_inv_sqrt_integral hK
  let f : ℝ → ℝ := fun u => K ^ 2 / u
  let f' : ℝ → ℝ := fun u => -K ^ 2 / u ^ 2
  have himg : f '' Ioi 0 = Ioi 0 := by
    ext x
    simp only [mem_image, mem_Ioi, f]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact div_pos (sq_pos_of_pos hK) hu
    · intro hx; exact ⟨K ^ 2 / x, div_pos (sq_pos_of_pos hK) hx, by field_simp [hx.ne']⟩
  have hf' : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' u) (Ioi 0) u := by
    intro u hu
    have hu0 : u ≠ 0 := (mem_Ioi.mp hu).ne'
    have hd : HasDerivAt (fun x : ℝ => K ^ 2 * x⁻¹) (K ^ 2 * (-(u ^ 2)⁻¹)) u :=
      (hasDerivAt_inv hu0).const_mul _
    have hf_eq : f = fun x : ℝ => K ^ 2 * x⁻¹ := by ext x; dsimp only [f]; rw [div_eq_mul_inv]
    rw [hf_eq]
    exact hd.hasDerivWithinAt.congr_deriv (by dsimp only [f']; ring)
  have hinj : InjOn f (Ioi 0) := by
    intro u1 hu1 u2 hu2 heq
    dsimp only [f] at heq
    field_simp [(mem_Ioi.mp hu1).ne', (mem_Ioi.mp hu2).ne'] at heq
    nlinarith only [sq_pos_of_pos hK, heq]
  have hcongr_fun : ∀ u ∈ Ioi (0 : ℝ),
      |f' u| • (fun x => Real.exp (-x / 2 - K ^ 2 / (2 * x)) / x ^ (3 / 2 : ℝ)) (f u) =
        K⁻¹ * (Real.exp (-u / 2 - K ^ 2 / (2 * u)) / Real.sqrt u) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have habs : |f' u| = K ^ 2 / u ^ 2 := by
      dsimp only [f']
      rw [neg_div, abs_neg, abs_of_pos (div_pos (sq_pos_of_pos hK) (sq_pos_of_pos hu0))]
    have hpow : (K ^ 2 / u) ^ (3 / 2 : ℝ) = K ^ 3 / (u * Real.sqrt u) := by
      rw [Real.div_rpow (sq_nonneg K) hu0.le]
      have hK3 : (K ^ 2) ^ (3 / 2 : ℝ) = K ^ 3 := by
        rw [← Real.rpow_natCast K 2, ← Real.rpow_mul hK.le]
        norm_num
      have hu3 : u ^ (3 / 2 : ℝ) = u * Real.sqrt u := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hu0, Real.rpow_one,
          Real.sqrt_eq_rpow]
      rw [hK3, hu3]
    rw [smul_eq_mul, habs]
    dsimp only [f]
    rw [hpow]
    have harg : -(K ^ 2 / u) / 2 - K ^ 2 / (2 * (K ^ 2 / u)) = -u / 2 - K ^ 2 / (2 * u) := by
      field_simp [hK.ne', hu0.ne']
      ring
    rw [harg]
    have hsq : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have hsq2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
    field_simp [hK.ne', hu0.ne', hsq.ne']
    nlinarith only [hsq2]
  have h_iff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf' hinj
    (fun x => Real.exp (-x / 2 - K ^ 2 / (2 * x)) / x ^ (3 / 2 : ℝ))
  rw [himg] at h_iff
  have hint_res := h_iff.mpr
    (IntegrableOn.congr_fun (hint_sqrt.const_mul K⁻¹) (fun u hu => (hcongr_fun u hu).symm)
      measurableSet_Ioi)
  have hval := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj
    (fun x => Real.exp (-x / 2 - K ^ 2 / (2 * x)) / x ^ (3 / 2 : ℝ))
  rw [himg] at hval
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_fun, integral_const_mul, hval_sqrt] at hval
  refine ⟨hint_res, ?_⟩
  rw [hval]
  ring

private lemma rpow_pos_eq_gamma {p B : ℝ} (_hp₀ : 0 < p) (hp₁ : p < 1) (hB : 0 < B) :
    IntegrableOn (fun t : ℝ => t ^ (-p) * (B * Real.exp (-B * t))) (Ioi 0) ∧
      B ^ p = (Real.Gamma (1 - p))⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (-p) * (B * Real.exp (-B * t)) := by
  have h1p : 0 < 1 - p := by linarith only [hp₁]
  have hint_base := OMA.R_arxiv_2611_27863_R1.integrableOn_exp_neg_mul_rpow hB h1p
  have heq : (fun t : ℝ => t ^ (-p) * (B * Real.exp (-B * t))) =
      fun t => B * (Real.exp (-B * t) * t ^ ((1 - p) - 1)) := by
    ext t
    rw [show (1 - p) - 1 = -p by ring]
    ring
  rw [heq]
  refine ⟨hint_base.const_mul B, ?_⟩
  rw [integral_const_mul, OMA.R_arxiv_2611_27863_R1.integral_exp_neg_mul_rpow hB h1p]
  have hG_ne : Real.Gamma (1 - p) ≠ 0 := (Real.Gamma_pos_of_pos h1p).ne'
  have hBp : B * B ^ (-(1 - p)) = B ^ p := by
    calc B * B ^ (-(1 - p)) = B ^ (1 : ℝ) * B ^ (-(1 - p)) := by rw [Real.rpow_one]
      _ = B ^ (1 + -(1 - p)) := by rw [← Real.rpow_add hB]
      _ = B ^ p := by congr 1; ring
  calc B ^ p = (Real.Gamma (1 - p))⁻¹ * (B * (B ^ (-(1 - p)) * Real.Gamma (1 - p))) := by
        rw [show B * (B ^ (-(1 - p)) * Real.Gamma (1 - p)) = (B * B ^ (-(1 - p))) * Real.Gamma (1 - p) by ring,
          hBp]
        field_simp [hG_ne]
    _ = _ := by ring

private lemma dens_integral_eq_sqrt_two_pi {c : ℝ} (hc : 0 < c) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x / 2 - c ^ 2 / (2 * x) + c) / Real.sqrt x) =
      Real.sqrt (2 * Real.pi) := by
  obtain ⟨_, hval⟩ := glasser_inv_sqrt_integral hc
  have heq : (fun x : ℝ => Real.exp (-x / 2 - c ^ 2 / (2 * x) + c) / Real.sqrt x) =
      fun x => Real.exp c * (Real.exp (-x / 2 - c ^ 2 / (2 * x)) / Real.sqrt x) := by
    ext x
    rw [Real.exp_add]
    ring
  rw [heq, integral_const_mul, hval]
  calc Real.exp c * (Real.sqrt (2 * Real.pi) * Real.exp (-c))
      = Real.sqrt (2 * Real.pi) * (Real.exp c * Real.exp (-c)) := by ring
    _ = Real.sqrt (2 * Real.pi) * Real.exp (c + -c) := by rw [← Real.exp_add]
    _ = Real.sqrt (2 * Real.pi) := by simp

private lemma ig_moment_eq_gamma {p q a ε : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq : 0 < q) (hε : 0 < ε) :
    let w : ℝ := (a ^ 2 + (1 + ε) ^ 2 / 2)⁻¹
    let x : ℝ := (1 + ε)⁻¹
    let R : ℝ := 2 / (w * (1 + ε) ^ 2)
    let dens : ℝ → ℝ := fun z =>
      Real.exp (-z / 2 - (q * ε * w) ^ 2 / (2 * z) + q * ε * w) / Real.sqrt z
    (∫ z in Ioi (0 : ℝ), (ε * w + w * (q * ε * w / z)) ^ p * dens z) /
        (∫ z in Ioi (0 : ℝ), dens z) =
      (ε * w) ^ p * (q ^ (1 - p) / Real.Gamma (1 - p)) *
        ∫ u in Ioi (0 : ℝ), u ^ (-p) * Real.exp (-q * u) * (1 - x * chi (R * u)) ^ (-p) := by
  intro w x R dens
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hx_lt : x < 1 := by
    dsimp only [x]
    rw [inv_lt_one_iff₀]
    right
    linarith only [hε]
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have h1p : 0 < 1 - p := by linarith only [hp₁]
  have hc_pos : 0 < q * ε * w := by positivity
  let c : ℝ := q * ε * w
  have hden : (∫ z in Ioi (0 : ℝ), dens z) = Real.sqrt (2 * Real.pi) :=
    dens_integral_eq_sqrt_two_pi hc_pos
  rw [hden]
  have h_num_rewrite : EqOn (fun z => (ε * w + w * (q * ε * w / z)) ^ p * dens z)
      (fun z => ((ε * w) ^ p * Real.exp c) *
        ((1 + q * w / z) ^ p * (Real.exp (-z / 2 - c ^ 2 / (2 * z)) / Real.sqrt z))) (Ioi 0) := by
    intro z hz
    have hz0 : 0 < z := mem_Ioi.mp hz
    dsimp only [dens, c]
    have hfac : ε * w + w * (q * ε * w / z) = (ε * w) * (1 + q * w / z) := by ring
    rw [hfac, Real.mul_rpow (by positivity) (by positivity), Real.exp_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h_num_rewrite, integral_const_mul]
  let F : ℝ → ℝ → ℝ := fun z t =>
    if 0 < z ∧ 0 < t then
      (Real.Gamma (1 - p))⁻¹ * t ^ (-p) * ((1 + q * w / z) *
        Real.exp (-z / 2 - (c ^ 2 + 2 * q * w * t) / (2 * z) - t)) / Real.sqrt z
    else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    refine Measurable.ite ((measurableSet_Ioi.preimage measurable_fst).inter
      (measurableSet_Ioi.preimage measurable_snd)) ?_ measurable_const
    have m1 : Measurable (fun zt : ℝ × ℝ => (Real.Gamma (1 - p))⁻¹ * zt.2 ^ (-p)) :=
      (measurable_snd.pow_const (-p)).const_mul _
    have m2 : Measurable (fun zt : ℝ × ℝ => (1 + q * w / zt.1) *
        Real.exp (-zt.1 / 2 - (c ^ 2 + 2 * q * w * zt.2) / (2 * zt.1) - zt.2)) :=
      (measurable_const.add (measurable_const.div measurable_fst)).mul
        (Real.continuous_exp.measurable.comp
          (((measurable_fst.neg.div_const 2).sub
            ((measurable_const.add (measurable_snd.const_mul _)).div
              (measurable_fst.const_mul 2))).sub measurable_snd))
    exact (m1.mul m2).div (Real.continuous_sqrt.measurable.comp measurable_fst)
  have hF_nn : ∀ z t, 0 ≤ F z t := by
    intro z t
    dsimp only [F]
    split_ifs with hzt
    · have hG : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos h1p
      have h1 : 0 < t := hzt.2
      have h2 : 0 < z := hzt.1
      positivity
    · exact le_rfl
  have h_inner_z : ∀ z ∈ Ioi (0 : ℝ),
      (∫ t in Ioi (0 : ℝ), F z t) =
        (1 + q * w / z) ^ p * (Real.exp (-z / 2 - c ^ 2 / (2 * z)) / Real.sqrt z) := by
    intro z hz
    have hz0 : 0 < z := mem_Ioi.mp hz
    have hB : 0 < 1 + q * w / z := by positivity
    obtain ⟨_, hrpow⟩ := rpow_pos_eq_gamma hp₀ hp₁ hB
    have hcongr : EqOn (F z) (fun t =>
        ((Real.Gamma (1 - p))⁻¹ * (Real.exp (-z / 2 - c ^ 2 / (2 * z)) / Real.sqrt z)) *
          (t ^ (-p) * ((1 + q * w / z) * Real.exp (-(1 + q * w / z) * t)))) (Ioi 0) := by
      intro t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      dsimp only [F]
      rw [if_pos ⟨hz0, ht0⟩]
      have hexp : Real.exp (-z / 2 - (c ^ 2 + 2 * q * w * t) / (2 * z) - t) =
          Real.exp (-z / 2 - c ^ 2 / (2 * z)) * Real.exp (-(1 + q * w / z) * t) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [hz0.ne']
        ring
      rw [hexp]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    calc (Real.Gamma (1 - p))⁻¹ * (Real.exp (-z / 2 - c ^ 2 / (2 * z)) / Real.sqrt z) *
          ∫ t in Ioi (0 : ℝ), t ^ (-p) * ((1 + q * w / z) * Real.exp (-(1 + q * w / z) * t))
        = ((Real.Gamma (1 - p))⁻¹ *
            ∫ t in Ioi (0 : ℝ), t ^ (-p) * ((1 + q * w / z) * Real.exp (-(1 + q * w / z) * t))) *
            (Real.exp (-z / 2 - c ^ 2 / (2 * z)) / Real.sqrt z) := by ring
      _ = (1 + q * w / z) ^ p * (Real.exp (-z / 2 - c ^ 2 / (2 * z)) / Real.sqrt z) := by
          rw [← hrpow]
  have hF_int_t : ∀ᵐ t ∂(volume.restrict (Ioi 0)), Integrable (fun z => F z t) (volume.restrict (Ioi 0)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    have ht0 : 0 < t := mem_Ioi.mp ht
    let K : ℝ := Real.sqrt (c ^ 2 + 2 * q * w * t)
    have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
    have hK_sq : K ^ 2 = c ^ 2 + 2 * q * w * t := Real.sq_sqrt (by positivity)
    obtain ⟨hgi1, _⟩ := glasser_inv_sqrt_integral hK_pos
    obtain ⟨hgi2, _⟩ := glasser_inv_three_halves_integral hK_pos
    have hint_comb : IntegrableOn (fun z : ℝ =>
        ((Real.Gamma (1 - p))⁻¹ * t ^ (-p) * Real.exp (-t)) *
          (Real.exp (-z / 2 - K ^ 2 / (2 * z)) / Real.sqrt z +
            (q * w) * (Real.exp (-z / 2 - K ^ 2 / (2 * z)) / z ^ (3 / 2 : ℝ)))) (Ioi 0) :=
      (hgi1.add (hgi2.const_mul _)).const_mul _
    refine hint_comb.congr_fun (fun z hz => ?_) measurableSet_Ioi
    have hz0 : 0 < z := mem_Ioi.mp hz
    dsimp only [F]
    rw [if_pos ⟨hz0, ht0⟩]
    have hz32 : z ^ (3 / 2 : ℝ) = z * Real.sqrt z := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hz0, Real.rpow_one, Real.sqrt_eq_rpow]
    have hexp : Real.exp (-t) * Real.exp (-z / 2 - K ^ 2 / (2 * z)) =
        Real.exp (-z / 2 - (c ^ 2 + 2 * q * w * t) / (2 * z) - t) := by
      rw [← Real.exp_add, hK_sq]
      congr 1
      ring
    rw [hz32]
    calc (Real.Gamma (1 - p))⁻¹ * t ^ (-p) * Real.exp (-t) *
          (Real.exp (-z / 2 - K ^ 2 / (2 * z)) / Real.sqrt z +
            q * w * (Real.exp (-z / 2 - K ^ 2 / (2 * z)) / (z * Real.sqrt z)))
        = (Real.Gamma (1 - p))⁻¹ * t ^ (-p) * (1 + q * w / z) *
            (Real.exp (-t) * Real.exp (-z / 2 - K ^ 2 / (2 * z))) / Real.sqrt z := by
          field_simp [hz0.ne', (Real.sqrt_pos.mpr hz0).ne']
      _ = _ := by rw [hexp]; ring
  have h_outer_t_eval : ∀ t ∈ Ioi (0 : ℝ),
      (∫ z in Ioi (0 : ℝ), F z t) =
        (Real.Gamma (1 - p))⁻¹ * Real.sqrt (2 * Real.pi) * t ^ (-p) *
          (1 + q * w / Real.sqrt (c ^ 2 + 2 * q * w * t)) *
          Real.exp (-t - Real.sqrt (c ^ 2 + 2 * q * w * t)) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    let K : ℝ := Real.sqrt (c ^ 2 + 2 * q * w * t)
    have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
    have hK_sq : K ^ 2 = c ^ 2 + 2 * q * w * t := Real.sq_sqrt (by positivity)
    obtain ⟨hgi1, hgv1⟩ := glasser_inv_sqrt_integral hK_pos
    obtain ⟨hgi2, hgv2⟩ := glasser_inv_three_halves_integral hK_pos
    have hcongr : EqOn (F · t) (fun z =>
        ((Real.Gamma (1 - p))⁻¹ * t ^ (-p) * Real.exp (-t)) *
          (Real.exp (-z / 2 - K ^ 2 / (2 * z)) / Real.sqrt z +
            (q * w) * (Real.exp (-z / 2 - K ^ 2 / (2 * z)) / z ^ (3 / 2 : ℝ)))) (Ioi 0) := by
      intro z hz
      have hz0 : 0 < z := mem_Ioi.mp hz
      dsimp only [F]
      rw [if_pos ⟨hz0, ht0⟩]
      have hz32 : z ^ (3 / 2 : ℝ) = z * Real.sqrt z := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hz0, Real.rpow_one, Real.sqrt_eq_rpow]
      have hexp : Real.exp (-t) * Real.exp (-z / 2 - K ^ 2 / (2 * z)) =
          Real.exp (-z / 2 - (c ^ 2 + 2 * q * w * t) / (2 * z) - t) := by
        rw [← Real.exp_add, hK_sq]
        congr 1
        ring
      rw [hz32, ← hexp]
      field_simp [hz0.ne', (Real.sqrt_pos.mpr hz0).ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_add hgi1 (hgi2.const_mul _), integral_const_mul, hgv1, hgv2]
    have hexp_tK : Real.exp (-t) * Real.exp (-K) = Real.exp (-t - K) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    calc (Real.Gamma (1 - p))⁻¹ * t ^ (-p) * Real.exp (-t) *
          (Real.sqrt (2 * Real.pi) * Real.exp (-K) +
            q * w * (Real.sqrt (2 * Real.pi) / K * Real.exp (-K)))
        = (Real.Gamma (1 - p))⁻¹ * Real.sqrt (2 * Real.pi) * t ^ (-p) * (1 + q * w / K) *
            (Real.exp (-t) * Real.exp (-K)) := by ring
      _ = _ := by rw [hexp_tK]
  have h_s_int : IntegrableOn
      (fun s : ℝ => s ^ (-p) * Real.exp (-s) * (1 - x * chi (R * s / q)) ^ (-p)) (Ioi 0) := by
    have hint_g := OMA.R_arxiv_2611_27863_R1.integrableOn_exp_neg_mul_rpow one_pos h1p
    have hint_g' : IntegrableOn (fun s : ℝ => s ^ (-p) * Real.exp (-s)) (Ioi 0) := by
      refine hint_g.congr_fun (fun s _ => ?_) measurableSet_Ioi
      rw [show (1 - p) - 1 = -p by ring]
      ring
    refine Integrable.mono (hint_g'.const_mul ((1 - x) ^ (-p))) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      have mchi : Measurable (fun s : ℝ => chi (R * s / q)) := by
        dsimp only [chi]
        fun_prop
      exact ((measurable_id.pow_const (-p)).mul (Real.continuous_exp.measurable.comp measurable_neg)).mul
        ((measurable_const.sub (mchi.const_mul x)).pow_const (-p))
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
      have hs0 : 0 < s := mem_Ioi.mp hs
      have hchi_bd : chi (R * s / q) ≤ 1 := chi_le_one (by positivity)
      have h1x : 0 < 1 - x := by linarith only [hx_lt]
      have h1xc_le : 1 - x ≤ 1 - x * chi (R * s / q) := by nlinarith only [hx_pos, hchi_bd]
      have hpow_le : (1 - x * chi (R * s / q)) ^ (-p) ≤ (1 - x) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos h1x h1xc_le (by linarith only [hp₀])
      have hbase_nn : 0 ≤ s ^ (-p) * Real.exp (-s) := by positivity
      have hval_nn : 0 ≤ s ^ (-p) * Real.exp (-s) * (1 - x * chi (R * s / q)) ^ (-p) :=
        mul_nonneg hbase_nn (Real.rpow_nonneg (by linarith only [h1x, h1xc_le]) _)
      rw [Real.norm_of_nonneg hval_nn, Real.norm_of_nonneg (mul_nonneg (by positivity) hbase_nn)]
      calc s ^ (-p) * Real.exp (-s) * (1 - x * chi (R * s / q)) ^ (-p)
          ≤ s ^ (-p) * Real.exp (-s) * (1 - x) ^ (-p) := mul_le_mul_of_nonneg_left hpow_le hbase_nn
        _ = (1 - x) ^ (-p) * (s ^ (-p) * Real.exp (-s)) := mul_comm _ _
  let sub : ℝ → ℝ := fun t => t + Real.sqrt (c ^ 2 + 2 * q * w * t) - c
  let sub' : ℝ → ℝ := fun t => 1 + q * w / Real.sqrt (c ^ 2 + 2 * q * w * t)
  have hsub_img : sub '' Ioi 0 = Ioi 0 := by
    have hcont : ContinuousOn sub (Ici 0) := by
      dsimp only [sub]
      refine Continuous.continuousOn ?_
      fun_prop
    have hmono : StrictMonoOn sub (Ici 0) := by
      intro t1 ht1 t2 ht2 hlt
      dsimp only [sub]
      have ht1_nn : 0 ≤ t1 := mem_Ici.mp ht1
      have harg_nn : 0 ≤ c ^ 2 + 2 * q * w * t1 := by positivity
      have h2qw : 0 < 2 * q * w := by positivity
      have hsq : Real.sqrt (c ^ 2 + 2 * q * w * t1) < Real.sqrt (c ^ 2 + 2 * q * w * t2) :=
        Real.sqrt_lt_sqrt harg_nn (by nlinarith only [h2qw, hlt])
      linarith only [hlt, hsq]
    have htend : Tendsto sub atTop atTop := by
      refine tendsto_atTop.mpr fun B => ?_
      refine eventually_atTop.mpr ⟨B + c, fun t ht => ?_⟩
      have h1 : 0 ≤ Real.sqrt (c ^ 2 + 2 * q * w * t) := Real.sqrt_nonneg _
      dsimp only [sub]
      linarith only [h1, ht]
    have hsub0 : sub 0 = 0 := by
      dsimp only [sub]
      rw [mul_zero, add_zero, Real.sqrt_sq hc_pos.le]
      ring
    rw [hcont.image_Ioi_of_strictMonoOn hmono htend, hsub0]
  have hsub' : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt sub (sub' t) (Ioi 0) t := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have harg : c ^ 2 + 2 * q * w * t ≠ 0 := by positivity
    have hd_in : HasDerivAt (fun z => c ^ 2 + 2 * q * w * z) (2 * q * w) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * q * w)).const_add (c ^ 2)
    have hd_sq : HasDerivAt (fun z => Real.sqrt (c ^ 2 + 2 * q * w * z))
        ((2 * q * w) / (2 * Real.sqrt (c ^ 2 + 2 * q * w * t))) t := hd_in.sqrt harg
    have hd_full : HasDerivAt sub
        (1 + (2 * q * w) / (2 * Real.sqrt (c ^ 2 + 2 * q * w * t))) t :=
      (hasDerivAt_id t).add hd_sq |>.sub_const c
    have hsimp : 1 + (2 * q * w) / (2 * Real.sqrt (c ^ 2 + 2 * q * w * t)) = sub' t := by
      dsimp only [sub']
      ring
    rw [hsimp] at hd_full
    exact hd_full.hasDerivWithinAt
  have hsub_inj : InjOn sub (Ioi 0) := by
    intro t1 ht1 t2 ht2 heq
    have hmono : StrictMonoOn sub (Ioi 0) := by
      intro a1 ha1 a2 ha2 hlt
      dsimp only [sub]
      have ha1_pos : 0 < a1 := mem_Ioi.mp ha1
      have harg_nn : 0 ≤ c ^ 2 + 2 * q * w * a1 := by positivity
      have h2qw : 0 < 2 * q * w := by positivity
      have hsq : Real.sqrt (c ^ 2 + 2 * q * w * a1) < Real.sqrt (c ^ 2 + 2 * q * w * a2) :=
        Real.sqrt_lt_sqrt harg_nn (by nlinarith only [h2qw, hlt])
      linarith only [hlt, hsq]
    exact hmono.injOn ht1 ht2 heq
  let gt : ℝ → ℝ := fun t =>
    t ^ (-p) * (1 + q * w / Real.sqrt (c ^ 2 + 2 * q * w * t)) *
      Real.exp (-t - Real.sqrt (c ^ 2 + 2 * q * w * t))
  have hsub_id : ∀ t ∈ Ioi (0 : ℝ),
      |sub' t| • (fun s => s ^ (-p) * Real.exp (-s) * (1 - x * chi (R * s / q)) ^ (-p)) (sub t) =
        Real.exp c * gt t := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hsub_pos : 0 < sub t := by
      have hadd_pos : 0 < 2 * q * w * t := by positivity
      have hsq : c < Real.sqrt (c ^ 2 + 2 * q * w * t) := by
        rw [Real.lt_sqrt hc_pos.le]
        linarith only [hadd_pos]
      dsimp only [sub]
      linarith only [ht0, hsq]
    have hs'_pos : 0 < sub' t := by dsimp only [sub']; positivity
    have hs_chi : sub t * (1 - x * chi (R * sub t / q)) = t := by
      have hRsq_pos : 0 < R * sub t / q := by positivity
      rw [chi_eq_sub hRsq_pos]
      have h_den : t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w ≠ 0 := by
        have hsub_def : sub t = t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w := rfl
        intro hz
        rw [hz] at hsub_def
        linarith only [hsub_pos, hsub_def]
      have hRsq : R * sub t / q =
          2 * (t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) /
            (q * w * (1 + ε) ^ 2) := by
        dsimp only [R, sub, c]
        field_simp [hq.ne', hw_pos.ne', (by linarith only [hε] : (1 + ε) ≠ 0)]
      have h1Rsq : 1 + R * sub t / q =
          (Real.sqrt (c ^ 2 + 2 * q * w * t) + q * w) ^ 2 / (q * w * (1 + ε)) ^ 2 := by
        rw [hRsq]
        have hsq : Real.sqrt (c ^ 2 + 2 * q * w * t) ^ 2 = c ^ 2 + 2 * q * w * t :=
          Real.sq_sqrt (by positivity)
        have hden1 : q * w * (1 + ε) ^ 2 ≠ 0 := by positivity
        have hqw : q * w ≠ 0 := by positivity
        have hnum_eq : q * w * (q * w * (1 + ε) ^ 2 + 2 * (t + Real.sqrt (c ^ 2 + 2 * q * w * t) - c)) =
            (Real.sqrt (c ^ 2 + 2 * q * w * t) + q * w) ^ 2 := by
          have hsq' : Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) ^ 2 = (q * ε * w) ^ 2 + 2 * q * w * t := hsq
          dsimp only [c]
          calc q * w * (q * w * (1 + ε) ^ 2 + 2 * (t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w))
              = ((q * ε * w) ^ 2 + 2 * q * w * t) +
                  2 * q * w * Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) + (q * w) ^ 2 := by ring
            _ = Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) ^ 2 +
                  2 * q * w * Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) + (q * w) ^ 2 := by
                  have hstep :
                      Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) ^ 2 +
                        2 * q * w * Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) + (q * w) ^ 2 =
                      ((q * ε * w) ^ 2 + 2 * q * w * t) +
                        2 * q * w * Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) + (q * w) ^ 2 := by
                    rw [hsq']
                  exact hstep.symm
            _ = (Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) + q * w) ^ 2 := by ring
        rw [one_add_div hden1, ← mul_div_mul_left _ _ hqw, hnum_eq]
        congr 1; ring
      have hsqrt_Rsq : Real.sqrt (1 + R * sub t / q) =
          (Real.sqrt (c ^ 2 + 2 * q * w * t) + q * w) / (q * w * (1 + ε)) := by
        rw [h1Rsq, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity),
          Real.sqrt_sq (by positivity)]
      rw [hsqrt_Rsq, hRsq]
      have h1e : 1 + ε ≠ 0 := by positivity
      have hqwe : q * w * (1 + ε) ≠ 0 := by positivity
      have hSt_sub : (Real.sqrt (c ^ 2 + 2 * q * w * t) + q * w) / (q * w * (1 + ε)) - 1 =
          (Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) / (q * w * (1 + ε)) := by
        rw [div_sub_one hqwe]
        dsimp only [c]
        congr 1
        ring
      have hchi_val : 2 * ((Real.sqrt (c ^ 2 + 2 * q * w * t) + q * w) / (q * w * (1 + ε)) - 1) /
          (2 * (t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) / (q * w * (1 + ε) ^ 2)) =
          (1 + ε) * (Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) /
            (t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) := by
        rw [hSt_sub]
        have hden2 : 2 * (t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) /
            (q * w * (1 + ε) ^ 2) ≠ 0 :=
          div_ne_zero (mul_ne_zero two_ne_zero h_den) (by positivity)
        rw [div_eq_div_iff hden2 h_den]
        calc 2 * ((Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) / (q * w * (1 + ε))) *
              (t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w)
            = (2 * (Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) *
                (t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w)) / (q * w * (1 + ε)) := by ring
          _ = ((1 + ε) * (2 * (Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) *
                (t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w))) /
                ((1 + ε) * (q * w * (1 + ε))) := by
              rw [mul_div_mul_left _ _ h1e]
          _ = (1 + ε) * (Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) *
                (2 * (t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) /
                  (q * w * (1 + ε) ^ 2)) := by
              rw [pow_two]; ring
      have hx_cancel : x * ((1 + ε) * (Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) /
          (t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w)) =
          (Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) /
            (t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) := by
        dsimp only [x]
        rw [mul_div_assoc', ← mul_assoc, inv_mul_cancel₀ h1e, one_mul]
      rw [hchi_val, hx_cancel, one_sub_div h_den]
      have hsub_eq' : sub t = t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w := rfl
      rw [hsub_eq', show t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w -
          (Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) = t by ring]
      calc (t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) *
              (t / (t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w))
          = t * ((t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w) /
              (t + Real.sqrt ((q * ε * w) ^ 2 + 2 * q * w * t) - q * ε * w)) := by ring
        _ = t * 1 := by rw [div_self h_den]
        _ = t := mul_one _
    have hpow : (sub t) ^ (-p) * (1 - x * chi (R * sub t / q)) ^ (-p) = t ^ (-p) := by
      have h1xc_pos : 0 < 1 - x * chi (R * sub t / q) := by
        have hlt := chi_lt_one (by positivity : 0 < R * sub t / q)
        have hle : x * chi (R * sub t / q) ≤ x * 1 := mul_le_mul_of_nonneg_left hlt.le hx_pos.le
        linarith only [hx_lt, hle]
      rw [← Real.mul_rpow hsub_pos.le h1xc_pos.le, hs_chi]
    have hexp : Real.exp (-(sub t)) =
        Real.exp c * Real.exp (-t - Real.sqrt (c ^ 2 + 2 * q * w * t)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [sub]
      ring
    rw [smul_eq_mul, abs_of_pos hs'_pos]
    dsimp only [sub', gt]
    calc (1 + q * w / Real.sqrt (c ^ 2 + 2 * q * w * t)) *
          ((sub t) ^ (-p) * Real.exp (-sub t) * (1 - x * chi (R * sub t / q)) ^ (-p))
        = (1 + q * w / Real.sqrt (c ^ 2 + 2 * q * w * t)) *
            ((sub t) ^ (-p) * (1 - x * chi (R * sub t / q)) ^ (-p)) * Real.exp (-sub t) := by ring
      _ = (1 + q * w / Real.sqrt (c ^ 2 + 2 * q * w * t)) * t ^ (-p) *
            (Real.exp c * Real.exp (-t - Real.sqrt (c ^ 2 + 2 * q * w * t))) := by rw [hpow, hexp]
      _ = _ := by ring
  have hgt_int : IntegrableOn gt (Ioi 0) := by
    have h_iff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hsub' hsub_inj
      (fun s => s ^ (-p) * Real.exp (-s) * (1 - x * chi (R * s / q)) ^ (-p))
    rw [hsub_img] at h_iff
    have heq := (h_iff.mp h_s_int).congr_fun hsub_id measurableSet_Ioi
    have heq2 : gt = fun t => Real.exp (-c) * (Real.exp c * gt t) := by
      ext t
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [heq2]
    exact heq.const_mul _
  have hgt_val : (∫ t in Ioi (0 : ℝ), gt t) =
      Real.exp (-c) * ∫ s in Ioi (0 : ℝ), s ^ (-p) * Real.exp (-s) * (1 - x * chi (R * s / q)) ^ (-p) := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hsub' hsub_inj
      (fun s => s ^ (-p) * Real.exp (-s) * (1 - x * chi (R * s / q)) ^ (-p))
    rw [hsub_img] at h
    rw [setIntegral_congr_fun measurableSet_Ioi hsub_id, integral_const_mul] at h
    calc (∫ t in Ioi (0 : ℝ), gt t)
        = Real.exp (-c) * (Real.exp c * ∫ t in Ioi (0 : ℝ), gt t) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = _ := by rw [h]
  have h_outer_t : Integrable (fun t => ∫ z in Ioi (0 : ℝ), F z t) (volume.restrict (Ioi 0)) := by
    have heq : EqOn (fun t => ∫ z in Ioi (0 : ℝ), F z t)
        (fun t => ((Real.Gamma (1 - p))⁻¹ * Real.sqrt (2 * Real.pi)) * gt t) (Ioi 0) := by
      intro t ht
      dsimp only
      rw [h_outer_t_eval t ht]
      dsimp only [gt]
      ring
    exact IntegrableOn.congr_fun (hgt_int.const_mul _) heq.symm measurableSet_Ioi
  have hton := tonelli_swap_of_outer_right (volume.restrict (Ioi 0)) (volume.restrict (Ioi 0))
    F hF_meas hF_nn hF_int_t h_outer_t
  have h_num_int : (∫ z in Ioi (0 : ℝ), (1 + q * w / z) ^ p *
      (Real.exp (-z / 2 - c ^ 2 / (2 * z)) / Real.sqrt z)) =
      (Real.Gamma (1 - p))⁻¹ * Real.sqrt (2 * Real.pi) * Real.exp (-c) *
        ∫ s in Ioi (0 : ℝ), s ^ (-p) * Real.exp (-s) * (1 - x * chi (R * s / q)) ^ (-p) := by
    calc (∫ z in Ioi (0 : ℝ), (1 + q * w / z) ^ p * (Real.exp (-z / 2 - c ^ 2 / (2 * z)) / Real.sqrt z))
        = ∫ z in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F z t :=
          setIntegral_congr_fun measurableSet_Ioi fun z hz => (h_inner_z z hz).symm
      _ = ∫ t in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ), F z t := hton.2
      _ = ∫ t in Ioi (0 : ℝ), ((Real.Gamma (1 - p))⁻¹ * Real.sqrt (2 * Real.pi)) * gt t := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          rw [h_outer_t_eval t ht]
          dsimp only [gt]
          ring
      _ = ((Real.Gamma (1 - p))⁻¹ * Real.sqrt (2 * Real.pi)) * ∫ t in Ioi (0 : ℝ), gt t :=
          integral_const_mul _ _
      _ = _ := by rw [hgt_val]; ring
  have h_rescale : (∫ s in Ioi (0 : ℝ), s ^ (-p) * Real.exp (-s) * (1 - x * chi (R * s / q)) ^ (-p)) =
      q ^ (1 - p) * ∫ u in Ioi (0 : ℝ), u ^ (-p) * Real.exp (-q * u) * (1 - x * chi (R * u)) ^ (-p) := by
    have hsub_q := MeasureTheory.integral_comp_mul_left_Ioi
      (fun s : ℝ => s ^ (-p) * Real.exp (-s) * (1 - x * chi (R * s / q)) ^ (-p)) 0 hq
    rw [mul_zero, smul_eq_mul] at hsub_q
    have hcongr_q : EqOn (fun u => (q * u) ^ (-p) * Real.exp (-(q * u)) *
        (1 - x * chi (R * (q * u) / q)) ^ (-p))
        (fun u => q ^ (-p) * (u ^ (-p) * Real.exp (-q * u) * (1 - x * chi (R * u)) ^ (-p))) (Ioi 0) := by
      intro u hu
      have hu0 : 0 < u := mem_Ioi.mp hu
      dsimp only
      rw [Real.mul_rpow hq.le hu0.le, show R * (q * u) / q = R * u by field_simp [hq.ne']]
      ring_nf
    calc (∫ s in Ioi (0 : ℝ), s ^ (-p) * Real.exp (-s) * (1 - x * chi (R * s / q)) ^ (-p))
        = q * ∫ u in Ioi (0 : ℝ), (q * u) ^ (-p) * Real.exp (-(q * u)) *
            (1 - x * chi (R * (q * u) / q)) ^ (-p) := by
          rw [hsub_q, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
      _ = q * ∫ u in Ioi (0 : ℝ), q ^ (-p) *
            (u ^ (-p) * Real.exp (-q * u) * (1 - x * chi (R * u)) ^ (-p)) := by
          congr 1
          exact setIntegral_congr_fun measurableSet_Ioi hcongr_q
      _ = (q * q ^ (-p)) *
            ∫ u in Ioi (0 : ℝ), u ^ (-p) * Real.exp (-q * u) * (1 - x * chi (R * u)) ^ (-p) := by
          rw [integral_const_mul, mul_assoc]
      _ = _ := by
          congr 1
          calc q * q ^ (-p) = q ^ (1 : ℝ) * q ^ (-p) := by rw [Real.rpow_one]
            _ = q ^ (1 + -p) := by rw [← Real.rpow_add hq]
            _ = q ^ (1 - p) := by rw [← sub_eq_add_neg]
  rw [h_num_int, h_rescale]
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp_cc : Real.exp c * Real.exp (-c) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (ε * w) ^ p * Real.exp c *
          ((Real.Gamma (1 - p))⁻¹ * Real.sqrt (2 * Real.pi) * Real.exp (-c) *
            (q ^ (1 - p) * ∫ u in Ioi (0 : ℝ), u ^ (-p) * Real.exp (-q * u) *
              (1 - x * chi (R * u)) ^ (-p))) / Real.sqrt (2 * Real.pi)
      = (ε * w) ^ p * (Real.exp c * Real.exp (-c)) * (q ^ (1 - p) / Real.Gamma (1 - p)) *
          (Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi)) *
          ∫ u in Ioi (0 : ℝ), u ^ (-p) * Real.exp (-q * u) * (1 - x * chi (R * u)) ^ (-p) := by
        ring
    _ = (ε * w) ^ p * (q ^ (1 - p) / Real.Gamma (1 - p)) *
          ∫ u in Ioi (0 : ℝ), u ^ (-p) * Real.exp (-q * u) * (1 - x * chi (R * u)) ^ (-p) := by
        rw [hexp_cc, div_self hpi_ne, mul_one, mul_one]

/-! ### Section 5: Expected value of `chi` under Beta'(1-p, p) and Gamma(1-p)/r -/

private lemma chi_expectation_beta_prime {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
        ∫ u in Ioi (0 : ℝ), u ^ (-p) / (1 + u) * chi u =
      2 * OMA.S_arxiv_2611_27863.onePointTarget p / p := by
  have h1p : 0 < 1 - p := by linarith only [hp₁]
  have hG_pos : 0 < Real.Gamma (1 - p) * Real.Gamma p :=
    mul_pos (Real.Gamma_pos_of_pos h1p) (Real.Gamma_pos_of_pos hp₀)
  have h_pt : ∀ u ∈ Ioi (0 : ℝ),
      u ^ (-p) / (1 + u) * chi u =
        2 * (u ^ (-p - 1) * (1 - (1 + u)⁻¹)) -
          2 * (u ^ (-p - 1) * (1 - (1 + u) ^ (-(1 / 2 : ℝ)))) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hu1 : 0 < 1 + u := by linarith only [hu0]
    rw [chi_eq_sub hu0]
    have hsqrt : (1 + u) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 + u))⁻¹ := by
      rw [Real.rpow_neg hu1.le, Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (1 + u) ^ 2 = 1 + u := Real.sq_sqrt hu1.le
    have hup : u ^ (-p - 1) = u ^ (-p) * u⁻¹ := by
      rw [show (-p - 1 : ℝ) = -p + -1 by ring, Real.rpow_add hu0, Real.rpow_neg_one]
    rw [hsqrt, hup]
    field_simp [hu0.ne', hu1.ne', (Real.sqrt_pos.mpr hu1).ne']
    nlinarith only [hsq]
  have hF1_int : IntegrableOn (fun u : ℝ => u ^ (-p - 1) * (1 - (1 + u)⁻¹)) (Ioi 0) := by
    have hleft : IntegrableOn (fun u : ℝ => u ^ (-p - 1) * (1 - (1 + u)⁻¹)) (Ioc 0 1) := by
      obtain ⟨hbeta_01, _⟩ := beta_integral_Ioo h1p one_pos
      have hdom_Ioo : IntegrableOn (fun u : ℝ => u ^ (-p)) (Ioo 0 1) := by
        refine hbeta_01.congr_fun (fun u _ => ?_) measurableSet_Ioo
        dsimp only
        rw [show (1 - p) - 1 = -p by ring, show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero, mul_one]
      have hdom : IntegrableOn (fun u : ℝ => u ^ (-p)) (Ioc 0 1) :=
        hdom_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm
      refine Integrable.mono hdom ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_
        exact (measurable_id.pow_const (-p - 1)).mul
          (measurable_const.sub (measurable_const.add measurable_id).inv)
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu => ?_)
        have hu0 : 0 < u := hu.1
        have hu1 : 0 < 1 + u := by linarith only [hu0]
        have hfac : 1 - (1 + u)⁻¹ = u / (1 + u) := by
          field_simp [hu1.ne']
          ring
        have hnn : 0 ≤ u ^ (-p - 1) * (u / (1 + u)) := by positivity
        rw [hfac, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
        have hle : u / (1 + u) ≤ u := div_le_self hu0.le (by linarith only [hu0])
        calc u ^ (-p - 1) * (u / (1 + u)) ≤ u ^ (-p - 1) * u :=
              mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hu0.le _)
          _ = u ^ (-p) := by
              conv_rhs => rw [show -p = (-p - 1) + 1 by ring, Real.rpow_add hu0, Real.rpow_one]
    have hright : IntegrableOn (fun u : ℝ => u ^ (-p - 1) * (1 - (1 + u)⁻¹)) (Ioi 1) := by
      have hdom := integrableOn_Ioi_rpow_of_lt (by linarith only [hp₀] : -p - 1 < -1) zero_lt_one
      refine Integrable.mono hdom ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_
        exact (measurable_id.pow_const (-p - 1)).mul
          (measurable_const.sub (measurable_const.add measurable_id).inv)
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
        have hu1 : 1 < u := mem_Ioi.mp hu
        have hu0 : 0 < u := by linarith only [hu1]
        have h1u : 1 < 1 + u := by linarith only [hu0]
        have hinv_le : (1 + u)⁻¹ ≤ 1 := (inv_le_one_iff₀.mpr (Or.inr h1u.le))
        have hinv_nn : 0 ≤ (1 + u)⁻¹ := by positivity
        have hnn : 0 ≤ u ^ (-p - 1) * (1 - (1 + u)⁻¹) :=
          mul_nonneg (Real.rpow_nonneg hu0.le _) (by linarith only [hinv_le])
        rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
        nlinarith only [Real.rpow_nonneg hu0.le (-p - 1), hinv_nn]
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hleft.union hright
  have hF2_int : IntegrableOn (fun u : ℝ => u ^ (-p - 1) * (1 - (1 + u) ^ (-(1 / 2 : ℝ)))) (Ioi 0) := by
    refine Integrable.mono hF1_int ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (measurable_id.pow_const (-p - 1)).mul
        (measurable_const.sub ((measurable_const.add measurable_id).pow_const _))
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
      have hu0 : 0 < u := mem_Ioi.mp hu
      have hu1 : 1 < 1 + u := by linarith only [hu0]
      have h1 : (1 + u)⁻¹ ≤ (1 + u) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one (1 + u)]
        exact Real.rpow_le_rpow_of_exponent_le hu1.le (by norm_num)
      have h2 : (1 + u) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu1.le (by norm_num))
      have hnn1 : 0 ≤ u ^ (-p - 1) * (1 - (1 + u) ^ (-(1 / 2 : ℝ))) :=
        mul_nonneg (Real.rpow_nonneg hu0.le _) (by linarith only [h2])
      have hnn2 : 0 ≤ u ^ (-p - 1) * (1 - (1 + u)⁻¹) :=
        mul_nonneg (Real.rpow_nonneg hu0.le _) (by linarith only [h1, h2])
      rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
      exact mul_le_mul_of_nonneg_left (by linarith only [h1]) (Real.rpow_nonneg hu0.le _)
  let H1 : ℝ → ℝ → ℝ := fun u v => if v < u ∧ 0 < v then u ^ (-p - 1) * (1 + v) ^ (-2 : ℝ) else 0
  let H2 : ℝ → ℝ → ℝ := fun u v =>
    if v < u ∧ 0 < v then u ^ (-p - 1) * ((1 / 2 : ℝ) * (1 + v) ^ (-(3 / 2 : ℝ))) else 0
  have hH1_meas : Measurable (Function.uncurry H1) := by
    refine Measurable.ite ((measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_Ioi.preimage measurable_snd)) ?_ measurable_const
    exact (measurable_fst.pow_const _).mul ((measurable_const.add measurable_snd).pow_const _)
  have hH2_meas : Measurable (Function.uncurry H2) := by
    refine Measurable.ite ((measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_Ioi.preimage measurable_snd)) ?_ measurable_const
    exact (measurable_fst.pow_const _).mul
      (((measurable_const.add measurable_snd).pow_const _).const_mul _)
  have hH1_nn : ∀ u v, 0 ≤ H1 u v := fun u v => by
    dsimp only [H1]
    split_ifs with h
    · have hv0 : 0 < v := h.2
      have hu0 : 0 < u := lt_trans hv0 h.1
      positivity
    · exact le_rfl
  have hH2_nn : ∀ u v, 0 ≤ H2 u v := fun u v => by
    dsimp only [H2]
    split_ifs with h
    · have hv0 : 0 < v := h.2
      have hu0 : 0 < u := lt_trans hv0 h.1
      positivity
    · exact le_rfl
  have hH1_inner_u : ∀ u ∈ Ioi (0 : ℝ),
      (∫ v in Ioi (0 : ℝ), H1 u v) = u ^ (-p - 1) * (1 - (1 + u)⁻¹) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hsplit : (∫ v in Ioi (0 : ℝ), H1 u v) = ∫ v in Ioc (0 : ℝ) u, H1 u v := by
      rw [← Ioc_union_Ioi_eq_Ioi hu0.le]
      have h_int_loc : IntegrableOn (H1 u) (Ioc 0 u) := by
        have hc : ContinuousOn (fun v => u ^ (-p - 1) * (1 + v) ^ (-2 : ℝ)) (Icc 0 u) := by
          refine ContinuousOn.mul continuousOn_const ?_
          intro v hv
          exact (Real.continuousAt_rpow_const (1 + v) (-2)
            (Or.inl (by linarith only [hv.1]))).comp
            (continuous_const.add continuous_id).continuousAt |>.continuousWithinAt
        have hne : ∀ᵐ v ∂volume, v ≠ u := ae_iff.mpr (by simp)
        refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr ?_
        refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
        filter_upwards [hne] with v hne_v hv
        dsimp only [H1]
        rw [if_pos ⟨lt_of_le_of_ne hv.2 hne_v, hv.1⟩]
      have h_zero_tail : IntegrableOn (H1 u) (Ioi u) := by
        refine (integrableOn_zero.congr_fun (fun v hv => ?_) measurableSet_Ioi)
        dsimp only [H1]
        rw [if_neg (fun h => (not_lt_of_ge (mem_Ioi.mp hv).le) h.1)]
      rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h_int_loc h_zero_tail]
      have hz : (∫ v in Ioi u, H1 u v) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun v hv => by
          dsimp only [H1]; rw [if_neg (fun h => (not_lt_of_ge (mem_Ioi.mp hv).le) h.1)]
      rw [hz, add_zero]
    rw [hsplit]
    have heq_Ioc : (∫ v in Ioc (0 : ℝ) u, H1 u v) =
        ∫ v in Ioc (0 : ℝ) u, u ^ (-p - 1) * (1 + v) ^ (-2 : ℝ) := by
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hne : ∀ᵐ v ∂volume, v ≠ u := ae_iff.mpr (by simp)
      filter_upwards [hne] with v hne_v hv
      dsimp only [H1]
      rw [if_pos ⟨lt_of_le_of_ne hv.2 hne_v, hv.1⟩]
    rw [heq_Ioc, ← intervalIntegral.integral_of_le hu0.le, intervalIntegral.integral_const_mul]
    have hftc : (∫ v in (0 : ℝ)..u, (1 + v) ^ (-2 : ℝ)) = 1 - (1 + u)⁻¹ := by
      have hd : ∀ v ∈ uIcc (0 : ℝ) u,
          HasDerivAt (fun t : ℝ => -(1 + t)⁻¹) ((1 + v) ^ (-2 : ℝ)) v := by
        intro v hv
        rw [uIcc_of_le hu0.le] at hv
        have hv1 : 0 < 1 + v := by linarith only [hv.1]
        have hder : HasDerivAt (fun t : ℝ => -(1 + t)⁻¹) (-(-1 / (1 + v) ^ 2)) v := by
          have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 v := (hasDerivAt_id v).const_add 1
          have h2 : HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-1 / (1 + v) ^ 2) v :=
            (h1.inv hv1.ne').congr_deriv (by ring)
          exact h2.neg
        exact hder.congr_deriv (by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hv1.le, Real.rpow_natCast]
          ring)
      have hint : IntervalIntegrable (fun t : ℝ => (1 + t) ^ (-2 : ℝ)) volume 0 u := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hu0.le]
        intro v hv
        exact (Real.continuousAt_rpow_const (1 + v) (-2)
          (Or.inl (by linarith only [hv.1]))).comp
          (continuous_const.add continuous_id).continuousAt |>.continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp only [add_zero]
      ring
    rw [hftc]
  have hH1_int_u : ∀ᵐ u ∂(volume.restrict (Ioi 0)),
      Integrable (fun v => H1 u v) (volume.restrict (Ioi 0)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
    have hu0 : 0 < u := mem_Ioi.mp hu
    have h_int_loc : IntegrableOn (H1 u) (Ioc 0 u) := by
      have hc : ContinuousOn (fun v => u ^ (-p - 1) * (1 + v) ^ (-2 : ℝ)) (Icc 0 u) := by
        refine ContinuousOn.mul continuousOn_const ?_
        intro v hv
        exact (Real.continuousAt_rpow_const (1 + v) (-2)
          (Or.inl (by linarith only [hv.1]))).comp
          (continuous_const.add continuous_id).continuousAt |>.continuousWithinAt
      have hne : ∀ᵐ v ∂volume, v ≠ u := ae_iff.mpr (by simp)
      refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
      filter_upwards [hne] with v hne_v hv
      dsimp only [H1]
      rw [if_pos ⟨lt_of_le_of_ne hv.2 hne_v, hv.1⟩]
    have h_zero_tail : IntegrableOn (H1 u) (Ioi u) := by
      refine integrableOn_zero.congr_fun (fun v hv => ?_) measurableSet_Ioi
      dsimp only [H1]
      rw [if_neg (fun h => (not_lt_of_ge (mem_Ioi.mp hv).le) h.1)]
    have h_union : IntegrableOn _ (Ioc 0 u ∪ Ioi u) := h_int_loc.union h_zero_tail
    rwa [Ioc_union_Ioi_eq_Ioi hu0.le] at h_union
  have hH1_outer_u : Integrable (fun u => ∫ v in Ioi (0 : ℝ), H1 u v) (volume.restrict (Ioi 0)) := by
    exact hF1_int.congr_fun (fun u hu => (hH1_inner_u u hu).symm) measurableSet_Ioi
  have hH1_ton := tonelli_swap_of_outer_right (volume.restrict (Ioi 0)) (volume.restrict (Ioi 0))
    (fun v u => H1 u v) (hH1_meas.comp measurable_swap) (fun v u => hH1_nn u v) hH1_int_u
    hH1_outer_u
  have hH1_eval_v : ∀ v ∈ Ioi (0 : ℝ),
      (∫ u in Ioi (0 : ℝ), H1 u v) = (v ^ (-p) / p) * (1 + v) ^ (-2 : ℝ) := by
    intro v hv
    have hv0 : 0 < v := mem_Ioi.mp hv
    have h_zero_head : IntegrableOn (fun u => H1 u v) (Ioc 0 v) := by
      refine integrableOn_zero.congr_fun (fun u hu => ?_) measurableSet_Ioc
      dsimp only [H1]
      rw [if_neg (fun h => not_lt_of_ge hu.2 h.1)]
    have h_tail_int : IntegrableOn (fun u => u ^ (-p - 1) * (1 + v) ^ (-2 : ℝ)) (Ioi v) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith only [hp₀] : -p - 1 < -1) hv0).mul_const _
    have h_tail : IntegrableOn (fun u => H1 u v) (Ioi v) := by
      refine h_tail_int.congr_fun (fun u hu => ?_) measurableSet_Ioi
      dsimp only [H1]
      rw [if_pos ⟨mem_Ioi.mp hu, hv0⟩]
    rw [← Ioc_union_Ioi_eq_Ioi hv0.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h_zero_head h_tail]
    have hz : (∫ u in Ioc (0 : ℝ) v, H1 u v) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
        dsimp only [H1]; rw [if_neg (fun h => not_lt_of_ge hu.2 h.1)]
    have ht : (∫ u in Ioi v, H1 u v) =
        ∫ u in Ioi v, u ^ (-p - 1) * (1 + v) ^ (-2 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      dsimp only [H1]
      rw [if_pos ⟨mem_Ioi.mp hu, hv0⟩]
    rw [hz, zero_add, ht, integral_mul_const,
      integral_Ioi_rpow_of_lt (by linarith only [hp₀] : -p - 1 < -1) hv0,
      show (-p - 1 + 1 : ℝ) = -p by ring]
    field_simp [hp₀.ne']
  have hF1_val : (∫ u in Ioi (0 : ℝ), u ^ (-p - 1) * (1 - (1 + u)⁻¹)) =
      Real.Gamma (1 - p) * Real.Gamma p := by
    have heq_u : (∫ u in Ioi (0 : ℝ), u ^ (-p - 1) * (1 - (1 + u)⁻¹)) =
        ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), H1 u v :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu => (hH1_inner_u u hu).symm
    rw [heq_u, ← hH1_ton.2]
    have heq_v : (∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), H1 u v) =
        ∫ v in Ioi (0 : ℝ), p⁻¹ * (v ^ ((1 - p) - 1) * (1 + v) ^ (-((1 - p) + (1 + p)))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      rw [hH1_eval_v v hv, show (1 - p) - 1 = -p by ring, show -((1 - p) + (1 + p)) = (-2 : ℝ) by ring]
      ring
    rw [heq_v, integral_const_mul]
    obtain ⟨_, hbp⟩ := beta_prime_integral_Ioi h1p (by linarith only [hp₀] : 0 < 1 + p)
    rw [hbp, show (1 - p) + (1 + p) = (2 : ℝ) by ring,
      show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one,
      div_one, add_comm (1 : ℝ) p, Real.Gamma_add_one hp₀.ne']
    field_simp [hp₀.ne']
  have hH2_inner_u : ∀ u ∈ Ioi (0 : ℝ),
      (∫ v in Ioi (0 : ℝ), H2 u v) = u ^ (-p - 1) * (1 - (1 + u) ^ (-(1 / 2 : ℝ))) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hsplit : (∫ v in Ioi (0 : ℝ), H2 u v) = ∫ v in Ioc (0 : ℝ) u, H2 u v := by
      rw [← Ioc_union_Ioi_eq_Ioi hu0.le]
      have h_int_loc : IntegrableOn (H2 u) (Ioc 0 u) := by
        have hc : ContinuousOn (fun v => u ^ (-p - 1) * ((1 / 2 : ℝ) * (1 + v) ^ (-(3 / 2 : ℝ))))
            (Icc 0 u) := by
          refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
          intro v hv
          exact (Real.continuousAt_rpow_const (1 + v) (-(3 / 2 : ℝ))
            (Or.inl (by linarith only [hv.1]))).comp
            (continuous_const.add continuous_id).continuousAt |>.continuousWithinAt
        have hne : ∀ᵐ v ∂volume, v ≠ u := ae_iff.mpr (by simp)
        refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr ?_
        refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
        filter_upwards [hne] with v hne_v hv
        dsimp only [H2]
        rw [if_pos ⟨lt_of_le_of_ne hv.2 hne_v, hv.1⟩]
      have h_zero_tail : IntegrableOn (H2 u) (Ioi u) := by
        refine integrableOn_zero.congr_fun (fun v hv => ?_) measurableSet_Ioi
        dsimp only [H2]
        rw [if_neg (fun h => (not_lt_of_ge (mem_Ioi.mp hv).le) h.1)]
      rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h_int_loc h_zero_tail]
      have hz : (∫ v in Ioi u, H2 u v) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun v hv => by
          dsimp only [H2]; rw [if_neg (fun h => (not_lt_of_ge (mem_Ioi.mp hv).le) h.1)]
      rw [hz, add_zero]
    rw [hsplit]
    have heq_Ioc : (∫ v in Ioc (0 : ℝ) u, H2 u v) =
        ∫ v in Ioc (0 : ℝ) u, u ^ (-p - 1) * ((1 / 2 : ℝ) * (1 + v) ^ (-(3 / 2 : ℝ))) := by
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hne : ∀ᵐ v ∂volume, v ≠ u := ae_iff.mpr (by simp)
      filter_upwards [hne] with v hne_v hv
      dsimp only [H2]
      rw [if_pos ⟨lt_of_le_of_ne hv.2 hne_v, hv.1⟩]
    rw [heq_Ioc, ← intervalIntegral.integral_of_le hu0.le, intervalIntegral.integral_const_mul]
    have hftc : (∫ v in (0 : ℝ)..u, (1 / 2 : ℝ) * (1 + v) ^ (-(3 / 2 : ℝ))) =
        1 - (1 + u) ^ (-(1 / 2 : ℝ)) := by
      have hd : ∀ v ∈ uIcc (0 : ℝ) u,
          HasDerivAt (fun t : ℝ => -(1 + t) ^ (-(1 / 2 : ℝ)))
            ((1 / 2 : ℝ) * (1 + v) ^ (-(3 / 2 : ℝ))) v := by
        intro v hv
        rw [uIcc_of_le hu0.le] at hv
        have hv1 : 0 < 1 + v := by linarith only [hv.1]
        have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 v := (hasDerivAt_id v).const_add 1
        have h2 := ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hv1.ne')).comp v h1).neg
        exact h2.congr_deriv (by
          rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
          ring)
      have hint : IntervalIntegrable (fun t : ℝ => (1 / 2 : ℝ) * (1 + t) ^ (-(3 / 2 : ℝ)))
          volume 0 u := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hu0.le]
        refine ContinuousOn.mul continuousOn_const fun v hv => ?_
        exact (Real.continuousAt_rpow_const (1 + v) (-(3 / 2 : ℝ))
          (Or.inl (by linarith only [hv.1]))).comp
          (continuous_const.add continuous_id).continuousAt |>.continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp only [add_zero, Real.one_rpow]
      ring
    rw [hftc]
  have hH2_int_u : ∀ᵐ u ∂(volume.restrict (Ioi 0)),
      Integrable (fun v => H2 u v) (volume.restrict (Ioi 0)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
    have hu0 : 0 < u := mem_Ioi.mp hu
    have h_int_loc : IntegrableOn (H2 u) (Ioc 0 u) := by
      have hc : ContinuousOn (fun v => u ^ (-p - 1) * ((1 / 2 : ℝ) * (1 + v) ^ (-(3 / 2 : ℝ))))
          (Icc 0 u) := by
        refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
        intro v hv
        exact (Real.continuousAt_rpow_const (1 + v) (-(3 / 2 : ℝ))
          (Or.inl (by linarith only [hv.1]))).comp
          (continuous_const.add continuous_id).continuousAt |>.continuousWithinAt
      have hne : ∀ᵐ v ∂volume, v ≠ u := ae_iff.mpr (by simp)
      refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
      filter_upwards [hne] with v hne_v hv
      dsimp only [H2]
      rw [if_pos ⟨lt_of_le_of_ne hv.2 hne_v, hv.1⟩]
    have h_zero_tail : IntegrableOn (H2 u) (Ioi u) := by
      refine integrableOn_zero.congr_fun (fun v hv => ?_) measurableSet_Ioi
      dsimp only [H2]
      rw [if_neg (fun h => (not_lt_of_ge (mem_Ioi.mp hv).le) h.1)]
    have h_union : IntegrableOn _ (Ioc 0 u ∪ Ioi u) := h_int_loc.union h_zero_tail
    rwa [Ioc_union_Ioi_eq_Ioi hu0.le] at h_union
  have hH2_outer_u : Integrable (fun u => ∫ v in Ioi (0 : ℝ), H2 u v) (volume.restrict (Ioi 0)) :=
    hF2_int.congr_fun (fun u hu => (hH2_inner_u u hu).symm) measurableSet_Ioi
  have hH2_ton := tonelli_swap_of_outer_right (volume.restrict (Ioi 0)) (volume.restrict (Ioi 0))
    (fun v u => H2 u v) (hH2_meas.comp measurable_swap) (fun v u => hH2_nn u v) hH2_int_u
    hH2_outer_u
  have hH2_eval_v : ∀ v ∈ Ioi (0 : ℝ),
      (∫ u in Ioi (0 : ℝ), H2 u v) = (v ^ (-p) / p) * ((1 / 2 : ℝ) * (1 + v) ^ (-(3 / 2 : ℝ))) := by
    intro v hv
    have hv0 : 0 < v := mem_Ioi.mp hv
    have h_zero_head : IntegrableOn (fun u => H2 u v) (Ioc 0 v) := by
      refine integrableOn_zero.congr_fun (fun u hu => ?_) measurableSet_Ioc
      dsimp only [H2]
      rw [if_neg (fun h => not_lt_of_ge hu.2 h.1)]
    have h_tail_int : IntegrableOn (fun u => u ^ (-p - 1) * ((1 / 2 : ℝ) * (1 + v) ^ (-(3 / 2 : ℝ))))
        (Ioi v) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith only [hp₀] : -p - 1 < -1) hv0).mul_const _
    have h_tail : IntegrableOn (fun u => H2 u v) (Ioi v) := by
      refine h_tail_int.congr_fun (fun u hu => ?_) measurableSet_Ioi
      dsimp only [H2]
      rw [if_pos ⟨mem_Ioi.mp hu, hv0⟩]
    rw [← Ioc_union_Ioi_eq_Ioi hv0.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h_zero_head h_tail]
    have hz : (∫ u in Ioc (0 : ℝ) v, H2 u v) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
        dsimp only [H2]; rw [if_neg (fun h => not_lt_of_ge hu.2 h.1)]
    have ht : (∫ u in Ioi v, H2 u v) =
        ∫ u in Ioi v, u ^ (-p - 1) * ((1 / 2 : ℝ) * (1 + v) ^ (-(3 / 2 : ℝ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      dsimp only [H2]
      rw [if_pos ⟨mem_Ioi.mp hu, hv0⟩]
    rw [hz, zero_add, ht, integral_mul_const,
      integral_Ioi_rpow_of_lt (by linarith only [hp₀] : -p - 1 < -1) hv0,
      show (-p - 1 + 1 : ℝ) = -p by ring]
    field_simp [hp₀.ne']
  have hF2_val : (∫ u in Ioi (0 : ℝ), u ^ (-p - 1) * (1 - (1 + u) ^ (-(1 / 2 : ℝ)))) =
      Real.Gamma (1 - p) * Real.Gamma (p + 1 / 2) / (p * Real.sqrt Real.pi) := by
    have heq_u : (∫ u in Ioi (0 : ℝ), u ^ (-p - 1) * (1 - (1 + u) ^ (-(1 / 2 : ℝ)))) =
        ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), H2 u v :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu => (hH2_inner_u u hu).symm
    rw [heq_u, ← hH2_ton.2]
    have heq_v : (∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), H2 u v) =
        ∫ v in Ioi (0 : ℝ),
          (2 * p)⁻¹ * (v ^ ((1 - p) - 1) * (1 + v) ^ (-((1 - p) + (p + 1 / 2)))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      rw [hH2_eval_v v hv, show (1 - p) - 1 = -p by ring,
        show -((1 - p) + (p + 1 / 2)) = -(3 / 2 : ℝ) by ring]
      ring
    rw [heq_v, integral_const_mul]
    obtain ⟨_, hbp⟩ := beta_prime_integral_Ioi h1p (by linarith only [hp₀] : 0 < p + 1 / 2)
    rw [hbp, show (1 - p) + (p + 1 / 2) = 1 / 2 + 1 by ring,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    field_simp [hp₀.ne', Real.sqrt_pos.mpr Real.pi_pos |>.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi h_pt,
    integral_sub (hF1_int.const_mul 2) (hF2_int.const_mul 2),
    integral_const_mul, integral_const_mul, hF1_val, hF2_val]
  dsimp only [OMA.S_arxiv_2611_27863.onePointTarget]
  field_simp [hG_pos.ne', (Real.Gamma_pos_of_pos h1p).ne', (Real.Gamma_pos_of_pos hp₀).ne',
    hp₀.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma chi_expectation_gamma {p r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hr : 0 < r) :
    (r ^ (1 - p) / Real.Gamma (1 - p)) *
        ∫ u in Ioi (0 : ℝ), u ^ (-p) * Real.exp (-r * u) * chi u =
      2 * OMA.S_arxiv_2611_27863.onePointIntegral p r / p := by
  have h1p : 0 < 1 - p := by linarith only [hp₁]
  have hG_pos : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos h1p
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_r : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have h_inner_t : ∀ u ∈ Ioi (0 : ℝ),
      IntegrableOn (fun t : ℝ => t ^ (-p - 1) * (Real.exp (-t) - Real.exp (-(1 + u) * t))) (Ioi 0) ∧
        (∫ t in Ioi (0 : ℝ), t ^ (-p - 1) * (Real.exp (-t) - Real.exp (-(1 + u) * t))) =
          Real.Gamma (1 - p) / p * ((1 + u) ^ p - 1) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    let K : ℝ → ℝ → ℝ := fun t v =>
      if 0 < t ∧ 0 < v ∧ v ≤ u then t ^ (-p) * Real.exp (-(1 + v) * t) else 0
    have hK_meas : Measurable (Function.uncurry K) := by
      refine Measurable.ite ((measurableSet_Ioi.preimage measurable_fst).inter
        ((measurableSet_Ioi.preimage measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))) ?_ measurable_const
      exact (measurable_fst.pow_const (-p)).mul
        (((measurable_const.add measurable_snd).neg.mul measurable_fst).exp)
    have hK_nn : ∀ t v, 0 ≤ K t v := fun t v => by
      dsimp only [K]
      split_ifs with h
      · exact mul_nonneg (Real.rpow_nonneg h.1.le _) (Real.exp_pos _).le
      · exact le_rfl
    have hK_int_v : ∀ᵐ v ∂(volume.restrict (Ioc 0 u)),
        Integrable (fun t => K t v) (volume.restrict (Ioi 0)) := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun v hv => ?_)
      have hv1 : 0 < 1 + v := by linarith only [hv.1]
      have hbase := OMA.R_arxiv_2611_27863_R1.integrableOn_exp_neg_mul_rpow hv1 h1p
      refine hbase.congr_fun (fun t ht => ?_) measurableSet_Ioi
      have ht0 : 0 < t := mem_Ioi.mp ht
      dsimp only [K]
      rw [if_pos ⟨ht0, hv.1, hv.2⟩, show (1 - p) - 1 = -p by ring, mul_comm]
    have hK_eval_v : ∀ v ∈ Ioc (0 : ℝ) u,
        (∫ t in Ioi (0 : ℝ), K t v) = Real.Gamma (1 - p) * (1 + v) ^ (p - 1) := by
      intro v hv
      have hv1 : 0 < 1 + v := by linarith only [hv.1]
      have heq : EqOn (fun t => K t v)
          (fun t => Real.exp (-(1 + v) * t) * t ^ ((1 - p) - 1)) (Ioi 0) := by
        intro t ht
        dsimp only [K]
        rw [if_pos ⟨mem_Ioi.mp ht, hv.1, hv.2⟩, show (1 - p) - 1 = -p by ring, mul_comm]
      rw [setIntegral_congr_fun measurableSet_Ioi heq,
        OMA.R_arxiv_2611_27863_R1.integral_exp_neg_mul_rpow hv1 h1p,
        show -(1 - p) = p - 1 by ring, mul_comm]
    have hK_outer_v : Integrable (fun v => ∫ t in Ioi (0 : ℝ), K t v)
        (volume.restrict (Ioc 0 u)) := by
      have hc : ContinuousOn (fun v : ℝ => Real.Gamma (1 - p) * (1 + v) ^ (p - 1)) (Icc 0 u) := by
        refine ContinuousOn.mul continuousOn_const fun v hv => ?_
        exact (Real.continuousAt_rpow_const (1 + v) (p - 1)
          (Or.inl (by linarith only [hv.1]))).comp
          (continuous_const.add continuous_id).continuousAt |>.continuousWithinAt
      exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun v hv => (hK_eval_v v hv).symm) measurableSet_Ioc
    have hK_ton := tonelli_swap_of_outer_right (volume.restrict (Ioi 0)) (volume.restrict (Ioc 0 u))
      K hK_meas hK_nn hK_int_v hK_outer_v
    have hK_eval_t : ∀ t ∈ Ioi (0 : ℝ),
        (∫ v in Ioc (0 : ℝ) u, K t v) =
          t ^ (-p - 1) * (Real.exp (-t) - Real.exp (-(1 + u) * t)) := by
      intro t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have heq : EqOn (fun v => K t v) (fun v => t ^ (-p) * Real.exp (-(1 + v) * t)) (Ioc 0 u) := by
        intro v hv
        dsimp only [K]
        rw [if_pos ⟨ht0, hv.1, hv.2⟩]
      rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le hu0.le]
      have hd : ∀ v ∈ uIcc (0 : ℝ) u,
          HasDerivAt (fun x : ℝ => -(t ^ (-p - 1) * Real.exp (-(1 + x) * t)))
            (t ^ (-p) * Real.exp (-(1 + v) * t)) v := by
        intro v _
        have h1 : HasDerivAt (fun x : ℝ => -(1 + x) * t) (-t) v := by
          have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 v := (hasDerivAt_id v).const_add 1
          exact ((hadd.neg).mul_const t).congr_deriv (by ring)
        have h2 := ((Real.hasDerivAt_exp (-(1 + v) * t)).comp v h1).const_mul (t ^ (-p - 1)) |>.neg
        refine h2.congr_deriv ?_
        have htp : t ^ (-p - 1) * t = t ^ (-p) := by
          calc t ^ (-p - 1) * t = t ^ (-p - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = t ^ ((-p - 1) + 1) := by rw [← Real.rpow_add ht0]
            _ = t ^ (-p) := by congr 1; ring
        calc -(t ^ (-p - 1) * (Real.exp (-(1 + v) * t) * -t))
            = (t ^ (-p - 1) * t) * Real.exp (-(1 + v) * t) := by ring
          _ = t ^ (-p) * Real.exp (-(1 + v) * t) := by rw [htp]
      have hint : IntervalIntegrable (fun v : ℝ => t ^ (-p) * Real.exp (-(1 + v) * t)) volume 0 u := by
        refine ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const ?_)
        exact (Continuous.continuousOn (Real.continuous_exp.comp
          (((continuous_const.add continuous_id).neg).mul continuous_const)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp only [add_zero, neg_mul, one_mul]
      ring
    have hK_outer_val : (∫ v in Ioc (0 : ℝ) u, ∫ t in Ioi (0 : ℝ), K t v) =
        Real.Gamma (1 - p) / p * ((1 + u) ^ p - 1) := by
      rw [setIntegral_congr_fun measurableSet_Ioc hK_eval_v,
        ← intervalIntegral.integral_of_le hu0.le]
      have hd : ∀ v ∈ uIcc (0 : ℝ) u,
          HasDerivAt (fun x : ℝ => Real.Gamma (1 - p) * ((1 + x) ^ p / p))
            (Real.Gamma (1 - p) * (1 + v) ^ (p - 1)) v := by
        intro v hv
        rw [uIcc_of_le hu0.le] at hv
        have hv1 : 0 < 1 + v := by linarith only [hv.1]
        have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 v := (hasDerivAt_id v).const_add 1
        have h2 := (((Real.hasDerivAt_rpow_const (p := p) (Or.inl hv1.ne')).comp v h1).div_const p).const_mul
          (Real.Gamma (1 - p))
        refine h2.congr_deriv ?_
        field_simp [hp₀.ne']
      have hint : IntervalIntegrable (fun v : ℝ => Real.Gamma (1 - p) * (1 + v) ^ (p - 1))
          volume 0 u := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hu0.le]
        refine ContinuousOn.mul continuousOn_const fun v hv => ?_
        exact (Real.continuousAt_rpow_const (1 + v) (p - 1)
          (Or.inl (by linarith only [hv.1]))).comp
          (continuous_const.add continuous_id).continuousAt |>.continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp only [add_zero, Real.one_rpow]
      ring
    refine ⟨IntegrableOn.congr_fun hK_ton.1 (fun t ht => hK_eval_t t ht) measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi hK_eval_t, hK_ton.2, hK_outer_val]
  have h_inner_u : ∀ t ∈ Ioi (0 : ℝ),
      IntegrableOn (fun u : ℝ => u ^ (-(3 / 2 : ℝ)) * (Real.exp (-r * u) - Real.exp (-(r + t) * u)))
        (Ioi 0) ∧
        (∫ u in Ioi (0 : ℝ), u ^ (-(3 / 2 : ℝ)) * (Real.exp (-r * u) - Real.exp (-(r + t) * u))) =
          2 * Real.sqrt Real.pi * (Real.sqrt (r + t) - Real.sqrt r) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    let K2 : ℝ → ℝ → ℝ := fun u s =>
      if 0 < u ∧ 0 < s ∧ s ≤ t then u ^ (-(1 / 2 : ℝ)) * Real.exp (-(r + s) * u) else 0
    have hK2_meas : Measurable (Function.uncurry K2) := by
      refine Measurable.ite ((measurableSet_Ioi.preimage measurable_fst).inter
        ((measurableSet_Ioi.preimage measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))) ?_ measurable_const
      exact (measurable_fst.pow_const _).mul
        (((measurable_const.add measurable_snd).neg.mul measurable_fst).exp)
    have hK2_nn : ∀ u s, 0 ≤ K2 u s := fun u s => by
      dsimp only [K2]
      split_ifs with h
      · exact mul_nonneg (Real.rpow_nonneg h.1.le _) (Real.exp_pos _).le
      · exact le_rfl
    have hK2_int_s : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)),
        Integrable (fun u => K2 u s) (volume.restrict (Ioi 0)) := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs => ?_)
      have hs1 : 0 < r + s := by linarith only [hr, hs.1]
      have hbase := OMA.R_arxiv_2611_27863_R1.integrableOn_exp_neg_mul_rpow hs1
        (by norm_num : (0 : ℝ) < 1 / 2)
      refine hbase.congr_fun (fun u hu => ?_) measurableSet_Ioi
      dsimp only [K2]
      rw [if_pos ⟨mem_Ioi.mp hu, hs.1, hs.2⟩, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        mul_comm]
    have hK2_eval_s : ∀ s ∈ Ioc (0 : ℝ) t,
        (∫ u in Ioi (0 : ℝ), K2 u s) = Real.sqrt Real.pi * (r + s) ^ (-(1 / 2 : ℝ)) := by
      intro s hs
      have hs1 : 0 < r + s := by linarith only [hr, hs.1]
      have heq : EqOn (fun u => K2 u s)
          (fun u => Real.exp (-(r + s) * u) * u ^ ((1 / 2 : ℝ) - 1)) (Ioi 0) := by
        intro u hu
        dsimp only [K2]
        rw [if_pos ⟨mem_Ioi.mp hu, hs.1, hs.2⟩, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
          mul_comm]
      rw [setIntegral_congr_fun measurableSet_Ioi heq,
        OMA.R_arxiv_2611_27863_R1.integral_exp_neg_mul_rpow hs1 (by norm_num : (0 : ℝ) < 1 / 2),
        Real.Gamma_one_half_eq, mul_comm]
    have hK2_outer_s : Integrable (fun s => ∫ u in Ioi (0 : ℝ), K2 u s)
        (volume.restrict (Ioc 0 t)) := by
      have hc : ContinuousOn (fun s : ℝ => Real.sqrt Real.pi * (r + s) ^ (-(1 / 2 : ℝ))) (Icc 0 t) := by
        refine ContinuousOn.mul continuousOn_const fun s hs => ?_
        exact (Real.continuousAt_rpow_const (r + s) (-(1 / 2 : ℝ))
          (Or.inl (by linarith only [hr, hs.1]))).comp
          (continuous_const.add continuous_id).continuousAt |>.continuousWithinAt
      exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun s hs => (hK2_eval_s s hs).symm) measurableSet_Ioc
    have hK2_ton := tonelli_swap_of_outer_right (volume.restrict (Ioi 0)) (volume.restrict (Ioc 0 t))
      K2 hK2_meas hK2_nn hK2_int_s hK2_outer_s
    have hK2_eval_u : ∀ u ∈ Ioi (0 : ℝ),
        (∫ s in Ioc (0 : ℝ) t, K2 u s) =
          u ^ (-(3 / 2 : ℝ)) * (Real.exp (-r * u) - Real.exp (-(r + t) * u)) := by
      intro u hu
      have hu0 : 0 < u := mem_Ioi.mp hu
      have heq : EqOn (fun s => K2 u s)
          (fun s => u ^ (-(1 / 2 : ℝ)) * Real.exp (-(r + s) * u)) (Ioc 0 t) := by
        intro s hs
        dsimp only [K2]
        rw [if_pos ⟨hu0, hs.1, hs.2⟩]
      rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le ht0.le]
      have hd : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun x : ℝ => -(u ^ (-(3 / 2 : ℝ)) * Real.exp (-(r + x) * u)))
            (u ^ (-(1 / 2 : ℝ)) * Real.exp (-(r + s) * u)) s := by
        intro s _
        have h1 : HasDerivAt (fun x : ℝ => -(r + x) * u) (-u) s := by
          have hadd : HasDerivAt (fun x : ℝ => r + x) 1 s := (hasDerivAt_id s).const_add r
          exact ((hadd.neg).mul_const u).congr_deriv (by ring)
        have h2 := ((Real.hasDerivAt_exp (-(r + s) * u)).comp s h1).const_mul
          (u ^ (-(3 / 2 : ℝ))) |>.neg
        refine h2.congr_deriv ?_
        have hu_pow : u ^ (-(3 / 2 : ℝ)) * u = u ^ (-(1 / 2 : ℝ)) := by
          rw [show -(1 / 2 : ℝ) = -(3 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hu0, Real.rpow_one]
        calc -(u ^ (-(3 / 2 : ℝ)) * (Real.exp (-(r + s) * u) * -u))
            = (u ^ (-(3 / 2 : ℝ)) * u) * Real.exp (-(r + s) * u) := by ring
          _ = u ^ (-(1 / 2 : ℝ)) * Real.exp (-(r + s) * u) := by rw [hu_pow]
      have hint : IntervalIntegrable (fun s : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-(r + s) * u))
          volume 0 t := by
        refine ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const ?_)
        exact (Continuous.continuousOn (Real.continuous_exp.comp
          (((continuous_const.add continuous_id).neg).mul continuous_const)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp only [add_zero]
      ring
    have hK2_outer_val : (∫ s in Ioc (0 : ℝ) t, ∫ u in Ioi (0 : ℝ), K2 u s) =
        2 * Real.sqrt Real.pi * (Real.sqrt (r + t) - Real.sqrt r) := by
      rw [setIntegral_congr_fun measurableSet_Ioc hK2_eval_s,
        ← intervalIntegral.integral_of_le ht0.le]
      have hd : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun x : ℝ => 2 * Real.sqrt Real.pi * (r + x) ^ (1 / 2 : ℝ))
            (Real.sqrt Real.pi * (r + s) ^ (-(1 / 2 : ℝ))) s := by
        intro s hs
        rw [uIcc_of_le ht0.le] at hs
        have hs1 : 0 < r + s := by linarith only [hr, hs.1]
        have h1 : HasDerivAt (fun x : ℝ => r + x) 1 s := (hasDerivAt_id s).const_add r
        have h2 := ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hs1.ne')).comp s h1).const_mul
          (2 * Real.sqrt Real.pi)
        refine h2.congr_deriv ?_
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
        ring
      have hint : IntervalIntegrable (fun s : ℝ => Real.sqrt Real.pi * (r + s) ^ (-(1 / 2 : ℝ)))
          volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht0.le]
        refine ContinuousOn.mul continuousOn_const fun s hs => ?_
        exact (Real.continuousAt_rpow_const (r + s) (-(1 / 2 : ℝ))
          (Or.inl (by linarith only [hr, hs.1]))).comp
          (continuous_const.add continuous_id).continuousAt |>.continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp only [add_zero]
      rw [← Real.sqrt_eq_rpow (r + t), ← Real.sqrt_eq_rpow r]
      ring
    refine ⟨IntegrableOn.congr_fun hK2_ton.1 (fun u hu => hK2_eval_u u hu) measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi hK2_eval_u, hK2_ton.2, hK2_outer_val]
  let g : ℝ → ℝ := fun u => u ^ (-p) * Real.exp (-r * u) * chi u
  have hg_int : IntegrableOn g (Ioi 0) := by
    have hbase := OMA.R_arxiv_2611_27863_R1.integrableOn_exp_neg_mul_rpow hr h1p
    refine Integrable.mono hbase ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      refine ((measurable_id.pow_const (-p)).mul (measurable_id.const_mul (-r) |>.exp)).mul ?_
      exact measurable_const.div (((measurable_const.add measurable_id).sqrt).add measurable_const)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
      have hu0 : 0 < u := mem_Ioi.mp hu
      have hchi_nn : 0 ≤ chi u := chi_pos hu0.le |>.le
      have hchi_le : chi u ≤ 1 := chi_le_one hu0.le
      have hg_nn : 0 ≤ g u := mul_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le) hchi_nn
      have hbase_nn : 0 ≤ Real.exp (-r * u) * u ^ ((1 - p) - 1) :=
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu0.le _)
      rw [Real.norm_of_nonneg hg_nn, Real.norm_of_nonneg hbase_nn, show (1 - p) - 1 = -p by ring]
      dsimp only [g]
      calc u ^ (-p) * Real.exp (-r * u) * chi u
          ≤ u ^ (-p) * Real.exp (-r * u) * 1 :=
            mul_le_mul_of_nonneg_left hchi_le
              (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)
        _ = Real.exp (-r * u) * u ^ (-p) := by ring
  let h_tgt : ℝ → ℝ := fun t => t ^ (-p - 1) * Real.exp (-t) * (Real.sqrt (r + t) - Real.sqrt r)
  have h_scale_pt : ∀ t ∈ Ioi (0 : ℝ),
      r ^ (1 - p) * r⁻¹ * g (r⁻¹ * t) = 2 * Real.sqrt r * h_tgt t := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hrt0 : 0 < r⁻¹ * t := by positivity
    dsimp only [g, h_tgt]
    rw [chi_eq_sub hrt0, Real.mul_rpow (inv_pos.mpr hr).le ht0.le, Real.inv_rpow hr.le,
      Real.rpow_neg hr.le, inv_inv]
    have hexp : Real.exp (-r * (r⁻¹ * t)) = Real.exp (-t) := by
      congr 1; field_simp [hr.ne']
    have hsqrt_eq : Real.sqrt (1 + r⁻¹ * t) = Real.sqrt (r + t) / Real.sqrt r := by
      rw [eq_div_iff hsqrt_r.ne', mul_comm, ← Real.sqrt_mul hr.le]
      congr 1
      field_simp [hr.ne']
    have hpow_r : r ^ (1 - p) * r ^ p = r := by
      rw [← Real.rpow_add hr, show (1 - p) + p = 1 by ring, Real.rpow_one]
    have hpow_t : t ^ (-p) / t = t ^ (-p - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht0, ← sub_eq_add_neg]
    have hdiv_sqrt : r / Real.sqrt r = Real.sqrt r := by
      have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
      field_simp [hsqrt_r.ne']
      nlinarith only [hsq]
    rw [hexp, hsqrt_eq]
    calc r ^ (1 - p) * r⁻¹ * (r ^ p * t ^ (-p) * Real.exp (-t) *
          (2 * (Real.sqrt (r + t) / Real.sqrt r - 1) / (r⁻¹ * t)))
        = 2 * (r ^ (1 - p) * r ^ p) * (t ^ (-p) / t) * Real.exp (-t) *
            ((Real.sqrt (r + t) - Real.sqrt r) / Real.sqrt r) := by
          field_simp [hr.ne', ht0.ne', hsqrt_r.ne']
      _ = 2 * (r / Real.sqrt r) * (t ^ (-p - 1) * Real.exp (-t) * (Real.sqrt (r + t) - Real.sqrt r)) := by
          rw [hpow_r, hpow_t]
          ring
      _ = 2 * Real.sqrt r * (t ^ (-p - 1) * Real.exp (-t) * (Real.sqrt (r + t) - Real.sqrt r)) := by
          rw [hdiv_sqrt]
  have hg_scaled_int : IntegrableOn (fun t : ℝ => g (r⁻¹ * t)) (Ioi 0) := by
    have heq : (fun u : ℝ => g (r⁻¹ * (r * u))) = g := by
      ext u; simp [hr.ne']
    have h0 : r * (0 : ℝ) = 0 := mul_zero r
    have hiff := integrableOn_Ioi_comp_mul_left_iff (fun t => g (r⁻¹ * t)) 0 hr
    rw [heq, h0] at hiff
    exact hiff.mp hg_int
  have h_tgt_int : IntegrableOn h_tgt (Ioi 0) := by
    have h_mul := hg_scaled_int.const_mul ((2 * Real.sqrt r)⁻¹ * (r ^ (1 - p) * r⁻¹))
    refine IntegrableOn.congr_fun h_mul (fun t ht => ?_) measurableSet_Ioi
    change (2 * Real.sqrt r)⁻¹ * (r ^ (1 - p) * r⁻¹) * g (r⁻¹ * t) = h_tgt t
    rw [mul_assoc, h_scale_pt t ht]
    field_simp [hsqrt_r.ne']
  have h_scaled_val : r ^ (1 - p) * (∫ u in Ioi (0 : ℝ), g u) =
      2 * Real.sqrt r * ∫ t in Ioi (0 : ℝ), h_tgt t := by
    have hcomp := integral_comp_mul_left_Ioi (fun t => g (r⁻¹ * t)) 0 hr
    have heq : (fun u : ℝ => g (r⁻¹ * (r * u))) = g := by
      ext u; simp [hr.ne']
    rw [heq, mul_zero, smul_eq_mul] at hcomp
    rw [hcomp, ← mul_assoc, ← integral_const_mul,
      setIntegral_congr_fun measurableSet_Ioi h_scale_pt, integral_const_mul]
  let M : ℝ → ℝ → ℝ := fun u t =>
    if 0 < u ∧ 0 < t then
      u ^ (-(3 / 2 : ℝ)) * t ^ (-p - 1) * Real.exp (-t) *
        (Real.exp (-r * u) - Real.exp (-(r + t) * u))
    else 0
  have hM_meas : Measurable (Function.uncurry M) := by
    refine Measurable.ite ((measurableSet_Ioi.preimage measurable_fst).inter
      (measurableSet_Ioi.preimage measurable_snd)) ?_ measurable_const
    refine (((measurable_fst.pow_const _).mul (measurable_snd.pow_const _)).mul
      (measurable_snd.neg.exp)).mul ?_
    exact ((measurable_fst.const_mul (-r)).exp).sub
      (((measurable_snd.const_add r).neg.mul measurable_fst).exp)
  have hM_nn : ∀ u t, 0 ≤ M u t := fun u t => by
    dsimp only [M]
    split_ifs with h
    · have hu0 : 0 < u := h.1
      have ht0 : 0 < t := h.2
      have hpow1 : 0 ≤ u ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hu0.le _
      have hpow2 : 0 ≤ t ^ (-p - 1) := Real.rpow_nonneg ht0.le _
      have hexp_le : Real.exp (-(r + t) * u) ≤ Real.exp (-r * u) :=
        Real.exp_le_exp.mpr (by nlinarith only [hu0, ht0])
      exact mul_nonneg (mul_nonneg (mul_nonneg hpow1 hpow2) (Real.exp_pos _).le)
        (by linarith only [hexp_le])
    · exact le_rfl
  have hM_int_t : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      Integrable (fun u => M u t) (volume.restrict (Ioi 0)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    obtain ⟨hint_u, _⟩ := h_inner_u t ht
    refine IntegrableOn.congr_fun (hint_u.const_mul (t ^ (-p - 1) * Real.exp (-t)))
      (fun u hu => ?_) measurableSet_Ioi
    dsimp only [M]
    rw [if_pos ⟨mem_Ioi.mp hu, mem_Ioi.mp ht⟩]
    ring
  have hM_eval_t : ∀ t ∈ Ioi (0 : ℝ),
      (∫ u in Ioi (0 : ℝ), M u t) = 2 * Real.sqrt Real.pi * h_tgt t := by
    intro t ht
    obtain ⟨_, hval_u⟩ := h_inner_u t ht
    have heq : EqOn (fun u => M u t)
        (fun u => (t ^ (-p - 1) * Real.exp (-t)) *
          (u ^ (-(3 / 2 : ℝ)) * (Real.exp (-r * u) - Real.exp (-(r + t) * u)))) (Ioi 0) := by
      intro u hu
      dsimp only [M]
      rw [if_pos ⟨mem_Ioi.mp hu, mem_Ioi.mp ht⟩]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hval_u]
    dsimp only [h_tgt]
    ring
  have hM_outer_t : Integrable (fun t => ∫ u in Ioi (0 : ℝ), M u t) (volume.restrict (Ioi 0)) :=
    IntegrableOn.congr_fun (h_tgt_int.const_mul (2 * Real.sqrt Real.pi))
      (fun t ht => (hM_eval_t t ht).symm) measurableSet_Ioi
  have hM_ton := tonelli_swap_of_outer_right (volume.restrict (Ioi 0)) (volume.restrict (Ioi 0))
    M hM_meas hM_nn hM_int_t hM_outer_t
  have hM_eval_u : ∀ u ∈ Ioi (0 : ℝ),
      (∫ t in Ioi (0 : ℝ), M u t) =
        (Real.Gamma (1 - p) / p) *
          (Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1)) := by
    intro u hu
    obtain ⟨_, hval_t⟩ := h_inner_t u hu
    have heq : EqOn (fun t => M u t)
        (fun t => (u ^ (-(3 / 2 : ℝ)) * Real.exp (-r * u)) *
          (t ^ (-p - 1) * (Real.exp (-t) - Real.exp (-(1 + u) * t)))) (Ioi 0) := by
      intro t ht
      dsimp only [M]
      rw [if_pos ⟨mem_Ioi.mp hu, mem_Ioi.mp ht⟩]
      have hsub : Real.exp (-t) * (Real.exp (-r * u) - Real.exp (-(r + t) * u)) =
          Real.exp (-r * u) * (Real.exp (-t) - Real.exp (-(1 + u) * t)) := by
        rw [mul_sub, mul_sub]
        congr 1
        · ring
        · rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
      calc u ^ (-(3 / 2 : ℝ)) * t ^ (-p - 1) * Real.exp (-t) *
            (Real.exp (-r * u) - Real.exp (-(r + t) * u))
          = u ^ (-(3 / 2 : ℝ)) * t ^ (-p - 1) *
              (Real.exp (-t) * (Real.exp (-r * u) - Real.exp (-(r + t) * u))) := by ring
        _ = (u ^ (-(3 / 2 : ℝ)) * Real.exp (-r * u)) *
              (t ^ (-p - 1) * (Real.exp (-t) - Real.exp (-(1 + u) * t))) := by
            rw [hsub]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hval_t]
    ring
  have hM_swap : 2 * Real.sqrt Real.pi * (∫ t in Ioi (0 : ℝ), h_tgt t) =
      (Real.Gamma (1 - p) / p) *
        ∫ u in Ioi (0 : ℝ), Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1) := by
    have h1 : (∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), M u t) =
        2 * Real.sqrt Real.pi * ∫ t in Ioi (0 : ℝ), h_tgt t := by
      rw [setIntegral_congr_fun measurableSet_Ioi hM_eval_t, integral_const_mul]
    have h2 : (∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), M u t) =
        (Real.Gamma (1 - p) / p) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hM_eval_u, integral_const_mul]
    rw [← h1, ← h2, hM_ton.2]
  dsimp only [OMA.S_arxiv_2611_27863.onePointIntegral]
  have h_goal_eq : r ^ (1 - p) * (∫ u in Ioi (0 : ℝ), g u) =
      (Real.Gamma (1 - p) * Real.sqrt r / (p * Real.sqrt Real.pi)) *
        ∫ u in Ioi (0 : ℝ), Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1) := by
    rw [h_scaled_val]
    have h_tgt_eq : (∫ t in Ioi (0 : ℝ), h_tgt t) =
        (Real.Gamma (1 - p) / (2 * p * Real.sqrt Real.pi)) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1) := by
      have h0 := congrArg (fun z : ℝ => (2 * Real.sqrt Real.pi)⁻¹ * z) hM_swap
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity : 2 * Real.sqrt Real.pi ≠ 0), one_mul] at h0
      rw [h0]
      ring
    rw [h_tgt_eq]
    field_simp [hpi_pos.ne', hp₀.ne']
  calc (r ^ (1 - p) / Real.Gamma (1 - p)) * ∫ u in Ioi (0 : ℝ), g u
      = (Real.Gamma (1 - p))⁻¹ * (r ^ (1 - p) * ∫ u in Ioi (0 : ℝ), g u) := by ring
    _ = (Real.Gamma (1 - p))⁻¹ * ((Real.Gamma (1 - p) * Real.sqrt r / (p * Real.sqrt Real.pi)) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1)) := by
          rw [h_goal_eq]
    _ = 2 * (Real.sqrt r / (2 * Real.sqrt Real.pi) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1)) / p := by
          field_simp [hG_pos.ne', hpi_pos.ne', hp₀.ne']

/-! ### Section 6: Convexity of `psiR` and crossing inequalities -/

private noncomputable def psiR (R y : ℝ) : ℝ :=
  2 * y / (Real.sqrt (y ^ 2 + 4 * R * (1 - y)) + y)

private noncomputable def psiR' (R y : ℝ) : ℝ :=
  let S := Real.sqrt (y ^ 2 + 4 * R * (1 - y))
  4 * R * (2 - y) / (S * (S + y) ^ 2)

private noncomputable def psiR'' (R y : ℝ) : ℝ :=
  let S := Real.sqrt (y ^ 2 + 4 * R * (1 - y))
  let d0 := 2 * (-3 * R * y ^ 2 + 12 * R * y - 8 * R + y ^ 3 - 3 * y ^ 2)
  let d1 := 2 * (R * (4 - y) - y * (3 - y))
  4 * R * (d0 + d1 * S) / (S ^ 3 * (S + y) ^ 3)

private lemma psiR_radicand_ge_one {R y : ℝ} (hR : 1 ≤ R) (hy : y ∈ Icc (0 : ℝ) 1) :
    1 ≤ y ^ 2 + 4 * R * (1 - y) := by
  have hid : y ^ 2 + 4 * R * (1 - y) = (2 - y) ^ 2 + 4 * (R - 1) * (1 - y) := by ring
  rw [hid]
  have h1 : 1 ≤ 2 - y := by linarith only [hy.2]
  have h2 : 0 ≤ 4 * (R - 1) * (1 - y) := by
    refine mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hR])) (by linarith only [hy.2])
  nlinarith only [h1, h2]

private lemma psiR_sqrt_ge_one {R y : ℝ} (hR : 1 ≤ R) (hy : y ∈ Icc (0 : ℝ) 1) :
    1 ≤ Real.sqrt (y ^ 2 + 4 * R * (1 - y)) :=
  Real.one_le_sqrt.mpr (psiR_radicand_ge_one hR hy)

private lemma psiR_mem_Icc {R y : ℝ} (hR : 1 ≤ R) (hy : y ∈ Icc (0 : ℝ) 1) :
    psiR R y ∈ Icc (0 : ℝ) 1 := by
  have hS1 : 1 ≤ Real.sqrt (y ^ 2 + 4 * R * (1 - y)) := psiR_sqrt_ge_one hR hy
  have hS2 : Real.sqrt (y ^ 2 + 4 * R * (1 - y)) ^ 2 = y ^ 2 + 4 * R * (1 - y) :=
    Real.sq_sqrt (by linarith only [psiR_radicand_ge_one hR hy])
  have hden : 0 < Real.sqrt (y ^ 2 + 4 * R * (1 - y)) + y := by linarith only [hS1, hy.1]
  refine ⟨div_nonneg (by linarith only [hy.1]) hden.le, ?_⟩
  rw [psiR, div_le_one hden]
  have hyS : y ^ 2 ≤ Real.sqrt (y ^ 2 + 4 * R * (1 - y)) ^ 2 := by
    rw [hS2]
    have h4 : 0 ≤ 4 * R * (1 - y) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hR])) (by linarith only [hy.2])
    linarith only [h4]
  have hy_le_S : y ≤ Real.sqrt (y ^ 2 + 4 * R * (1 - y)) := by
    nlinarith only [hyS, hS1, hy.1]
  linarith only [hy_le_S]

private lemma chi_mul_eq_psiR {R s : ℝ} (hR : 1 ≤ R) (hs : 0 ≤ s) :
    chi (R * s) = psiR R (chi s) := by
  have hR_pos : 0 < R := by linarith only [hR]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · norm_num [chi, psiR]
  · set y : ℝ := chi s
    have hy0 : 0 < y := chi_pos hs
    have hy1 : y < 1 := chi_lt_one hs_pos
    have h1s : 0 < 1 + s := by linarith only [hs_pos]
    have hs_eq : s = 4 * (1 - y) / y ^ 2 := by
      have hy_def : y * (Real.sqrt (1 + s) + 1) = 2 := by
        dsimp only [y, chi]
        field_simp [(by positivity : 0 < Real.sqrt (1 + s) + 1).ne']
      have hsq : Real.sqrt (1 + s) ^ 2 = 1 + s := Real.sq_sqrt h1s.le
      have hsqrt_eq : Real.sqrt (1 + s) = 2 / y - 1 := by
        field_simp [hy0.ne']
        linarith only [hy_def]
      rw [hsqrt_eq] at hsq
      field_simp [hy0.ne'] at hsq ⊢
      linarith only [hsq]
    have hRs_eq : 1 + R * s = (y ^ 2 + 4 * R * (1 - y)) / y ^ 2 := by
      rw [hs_eq]
      field_simp [hy0.ne']
    have hrad : 0 ≤ y ^ 2 + 4 * R * (1 - y) := by
      linarith only [psiR_radicand_ge_one hR ⟨hy0.le, hy1.le⟩]
    have hsqrt_Rs : Real.sqrt (1 + R * s) = Real.sqrt (y ^ 2 + 4 * R * (1 - y)) / y := by
      rw [hRs_eq, Real.sqrt_div hrad, Real.sqrt_sq hy0.le]
    dsimp only [chi, psiR]
    rw [hsqrt_Rs]
    have hS1 : 1 ≤ Real.sqrt (y ^ 2 + 4 * R * (1 - y)) := psiR_sqrt_ge_one hR ⟨hy0.le, hy1.le⟩
    have hden1 : Real.sqrt (y ^ 2 + 4 * R * (1 - y)) / y + 1 ≠ 0 := by positivity
    have hden2 : Real.sqrt (y ^ 2 + 4 * R * (1 - y)) + y ≠ 0 := by positivity
    field_simp [hy0.ne', hden1, hden2]

private lemma continuousOn_psiR {R : ℝ} (hR : 1 ≤ R) : ContinuousOn (psiR R) (Icc 0 1) := by
  refine ContinuousOn.div (continuous_const.mul continuous_id).continuousOn ?_ ?_
  · refine ContinuousOn.add ?_ continuousOn_id
    refine Real.continuous_sqrt.continuousOn.comp ?_ (mapsTo_univ _ _)
    exact ((continuous_pow 2).add
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  · intro y hy
    have hS1 : 1 ≤ Real.sqrt (y ^ 2 + 4 * R * (1 - y)) := psiR_sqrt_ge_one hR hy
    linarith only [hS1, hy.1]

private lemma hasDerivAt_psiR {R y : ℝ} (hR : 1 ≤ R) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (psiR R) (psiR' R y) y := by
  have hyIcc : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy
  let g : ℝ → ℝ := fun z => z ^ 2 + 4 * R * (1 - z)
  have hg_pos : 0 < g y := by linarith only [psiR_radicand_ge_one hR hyIcc]
  let S : ℝ := Real.sqrt (g y)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hg_pos
  have hS2 : S ^ 2 = g y := Real.sq_sqrt hg_pos.le
  have hg_deriv : HasDerivAt g (2 * y - 4 * R) y := by
    have h1 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y :=
      (hasDerivAt_pow 2 y).congr_deriv (by simp)
    have h2 : HasDerivAt (fun z : ℝ => 4 * R * (1 - z)) (4 * R * (-1)) y :=
      (((hasDerivAt_id y).const_sub 1).const_mul (4 * R)).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by ring)
  have hS_deriv : HasDerivAt (fun z : ℝ => Real.sqrt (g z)) ((y - 2 * R) / S) y := by
    have hrpow := ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hg_pos.ne')).comp
      y hg_deriv).congr_of_eventuallyEq (Eventually.of_forall fun z => Real.sqrt_eq_rpow (g z))
    refine hrpow.congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hg_pos.le,
      ← Real.sqrt_eq_rpow]
    change 1 / 2 * S⁻¹ * (2 * y - 4 * R) = (y - 2 * R) / S
    field_simp [hS_pos.ne']
    ring
  have hden_deriv : HasDerivAt (fun z : ℝ => Real.sqrt (g z) + z) ((y - 2 * R) / S + 1) y :=
    hS_deriv.add (hasDerivAt_id y)
  have hden_ne : S + y ≠ 0 := by linarith only [hS_pos, hy.1]
  have hnum_deriv : HasDerivAt (fun z : ℝ => 2 * z) 2 y :=
    ((hasDerivAt_id y).const_mul 2).congr_deriv (by ring)
  have hq := hnum_deriv.div hden_deriv hden_ne
  refine hq.congr_deriv ?_
  have hS_pos' : 0 < Real.sqrt (y ^ 2 + 4 * R * (1 - y)) := hS_pos
  have hden_ne' : Real.sqrt (y ^ 2 + 4 * R * (1 - y)) + y ≠ 0 := hden_ne
  have hS2' : Real.sqrt (y ^ 2 + 4 * R * (1 - y)) ^ 2 = y ^ 2 + 4 * R * (1 - y) := hS2
  dsimp only [psiR', S, g]
  field_simp [hS_pos'.ne', hden_ne']
  generalize Real.sqrt (y ^ 2 + 4 * R * (1 - y)) = Sr at hS2' ⊢
  ring_nf
  simp only [hS2']
  ring

private lemma hasDerivAt_psiR' {R y : ℝ} (hR : 1 ≤ R) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (psiR' R) (psiR'' R y) y := by
  have hyIcc : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy
  let g : ℝ → ℝ := fun z => z ^ 2 + 4 * R * (1 - z)
  have hg_pos : 0 < g y := by linarith only [psiR_radicand_ge_one hR hyIcc]
  let S : ℝ := Real.sqrt (g y)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hg_pos
  have hS2 : S ^ 2 = g y := Real.sq_sqrt hg_pos.le
  have hg_deriv : HasDerivAt g (2 * y - 4 * R) y := by
    have h1 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y :=
      (hasDerivAt_pow 2 y).congr_deriv (by simp)
    have h2 : HasDerivAt (fun z : ℝ => 4 * R * (1 - z)) (4 * R * (-1)) y :=
      (((hasDerivAt_id y).const_sub 1).const_mul (4 * R)).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by ring)
  have hS_deriv : HasDerivAt (fun z : ℝ => Real.sqrt (g z)) ((y - 2 * R) / S) y := by
    have hrpow := ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hg_pos.ne')).comp
      y hg_deriv).congr_of_eventuallyEq (Eventually.of_forall fun z => Real.sqrt_eq_rpow (g z))
    refine hrpow.congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hg_pos.le,
      ← Real.sqrt_eq_rpow]
    change 1 / 2 * S⁻¹ * (2 * y - 4 * R) = (y - 2 * R) / S
    field_simp [hS_pos.ne']
    ring
  have hSy_deriv : HasDerivAt (fun z : ℝ => Real.sqrt (g z) + z) ((y - 2 * R) / S + 1) y :=
    hS_deriv.add (hasDerivAt_id y)
  have hSy2_deriv : HasDerivAt (fun z : ℝ => (Real.sqrt (g z) + z) ^ 2)
      (2 * (S + y) * ((y - 2 * R) / S + 1)) y :=
    (hSy_deriv.pow 2).congr_deriv (by simp [S])
  have hM_deriv : HasDerivAt (fun z : ℝ => Real.sqrt (g z) * (Real.sqrt (g z) + z) ^ 2)
      (((y - 2 * R) / S) * (S + y) ^ 2 + S * (2 * (S + y) * ((y - 2 * R) / S + 1))) y :=
    hS_deriv.mul hSy2_deriv
  have hnum_deriv : HasDerivAt (fun z : ℝ => 4 * R * (2 - z)) (-4 * R) y := by
    have hsub : HasDerivAt (fun z : ℝ => 2 - z) (-1) y :=
      ((hasDerivAt_id y).const_sub 2).congr_deriv (by ring)
    exact (hsub.const_mul (4 * R)).congr_deriv (by ring)
  have hSy_ne : S + y ≠ 0 := by linarith only [hS_pos, hy.1]
  have hM_ne : S * (S + y) ^ 2 ≠ 0 := by positivity
  have hq := hnum_deriv.div hM_deriv hM_ne
  refine hq.congr_deriv ?_
  have hS_pos' : 0 < Real.sqrt (y ^ 2 + 4 * R * (1 - y)) := hS_pos
  have hSy_ne' : Real.sqrt (y ^ 2 + 4 * R * (1 - y)) + y ≠ 0 := hSy_ne
  have hS2' : Real.sqrt (y ^ 2 + 4 * R * (1 - y)) ^ 2 = y ^ 2 + 4 * R * (1 - y) := hS2
  have hS3' : Real.sqrt (y ^ 2 + 4 * R * (1 - y)) ^ 3 =
      Real.sqrt (y ^ 2 + 4 * R * (1 - y)) * (y ^ 2 + 4 * R * (1 - y)) := by
    rw [pow_succ, hS2']; ring
  dsimp only [psiR'', S, g]
  field_simp [hS_pos'.ne', hSy_ne']
  generalize Real.sqrt (y ^ 2 + 4 * R * (1 - y)) = Sr at hS3' hS2' ⊢
  ring_nf
  simp only [hS3', hS2']
  ring

private lemma psiR''_nonneg {R y : ℝ} (hR : 1 ≤ R) (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 ≤ psiR'' R y := by
  have hyIcc : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy
  have hS1 : 1 ≤ Real.sqrt (y ^ 2 + 4 * R * (1 - y)) := psiR_sqrt_ge_one hR hyIcc
  have hS2 : Real.sqrt (y ^ 2 + 4 * R * (1 - y)) ^ 2 = y ^ 2 + 4 * R * (1 - y) :=
    Real.sq_sqrt (by linarith only [psiR_radicand_ge_one hR hyIcc])
  set S : ℝ := Real.sqrt (y ^ 2 + 4 * R * (1 - y))
  set d0 : ℝ := 2 * (-3 * R * y ^ 2 + 12 * R * y - 8 * R + y ^ 3 - 3 * y ^ 2)
  set d1 : ℝ := 2 * (R * (4 - y) - y * (3 - y))
  have hy0 : 0 < y := hy.1
  have hy1 : y < 1 := hy.2
  have hd1_pos : 0 < d1 := by
    dsimp only [d1]
    nlinarith only [hR, hy0, hy1]
  have hS_pos : 0 < S := by linarith only [hS1]
  have hd1S_pos : 0 < d1 * S := mul_pos hd1_pos hS_pos
  have hdiff : (d1 * S) ^ 2 - d0 ^ 2 =
      16 * R * (R - 1) * (R * (1 - y) * (4 - y) ^ 2 + y ^ 2 * (3 - y)) := by
    calc (d1 * S) ^ 2 - d0 ^ 2
        = d1 ^ 2 * S ^ 2 - d0 ^ 2 := by ring
      _ = d1 ^ 2 * (y ^ 2 + 4 * R * (1 - y)) - d0 ^ 2 := by rw [hS2]
      _ = 16 * R * (R - 1) * (R * (1 - y) * (4 - y) ^ 2 + y ^ 2 * (3 - y)) := by
          dsimp only [d0, d1]; ring
  have hdiff_nn : 0 ≤ (d1 * S) ^ 2 - d0 ^ 2 := by
    rw [hdiff]
    have h1 : 0 ≤ R - 1 := by linarith only [hR]
    have h2 : 0 ≤ 1 - y := by linarith only [hy1]
    have h3 : 0 ≤ 3 - y := by linarith only [hy1]
    positivity
  have hsum_nn : 0 ≤ d0 + d1 * S := by
    nlinarith only [hdiff_nn, hd1S_pos]
  dsimp only [psiR'']
  change 0 ≤ 4 * R * (d0 + d1 * S) / (S ^ 3 * (S + y) ^ 3)
  have hden_pos : 0 < S ^ 3 * (S + y) ^ 3 := by positivity
  exact div_nonneg (mul_nonneg (by linarith only [hR]) hsum_nn) hden_pos.le

private lemma convexOn_psiR {R : ℝ} (hR : 1 ≤ R) : ConvexOn ℝ (Icc 0 1) (psiR R) := by
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) (continuousOn_psiR hR) ?_ ?_ ?_
  · rw [interior_Icc]
    exact fun y hy => (hasDerivAt_psiR hR hy).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro y hy
    have hev : deriv (psiR R) =ᶠ[𝓝 y] psiR' R := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hy, ?_⟩
      intro z hz
      exact (hasDerivAt_psiR hR hz).deriv
    exact ((hasDerivAt_psiR' hR hy).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro y hy
    have hev : deriv (psiR R) =ᶠ[𝓝 y] psiR' R := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hy, ?_⟩
      intro z hz
      exact (hasDerivAt_psiR hR hz).deriv
    have hd2 : HasDerivAt (deriv (psiR R)) (psiR'' R y) y :=
      (hasDerivAt_psiR' hR hy).congr_of_eventuallyEq hev
    change 0 ≤ deriv (deriv (psiR R)) y
    rw [hd2.deriv]
    exact psiR''_nonneg hR hy

private lemma convexOn_phi_comp {p x R : ℝ} (hp₀ : 0 < p) (hx₀ : 0 < x) (hx₁ : x < 1)
    (hR : 1 ≤ R) :
    ConvexOn ℝ (Icc 0 1) (fun y : ℝ => (1 - x * psiR R y) ^ (-p)) := by
  let Φ : ℝ → ℝ := fun t => (1 - x * t) ^ (-p)
  let Φ' : ℝ → ℝ := fun t => p * x * (1 - x * t) ^ (-p - 1)
  let Φ'' : ℝ → ℝ := fun t => p * (p + 1) * x ^ 2 * (1 - x * t) ^ (-p - 2)
  have h1xt_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - x * t := fun t ht => by
    have hle : x * t ≤ x * 1 := mul_le_mul_of_nonneg_left ht.2 hx₀.le
    linarith only [hle, hx₁]
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) := by
    have hc_lin : Continuous (fun s : ℝ => 1 - x * s) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    intro t ht
    exact ((hc_lin.continuousAt : ContinuousAt (fun s => 1 - x * s) t).rpow_const
      (Or.inl (h1xt_pos t ht).ne')).continuousWithinAt
  have hΦ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := by
    intro t ht
    have hpos := h1xt_pos t (Ioo_subset_Icc_self ht)
    have h1 : HasDerivAt (fun s : ℝ => 1 - x * s) (-x) t :=
      (((hasDerivAt_id t).const_mul x).const_sub 1).congr_deriv (by ring)
    have h2 := (Real.hasDerivAt_rpow_const (p := -p) (Or.inl hpos.ne')).comp t h1
    refine h2.congr_deriv ?_
    dsimp only [Φ']
    ring
  have hΦ'_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ' (Φ'' t) t := by
    intro t ht
    have hpos := h1xt_pos t (Ioo_subset_Icc_self ht)
    have h1 : HasDerivAt (fun s : ℝ => 1 - x * s) (-x) t :=
      (((hasDerivAt_id t).const_mul x).const_sub 1).congr_deriv (by ring)
    have h2 := ((Real.hasDerivAt_rpow_const (p := -p - 1) (Or.inl hpos.ne')).comp t h1).const_mul
      (p * x)
    refine h2.congr_deriv ?_
    dsimp only [Φ'']
    rw [show -p - 1 - 1 = -p - 2 by ring]
    ring
  have hΦ_conv : ConvexOn ℝ (Icc 0 1) Φ := by
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) hΦ_cont ?_ ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hΦ_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have hev : deriv Φ =ᶠ[𝓝 t] Φ' := by
        refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 1, isOpen_Ioo.mem_nhds ht, ?_⟩
        exact fun s hs => (hΦ_deriv s hs).deriv
      exact ((hΦ'_deriv t ht).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have hev : deriv Φ =ᶠ[𝓝 t] Φ' := by
        refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 1, isOpen_Ioo.mem_nhds ht, ?_⟩
        exact fun s hs => (hΦ_deriv s hs).deriv
      have hd2 : HasDerivAt (deriv Φ) (Φ'' t) t :=
        (hΦ'_deriv t ht).congr_of_eventuallyEq hev
      change 0 ≤ deriv (deriv Φ) t
      rw [hd2.deriv]
      have hpos := h1xt_pos t (Ioo_subset_Icc_self ht)
      dsimp only [Φ'']
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hpos.le _)
  have hΦ_mono : MonotoneOn Φ (Icc 0 1) := by
    intro t1 ht1 t2 ht2 h12
    have hp1 : 0 < 1 - x * t1 := h1xt_pos t1 ht1
    have hp2 : 0 < 1 - x * t2 := h1xt_pos t2 ht2
    have hle : 1 - x * t2 ≤ 1 - x * t1 := by nlinarith only [h12, hx₀]
    dsimp only [Φ]
    rw [Real.rpow_neg hp1.le, Real.rpow_neg hp2.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hp2 p) (Real.rpow_le_rpow hp2.le hle hp₀.le)
  have hpsi_conv := convexOn_psiR hR
  refine ⟨convex_Icc 0 1, ?_⟩
  intro y1 hy1 y2 hy2 a b ha hb hab
  have hconv_pt : a * y1 + b * y2 ∈ Icc (0 : ℝ) 1 :=
    convex_Icc (0 : ℝ) 1 hy1 hy2 ha hb hab
  have hg_conv : psiR R (a * y1 + b * y2) ≤ a * psiR R y1 + b * psiR R y2 := by
    simpa only [smul_eq_mul] using hpsi_conv.2 hy1 hy2 ha hb hab
  have hp1 : psiR R y1 ∈ Icc (0 : ℝ) 1 := psiR_mem_Icc hR hy1
  have hp2 : psiR R y2 ∈ Icc (0 : ℝ) 1 := psiR_mem_Icc hR hy2
  have hmix : a * psiR R y1 + b * psiR R y2 ∈ Icc (0 : ℝ) 1 :=
    convex_Icc (0 : ℝ) 1 hp1 hp2 ha hb hab
  have h1 : Φ (psiR R (a * y1 + b * y2)) ≤ Φ (a * psiR R y1 + b * psiR R y2) :=
    hΦ_mono (psiR_mem_Icc hR hconv_pt) hmix hg_conv
  have h2 : Φ (a * psiR R y1 + b * psiR R y2) ≤ a * Φ (psiR R y1) + b * Φ (psiR R y2) := by
    simpa only [smul_eq_mul] using hΦ_conv.2 hp1 hp2 ha hb hab
  simpa only [smul_eq_mul] using h1.trans h2

private lemma convexOn_secant_sign {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {y1 y2 : ℝ} (hy1 : y1 ∈ s) (hy2 : y2 ∈ s) (h12 : y1 < y2) :
    let slope : ℝ := (f y2 - f y1) / (y2 - y1)
    let L : ℝ → ℝ := fun y => f y1 + slope * (y - y1)
    (∀ y ∈ Icc y1 y2, f y ≤ L y) ∧
      (∀ y ∈ s, y ≤ y1 → L y ≤ f y) ∧
      (∀ y ∈ s, y2 ≤ y → L y ≤ f y) := by
  intro slope L
  have h21 : 0 < y2 - y1 := sub_pos.mpr h12
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    let a : ℝ := (y2 - y) / (y2 - y1)
    let b : ℝ := (y - y1) / (y2 - y1)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hy.2) h21.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hy.1) h21.le
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp [h21.ne']; ring
    have hy_eq : a • y1 + b • y2 = y := by
      dsimp only [a, b]; rw [smul_eq_mul, smul_eq_mul]; field_simp [h21.ne']; ring
    have hc := hf.2 hy1 hy2 ha hb hab
    rw [hy_eq, smul_eq_mul, smul_eq_mul] at hc
    have hL_eq : a * f y1 + b * f y2 = L y := by
      dsimp only [a, b, L, slope]
      field_simp [h21.ne']
      ring
    linarith only [hc, hL_eq]
  · intro y hy hy_le
    let a : ℝ := (y2 - y1) / (y2 - y)
    let b : ℝ := (y1 - y) / (y2 - y)
    have h2y : 0 < y2 - y := by linarith only [h12, hy_le]
    have ha : 0 ≤ a := div_nonneg h21.le h2y.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hy_le) h2y.le
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp [h2y.ne']; ring
    have hy1_eq : a • y + b • y2 = y1 := by
      dsimp only [a, b]; rw [smul_eq_mul, smul_eq_mul]; field_simp [h2y.ne']; ring
    have hc := hf.2 hy hy2 ha hb hab
    rw [hy1_eq, smul_eq_mul, smul_eq_mul] at hc
    have hmul : (y2 - y) * f y1 ≤ (y2 - y1) * f y + (y1 - y) * f y2 := by
      have hc' : f y1 ≤ (y2 - y1) / (y2 - y) * f y + (y1 - y) / (y2 - y) * f y2 := hc
      have h' := mul_le_mul_of_nonneg_left hc' h2y.le
      have h_id : (y2 - y) * ((y2 - y1) / (y2 - y) * f y + (y1 - y) / (y2 - y) * f y2) =
          (y2 - y1) * f y + (y1 - y) * f y2 := by
        field_simp [h2y.ne']
      linarith only [h', h_id]
    have hre : (y2 - y1) * L y ≤ (y2 - y1) * f y := by
      have hL_mul : (y2 - y1) * L y = (y2 - y1) * f y1 + (f y2 - f y1) * (y - y1) := by
        dsimp only [L, slope]
        field_simp [h21.ne']
      linarith only [hmul, hL_mul]
    exact (mul_le_mul_iff_right₀ h21).mp hre
  · intro y hy hy_ge
    let a : ℝ := (y2 - y1) / (y - y1)
    let b : ℝ := (y - y2) / (y - y1)
    have hy1_pos : 0 < y - y1 := by linarith only [h12, hy_ge]
    have ha : 0 ≤ a := div_nonneg h21.le hy1_pos.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hy_ge) hy1_pos.le
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hy1_pos.ne']; ring
    have hy2_eq : a • y + b • y1 = y2 := by
      dsimp only [a, b]; rw [smul_eq_mul, smul_eq_mul]; field_simp [hy1_pos.ne']; ring
    have hc := hf.2 hy hy1 ha hb hab
    rw [hy2_eq, smul_eq_mul, smul_eq_mul] at hc
    have hmul : (y - y1) * f y2 ≤ (y2 - y1) * f y + (y - y2) * f y1 := by
      have hc' : f y2 ≤ (y2 - y1) / (y - y1) * f y + (y - y2) / (y - y1) * f y1 := hc
      have h' := mul_le_mul_of_nonneg_left hc' hy1_pos.le
      have h_id : (y - y1) * ((y2 - y1) / (y - y1) * f y + (y - y2) / (y - y1) * f y1) =
          (y2 - y1) * f y + (y - y2) * f y1 := by
        field_simp [hy1_pos.ne']
      linarith only [h', h_id]
    have hre : (y2 - y1) * L y ≤ (y2 - y1) * f y := by
      have hL_mul : (y2 - y1) * L y = (y2 - y1) * f y1 + (f y2 - f y1) * (y - y1) := by
        dsimp only [L, slope]
        field_simp [h21.ne']
      linarith only [hmul, hL_mul]
    exact (mul_le_mul_iff_right₀ h21).mp hre

private lemma integrableOn_mul_bounded {f h : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : IntegrableOn f (Ioi 0)) (hm : Measurable h)
    (hb : ∀ u ∈ Ioi (0 : ℝ), |h u| ≤ C) :
    IntegrableOn (fun u => f u * h u) (Ioi 0) := by
  refine Integrable.mono (hf.const_mul C) (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb u hu) (abs_nonneg _)

private lemma pos_integral_of_continuousAt_pos {g : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hg_int : IntegrableOn g (Ioi 0)) (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u)
    (hg_cont : ContinuousAt g m) (hg_pos : 0 < g m) :
    0 < ∫ u in Ioi (0 : ℝ), g u := by
  have hev := hg_cont.eventually ((lt_mem_nhds (half_lt_self hg_pos)).mono fun _ h => h.le)
  rcases Metric.mem_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
  set δ' : ℝ := min (δ / 2) (m / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos hm)
  have hsub : Icc (m - δ') (m + δ') ⊆ Ioi 0 := fun u hu => by
    have hdm : δ' ≤ m / 2 := min_le_right _ _
    have hu0 : 0 < m - δ' := by linarith only [hm, hdm]
    exact lt_of_lt_of_le hu0 hu.1
  have h_lower : ∀ u ∈ Icc (m - δ') (m + δ'), g m / 2 ≤ g u := by
    intro u hu
    refine hδ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hdd : δ' ≤ δ / 2 := min_le_left _ _
    constructor <;> linarith only [hu.1, hu.2, hdd, hδ_pos]
  have hint_sub : IntegrableOn g (Icc (m - δ') (m + δ')) := hg_int.mono_set hsub
  have h_ge_sub : (∫ u in Icc (m - δ') (m + δ'), g u) ≤ ∫ u in Ioi (0 : ℝ), g u :=
    setIntegral_mono_set hg_int ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hg_nn))
      (LE.le.eventuallyLE hsub)
  have h_const_int : IntegrableOn (fun _ : ℝ => g m / 2) (Icc (m - δ') (m + δ')) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have h_le_const : (∫ _ in Icc (m - δ') (m + δ'), g m / 2) ≤
      ∫ u in Icc (m - δ') (m + δ'), g u :=
    setIntegral_mono_on h_const_int hint_sub measurableSet_Icc h_lower
  have h_const_val : (∫ _ in Icc (m - δ') (m + δ'), g m / 2) =
      (2 * δ') * (g m / 2) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith only [hδ'_pos])]
    ring
  have h_pos_val : 0 < (2 * δ') * (g m / 2) := by positivity
  linarith only [h_pos_val, h_const_val, h_le_const, h_ge_sub]

private lemma tendsto_one_add_mul_exp_neg_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun u : ℝ => (1 + u) * Real.exp (-r * u)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun u : ℝ => r * u) atTop atTop :=
    tendsto_id.const_mul_atTop hr
  have h0 : Tendsto (fun u : ℝ => Real.exp (-r * u)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)).congr fun u => by
      simp [neg_mul]
  have h1 : Tendsto (fun u : ℝ => r⁻¹ * ((r * u) * Real.exp (-(r * u)))) atTop (𝓝 (r⁻¹ * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul).const_mul r⁻¹ |>.congr fun u => by
      simp [pow_one]
  rw [mul_zero] at h1
  have hsum := h0.add h1
  rw [add_zero] at hsum
  refine hsum.congr fun u => ?_
  rw [neg_mul]
  calc Real.exp (-(r * u)) + r⁻¹ * (r * u * Real.exp (-(r * u)))
      = Real.exp (-(r * u)) + (r⁻¹ * r) * (u * Real.exp (-(r * u))) := by ring
    _ = Real.exp (-(r * u)) + 1 * (u * Real.exp (-(r * u))) := by rw [inv_mul_cancel₀ hr.ne']
    _ = (1 + u) * Real.exp (-(r * u)) := by ring

private lemma chi_measurable : Measurable chi :=
  measurable_const.div (((measurable_const.add measurable_id).sqrt).add measurable_const)

private lemma phi_chi_measurable {p x R : ℝ} :
    Measurable (fun u : ℝ => (1 - x * chi (R * u)) ^ (-p)) :=
  (measurable_const.sub ((chi_measurable.comp (measurable_id.const_mul R)).const_mul x)).pow_const (-p)

private lemma lower_bound_of_crossing {p r x R : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hr₀ : 0 < r)
    (hr₁ : r < 1) (hx₀ : 0 < x) (hx₁ : x < 1) (hR : 1 ≤ R)
    (hcal : OMA.S_arxiv_2611_27863.onePointIntegral p r = OMA.S_arxiv_2611_27863.onePointTarget p) :
    (r ^ (1 - p) / Real.Gamma (1 - p)) *
        (∫ u in Ioi (0 : ℝ), u ^ (-p) * Real.exp (-r * u) * (1 - x * chi (R * u)) ^ (-p)) ≤
      (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
        ∫ u in Ioi (0 : ℝ), u ^ (-p) / (1 + u) * (1 - x * chi (R * u)) ^ (-p) := by
  have h1p : 0 < 1 - p := by linarith only [hp₁]
  have hG1p_pos : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos h1p
  have hGp_pos : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp₀
  let fU : ℝ → ℝ := fun u => (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ * (u ^ (-p) / (1 + u))
  let fV : ℝ → ℝ := fun u => (r ^ (1 - p) / Real.Gamma (1 - p)) * (u ^ (-p) * Real.exp (-r * u))
  have hfU_int : IntegrableOn fU (Ioi 0) := by
    obtain ⟨hb_int, _⟩ := beta_prime_integral_Ioi h1p hp₀
    refine IntegrableOn.congr_fun (hb_int.const_mul (Real.Gamma (1 - p) * Real.Gamma p)⁻¹)
      (fun u hu => ?_) measurableSet_Ioi
    have hu1 : 0 < 1 + u := by linarith only [mem_Ioi.mp hu]
    dsimp only [fU]
    rw [show (1 - p) - 1 = -p by ring, show -((1 - p) + p) = (-1 : ℝ) by ring,
      Real.rpow_neg hu1.le, Real.rpow_one, div_eq_mul_inv]
  have hfU_val : (∫ u in Ioi (0 : ℝ), fU u) = 1 := by
    obtain ⟨_, hb_val⟩ := beta_prime_integral_Ioi h1p hp₀
    have heq : EqOn fU
        (fun u => (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
          (u ^ ((1 - p) - 1) * (1 + u) ^ (-((1 - p) + p)))) (Ioi 0) := by
      intro u hu
      have hu1 : 0 < 1 + u := by linarith only [mem_Ioi.mp hu]
      dsimp only [fU]
      rw [show (1 - p) - 1 = -p by ring, show -((1 - p) + p) = (-1 : ℝ) by ring,
        Real.rpow_neg hu1.le, Real.rpow_one, div_eq_mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hb_val,
      show (1 - p) + p = 1 by ring, Real.Gamma_one, div_one]
    field_simp [hG1p_pos.ne', hGp_pos.ne']
  have hfV_int : IntegrableOn fV (Ioi 0) := by
    have hb := OMA.R_arxiv_2611_27863_R1.integrableOn_exp_neg_mul_rpow hr₀ h1p
    refine IntegrableOn.congr_fun (hb.const_mul (r ^ (1 - p) / Real.Gamma (1 - p)))
      (fun u _ => ?_) measurableSet_Ioi
    dsimp only [fV]
    rw [show (1 - p) - 1 = -p by ring]
    ring
  have hfV_val : (∫ u in Ioi (0 : ℝ), fV u) = 1 := by
    have heq : EqOn fV
        (fun u => (r ^ (1 - p) / Real.Gamma (1 - p)) * (Real.exp (-r * u) * u ^ ((1 - p) - 1)))
        (Ioi 0) := by
      intro u _
      dsimp only [fV]
      rw [show (1 - p) - 1 = -p by ring]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      OMA.R_arxiv_2611_27863_R1.integral_exp_neg_mul_rpow hr₀ h1p]
    have hr_inv : r ^ (1 - p) * r ^ (-(1 - p)) = 1 := by
      rw [← Real.rpow_add hr₀, add_neg_cancel, Real.rpow_zero]
    calc (r ^ (1 - p) / Real.Gamma (1 - p)) * (r ^ (-(1 - p)) * Real.Gamma (1 - p))
        = (r ^ (1 - p) * r ^ (-(1 - p))) * (Real.Gamma (1 - p) / Real.Gamma (1 - p)) := by ring
      _ = 1 := by rw [hr_inv, div_self hG1p_pos.ne', one_mul]
  have hfU_chi_int : IntegrableOn (fun u => fU u * chi u) (Ioi 0) := by
    refine integrableOn_mul_bounded (by norm_num : (0 : ℝ) ≤ 1) hfU_int chi_measurable ?_
    intro u hu
    rw [abs_of_nonneg (chi_pos (mem_Ioi.mp hu).le).le]
    exact chi_le_one (mem_Ioi.mp hu).le
  have hfV_chi_int : IntegrableOn (fun u => fV u * chi u) (Ioi 0) := by
    refine integrableOn_mul_bounded (by norm_num : (0 : ℝ) ≤ 1) hfV_int chi_measurable ?_
    intro u hu
    rw [abs_of_nonneg (chi_pos (mem_Ioi.mp hu).le).le]
    exact chi_le_one (mem_Ioi.mp hu).le
  have hchi_eq : (∫ u in Ioi (0 : ℝ), fV u * chi u) = ∫ u in Ioi (0 : ℝ), fU u * chi u := by
    have hL : (∫ u in Ioi (0 : ℝ), fV u * chi u) = 2 * OMA.S_arxiv_2611_27863.onePointIntegral p r / p := by
      have heq : EqOn (fun u => fV u * chi u)
          (fun u => (r ^ (1 - p) / Real.Gamma (1 - p)) * (u ^ (-p) * Real.exp (-r * u) * chi u))
          (Ioi 0) := by
        intro u _; dsimp only [fV]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
        chi_expectation_gamma hp₀ hp₁ hr₀]
    have hR_val : (∫ u in Ioi (0 : ℝ), fU u * chi u) = 2 * OMA.S_arxiv_2611_27863.onePointTarget p / p := by
      have heq : EqOn (fun u => fU u * chi u)
          (fun u => (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ * (u ^ (-p) / (1 + u) * chi u))
          (Ioi 0) := by
        intro u _; dsimp only [fU]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
        chi_expectation_beta_prime hp₀ hp₁]
    rw [hL, hR_val, hcal]
  let c : ℝ := r ^ (1 - p) * Real.Gamma p
  have hc_pos : 0 < c := mul_pos (Real.rpow_pos_of_pos hr₀ _) hGp_pos
  let ratio : ℝ → ℝ := fun u => c * (1 + u) * Real.exp (-r * u)
  let ratio' : ℝ → ℝ := fun u => c * Real.exp (-r * u) * (1 - r - r * u)
  have hratio_eq : ∀ u ∈ Ioi (0 : ℝ), fV u = ratio u * fU u := by
    intro u hu
    have hu1 : (1 + u) ≠ 0 := by linarith only [mem_Ioi.mp hu]
    dsimp only [fV, fU, ratio, c]
    field_simp [hG1p_pos.ne', hGp_pos.ne', hu1]
  have hfU_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < fU u := fun u hu => by
    have hu0 : 0 < u := mem_Ioi.mp hu
    dsimp only [fU]
    positivity
  have hratio_cont : Continuous ratio :=
    (continuous_const.mul (continuous_const.add continuous_id)).mul
      (Real.continuous_exp.comp (continuous_id.const_mul (-r)))
  have hratio_deriv : ∀ u : ℝ, HasDerivAt ratio (ratio' u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => c * (1 + t)) c u :=
      (((hasDerivAt_id u).const_add 1).const_mul c).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-r * t)) ((-r) * Real.exp (-r * u)) u := by
      have h_lin : HasDerivAt (fun t : ℝ => -r * t) (-r) u :=
        ((hasDerivAt_id u).const_mul (-r)).congr_deriv (by ring)
      exact ((Real.hasDerivAt_exp (-r * u)).comp u h_lin).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [ratio']
    ring
  let u_peak : ℝ := (1 - r) / r
  have hu_peak_pos : 0 < u_peak := div_pos (by linarith only [hr₁]) hr₀
  have hratio_mono : StrictMonoOn ratio (Icc 0 u_peak) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u_peak) hratio_cont.continuousOn ?_
    rw [interior_Icc]
    intro u hu
    rw [(hratio_deriv u).deriv]
    have h_lt : r * u < 1 - r := by linarith only [(lt_div_iff₀ hr₀).mp hu.2]
    have h_pos : 0 < 1 - r - r * u := by linarith only [h_lt]
    dsimp only [ratio']
    exact mul_pos (mul_pos hc_pos (Real.exp_pos _)) h_pos
  have hratio_anti : StrictAntiOn ratio (Ici u_peak) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici u_peak) hratio_cont.continuousOn ?_
    rw [interior_Ici]
    intro u hu
    rw [(hratio_deriv u).deriv]
    have h_gt : 1 - r < r * u := by linarith only [(div_lt_iff₀ hr₀).mp (mem_Ioi.mp hu)]
    have h_neg : 1 - r - r * u < 0 := by linarith only [h_gt]
    dsimp only [ratio']
    exact mul_neg_of_pos_of_neg (mul_pos hc_pos (Real.exp_pos _)) h_neg
  have hratio_tendsto : Tendsto ratio atTop (𝓝 0) := by
    have h := (tendsto_one_add_mul_exp_neg_atTop hr₀).const_mul c
    rw [mul_zero] at h
    exact h.congr fun u => by dsimp only [ratio]; ring
  have h_exists_small : ∀ B : ℝ, ∃ M > B, ratio M < 1 := by
    intro B
    have hev1 : ∀ᶠ M in atTop, ratio M < 1 := hratio_tendsto.eventually (gt_mem_nhds one_pos)
    have hev2 : ∀ᶠ M in atTop, B < M := eventually_gt_atTop B
    exact (hev1.and hev2).exists.imp fun M ⟨h1, h2⟩ => ⟨h2, h1⟩
  have hpeak_gt : 1 < ratio u_peak := by
    by_contra h_le
    push Not at h_le
    have hall_le : ∀ u ∈ Ioi (0 : ℝ), ratio u ≤ 1 := by
      intro u hu
      rcases lt_trichotomy u u_peak with hlt | rfl | hgt
      · exact (hratio_mono (mem_Icc.mpr ⟨(mem_Ioi.mp hu).le, hlt.le⟩)
          (mem_Icc.mpr ⟨hu_peak_pos.le, le_rfl⟩) hlt).le.trans h_le
      · exact h_le
      · exact (hratio_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt).le.trans h_le
    let m : ℝ := u_peak + 1
    have hm_pos : 0 < m := by linarith only [hu_peak_pos]
    have hrm_lt : ratio m < 1 :=
      (hratio_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith only))
        (by linarith only : u_peak < m)).trans_le h_le
    have hdiff_cont : ContinuousAt (fun u => fU u - fV u) m := by
      have hcU : ContinuousAt fU m := by
        dsimp only [fU]
        refine ContinuousAt.mul continuousAt_const ?_
        refine ContinuousAt.div
          (Real.continuousAt_rpow_const m (-p) (Or.inl hm_pos.ne'))
          (continuousAt_const.add continuousAt_id) (by linarith only [hm_pos])
      have hcV : ContinuousAt fV m := by
        dsimp only [fV]
        refine ContinuousAt.mul continuousAt_const (ContinuousAt.mul
          (Real.continuousAt_rpow_const m (-p) (Or.inl hm_pos.ne'))
          ((Real.continuous_exp.comp (continuous_id.const_mul (-r))).continuousAt))
      exact hcU.sub hcV
    have hdiff_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ fU u - fV u := by
      intro u hu
      rw [hratio_eq u hu]
      have h1r : 0 ≤ 1 - ratio u := sub_nonneg.mpr (hall_le u hu)
      calc 0 ≤ (1 - ratio u) * fU u := mul_nonneg h1r (hfU_pos u hu).le
        _ = fU u - ratio u * fU u := by ring
    have hdiff_pos : 0 < fU m - fV m := by
      rw [hratio_eq m hm_pos]
      have h1r : 0 < 1 - ratio m := sub_pos.mpr hrm_lt
      calc 0 < (1 - ratio m) * fU m := mul_pos h1r (hfU_pos m hm_pos)
        _ = fU m - ratio m * fU m := by ring
    have hpos_int : 0 < ∫ u in Ioi (0 : ℝ), fU u - fV u :=
      pos_integral_of_continuousAt_pos hm_pos (hfU_int.sub hfV_int) hdiff_nn hdiff_cont hdiff_pos
    rw [integral_sub hfU_int hfV_int, hfU_val, hfV_val, sub_self] at hpos_int
    exact lt_irrefl 0 hpos_int
  have hc_lt : c < 1 := by
    by_contra h_ge
    push Not at h_ge
    have hc1 : 1 ≤ ratio 0 := by
      dsimp only [ratio]
      rw [add_zero, mul_one, mul_zero, Real.exp_zero, mul_one]
      exact h_ge
    obtain ⟨M, hM_gt, hM_lt⟩ := h_exists_small u_peak
    have hivt := intermediate_value_Icc' hM_gt.le hratio_cont.continuousOn
    obtain ⟨u0, hu0_mem, hu0_eq⟩ := hivt ⟨hM_lt.le, hpeak_gt.le⟩
    have hu0_gt : u_peak < u0 := by
      rcases eq_or_lt_of_le hu0_mem.1 with rfl | hgt
      · linarith only [hpeak_gt, hu0_eq]
      · exact hgt
    have hu0_pos : 0 < u0 := lt_trans hu_peak_pos hu0_gt
    let G : ℝ → ℝ := fun u => (fV u - fU u) * (chi u - chi u0)
    have hG_int : IntegrableOn G (Ioi 0) := by
      have heq : G = fun u => (fV u * chi u - fU u * chi u) - chi u0 * (fV u - fU u) := by
        ext u; dsimp only [G]; ring
      rw [heq]
      exact (hfV_chi_int.sub hfU_chi_int).sub ((hfV_int.sub hfU_int).const_mul (chi u0))
    have hG_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ G u := by
      intro u hu
      have hu0' : 0 < u := mem_Ioi.mp hu
      dsimp only [G]
      rcases lt_trichotomy u u0 with hlt | rfl | hgt
      · have hratio_gt : 1 < ratio u := by
          rcases le_or_gt u u_peak with hle | hgt_p
          · calc (1 : ℝ) ≤ ratio 0 := hc1
              _ < ratio u := hratio_mono (mem_Icc.mpr ⟨le_rfl, hu_peak_pos.le⟩)
                    (mem_Icc.mpr ⟨hu0'.le, hle⟩) hu0'
          · calc (1 : ℝ) = ratio u0 := hu0_eq.symm
              _ < ratio u := hratio_anti (mem_Ici.mpr hgt_p.le) (mem_Ici.mpr hu0_gt.le) hlt
        have hf_pos : 0 < fV u - fU u := by
          rw [hratio_eq u hu]
          calc 0 < (ratio u - 1) * fU u := mul_pos (sub_pos.mpr hratio_gt) (hfU_pos u hu)
            _ = ratio u * fU u - fU u := by ring
        have hc_pos' : 0 < chi u - chi u0 :=
          sub_pos.mpr (strictAntiOn_chi (mem_Ici.mpr hu0'.le) (mem_Ici.mpr hu0_pos.le) hlt)
        exact mul_nonneg hf_pos.le hc_pos'.le
      · simp
      · have hratio_lt : ratio u < 1 := by
          calc ratio u < ratio u0 := hratio_anti (mem_Ici.mpr hu0_gt.le)
                (mem_Ici.mpr (hu0_gt.trans hgt).le) hgt
            _ = 1 := hu0_eq
        have hf_neg : fV u - fU u < 0 := by
          rw [hratio_eq u hu]
          calc ratio u * fU u - fU u = (ratio u - 1) * fU u := by ring
            _ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hratio_lt) (hfU_pos u hu)
        have hc_neg : chi u - chi u0 < 0 :=
          sub_neg.mpr (strictAntiOn_chi (mem_Ici.mpr hu0_pos.le) (mem_Ici.mpr hu0'.le) hgt)
        exact mul_nonneg_of_nonpos_of_nonpos hf_neg.le hc_neg.le
    let m : ℝ := u0 / 2
    have hm_pos : 0 < m := half_pos hu0_pos
    have hm_lt : m < u0 := half_lt_self hu0_pos
    have hG_pos : 0 < G m := by
      have hratio_gt : 1 < ratio m := by
        rcases le_or_gt m u_peak with hle | hgt_p
        · calc (1 : ℝ) ≤ ratio 0 := hc1
            _ < ratio m := hratio_mono (mem_Icc.mpr ⟨le_rfl, hu_peak_pos.le⟩)
                  (mem_Icc.mpr ⟨hm_pos.le, hle⟩) hm_pos
        · calc (1 : ℝ) = ratio u0 := hu0_eq.symm
            _ < ratio m := hratio_anti (mem_Ici.mpr hgt_p.le) (mem_Ici.mpr hu0_gt.le) hm_lt
      have hf_pos : 0 < fV m - fU m := by
        rw [hratio_eq m hm_pos]
        calc 0 < (ratio m - 1) * fU m := mul_pos (sub_pos.mpr hratio_gt) (hfU_pos m hm_pos)
          _ = ratio m * fU m - fU m := by ring
      have hc_pos' : 0 < chi m - chi u0 :=
        sub_pos.mpr (strictAntiOn_chi (mem_Ici.mpr hm_pos.le) (mem_Ici.mpr hu0_pos.le) hm_lt)
      exact mul_pos hf_pos hc_pos'
    have hG_cont : ContinuousAt G m := by
      have hcU : ContinuousAt fU m := by
        dsimp only [fU]
        exact ContinuousAt.mul continuousAt_const (ContinuousAt.div
          (Real.continuousAt_rpow_const m (-p) (Or.inl hm_pos.ne'))
          (continuousAt_const.add continuousAt_id) (by linarith only [hm_pos]))
      have hcV : ContinuousAt fV m := by
        dsimp only [fV]
        exact ContinuousAt.mul continuousAt_const (ContinuousAt.mul
          (Real.continuousAt_rpow_const m (-p) (Or.inl hm_pos.ne'))
          ((Real.continuous_exp.comp (continuous_id.const_mul (-r))).continuousAt))
      have hc_chi : ContinuousAt chi m := by
        change ContinuousAt (fun s : ℝ => 2 / (Real.sqrt (1 + s) + 1)) m
        refine ContinuousAt.div continuousAt_const (ContinuousAt.add ?_ continuousAt_const)
          (by positivity)
        exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id)
      exact (hcV.sub hcU).mul (hc_chi.sub continuousAt_const)
    have hpos_int := pos_integral_of_continuousAt_pos hm_pos hG_int hG_nn hG_cont hG_pos
    have hG_zero : (∫ u in Ioi (0 : ℝ), G u) = 0 := by
      have hVU_int : IntegrableOn (fun u => fV u - fU u) (Ioi 0) := hfV_int.sub hfU_int
      have hVU_chi_int : IntegrableOn (fun u => fV u * chi u - fU u * chi u) (Ioi 0) :=
        hfV_chi_int.sub hfU_chi_int
      have hc_int : IntegrableOn (fun u => chi u0 * (fV u - fU u)) (Ioi 0) :=
        hVU_int.const_mul (chi u0)
      have heq : G = fun u => (fV u * chi u - fU u * chi u) - chi u0 * (fV u - fU u) := by
        ext u; dsimp only [G]; ring
      rw [heq, integral_sub hVU_chi_int hc_int, integral_sub hfV_chi_int hfU_chi_int,
        integral_const_mul, integral_sub hfV_int hfU_int, hchi_eq, sub_self, hfV_val, hfU_val,
        sub_self, mul_zero, sub_zero]
    linarith only [hpos_int, hG_zero]
  have hr0_lt : ratio 0 < 1 := by
    dsimp only [ratio]
    rw [add_zero, mul_one, mul_zero, Real.exp_zero, mul_one]
    exact hc_lt
  obtain ⟨s1, hs1_mem, hs1_eq⟩ := intermediate_value_Icc hu_peak_pos.le hratio_cont.continuousOn
    ⟨hr0_lt.le, hpeak_gt.le⟩
  have hs1_pos : 0 < s1 := by
    rcases eq_or_lt_of_le hs1_mem.1 with rfl | hgt
    · linarith only [hr0_lt, hs1_eq]
    · exact hgt
  have hs1_lt_peak : s1 < u_peak := by
    rcases eq_or_lt_of_le hs1_mem.2 with hEq | hlt
    · rw [hEq] at hs1_eq; linarith only [hpeak_gt, hs1_eq]
    · exact hlt
  obtain ⟨M, hM_gt, hM_lt⟩ := h_exists_small u_peak
  obtain ⟨s2, hs2_mem, hs2_eq⟩ := intermediate_value_Icc' hM_gt.le hratio_cont.continuousOn
    ⟨hM_lt.le, hpeak_gt.le⟩
  have hs2_gt_peak : u_peak < s2 := by
    rcases eq_or_lt_of_le hs2_mem.1 with hEq | hgt
    · rw [← hEq] at hs2_eq; linarith only [hpeak_gt, hs2_eq]
    · exact hgt
  have hs12 : s1 < s2 := hs1_lt_peak.trans hs2_gt_peak
  have hs2_pos : 0 < s2 := hs1_pos.trans hs12
  let y1 : ℝ := chi s2
  let y2 : ℝ := chi s1
  have hy1_mem : y1 ∈ Icc (0 : ℝ) 1 := ⟨(chi_pos hs2_pos.le).le, chi_le_one hs2_pos.le⟩
  have hy2_mem : y2 ∈ Icc (0 : ℝ) 1 := ⟨(chi_pos hs1_pos.le).le, chi_le_one hs1_pos.le⟩
  have hy12 : y1 < y2 := strictAntiOn_chi (mem_Ici.mpr hs1_pos.le) (mem_Ici.mpr hs2_pos.le) hs12
  let Φ : ℝ → ℝ := fun y => (1 - x * psiR R y) ^ (-p)
  have hΦ_conv : ConvexOn ℝ (Icc 0 1) Φ := convexOn_phi_comp hp₀ hx₀ hx₁ hR
  obtain ⟨hsec_in, hsec_left, hsec_right⟩ := convexOn_secant_sign hΦ_conv hy1_mem hy2_mem hy12
  let slope : ℝ := (Φ y2 - Φ y1) / (y2 - y1)
  let L : ℝ → ℝ := fun y => Φ y1 + slope * (y - y1)
  have h_pt_ineq : ∀ u ∈ Ioi (0 : ℝ), (fV u - fU u) * (Φ (chi u) - L (chi u)) ≤ 0 := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hchi_mem : chi u ∈ Icc (0 : ℝ) 1 := ⟨(chi_pos hu0.le).le, chi_le_one hu0.le⟩
    rcases lt_or_ge u s1 with h_lt1 | h_ge1
    · have hrat_lt : ratio u < 1 := by
        calc ratio u < ratio s1 := hratio_mono (mem_Icc.mpr ⟨hu0.le, (h_lt1.le.trans hs1_lt_peak.le)⟩)
              hs1_mem h_lt1
          _ = 1 := hs1_eq
      have hf_neg : fV u - fU u ≤ 0 := by
        rw [hratio_eq u hu]
        calc ratio u * fU u - fU u = (ratio u - 1) * fU u := by ring
          _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hrat_lt]) (hfU_pos u hu).le
      have hy_ge : y2 ≤ chi u :=
        (strictAntiOn_chi.antitoneOn (mem_Ici.mpr hu0.le) (mem_Ici.mpr hs1_pos.le) h_lt1.le)
      have hsec_pos : 0 ≤ Φ (chi u) - L (chi u) := sub_nonneg.mpr (hsec_right (chi u) hchi_mem hy_ge)
      exact mul_nonpos_of_nonpos_of_nonneg hf_neg hsec_pos
    · rcases le_or_gt u s2 with h_le2 | h_gt2
      · have hrat_ge : 1 ≤ ratio u := by
          rcases le_or_gt u u_peak with h_lep | h_gtp
          · calc (1 : ℝ) = ratio s1 := hs1_eq.symm
              _ ≤ ratio u := hratio_mono.monotoneOn hs1_mem
                    (mem_Icc.mpr ⟨hu0.le, h_lep⟩) h_ge1
          · calc (1 : ℝ) = ratio s2 := hs2_eq.symm
              _ ≤ ratio u := hratio_anti.antitoneOn (mem_Ici.mpr h_gtp.le)
                    (mem_Ici.mpr hs2_gt_peak.le) h_le2
        have hf_pos : 0 ≤ fV u - fU u := by
          rw [hratio_eq u hu]
          calc 0 ≤ (ratio u - 1) * fU u := mul_nonneg (by linarith only [hrat_ge]) (hfU_pos u hu).le
            _ = ratio u * fU u - fU u := by ring
        have hchi_in : chi u ∈ Icc y1 y2 :=
          ⟨strictAntiOn_chi.antitoneOn (mem_Ici.mpr hu0.le) (mem_Ici.mpr hs2_pos.le) h_le2,
           strictAntiOn_chi.antitoneOn (mem_Ici.mpr hs1_pos.le) (mem_Ici.mpr hu0.le) h_ge1⟩
        have hsec_neg : Φ (chi u) - L (chi u) ≤ 0 := sub_nonpos.mpr (hsec_in (chi u) hchi_in)
        exact mul_nonpos_of_nonneg_of_nonpos hf_pos hsec_neg
      · have hrat_lt : ratio u < 1 := by
          calc ratio u < ratio s2 := hratio_anti (mem_Ici.mpr hs2_gt_peak.le)
                (mem_Ici.mpr (hs2_gt_peak.trans h_gt2).le) h_gt2
            _ = 1 := hs2_eq
        have hf_neg : fV u - fU u ≤ 0 := by
          rw [hratio_eq u hu]
          calc ratio u * fU u - fU u = (ratio u - 1) * fU u := by ring
            _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hrat_lt]) (hfU_pos u hu).le
        have hy_le : chi u ≤ y1 :=
          strictAntiOn_chi.antitoneOn (mem_Ici.mpr hs2_pos.le) (mem_Ici.mpr hu0.le) h_gt2.le
        have hsec_pos : 0 ≤ Φ (chi u) - L (chi u) := sub_nonneg.mpr (hsec_left (chi u) hchi_mem hy_le)
        exact mul_nonpos_of_nonpos_of_nonneg hf_neg hsec_pos
  have hPhi_eq : ∀ u ∈ Ioi (0 : ℝ), Φ (chi u) = (1 - x * chi (R * u)) ^ (-p) := fun u hu => by
    dsimp only [Φ]
    rw [chi_mul_eq_psiR hR (mem_Ioi.mp hu).le]
  let k : ℝ → ℝ := fun u => (1 - x * chi (R * u)) ^ (-p)
  have hk_bd : ∀ u ∈ Ioi (0 : ℝ), |k u| ≤ (1 - x) ^ (-p) := by
    intro u hu
    have hRu : 0 ≤ R * u := mul_nonneg (by linarith only [hR]) (mem_Ioi.mp hu).le
    have hc1 : 1 - x ≤ 1 - x * chi (R * u) := by
      have hcle : x * chi (R * u) ≤ x * 1 := mul_le_mul_of_nonneg_left (chi_le_one hRu) hx₀.le
      linarith only [hcle]
    have h1x_pos : 0 < 1 - x := by linarith only [hx₁]
    have hpow_pos : 0 < 1 - x * chi (R * u) := by linarith only [h1x_pos, hc1]
    dsimp only [k]
    rw [abs_of_nonneg (Real.rpow_nonneg hpow_pos.le _), Real.rpow_neg hpow_pos.le,
      Real.rpow_neg h1x_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1x_pos p) (Real.rpow_le_rpow h1x_pos.le hc1 hp₀.le)
  have hfU_k_int : IntegrableOn (fun u => fU u * k u) (Ioi 0) :=
    integrableOn_mul_bounded (Real.rpow_nonneg (by linarith only [hx₁]) _) hfU_int
      phi_chi_measurable hk_bd
  have hfV_k_int : IntegrableOn (fun u => fV u * k u) (Ioi 0) :=
    integrableOn_mul_bounded (Real.rpow_nonneg (by linarith only [hx₁]) _) hfV_int
      phi_chi_measurable hk_bd
  let A : ℝ := Φ y1 - slope * y1
  have hL_expand : ∀ u ∈ Ioi (0 : ℝ),
      (fV u - fU u) * (Φ (chi u) - L (chi u)) =
        (fV u * k u - fU u * k u) - (A * (fV u - fU u) + slope * (fV u * chi u - fU u * chi u)) := by
    intro u hu
    rw [hPhi_eq u hu]
    dsimp only [k, L, A]
    ring
  have hVU_int : IntegrableOn (fun u => fV u - fU u) (Ioi 0) := hfV_int.sub hfU_int
  have hVU_chi_int : IntegrableOn (fun u => fV u * chi u - fU u * chi u) (Ioi 0) :=
    hfV_chi_int.sub hfU_chi_int
  have hVU_k_int : IntegrableOn (fun u => fV u * k u - fU u * k u) (Ioi 0) :=
    hfV_k_int.sub hfU_k_int
  have hA_int : IntegrableOn (fun u => A * (fV u - fU u)) (Ioi 0) := hVU_int.const_mul A
  have hsl_int : IntegrableOn (fun u => slope * (fV u * chi u - fU u * chi u)) (Ioi 0) :=
    hVU_chi_int.const_mul slope
  have hAsl_int : IntegrableOn (fun u => A * (fV u - fU u) + slope * (fV u * chi u - fU u * chi u))
      (Ioi 0) := hA_int.add hsl_int
  have h_tot_int : IntegrableOn
      (fun u => (fV u * k u - fU u * k u) - (A * (fV u - fU u) + slope * (fV u * chi u - fU u * chi u)))
      (Ioi 0) := hVU_k_int.sub hAsl_int
  have h_int_nonpos : (∫ u in Ioi (0 : ℝ),
      (fV u * k u - fU u * k u) - (A * (fV u - fU u) + slope * (fV u * chi u - fU u * chi u))) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioi fun u hu => ?_
    rw [← hL_expand u hu]
    exact h_pt_ineq u hu
  rw [integral_sub hVU_k_int hAsl_int, integral_add hA_int hsl_int, integral_const_mul,
    integral_const_mul, integral_sub hfV_int hfU_int, hfV_val, hfU_val, sub_self, mul_zero,
    zero_add, integral_sub hfV_chi_int hfU_chi_int, hchi_eq, sub_self, mul_zero, sub_zero,
    integral_sub hfV_k_int hfU_k_int] at h_int_nonpos
  have h_res : (∫ u in Ioi (0 : ℝ), fV u * k u) ≤ ∫ u in Ioi (0 : ℝ), fU u * k u := by
    linarith only [h_int_nonpos]
  have heq_V : (∫ u in Ioi (0 : ℝ), fV u * k u) =
      (r ^ (1 - p) / Real.Gamma (1 - p)) *
        ∫ u in Ioi (0 : ℝ), u ^ (-p) * Real.exp (-r * u) * (1 - x * chi (R * u)) ^ (-p) := by
    have he : EqOn (fun u => fV u * k u)
        (fun u => (r ^ (1 - p) / Real.Gamma (1 - p)) *
          (u ^ (-p) * Real.exp (-r * u) * (1 - x * chi (R * u)) ^ (-p))) (Ioi 0) := by
      intro u _; dsimp only [fV, k]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul]
  have heq_U : (∫ u in Ioi (0 : ℝ), fU u * k u) =
      (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
        ∫ u in Ioi (0 : ℝ), u ^ (-p) / (1 + u) * (1 - x * chi (R * u)) ^ (-p) := by
    have he : EqOn (fun u => fU u * k u)
        (fun u => (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
          (u ^ (-p) / (1 + u) * (1 - x * chi (R * u)) ^ (-p))) (Ioi 0) := by
      intro u _; dsimp only [fU, k]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul]
  rw [← heq_V, ← heq_U]
  exact h_res

private lemma upper_bound_of_single_crossing {p x R : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hR : 1 ≤ R) :
    (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
        (∫ u in Ioi (0 : ℝ), u ^ (-p) / (1 + u) * (1 - x * chi (R * u)) ^ (-p)) ≤
      ((1 : ℝ) ^ (1 - p) / Real.Gamma (1 - p)) *
        ∫ u in Ioi (0 : ℝ), u ^ (-p) * Real.exp (-(1 : ℝ) * u) * (1 - x * chi (R * u)) ^ (-p) := by
  have hp_lt1 : p < 1 := lt_of_le_of_lt hp₁ (by norm_num)
  have h1p : 0 < 1 - p := by linarith only [hp_lt1]
  have hG1p_pos : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos h1p
  have hGp_pos : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp₀
  have hGp_gt : 1 < Real.Gamma p := gamma_gt_one_of_le_half hp₀ hp₁
  let fU : ℝ → ℝ := fun u => (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ * (u ^ (-p) / (1 + u))
  let fW : ℝ → ℝ := fun u => (Real.Gamma (1 - p))⁻¹ * (u ^ (-p) * Real.exp (-u))
  have hfU_int : IntegrableOn fU (Ioi 0) := by
    obtain ⟨hb_int, _⟩ := beta_prime_integral_Ioi h1p hp₀
    refine IntegrableOn.congr_fun (hb_int.const_mul (Real.Gamma (1 - p) * Real.Gamma p)⁻¹)
      (fun u hu => ?_) measurableSet_Ioi
    have hu1 : 0 < 1 + u := by linarith only [mem_Ioi.mp hu]
    dsimp only [fU]
    rw [show (1 - p) - 1 = -p by ring, show -((1 - p) + p) = (-1 : ℝ) by ring,
      Real.rpow_neg hu1.le, Real.rpow_one, div_eq_mul_inv]
  have hfU_val : (∫ u in Ioi (0 : ℝ), fU u) = 1 := by
    obtain ⟨_, hb_val⟩ := beta_prime_integral_Ioi h1p hp₀
    have heq : EqOn fU
        (fun u => (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
          (u ^ ((1 - p) - 1) * (1 + u) ^ (-((1 - p) + p)))) (Ioi 0) := by
      intro u hu
      have hu1 : 0 < 1 + u := by linarith only [mem_Ioi.mp hu]
      dsimp only [fU]
      rw [show (1 - p) - 1 = -p by ring, show -((1 - p) + p) = (-1 : ℝ) by ring,
        Real.rpow_neg hu1.le, Real.rpow_one, div_eq_mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hb_val,
      show (1 - p) + p = 1 by ring, Real.Gamma_one, div_one]
    field_simp [hG1p_pos.ne', hGp_pos.ne']
  have hfW_int : IntegrableOn fW (Ioi 0) := by
    have hb := OMA.R_arxiv_2611_27863_R1.integrableOn_exp_neg_mul_rpow one_pos h1p
    refine IntegrableOn.congr_fun (hb.const_mul (Real.Gamma (1 - p))⁻¹) (fun u _ => ?_) measurableSet_Ioi
    dsimp only [fW]
    rw [show (1 - p) - 1 = -p by ring, show -(1 : ℝ) * u = -u by ring]
    ring
  have hfW_val : (∫ u in Ioi (0 : ℝ), fW u) = 1 := by
    have heq : EqOn fW
        (fun u => (Real.Gamma (1 - p))⁻¹ * (Real.exp (-(1 : ℝ) * u) * u ^ ((1 - p) - 1))) (Ioi 0) := by
      intro u _
      dsimp only [fW]
      rw [show (1 - p) - 1 = -p by ring, show -(1 : ℝ) * u = -u by ring]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      OMA.R_arxiv_2611_27863_R1.integral_exp_neg_mul_rpow one_pos h1p, Real.one_rpow, one_mul]
    exact inv_mul_cancel₀ hG1p_pos.ne'
  let ratio1 : ℝ → ℝ := fun u => Real.Gamma p * (1 + u) * Real.exp (-u)
  have hratio_eq : ∀ u ∈ Ioi (0 : ℝ), fW u = ratio1 u * fU u := by
    intro u hu
    have hu1 : (1 + u) ≠ 0 := by linarith only [mem_Ioi.mp hu]
    dsimp only [fW, fU, ratio1]
    field_simp [hG1p_pos.ne', hGp_pos.ne', hu1]
  have hfU_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < fU u := fun u hu => by
    have hu0 : 0 < u := mem_Ioi.mp hu
    dsimp only [fU]
    positivity
  have hratio_cont : Continuous ratio1 :=
    (continuous_const.mul (continuous_const.add continuous_id)).mul (Real.continuous_exp.comp continuous_neg)
  have hratio_deriv : ∀ u : ℝ, HasDerivAt ratio1 (-Real.Gamma p * u * Real.exp (-u)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => Real.Gamma p * (1 + t)) (Real.Gamma p) u :=
      (((hasDerivAt_id u).const_add 1).const_mul (Real.Gamma p)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u :=
      ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hratio_anti : StrictAntiOn ratio1 (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hratio_cont.continuousOn ?_
    rw [interior_Ici]
    intro u hu
    rw [(hratio_deriv u).deriv]
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hneg : -Real.Gamma p * u < 0 := by nlinarith only [hGp_pos, hu0]
    exact mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
  have hratio_tendsto : Tendsto ratio1 atTop (𝓝 0) := by
    have h := (tendsto_one_add_mul_exp_neg_atTop one_pos).const_mul (Real.Gamma p)
    rw [mul_zero] at h
    exact h.congr fun u => by
      dsimp only [ratio1]
      rw [show (-1 : ℝ) * u = -u by ring]
      ring
  have hr0_gt : 1 < ratio1 0 := by
    dsimp only [ratio1]
    rw [add_zero, mul_one, neg_zero, Real.exp_zero, mul_one]
    exact hGp_gt
  obtain ⟨M, hM_gt, hM_lt⟩ : ∃ M > (0 : ℝ), ratio1 M < 1 :=
    ((hratio_tendsto.eventually (gt_mem_nhds one_pos)).and (eventually_gt_atTop 0)).exists.imp
      fun M ⟨h1, h2⟩ => ⟨h2, h1⟩
  obtain ⟨s0, hs0_mem, hs0_eq⟩ := intermediate_value_Icc' hM_gt.le hratio_cont.continuousOn
    ⟨hM_lt.le, hr0_gt.le⟩
  have hs0_pos : 0 < s0 := by
    rcases eq_or_lt_of_le hs0_mem.1 with rfl | hgt
    · linarith only [hr0_gt, hs0_eq]
    · exact hgt
  let k : ℝ → ℝ := fun u => (1 - x * chi (R * u)) ^ (-p)
  have hk_anti : AntitoneOn k (Ici 0) := by
    intro u1 hu1 u2 hu2 h12
    have hR0 : 0 ≤ R := by linarith only [hR]
    have hRu1 : 0 ≤ R * u1 := mul_nonneg hR0 (mem_Ici.mp hu1)
    have hRu2 : 0 ≤ R * u2 := mul_nonneg hR0 (mem_Ici.mp hu2)
    have hchi_le : chi (R * u2) ≤ chi (R * u1) :=
      strictAntiOn_chi.antitoneOn (mem_Ici.mpr hRu1) (mem_Ici.mpr hRu2)
        (mul_le_mul_of_nonneg_left h12 hR0)
    have hsub_le : 1 - x * chi (R * u1) ≤ 1 - x * chi (R * u2) := by nlinarith only [hchi_le, hx₀]
    have h1x_pos : 0 < 1 - x := by linarith only [hx₁]
    have h1_pos : 0 < 1 - x * chi (R * u1) := by
      have hcle : x * chi (R * u1) ≤ x * 1 := mul_le_mul_of_nonneg_left (chi_le_one hRu1) hx₀.le
      linarith only [h1x_pos, hcle]
    dsimp only [k]
    rw [Real.rpow_neg h1_pos.le, Real.rpow_neg (h1_pos.trans_le hsub_le).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1_pos p) (Real.rpow_le_rpow h1_pos.le hsub_le hp₀.le)
  have hk_bd : ∀ u ∈ Ioi (0 : ℝ), |k u| ≤ (1 - x) ^ (-p) := by
    intro u hu
    have hRu : 0 ≤ R * u := mul_nonneg (by linarith only [hR]) (mem_Ioi.mp hu).le
    have h1x_pos : 0 < 1 - x := by linarith only [hx₁]
    have hcle : x * chi (R * u) ≤ x * 1 := mul_le_mul_of_nonneg_left (chi_le_one hRu) hx₀.le
    have hc1 : 1 - x ≤ 1 - x * chi (R * u) := by linarith only [hcle]
    have hpow_pos : 0 < 1 - x * chi (R * u) := by linarith only [h1x_pos, hc1]
    dsimp only [k]
    rw [abs_of_nonneg (Real.rpow_nonneg hpow_pos.le _), Real.rpow_neg hpow_pos.le,
      Real.rpow_neg h1x_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1x_pos p) (Real.rpow_le_rpow h1x_pos.le hc1 hp₀.le)
  have hfU_k_int : IntegrableOn (fun u => fU u * k u) (Ioi 0) :=
    integrableOn_mul_bounded (Real.rpow_nonneg (by linarith only [hx₁]) _) hfU_int
      phi_chi_measurable hk_bd
  have hfW_k_int : IntegrableOn (fun u => fW u * k u) (Ioi 0) :=
    integrableOn_mul_bounded (Real.rpow_nonneg (by linarith only [hx₁]) _) hfW_int
      phi_chi_measurable hk_bd
  have h_pt_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ (fW u - fU u) * (k u - k s0) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    rcases le_or_gt u s0 with hle | hgt
    · have hrat_ge : 1 ≤ ratio1 u := by
        calc (1 : ℝ) = ratio1 s0 := hs0_eq.symm
          _ ≤ ratio1 u := hratio_anti.antitoneOn (mem_Ici.mpr hu0.le) (mem_Ici.mpr hs0_pos.le) hle
      have hf_nn : 0 ≤ fW u - fU u := by
        rw [hratio_eq u hu]
        calc 0 ≤ (ratio1 u - 1) * fU u := mul_nonneg (by linarith only [hrat_ge]) (hfU_pos u hu).le
          _ = ratio1 u * fU u - fU u := by ring
      have hk_nn : 0 ≤ k u - k s0 :=
        sub_nonneg.mpr (hk_anti (mem_Ici.mpr hu0.le) (mem_Ici.mpr hs0_pos.le) hle)
      exact mul_nonneg hf_nn hk_nn
    · have hrat_le : ratio1 u ≤ 1 := by
        calc ratio1 u ≤ ratio1 s0 := hratio_anti.antitoneOn (mem_Ici.mpr hs0_pos.le)
              (mem_Ici.mpr hu0.le) hgt.le
          _ = 1 := hs0_eq
      have hf_np : fW u - fU u ≤ 0 := by
        rw [hratio_eq u hu]
        calc ratio1 u * fU u - fU u = (ratio1 u - 1) * fU u := by ring
          _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hrat_le]) (hfU_pos u hu).le
      have hk_np : k u - k s0 ≤ 0 :=
        sub_nonpos.mpr (hk_anti (mem_Ici.mpr hs0_pos.le) (mem_Ici.mpr hu0.le) hgt.le)
      exact mul_nonneg_of_nonpos_of_nonpos hf_np hk_np
  have hexpand : ∀ u : ℝ, (fW u - fU u) * (k u - k s0) = (fW u * k u - fU u * k u) - k s0 * (fW u - fU u) :=
    fun u => by ring
  have hWU_int : IntegrableOn (fun u => fW u - fU u) (Ioi 0) := hfW_int.sub hfU_int
  have hWU_k_int : IntegrableOn (fun u => fW u * k u - fU u * k u) (Ioi 0) :=
    hfW_k_int.sub hfU_k_int
  have hk_sub_int : IntegrableOn (fun u => k s0 * (fW u - fU u)) (Ioi 0) :=
    hWU_int.const_mul (k s0)
  have hint_prod : IntegrableOn (fun u => (fW u * k u - fU u * k u) - k s0 * (fW u - fU u)) (Ioi 0) :=
    hWU_k_int.sub hk_sub_int
  have h_int_nn : 0 ≤ ∫ u in Ioi (0 : ℝ),
      (fW u * k u - fU u * k u) - k s0 * (fW u - fU u) := by
    refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
    rw [← hexpand u]
    exact h_pt_nn u hu
  rw [integral_sub hWU_k_int hk_sub_int, integral_const_mul, integral_sub hfW_int hfU_int,
    hfW_val, hfU_val, sub_self, mul_zero, sub_zero, integral_sub hfW_k_int hfU_k_int] at h_int_nn
  have heq_W : (∫ u in Ioi (0 : ℝ), fW u * k u) =
      ((1 : ℝ) ^ (1 - p) / Real.Gamma (1 - p)) *
        ∫ u in Ioi (0 : ℝ), u ^ (-p) * Real.exp (-(1 : ℝ) * u) * (1 - x * chi (R * u)) ^ (-p) := by
    have he : EqOn (fun u => fW u * k u)
        (fun u => ((1 : ℝ) ^ (1 - p) / Real.Gamma (1 - p)) *
          (u ^ (-p) * Real.exp (-(1 : ℝ) * u) * (1 - x * chi (R * u)) ^ (-p))) (Ioi 0) := by
      intro u _; dsimp only [fW, k]; rw [Real.one_rpow, one_div, neg_one_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul]
  have heq_U : (∫ u in Ioi (0 : ℝ), fU u * k u) =
      (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
        ∫ u in Ioi (0 : ℝ), u ^ (-p) / (1 + u) * (1 - x * chi (R * u)) ^ (-p) := by
    have he : EqOn (fun u => fU u * k u)
        (fun u => (Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
          (u ^ (-p) / (1 + u) * (1 - x * chi (R * u)) ^ (-p))) (Ioi 0) := by
      intro u _; dsimp only [fU, k]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul]
  rw [← heq_W, ← heq_U]
  linarith only [h_int_nn]

end H1Proof

theorem OMA.solution : OMA.R_arxiv_2611_27863_R1.H1 := by
  intro p r a ε hp₀ hp₁ hr₀ hr₁ hcal hε w μ dens
  have hp_lt1 : p < 1 := lt_of_le_of_lt hp₁ (by norm_num)
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  set x : ℝ := (1 + ε)⁻¹
  have hx₀ : 0 < x := by dsimp only [x]; positivity
  have hx₁ : x < 1 := by
    dsimp only [x]
    rw [inv_lt_one_iff₀]
    right
    linarith only [hε]
  set R : ℝ := 2 / (w * (1 + ε) ^ 2)
  have hR : 1 ≤ R := by
    have hw_inv : w⁻¹ = a ^ 2 + (1 + ε) ^ 2 / 2 := inv_inv _
    have hdiff : R - 1 = 2 * a ^ 2 / (1 + ε) ^ 2 := by
      dsimp only [R]
      have hden2 : (1 + ε) ^ 2 ≠ 0 := by positivity
      rw [sub_eq_iff_eq_add, div_add_one hden2]
      calc 2 / (w * (1 + ε) ^ 2) = (2 * w⁻¹) / (1 + ε) ^ 2 := by
            rw [div_mul_eq_div_div, div_eq_mul_inv 2 w]
        _ = (2 * a ^ 2 + (1 + ε) ^ 2) / (1 + ε) ^ 2 := by rw [hw_inv]; ring
    have hdiff_nn : 0 ≤ 2 * a ^ 2 / (1 + ε) ^ 2 := by positivity
    linarith only [hdiff, hdiff_nn]
  have hM := H1Proof.cauchy_moment_eq_beta_prime hp₀ hp_lt1 hε (a := a)
  have hLr := H1Proof.ig_moment_eq_gamma hp₀ hp_lt1 hr₀ hε (a := a)
  have hL1 := H1Proof.ig_moment_eq_gamma hp₀ hp_lt1 one_pos hε (a := a)
  have hew_nn : 0 ≤ (ε * w) ^ p := Real.rpow_nonneg (by positivity) _
  have h_lower_core := H1Proof.lower_bound_of_crossing hp₀ hp_lt1 hr₀ hr₁ hx₀ hx₁ hR hcal
  have h_upper_core := H1Proof.upper_bound_of_single_crossing hp₀ hp₁ hx₀ hx₁ hR
  constructor
  · have hLr_eq :
        (∫ z in Set.Ioi (0 : ℝ), (ε * w + w * (r * ε * w / z)) ^ p * dens r z) /
            (∫ z in Set.Ioi (0 : ℝ), dens r z) =
          (ε * w) ^ p * ((r ^ (1 - p) / Real.Gamma (1 - p)) *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (-p) * Real.exp (-r * u) *
              (1 - x * H1Proof.chi (R * u)) ^ (-p)) := by
      dsimp only [dens]
      rw [hLr]
      ring
    have hM_eq :
        (∫ v : ℝ, (ε / ((a + v) ^ 2 + ε ^ 2 / 2)) ^ p ∂μ) =
          (ε * w) ^ p * ((Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
            ∫ s in Set.Ioi (0 : ℝ), s ^ (-p) / (1 + s) *
              (1 - x * H1Proof.chi (R * s)) ^ (-p)) := by
      dsimp only [μ]
      rw [hM]
      ring
    rw [hLr_eq, hM_eq]
    exact mul_le_mul_of_nonneg_left h_lower_core hew_nn
  · have hM_eq :
        (∫ v : ℝ, (ε / ((a + v) ^ 2 + ε ^ 2 / 2)) ^ p ∂μ) =
          (ε * w) ^ p * ((Real.Gamma (1 - p) * Real.Gamma p)⁻¹ *
            ∫ s in Set.Ioi (0 : ℝ), s ^ (-p) / (1 + s) *
              (1 - x * H1Proof.chi (R * s)) ^ (-p)) := by
      dsimp only [μ]
      rw [hM]
      ring
    have hL1_eq :
        (∫ z in Set.Ioi (0 : ℝ), (ε * w + w * (ε * w / z)) ^ p * dens 1 z) /
            (∫ z in Set.Ioi (0 : ℝ), dens 1 z) =
          (ε * w) ^ p * (((1 : ℝ) ^ (1 - p) / Real.Gamma (1 - p)) *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (-p) * Real.exp (-(1 : ℝ) * u) *
              (1 - x * H1Proof.chi (R * u)) ^ (-p)) := by
      have h1 : (fun z : ℝ => (ε * w + w * (ε * w / z)) ^ p * dens 1 z) =
          fun z => (ε * w + w * (1 * ε * w / z)) ^ p *
            (Real.exp (-z / 2 - (1 * ε * w) ^ 2 / (2 * z) + 1 * ε * w) / Real.sqrt z) := by
        ext z; dsimp only [dens]; simp only [one_mul]
      have h2 : (fun z : ℝ => dens 1 z) =
          fun z => Real.exp (-z / 2 - (1 * ε * w) ^ 2 / (2 * z) + 1 * ε * w) / Real.sqrt z := by
        ext z; dsimp only [dens]
      rw [h1, h2, hL1]
      ring
    rw [hM_eq, hL1_eq]
    exact mul_le_mul_of_nonneg_left h_upper_core hew_nn
