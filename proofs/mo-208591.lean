import OMAStatements.S_mo_208591
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open OMA.S_mo_208591

theorem OMA.solution : type_of% @OMA.S_mo_208591.main := by
  intro s hs0 hs1
  have h1s : 0 < 1 - s := by linarith
  have hGpos : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos h1s
  have hG_int : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (-s)) (Set.Ioi 0) := by
    have h := Real.GammaIntegral_convergent h1s
    have heq : (fun t : ℝ => Real.exp (-t) * t ^ ((1 - s) - 1)) =
        (fun t : ℝ => Real.exp (-t) * t ^ (-s)) := by
      ext t; congr 2; ring
    rwa [heq] at h
  have hG_val : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (-s)) = Real.Gamma (1 - s) := by
    rw [Real.Gamma_eq_integral h1s]
    congr 1; ext t; congr 2; ring
  constructor
  · intro lam hlam
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · simp
    set a : ℝ := 1 + lam
    have ha : 0 < a := by linarith
    let u : ℝ → ℝ := fun t => Real.exp (-t) - Real.exp (-a * t)
    let u' : ℝ → ℝ := fun t => -Real.exp (-t) + a * Real.exp (-a * t)
    let v : ℝ → ℝ := fun t => -(1 / s) * t ^ (-s)
    let v' : ℝ → ℝ := fun t => t ^ (-1 - s)
    have hu : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' t) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_id t).neg.exp
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (Real.exp (-a * t) * (-a)) t := by
        have hlin : HasDerivAt (fun x : ℝ => -a * x) (-a * 1) t := (hasDerivAt_id t).const_mul (-a)
        simpa using hlin.exp
      have hsub := h1.sub h2
      have heq : Real.exp (-t) * (-1) - Real.exp (-a * t) * (-a) = u' t := by
        simp only [u']; ring
      rw [heq] at hsub
      exact hsub
    have hv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun x : ℝ => x ^ (-s)) (-s * t ^ (-s - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp ht).ne')
      have h2 := h1.const_mul (-(1 / s))
      have heq : -(1 / s) * (-s * t ^ (-s - 1)) = v' t := by
        simp only [v']
        have hsub : -s - 1 = -1 - s := by ring
        rw [hsub]
        field_simp [hs0.ne']
      rw [heq] at h2
      exact h2
    have h_u_eq : ∀ t : ℝ, u t = Real.exp (-t) * (1 - Real.exp (-t * lam)) := by
      intro t
      simp only [u, a]
      have : -((1 + lam) * t) = -t + -(t * lam) := by ring
      rw [neg_mul, this, Real.exp_add]
      ring
    have h_exp_bound : ∀ t : ℝ, 0 < t →
        0 ≤ 1 - Real.exp (-t * lam) ∧ 1 - Real.exp (-t * lam) ≤ t * lam := by
      intro t ht
      constructor
      · have : Real.exp (-t * lam) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith
      · have := Real.add_one_le_exp (-t * lam)
        linarith
    have huv' : MeasureTheory.IntegrableOn (u * v') (Set.Ioi 0) := by
      have hdom : MeasureTheory.IntegrableOn (fun t : ℝ => lam * (Real.exp (-t) * t ^ (-s)))
          (Set.Ioi 0) := hG_int.const_mul lam
      apply hdom.mono'
      · have hcont : ContinuousOn (u * v') (Set.Ioi 0) := by
          have hc1 : Continuous u :=
            (Real.continuous_exp.comp continuous_neg).sub
              (Real.continuous_exp.comp (continuous_const.mul continuous_id))
          have hc2 : ContinuousOn v' (Set.Ioi 0) := fun t ht =>
            (Real.continuousAt_rpow_const t (-1 - s)
              (Or.inl (Set.mem_Ioi.mp ht).ne')).continuousWithinAt
          exact hc1.continuousOn.mul hc2
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        rw [Pi.mul_apply, h_u_eq t]
        have hb := h_exp_bound t ht0
        have htpow : t * t ^ (-1 - s) = t ^ (-s) := by
          nth_rw 1 [← Real.rpow_one t]
          rw [← Real.rpow_add ht0]
          congr 1; ring
        have hnn : 0 ≤ Real.exp (-t) * (1 - Real.exp (-t * lam)) * v' t := by
          simp only [v']
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hb.1) (Real.rpow_nonneg ht0.le _)
        rw [Real.norm_of_nonneg hnn]
        simp only [v']
        calc Real.exp (-t) * (1 - Real.exp (-t * lam)) * t ^ (-1 - s)
            ≤ Real.exp (-t) * (t * lam) * t ^ (-1 - s) := by
              gcongr; exact hb.2
          _ = lam * (Real.exp (-t) * (t * t ^ (-1 - s))) := by ring
          _ = lam * (Real.exp (-t) * t ^ (-s)) := by rw [htpow]
    have h_scaled_int : MeasureTheory.IntegrableOn
        (fun t : ℝ => Real.exp (-a * t) * t ^ (-s)) (Set.Ioi 0) := by
      have h1 := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ => Real.exp (-x) * x ^ (-s)) 0 ha).mpr (by simpa using hG_int)
      have h2 := h1.const_mul (a ^ s)
      apply MeasureTheory.IntegrableOn.congr_fun h2 _ measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := ht
      have hmul : (a * t) ^ (-s) = a ^ (-s) * t ^ (-s) := Real.mul_rpow ha.le ht0.le
      have hcancel : a ^ s * a ^ (-s) = 1 := by
        rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
      simp only [Function.comp_apply, neg_mul, hmul]
      calc a ^ s * (Real.exp (-(a * t)) * (a ^ (-s) * t ^ (-s)))
          = (a ^ s * a ^ (-s)) * (Real.exp (-(a * t)) * t ^ (-s)) := by ring
        _ = Real.exp (-(a * t)) * t ^ (-s) := by rw [hcancel, one_mul]
    have hu'v : MeasureTheory.IntegrableOn (u' * v) (Set.Ioi 0) := by
      have hcomb : MeasureTheory.IntegrableOn
          (fun t : ℝ => (1 / s) * (Real.exp (-t) * t ^ (-s)) -
            (a / s) * (Real.exp (-a * t) * t ^ (-s))) (Set.Ioi 0) :=
        (hG_int.const_mul (1 / s)).sub (h_scaled_int.const_mul (a / s))
      apply MeasureTheory.IntegrableOn.congr_fun hcomb _ measurableSet_Ioi
      intro t _
      simp only [Pi.mul_apply, u', v]
      ring
    have h_zero : Filter.Tendsto (u * v) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hlim : Filter.Tendsto (fun t : ℝ => (lam / s) * t ^ (1 - s))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h1 : Filter.Tendsto (fun t : ℝ => t ^ (1 - s))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ (1 - s))) :=
          (Real.continuousAt_rpow_const 0 (1 - s) (Or.inr h1s.le)).continuousWithinAt.tendsto
        rw [Real.zero_rpow h1s.ne'] at h1
        simpa using h1.const_mul (lam / s)
      apply squeeze_zero_norm' _ hlim
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      rw [Pi.mul_apply, h_u_eq t]
      have hb := h_exp_bound t ht0
      have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have htpow : t * t ^ (-s) = t ^ (1 - s) := by
        nth_rw 1 [← Real.rpow_one t]
        rw [← Real.rpow_add ht0]
        congr 1
      simp only [v, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (div_pos one_pos hs0),
        abs_of_pos (Real.exp_pos _), abs_of_nonneg hb.1, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
      calc Real.exp (-t) * (1 - Real.exp (-t * lam)) * (1 / s * t ^ (-s))
          ≤ 1 * (t * lam) * (1 / s * t ^ (-s)) := by
            gcongr
            · exact hb.1
            · exact hb.2
        _ = (lam / s) * (t * t ^ (-s)) := by ring
        _ = (lam / s) * t ^ (1 - s) := by rw [htpow]
    have h_infty : Filter.Tendsto (u * v) Filter.atTop (nhds 0) := by
      have hlim : Filter.Tendsto (fun t : ℝ => (1 / s) * Real.exp (-t)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun t : ℝ => Real.exp (-t)) Filter.atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
        simpa using h1.const_mul (1 / s)
      apply squeeze_zero_norm' _ hlim
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht1
      have ht0 : 0 < t := by linarith
      rw [Pi.mul_apply, h_u_eq t]
      have hb := h_exp_bound t ht0
      have h1m : 1 - Real.exp (-t * lam) ≤ 1 := by linarith [Real.exp_pos (-t * lam)]
      have htpow : t ^ (-s) ≤ 1 := by
        calc t ^ (-s) ≤ t ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
          _ = 1 := Real.rpow_zero t
      simp only [v, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (div_pos one_pos hs0),
        abs_of_pos (Real.exp_pos _), abs_of_nonneg hb.1, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
      calc Real.exp (-t) * (1 - Real.exp (-t * lam)) * (1 / s * t ^ (-s))
          ≤ Real.exp (-t) * 1 * (1 / s * 1) := by gcongr
        _ = (1 / s) * Real.exp (-t) := by ring
    have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
    have h_scaled_val : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * t ^ (-s)) =
        a ^ (s - 1) * Real.Gamma (1 - s) := by
      have h1 := MeasureTheory.integral_comp_mul_left_Ioi
        (fun x : ℝ => Real.exp (-x) * x ^ (-s)) 0 ha
      simp only [mul_zero] at h1
      rw [hG_val] at h1
      have h2 : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a * t)) * (a * t) ^ (-s)) =
          a ^ (-s) * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * t ^ (-s)) := by
        rw [← MeasureTheory.integral_const_mul]
        apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        rw [Real.mul_rpow ha.le (Set.mem_Ioi.mp ht).le, neg_mul]
        ring
      rw [h2] at h1
      have hmul := congr_arg (fun z => a ^ s * z) h1
      have hcancel : a ^ s * (a ^ (-s) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * t ^ (-s)) =
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * t ^ (-s) := by
        rw [← mul_assoc, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [hcancel] at hmul
      rw [hmul, smul_eq_mul, ← mul_assoc]
      congr 1
      rw [← Real.rpow_neg_one a, ← Real.rpow_add ha]
      congr 1
    have h_rhs_val : (∫ t in Set.Ioi (0 : ℝ), u' t * v t) =
        (Real.Gamma (1 - s) / s) * (1 - a ^ s) := by
      have hfun : (fun t : ℝ => u' t * v t) =
          (fun t : ℝ => (1 / s) * (Real.exp (-t) * t ^ (-s)) -
            (a / s) * (Real.exp (-a * t) * t ^ (-s))) := by
        ext t; simp only [u', v]; ring
      rw [hfun, MeasureTheory.integral_sub (hG_int.const_mul _) (h_scaled_int.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hG_val, h_scaled_val]
      have ha_pow : a * a ^ (s - 1) = a ^ s := by
        nth_rw 1 [← Real.rpow_one a]
        rw [← Real.rpow_add ha]
        congr 1; ring
      calc 1 / s * Real.Gamma (1 - s) - a / s * (a ^ (s - 1) * Real.Gamma (1 - s))
          = (Real.Gamma (1 - s) / s) * (1 - a * a ^ (s - 1)) := by ring
        _ = (Real.Gamma (1 - s) / s) * (1 - a ^ s) := by rw [ha_pow]
    have h_lhs_eq : (∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-t) * (1 - Real.exp (-t * lam)) * t ^ (-1 - s)) =
        ∫ t in Set.Ioi (0 : ℝ), u t * v' t := by
      congr 1; ext t; rw [h_u_eq t]
    rw [h_lhs_eq, hibp, h_rhs_val]
    field_simp [hs0.ne', hGpos.ne']
    ring
  · intro M Ef EfStar hmono hint_f hint_fstar
    have hcoeff : 0 ≤ s / Real.Gamma (1 - s) := div_nonneg hs0.le hGpos.le
    have hint_le :
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (M - EfStar t) * t ^ (-1 - s)) ≤
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (M - Ef t) * t ^ (-1 - s)) := by
      apply MeasureTheory.setIntegral_mono_on hint_fstar hint_f measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := ht
      have hle : M - EfStar t ≤ M - Ef t := by linarith [hmono t ht]
      have h1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-t)).le
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
    have hmul := mul_le_mul_of_nonneg_left hint_le hcoeff
    linarith
