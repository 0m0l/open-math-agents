import OMAStatements.S_mo_325047
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Set MeasureTheory intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_325047.main := by
  intro ν
  have hsl : ∀ (f' f'' : ℝ → ℝ) (r : ℝ), 0 < r → HasDerivAt f' (f'' r) r →
      HasDerivAt (fun t : ℝ => t ^ (1 + 2 * ν) * f' t)
        (2 * r ^ (1 + 2 * ν) * ((1 / 2 : ℝ) * f'' r + (1 + 2 * ν) / (2 * r) * f' r)) r := by
    intro f' f'' r hr hf'
    have hpow : HasDerivAt (fun t : ℝ => t ^ (1 + 2 * ν)) ((1 + 2 * ν) * r ^ (1 + 2 * ν - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hr))
    have hmul := hpow.mul hf'
    have hval : 2 * r ^ (1 + 2 * ν) * ((1 / 2 : ℝ) * f'' r + (1 + 2 * ν) / (2 * r) * f' r) =
        (1 + 2 * ν) * r ^ (1 + 2 * ν - 1) * f' r + r ^ (1 + 2 * ν) * f'' r := by
      have hrne : r ≠ 0 := ne_of_gt hr
      have hsub : r ^ (1 + 2 * ν) = r ^ (1 + 2 * ν - 1) * r := by
        have : 1 + 2 * ν = (1 + 2 * ν - 1) + 1 := by ring
        conv_lhs => rw [this, Real.rpow_add hr, Real.rpow_one]
      rw [hsub]
      field_simp [hrne]
      ring
    rw [hval]
    exact hmul
  refine ⟨hsl, ?_, ?_⟩
  · -- Part 2: Scale function s(r) = r^{-2ν}
    intro r hr
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-2 * ν)) (-2 * ν * r ^ (-2 * ν - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hr))
    have h2 : HasDerivAt (fun t : ℝ => -2 * ν * t ^ (-2 * ν - 1))
        (-2 * ν * (-2 * ν - 1) * r ^ (-2 * ν - 2)) r := by
      have hd := (Real.hasDerivAt_rpow_const (p := -2 * ν - 1) (Or.inl (ne_of_gt hr))).const_mul (-2 * ν)
      have hexp : -2 * ν - 1 - 1 = -2 * ν - 2 := by ring
      have hval : -2 * ν * (-2 * ν - 1) * r ^ (-2 * ν - 2) =
          -2 * ν * ((-2 * ν - 1) * r ^ (-2 * ν - 1 - 1)) := by
        rw [hexp]; ring
      rw [hval]
      exact hd
    refine ⟨h1, h2, ?_⟩
    have hrne : r ≠ 0 := ne_of_gt hr
    have hpow : r ^ (-2 * ν - 1) = r ^ (-2 * ν - 2) * r := by
      have : -2 * ν - 1 = (-2 * ν - 2) + 1 := by ring
      conv_lhs => rw [this, Real.rpow_add hr, Real.rpow_one]
    rw [hpow]
    field_simp [hrne]
    ring
  · -- Part 3: Integration by parts against speed measure 2 r^{1+2ν} dr
    intro ε R f' f'' g g' hε hεR hf'_cont hf''_cont hg_cont hg'_cont hf'_deriv hg_deriv
    have hpos_on : ∀ r ∈ Icc ε R, 0 < r := fun r hr => lt_of_lt_of_le hε hr.1
    have hpow_cont : ContinuousOn (fun r : ℝ => r ^ (1 + 2 * ν)) (Icc ε R) := fun r hr =>
      (Real.continuousAt_rpow_const r (1 + 2 * ν) (Or.inl (ne_of_gt (hpos_on r hr)))).continuousWithinAt
    let u : ℝ → ℝ := fun r => g r
    let u' : ℝ → ℝ := fun r => g' r
    let v : ℝ → ℝ := fun r => r ^ (1 + 2 * ν) * f' r
    let v' : ℝ → ℝ := fun r =>
      2 * r ^ (1 + 2 * ν) * ((1 / 2 : ℝ) * f'' r + (1 + 2 * ν) / (2 * r) * f' r)
    have hv_cont : ContinuousOn v (Icc ε R) := hpow_cont.mul hf'_cont
    have hv'_cont : ContinuousOn v' (Icc ε R) := by
      refine (continuousOn_const.mul hpow_cont).mul ?_
      refine (continuousOn_const.mul hf''_cont).add ?_
      have hdiv : ContinuousOn (fun r : ℝ => (1 + 2 * ν) / (2 * r)) (Icc ε R) :=
        continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          (fun r hr => mul_ne_zero two_ne_zero (ne_of_gt (hpos_on r hr)))
      exact hdiv.mul hf'_cont
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := ε) (b := R) (u := u) (u' := u') (v := v) (v' := v')
      (by rwa [uIcc_of_le hεR])
      (by rwa [uIcc_of_le hεR])
      (fun r hr => by
        rw [min_eq_left hεR, max_eq_right hεR] at hr
        exact hg_deriv r hr)
      (fun r hr => by
        rw [min_eq_left hεR, max_eq_right hεR] at hr
        exact hsl f' f'' r (lt_trans hε hr.1) (hf'_deriv r hr))
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hεR]))
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hεR]))
    have hlhs : (∫ r in ε..R, ((1 / 2 : ℝ) * f'' r + (1 + 2 * ν) / (2 * r) * f' r) *
          g r * (2 * r ^ (1 + 2 * ν))) = ∫ r in ε..R, u r * v' r := by
      refine intervalIntegral.integral_congr fun r _ => ?_
      dsimp only [u, v']
      ring
    have hrhs : (∫ r in ε..R, u' r * v r) = ∫ r in ε..R, r ^ (1 + 2 * ν) * f' r * g' r := by
      refine intervalIntegral.integral_congr fun r _ => ?_
      dsimp only [u', v]
      ring
    rw [hlhs, hibp, hrhs]
    dsimp only [u, v]
    ring
