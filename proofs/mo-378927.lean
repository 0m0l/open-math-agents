import OMAStatements.S_mo_378927
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_378927 MeasureTheory

namespace OMA.P_mo_378927

private lemma duhamelU_split {lam : ℝ} (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    duhamelU lam g t =
      (1 / Real.sqrt lam) *
        (Real.sin (Real.sqrt lam * t) * (∫ s in (0 : ℝ)..t, Real.cos (Real.sqrt lam * s) * g s) -
         Real.cos (Real.sqrt lam * t) * (∫ s in (0 : ℝ)..t, Real.sin (Real.sqrt lam * s) * g s)) := by
  set ω := Real.sqrt lam
  unfold duhamelU
  congr 1
  have hfun : (fun s => Real.sin (ω * (t - s)) * g s) =
      fun s => Real.sin (ω * t) * (Real.cos (ω * s) * g s) -
        Real.cos (ω * t) * (Real.sin (ω * s) * g s) := by
    funext s
    have hsub : ω * (t - s) = ω * t - ω * s := by ring
    rw [hsub, Real.sin_sub]
    ring
  rw [hfun]
  have hc1 : Continuous (fun s => Real.cos (ω * s) * g s) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hg
  have hc2 : Continuous (fun s => Real.sin (ω * s) * g s) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hg
  have hi1 : IntervalIntegrable (fun s => Real.sin (ω * t) * (Real.cos (ω * s) * g s)) volume 0 t :=
    (continuous_const.mul hc1).intervalIntegrable 0 t
  have hi2 : IntervalIntegrable (fun s => Real.cos (ω * t) * (Real.sin (ω * s) * g s)) volume 0 t :=
    (continuous_const.mul hc2).intervalIntegrable 0 t
  rw [intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma duhamelV_split {lam : ℝ} (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    duhamelV lam g t =
      Real.cos (Real.sqrt lam * t) * (∫ s in (0 : ℝ)..t, Real.cos (Real.sqrt lam * s) * g s) +
      Real.sin (Real.sqrt lam * t) * (∫ s in (0 : ℝ)..t, Real.sin (Real.sqrt lam * s) * g s) := by
  set ω := Real.sqrt lam
  unfold duhamelV
  have hfun : (fun s => Real.cos (ω * (t - s)) * g s) =
      fun s => Real.cos (ω * t) * (Real.cos (ω * s) * g s) +
        Real.sin (ω * t) * (Real.sin (ω * s) * g s) := by
    funext s
    have hsub : ω * (t - s) = ω * t - ω * s := by ring
    rw [hsub, Real.cos_sub]
    ring
  rw [hfun]
  have hc1 : Continuous (fun s => Real.cos (ω * s) * g s) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hg
  have hc2 : Continuous (fun s => Real.sin (ω * s) * g s) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hg
  have hi1 : IntervalIntegrable (fun s => Real.cos (ω * t) * (Real.cos (ω * s) * g s)) volume 0 t :=
    (continuous_const.mul hc1).intervalIntegrable 0 t
  have hi2 : IntervalIntegrable (fun s => Real.sin (ω * t) * (Real.sin (ω * s) * g s)) volume 0 t :=
    (continuous_const.mul hc2).intervalIntegrable 0 t
  rw [intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma cauchy_schwarz_zero_t {t : ℝ} (ht : 0 ≤ t) {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ s in (0 : ℝ)..t, h s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, (h s) ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · set I := ∫ s in (0 : ℝ)..t, h s
    set J := ∫ s in (0 : ℝ)..t, (h s) ^ 2
    set c := I / t
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (h s - c) ^ 2 :=
      intervalIntegral.integral_nonneg ht fun s _ => sq_nonneg _
    have hexp : ∫ s in (0 : ℝ)..t, (h s - c) ^ 2 = J - 2 * c * I + t * c ^ 2 := by
      have hfun : (fun s => (h s - c) ^ 2) = fun s => ((h s) ^ 2 - (2 * c) * h s) + c ^ 2 := by
        funext s; ring
      rw [hfun]
      have hi2 : IntervalIntegrable (fun s => (h s) ^ 2) volume 0 t :=
        (hh.pow 2).intervalIntegrable 0 t
      have himid : IntervalIntegrable (fun s => (2 * c) * h s) volume 0 t :=
        (continuous_const.mul hh).intervalIntegrable 0 t
      rw [intervalIntegral.integral_add (hi2.sub himid) intervalIntegrable_const,
        intervalIntegral.integral_sub hi2 himid,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [hexp] at hnn
    have hmul := mul_nonneg ht hnn
    have hsimp : t * (J - 2 * c * I + t * c ^ 2) = t * J - I ^ 2 := by
      have htne : t ≠ 0 := ne_of_gt ht_pos
      simp only [c]
      field_simp [htne]
      ring
    linarith

end OMA.P_mo_378927

theorem OMA.solution : type_of% @OMA.S_mo_378927.main := by
  intro lam hlam g hg
  set ω := Real.sqrt lam
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hlam
  have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
  have hω_sq : ω ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
  have hc_cos : Continuous (fun s => Real.cos (ω * s) * g s) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hg
  have hc_sin : Continuous (fun s => Real.sin (ω * s) * g s) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hg
  have hC : ∀ t : ℝ, HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, Real.cos (ω * s) * g s)
      (Real.cos (ω * t) * g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc_cos.intervalIntegrable 0 t)
      (hc_cos.stronglyMeasurableAtFilter volume (nhds t)) hc_cos.continuousAt
  have hS : ∀ t : ℝ, HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, Real.sin (ω * s) * g s)
      (Real.sin (ω * t) * g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc_sin.intervalIntegrable 0 t)
      (hc_sin.stronglyMeasurableAtFilter volume (nhds t)) hc_sin.continuousAt
  have hsin : ∀ t : ℝ, HasDerivAt (fun r => Real.sin (ω * r)) (ω * Real.cos (ω * t)) t := by
    intro t
    have hlin : HasDerivAt (fun r => ω * r) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h1 := hlin.sin
    convert h1 using 1
    ring
  have hcos : ∀ t : ℝ, HasDerivAt (fun r => Real.cos (ω * r)) (-ω * Real.sin (ω * t)) t := by
    intro t
    have hlin : HasDerivAt (fun r => ω * r) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h1 := hlin.cos
    convert h1 using 1
    ring
  refine ⟨by simp [duhamelU], by simp [duhamelV], ?_, ?_, ?_⟩
  · intro t
    have hfun : duhamelU lam g = fun r =>
        (1 / ω) *
          (Real.sin (ω * r) * (∫ s in (0 : ℝ)..r, Real.cos (ω * s) * g s) -
           Real.cos (ω * r) * (∫ s in (0 : ℝ)..r, Real.sin (ω * s) * g s)) :=
      funext (OMA.P_mo_378927.duhamelU_split g hg)
    rw [hfun, OMA.P_mo_378927.duhamelV_split g hg t]
    have h1 := (hsin t).mul (hC t)
    have h2 := (hcos t).mul (hS t)
    have hsub : HasDerivAt
        (fun r => Real.sin (ω * r) * (∫ s in (0 : ℝ)..r, Real.cos (ω * s) * g s) -
          Real.cos (ω * r) * (∫ s in (0 : ℝ)..r, Real.sin (ω * s) * g s))
        ((ω * Real.cos (ω * t) * (∫ s in (0 : ℝ)..t, Real.cos (ω * s) * g s) +
          Real.sin (ω * t) * (Real.cos (ω * t) * g t)) -
         (-ω * Real.sin (ω * t) * (∫ s in (0 : ℝ)..t, Real.sin (ω * s) * g s) +
          Real.cos (ω * t) * (Real.sin (ω * t) * g t))) t :=
      h1.sub h2
    have htot := hsub.const_mul (1 / ω)
    have hderiv_eq : (1 / ω) *
        ((ω * Real.cos (ω * t) * (∫ s in (0 : ℝ)..t, Real.cos (ω * s) * g s) +
          Real.sin (ω * t) * (Real.cos (ω * t) * g t)) -
         (-ω * Real.sin (ω * t) * (∫ s in (0 : ℝ)..t, Real.sin (ω * s) * g s) +
          Real.cos (ω * t) * (Real.sin (ω * t) * g t))) =
        Real.cos (ω * t) * (∫ s in (0 : ℝ)..t, Real.cos (ω * s) * g s) +
        Real.sin (ω * t) * (∫ s in (0 : ℝ)..t, Real.sin (ω * s) * g s) := by
      field_simp [hω_ne]
      ring
    rwa [hderiv_eq] at htot
  · intro t
    have hfun : duhamelV lam g = fun r =>
        Real.cos (ω * r) * (∫ s in (0 : ℝ)..r, Real.cos (ω * s) * g s) +
        Real.sin (ω * r) * (∫ s in (0 : ℝ)..r, Real.sin (ω * s) * g s) :=
      funext (OMA.P_mo_378927.duhamelV_split g hg)
    rw [hfun, OMA.P_mo_378927.duhamelU_split g hg t]
    have h1 := (hcos t).mul (hC t)
    have h2 := (hsin t).mul (hS t)
    have hadd : HasDerivAt
        (fun r => Real.cos (ω * r) * (∫ s in (0 : ℝ)..r, Real.cos (ω * s) * g s) +
          Real.sin (ω * r) * (∫ s in (0 : ℝ)..r, Real.sin (ω * s) * g s))
        ((-ω * Real.sin (ω * t) * (∫ s in (0 : ℝ)..t, Real.cos (ω * s) * g s) +
          Real.cos (ω * t) * (Real.cos (ω * t) * g t)) +
         (ω * Real.cos (ω * t) * (∫ s in (0 : ℝ)..t, Real.sin (ω * s) * g s) +
          Real.sin (ω * t) * (Real.sin (ω * t) * g t))) t :=
      h1.add h2
    convert hadd using 1
    have htrig : Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (ω * t)
    simp only [show Real.sqrt lam = ω from rfl]
    rw [← hω_sq]
    field_simp [hω_ne]
    linear_combination -g t * htrig
  · intro t ht
    constructor
    · unfold duhamelU
      have hcs := OMA.P_mo_378927.cauchy_schwarz_zero_t (h := fun s => Real.sin (ω * (t - s)) * g s) ht
        ((Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul hg)
      have hmono : ∫ s in (0 : ℝ)..t, (Real.sin (ω * (t - s)) * g s) ^ 2 ≤
          ∫ s in (0 : ℝ)..t, (g s) ^ 2 := by
        have hi1 : IntervalIntegrable (fun s => (Real.sin (ω * (t - s)) * g s) ^ 2) volume 0 t :=
          (((Real.continuous_sin.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).mul hg).pow 2).intervalIntegrable 0 t
        have hi2 : IntervalIntegrable (fun s => (g s) ^ 2) volume 0 t :=
          (hg.pow 2).intervalIntegrable 0 t
        refine intervalIntegral.integral_mono_on ht hi1 hi2 fun s _ => ?_
        have hsin_le : Real.sin (ω * (t - s)) ^ 2 ≤ 1 := by
          have := Real.sin_sq_le_one (ω * (t - s))
          exact this
        rw [mul_pow]
        nlinarith [sq_nonneg (g s)]
      have h1 : (∫ s in (0 : ℝ)..t, Real.sin (ω * (t - s)) * g s) ^ 2 ≤
          t * ∫ s in (0 : ℝ)..t, (g s) ^ 2 :=
        le_trans hcs (mul_le_mul_of_nonneg_left hmono ht)
      rw [mul_pow, one_div, inv_pow, hω_sq]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hlam))
      have heq : lam⁻¹ * (t * ∫ s in (0 : ℝ)..t, (g s) ^ 2) =
          (t / lam) * ∫ s in (0 : ℝ)..t, (g s) ^ 2 := by ring
      linarith
    · unfold duhamelV
      have hcs := OMA.P_mo_378927.cauchy_schwarz_zero_t (h := fun s => Real.cos (ω * (t - s)) * g s) ht
        ((Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul hg)
      have hmono : ∫ s in (0 : ℝ)..t, (Real.cos (ω * (t - s)) * g s) ^ 2 ≤
          ∫ s in (0 : ℝ)..t, (g s) ^ 2 := by
        have hi1 : IntervalIntegrable (fun s => (Real.cos (ω * (t - s)) * g s) ^ 2) volume 0 t :=
          (((Real.continuous_cos.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).mul hg).pow 2).intervalIntegrable 0 t
        have hi2 : IntervalIntegrable (fun s => (g s) ^ 2) volume 0 t :=
          (hg.pow 2).intervalIntegrable 0 t
        refine intervalIntegral.integral_mono_on ht hi1 hi2 fun s _ => ?_
        have hcos_le : Real.cos (ω * (t - s)) ^ 2 ≤ 1 := Real.cos_sq_le_one (ω * (t - s))
        rw [mul_pow]
        nlinarith [sq_nonneg (g s)]
      have h1 : (∫ s in (0 : ℝ)..t, Real.cos (ω * (t - s)) * g s) ^ 2 ≤
          t * ∫ s in (0 : ℝ)..t, (g s) ^ 2 :=
        le_trans hcs (mul_le_mul_of_nonneg_left hmono ht)
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hlam)
      have heq : (t * ∫ s in (0 : ℝ)..t, (g s) ^ 2) / lam =
          (t / lam) * ∫ s in (0 : ℝ)..t, (g s) ^ 2 := by ring
      linarith
