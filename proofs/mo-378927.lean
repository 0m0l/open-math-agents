import OMAStatements.S_mo_378927
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open MeasureTheory
open OMA.S_mo_378927

namespace OMA.P_mo_378927

theorem integral_sq_bound {k g : ℝ → ℝ} (hk : Continuous k) (hg : Continuous g)
    (hb : ∀ s, |k s| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, k s * g s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, (g s) ^ 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  let a := ∫ s in (0 : ℝ)..t, k s * g s
  have hl : Continuous (fun s => (2 * t * a) * (k s * g s)) :=
    continuous_const.mul (hk.mul hg)
  have hr : Continuous (fun s => t ^ 2 * (g s) ^ 2 + a ^ 2) :=
    (continuous_const.mul (hg.pow 2)).add continuous_const
  have hi := intervalIntegral.integral_mono_on (μ := volume) ht.le (hl.intervalIntegrable 0 t)
    (hr.intervalIntegrable 0 t) (fun s _ => by
      have hsq : (k s * g s) ^ 2 ≤ (g s) ^ 2 := by
        apply sq_le_sq.mpr
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb s) (abs_nonneg (g s))
      have hscaled := mul_le_mul_of_nonneg_left hsq (sq_nonneg t)
      nlinarith only [hscaled, sq_nonneg (t * (k s * g s) - a)])
  rw [intervalIntegral.integral_add (f := fun s => t ^ 2 * (g s) ^ 2)
    (g := fun _ => a ^ 2) ((continuous_const.mul (hg.pow 2)).intervalIntegrable 0 t)
    (continuous_const.intervalIntegrable 0 t)] at hi
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  change (2 * t * a) * a ≤ t ^ 2 * (∫ s in (0 : ℝ)..t, (g s) ^ 2) + t * a ^ 2 at hi
  change a ^ 2 ≤ _
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [hi]

theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

end OMA.P_mo_378927

open OMA.P_mo_378927

theorem OMA.solution : type_of% @OMA.S_mo_378927.main := by
  intro lam hlam g hg
  let w := Real.sqrt lam
  have hw : 0 < w := Real.sqrt_pos.2 hlam
  have hw2 : w ^ 2 = lam := Real.sq_sqrt hlam.le
  let c : ℝ → ℝ := fun s => Real.cos (w * s) * g s
  let s : ℝ → ℝ := fun x => Real.sin (w * x) * g x
  have hc : Continuous c := (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hg
  have hs : Continuous s := (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hg
  let C := fun t : ℝ => ∫ x in (0 : ℝ)..t, c x
  let S := fun t : ℝ => ∫ x in (0 : ℝ)..t, s x
  have hu : duhamelU lam g = fun t => (1 / w) * (Real.sin (w * t) * C t -
      Real.cos (w * t) * S t) := by
    funext t
    change (1 / w) * (∫ x in (0 : ℝ)..t, Real.sin (w * (t - x)) * g x) = _
    congr 1
    calc
      _ = ∫ x in (0 : ℝ)..t, Real.sin (w * t) * c x - Real.cos (w * t) * s x := by
        apply intervalIntegral.integral_congr
        intro x _
        simp only [mul_sub, Real.sin_sub, c, s]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (f := fun x => Real.sin (w * t) * c x)
          (g := fun x => Real.cos (w * t) * s x) ((continuous_const.mul hc).intervalIntegrable 0 t)
          ((continuous_const.mul hs).intervalIntegrable 0 t)]
        simp only [intervalIntegral.integral_const_mul, C, S]
  have hv : duhamelV lam g = fun t => Real.cos (w * t) * C t +
      Real.sin (w * t) * S t := by
    funext t
    change (∫ x in (0 : ℝ)..t, Real.cos (w * (t - x)) * g x) = _
    calc
      _ = ∫ x in (0 : ℝ)..t, Real.cos (w * t) * c x + Real.sin (w * t) * s x := by
        apply intervalIntegral.integral_congr
        intro x _
        simp only [mul_sub, Real.cos_sub, c, s]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (f := fun x => Real.cos (w * t) * c x)
          (g := fun x => Real.sin (w * t) * s x) ((continuous_const.mul hc).intervalIntegrable 0 t)
          ((continuous_const.mul hs).intervalIntegrable 0 t)]
        simp only [intervalIntegral.integral_const_mul, C, S]
  have derivs (t : ℝ) :
      HasDerivAt (duhamelU lam g) (duhamelV lam g t) t ∧
      HasDerivAt (duhamelV lam g) (g t - lam * duhamelU lam g t) t := by
    have dw := (hasDerivAt_id t).const_mul w
    have ds : HasDerivAt (fun x => Real.sin (w * x)) (Real.cos (w * t) * w) t := by
      simpa only [mul_one, Function.comp_def] using! (Real.hasDerivAt_sin (w * t)).comp t dw
    have dc : HasDerivAt (fun x => Real.cos (w * x)) (-Real.sin (w * t) * w) t := by
      simpa only [mul_one, Function.comp_def] using! (Real.hasDerivAt_cos (w * t)).comp t dw
    have dC : HasDerivAt C (c t) t := primitive_deriv hc t
    have dS : HasDerivAt S (s t) t := primitive_deriv hs t
    rw [hu, hv]
    constructor
    · convert (((ds.mul dC).sub (dc.mul dS)).const_mul (1 / w)) using 1 <;> try rfl
      simp only [c, s, mul_one]
      field_simp [hw.ne'] <;> ring
    · convert ((dc.mul dC).add (ds.mul dS)) using 1 <;> try rfl
      simp only [c, s, mul_one, ← hw2]
      field_simp [hw.ne']
      linear_combination (-g t) * Real.sin_sq_add_cos_sq (w * t)
  refine ⟨by simp [duhamelU], by simp [duhamelV], fun t => (derivs t).1,
    fun t => (derivs t).2, ?_⟩
  intro t ht
  have hsin := integral_sq_bound
    (k := fun x => Real.sin (w * (t - x)))
    (Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    hg (fun _ => Real.abs_sin_le_one _) ht
  have hcos := integral_sq_bound
    (k := fun x => Real.cos (w * (t - x)))
    (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    hg (fun _ => Real.abs_cos_le_one _) ht
  constructor
  · unfold duhamelU
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hlam.le, one_div, ← div_eq_inv_mul,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsin hlam.le
  · unfold duhamelV
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hcos hlam.le
