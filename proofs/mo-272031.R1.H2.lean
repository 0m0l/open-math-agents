import OMAReductions.R_mo_272031_R1
import Mathlib

/-!
# Gaussian derivative bounds from two finite-interval barriers

Step mo-272031.R1.H2. Credit: @samuelkahessay.
The one-dimensional obstruction in the parent proof by @kent234535
uses the derivative of x u(x) (see PR #264477). Here two explicit Gaussian primitives
give a strict bound for signed C¹ functions and arbitrary centers and scales.
-/

namespace OMA.GaussianSlice

open Set MeasureTheory Real
open scoped ContDiff

private noncomputable def weight (a c x : ℝ) := Real.exp (-(a * (x-c)^2))

private noncomputable def barrier (u : ℝ → ℝ) (a c s x : ℝ) :=
  (x-c)*u x - s/2 * weight a c x

private theorem barrier_deriv {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (a c s x : ℝ) :
    HasDerivAt (barrier u a c s)
      (u x + (x-c)*(deriv u x + s*a*weight a c x)) x := by
  have hx : HasDerivAt (fun t : ℝ => t-c) 1 x := (hasDerivAt_id' x).sub_const c
  have he : HasDerivAt (weight a c) (weight a c x * (-(a * (2*(x-c))))) x := by
    unfold weight
    simpa using (((hx.pow 2).const_mul a).neg.exp)
  have hd := (hx.mul (hu.differentiable (by simp) x).hasDerivAt).sub (he.const_mul (s/2))
  rw [show u x + (x-c)*(deriv u x + s*a*weight a c x) =
      (1*u x + (x-c)*deriv u x) - s/2*(weight a c x * (-(a * (2*(x-c))))) by ring]
  exact hd

private theorem compare_slice {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (a c s : ℝ) {l r : ℝ} (hlr : l ≤ r)
    (h : ∀ x ∈ Icc l r, 0 ≤ (x-c)*(deriv u x + s*a*weight a c x)) :
    (∫ x in l..r, u x) ≤ barrier u a c s r - barrier u a c s l := by
  have hf : Continuous (fun x => u x + (x-c)*(deriv u x + s*a*weight a c x)) := by
    have := hu.continuous
    have := hu.continuous_deriv_one
    unfold weight
    fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => barrier_deriv hu a c s x) (hf.intervalIntegrable l r)
  rw [← he]
  exact intervalIntegral.integral_mono_on hlr (hu.continuous.intervalIntegrable l r)
    (hf.intervalIntegrable l r) (fun x hx => le_add_of_nonneg_right (h x hx))

/-- A finite interval costs a positive Gaussian boundary term at either end. -/
theorem mass_bound {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {a c l r : ℝ} (hl : l ≤ c) (hr : c ≤ r) (hL : u l = 0) (hR : u r = 0)
    (h : ∀ x, Real.exp (a*(x-c)^2) * |deriv u x| ≤ a) :
    (∫ x in l..r, u x) ≤ 1 - (weight a c l + weight a c r)/2 := by
  have bound (x : ℝ) : |deriv u x| ≤ a*weight a c x := by
    rw [weight, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h x
  have hlft := compare_slice hu a c (-1) hl (by
    intro x hx
    refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.2) ?_
    linarith only [(abs_le.mp (bound x)).2])
  have hrgt := compare_slice hu a c 1 hr (by
    intro x hx
    refine mul_nonneg (sub_nonneg.mpr hx.1) ?_
    linarith only [(abs_le.mp (bound x)).1])
  have hcc : weight a c c = 1 := by simp [weight]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hu.continuous.intervalIntegrable l c) (hu.continuous.intervalIntegrable c r)]
  refine (add_le_add hlft hrgt).trans_eq ?_
  simp only [barrier,hcc,hL,hR]
  ring

/-- No sign assumption, and the same constant works at every translation. -/
theorem large_derivative {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    (hi : 1 ≤ ∫ x : ℝ, u x) (a c : ℝ) :
    ∃ x : ℝ, a < Real.exp (a*(x-c)^2) * |deriv u x| := by
  obtain ⟨B,hB⟩ := hs.isCompact.isBounded.subset_ball c
  let R := |B| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hBR : B < R := by dsimp [R]; linarith [le_abs_self B]
  have hwin : Function.support u ⊆ Ioo (c-R) (c+R) := by
    intro x hx
    have hm := Metric.mem_ball.mp (hB (subset_closure hx))
    rw [Real.dist_eq, abs_lt] at hm
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hl : u (c-R) = 0 := by
    by_contra hz
    exact lt_irrefl _ (hwin (Function.mem_support.mpr hz)).1
  have hr : u (c+R) = 0 := by
    by_contra hz
    exact lt_irrefl _ (hwin (Function.mem_support.mpr hz)).2
  by_contra! h
  have H := mass_bound hu (a := a) (c := c) (by linarith : c-R ≤ c)
    (by linarith : c ≤ c+R) hl hr h
  rw [intervalIntegral.integral_eq_integral_of_support_subset
    (hwin.trans Ioo_subset_Ioc_self)] at H
  have hp : 0 < weight a c (c-R) + weight a c (c+R) := by unfold weight; positivity
  linarith

end OMA.GaussianSlice

theorem OMA.solution : OMA.R_mo_272031_R1.H2 := by
  refine ⟨1, one_pos, ?_⟩
  intro u hu hs _ hi
  obtain ⟨x,hx⟩ := OMA.GaussianSlice.large_derivative (hu.of_le (by simp)) hs hi.ge 1 0
  exact ⟨x, by simpa using hx.le⟩
