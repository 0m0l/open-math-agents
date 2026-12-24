import OMAStatements.S_mo_211994
import Mathlib

namespace OMA_H_S
open Filter MeasureTheory OMA.S_mo_211994

theorem mode (a c d k t x : ℝ) : (deriv (fun s => advMode a c d k s x) t + a * deriv (fun y => advMode a c d k t y) x = -c * advMode a c d k t x + d * deriv (deriv (fun y => advMode a c d k t y)) x) := by
  have h1 : HasDerivAt (fun s => advMode a c d k s x) (Real.exp (-(c + d * k ^ 2) * t) * (-(c + d * k ^ 2)) * Real.cos (k * (x - a * t)) + Real.exp (-(c + d * k ^ 2) * t) * (-Real.sin (k * (x - a * t)) * (k * (-a)))) t := by
    unfold advMode
    have e1 : HasDerivAt (fun s => -(c + d * k ^ 2) * s) (-(c + d * k ^ 2)) t := by
      exact ((hasDerivAt_id t).const_mul (-(c + d * k ^ 2))).congr_deriv (mul_one _)
    have e2 : HasDerivAt (fun s => k * (x - a * s)) (k * (-a)) t := by
      exact ((((hasDerivAt_id t).const_mul a).const_sub x).const_mul k).congr_deriv (by ring)
    exact e1.exp.mul e2.cos
  have e3 : ∀ y : ℝ, HasDerivAt (fun y => k * (y - a * t)) k y := fun y => by
    exact (((hasDerivAt_id y).sub_const (a*t)).const_mul k).congr_deriv (mul_one _)
  have h2 : ∀ y, HasDerivAt (fun y => advMode a c d k t y) (Real.exp (-(c + d * k ^ 2) * t) * (-Real.sin (k * (y - a * t)) * k)) y := fun y => by
    unfold advMode
    exact (e3 y).cos.const_mul _
  have h3 : deriv (fun y => advMode a c d k t y) = fun y => Real.exp (-(c + d * k ^ 2) * t) * (-Real.sin (k * (y - a * t)) * k) := funext fun y => (h2 y).deriv
  have h4 : HasDerivAt (fun y => Real.exp (-(c + d * k ^ 2) * t) * (-Real.sin (k * (y - a * t)) * k)) (Real.exp (-(c + d * k ^ 2) * t) * (-(Real.cos (k * (x - a * t)) * k) * k)) x :=
    (((e3 x).sin.neg).mul_const k).const_mul _
  rw [h1.deriv, h3, h4.deriv]
  unfold advMode
  ring

theorem energy (L gamma d₀ : ℝ) (a s D u : ℝ → ℝ) (hL : 0 ≤ L) (ha : ContDiff ℝ 1 a) (hs : Continuous s) (hD : ContDiff ℝ 1 D) (hu : ContDiff ℝ 2 u) (u0 : u 0 = 0) (uL : u L = 0) : (∫ x in (0 : ℝ)..L, u x * (-deriv (fun y => a y * u y) x + s x * u x + deriv (fun y => D y * deriv u y) x) = ∫ x in (0 : ℝ)..L, ((s x - (1 / 2 : ℝ) * deriv a x) * (u x) ^ 2 - D x * (deriv u x) ^ 2)) ∧ ((∀ x ∈ Set.Icc 0 L, s x - (1 / 2 : ℝ) * deriv a x ≤ -gamma) → (∀ x ∈ Set.Icc 0 L, d₀ ≤ D x) → ∫ x in (0 : ℝ)..L, u x * (-deriv (fun y => a y * u y) x + s x * u x + deriv (fun y => D y * deriv u y) x) ≤ -gamma * (∫ x in (0 : ℝ)..L, (u x) ^ 2) - d₀ * (∫ x in (0 : ℝ)..L, (deriv u x) ^ 2)) := by
  have hu1 : ContDiff ℝ 1 (deriv u) := by
    have : ContDiff ℝ (1+1) u := by simpa [one_add_one_eq_two] using hu
    exact (contDiff_succ_iff_deriv.mp this).2.2
  have cu : Continuous u := hu.continuous
  have cu' : Continuous (deriv u) := hu1.continuous
  have ca : Continuous a := ha.continuous
  have ca' : Continuous (deriv a) := ha.continuous_deriv le_rfl
  have cD : Continuous D := hD.continuous
  have hw : ContDiff ℝ 1 (fun y => D y * deriv u y) := hD.mul hu1
  have cw' : Continuous (deriv (fun y => D y * deriv u y)) := hw.continuous_deriv le_rfl
  have du : ∀ x, HasDerivAt u (deriv u x) x := fun x => (hu.differentiable (by norm_num) x).hasDerivAt
  have da : ∀ x, HasDerivAt a (deriv a x) x := fun x => (ha.differentiable (by norm_num) x).hasDerivAt
  have dw : ∀ x, HasDerivAt (fun y => D y * deriv u y) (deriv (fun y => D y * deriv u y) x) x := fun x => (hw.differentiable (by norm_num) x).hasDerivAt
  have dau : ∀ x, deriv (fun y => a y * u y) x = deriv a x * u x + a x * deriv u x := fun x => ((da x).mul (du x)).deriv
  have key : (∫ x in (0 : ℝ)..L, u x * (-deriv (fun y => a y * u y) x + s x * u x + deriv (fun y => D y * deriv u y) x) = ∫ x in (0 : ℝ)..L, ((s x - (1 / 2 : ℝ) * deriv a x) * (u x) ^ 2 - D x * (deriv u x) ^ 2)) := by
    simp only [dau]
    let F := fun x => -(1/2 : ℝ) * (a x * u x ^ 2) + u x * (D x * deriv u x)
    let F' := fun x => -(1/2 : ℝ) * (deriv a x * u x ^ 2 + a x * (2 * u x * deriv u x)) + (deriv u x * (D x * deriv u x) + u x * deriv (fun y => D y * deriv u y) x)
    have dF : ∀ x, HasDerivAt F (F' x) x := fun x => by
      have h2 : HasDerivAt (fun y => u y ^ 2) (2 * u x * deriv u x) x := by
        simpa using (du x).fun_pow 2
      exact (((da x).mul h2).const_mul _).add ((du x).mul (dw x))
    have cF' : Continuous F' := by
      simp only [F']; fun_prop
    have h0 : ∫ x in (0:ℝ)..L, F' x = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dF x) (cF'.intervalIntegrable _ _)]
      simp [F, u0, uL]
    rw [← sub_eq_zero, ← intervalIntegral.integral_sub, ← h0]
    · congr 1; funext x; simp only [F']; ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  refine ⟨key, fun h1 h2 => ?_⟩
  rw [key, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
  · apply intervalIntegral.integral_mono_on hL
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro x hx
      have A := mul_le_mul_of_nonneg_right (h1 x hx) (sq_nonneg (u x))
      have B := mul_le_mul_of_nonneg_right (h2 x hx) (sq_nonneg (deriv u x))
      linarith
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

end OMA_H_S

open Filter OMA.S_mo_211994 in
theorem OMA.solution : type_of% @OMA.S_mo_211994.main := by
  refine ⟨fun a c d k t x => ⟨OMA_H_S.mode a c d k t x, ?_, ?_⟩, fun L g d0 a s D u h1 h2 h3 h4 h5 h6 h7 => OMA_H_S.energy L g d0 a s D u h1 h2 h3 h4 h5 h6 h7, ?_⟩
  · intro hd ht
    unfold advMode
    rw [abs_mul, Real.abs_exp]
    refine le_trans (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)) (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_nonneg (mul_nonneg hd (sq_nonneg k)) ht]
  · intro h
    unfold advMode
    have : Tendsto (fun s => Real.exp (-(c + d * k ^ 2) * s)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    refine squeeze_zero_norm (fun s => ?_) this
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  · intro g t E hE hd ht
    have bound : ∀ t : ℝ, 0 ≤ t → E t ≤ Real.exp (-2 * g * t) * E 0 := by
      intro t ht
      have dG : ∀ r : ℝ, HasDerivAt (fun r => Real.exp (2 * g * r) * E r) (Real.exp (2 * g * r) * (2 * g) * E r + Real.exp (2 * g * r) * deriv E r) r := fun r => by
        have e1 : HasDerivAt (fun r => 2 * g * r) (2 * g) r := by
          exact ((hasDerivAt_id r).const_mul (2 * g)).congr_deriv (mul_one _)
        exact e1.exp.mul (hE r).hasDerivAt
      have anti : AntitoneOn (fun r => Real.exp (2 * g * r) * E r) (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        · exact fun r _ => (dG r).continuousAt.continuousWithinAt
        · exact fun r _ => (dG r).differentiableAt.differentiableWithinAt
        · intro r hr
          rw [interior_Ici] at hr
          rw [(dG r).deriv]
          have := mul_le_mul_of_nonneg_left (hd r (le_of_lt hr)) (Real.exp_pos (2 * g * r)).le
          nlinarith
      have := anti Set.self_mem_Ici ht ht
      simp only [mul_zero, Real.exp_zero, one_mul] at this
      have := mul_le_mul_of_nonneg_left this (Real.exp_pos (-2 * g * t)).le
      rwa [← mul_assoc, ← Real.exp_add, show -2 * g * t + 2 * g * t = 0 by ring, Real.exp_zero, one_mul] at this
    refine ⟨bound t ht, fun hg hpos => ?_⟩
    have lim : Tendsto (fun s => Real.exp (-2 * g * s) * E 0) atTop (nhds 0) := by
      have : Tendsto (fun s => Real.exp (-2 * g * s)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa using this.mul_const (E 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      ((eventually_ge_atTop 0).mono fun s hs => hpos s hs) ((eventually_ge_atTop 0).mono fun s hs => bound s hs)
