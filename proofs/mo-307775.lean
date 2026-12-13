import OMAStatements.S_mo_307775
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307775.main := by
  intro M
  have hpi := Real.pi_pos
  set N : ℕ := ⌈M / Real.pi⌉₊ + 1 with hNdef
  have hN : M / Real.pi < N := by
    rw [hNdef]; push_cast; linarith [Nat.le_ceil (M / Real.pi)]
  have hNpos : (0 : ℝ) < N := by rw [hNdef]; positivity
  set w : ℝ := 2 * Real.pi * N with hw
  have hwpos : 0 < w := by positivity
  have dx : ∀ t, HasDerivAt (fun t => 1/2 + Real.cos (w * t) / 2) (-(w/2) * Real.sin (w * t)) t := by
    intro t
    have := (((hasDerivAt_id t).const_mul w).cos.div_const 2).const_add (1/2 : ℝ)
    exact this.congr_deriv (by simp only [id]; ring)
  have dy : ∀ t, HasDerivAt (fun t => 1/2 + Real.sin (w * t) / 2) ((w/2) * Real.cos (w * t)) t := by
    intro t
    have := (((hasDerivAt_id t).const_mul w).sin.div_const 2).const_add (1/2 : ℝ)
    exact this.congr_deriv (by simp only [id]; ring)
  have ddx : ∀ t, HasDerivAt (fun t => -(w/2) * Real.sin (w * t)) (-(w^2/2) * Real.cos (w * t)) t := by
    intro t
    have := (((hasDerivAt_id t).const_mul w).sin.const_mul (-(w/2)))
    exact this.congr_deriv (by simp only [id]; ring)
  have ddy : ∀ t, HasDerivAt (fun t => (w/2) * Real.cos (w * t)) (-(w^2/2) * Real.sin (w * t)) t := by
    intro t
    have := (((hasDerivAt_id t).const_mul w).cos.const_mul (w/2))
    exact this.congr_deriv (by simp only [id]; ring)
  have Dx : deriv (fun t => 1/2 + Real.cos (w * t) / 2) = fun t => -(w/2) * Real.sin (w * t) :=
    funext fun t => (dx t).deriv
  have Dy : deriv (fun t => 1/2 + Real.sin (w * t) / 2) = fun t => (w/2) * Real.cos (w * t) :=
    funext fun t => (dy t).deriv
  have hsp : ∀ t, OMA.S_mo_307775.speed (fun t => 1/2 + Real.cos (w * t) / 2) (fun t => 1/2 + Real.sin (w * t) / 2) t
      = w / 2 := by
    intro t
    unfold OMA.S_mo_307775.speed
    rw [Dx, Dy]
    have : (-(w/2) * Real.sin (w * t)) ^ 2 + ((w/2) * Real.cos (w * t)) ^ 2 = (w/2) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (w * t)
      linear_combination (w/2)^2 * this
    rw [this, Real.sqrt_sq (by positivity)]
  have hper : ∀ t, w * (t + 1) = w * t + N * (2 * Real.pi) := by intro t; rw [hw]; ring
  refine ⟨fun t => 1/2 + Real.cos (w * t) / 2, fun t => 1/2 + Real.sin (w * t) / 2,
    fun k => ?_, fun k => ?_, fun t => ?_, fun t => ?_, fun t _ => ⟨?_, ?_, ?_⟩, fun t => ?_⟩
  · exact contDiff_const.add ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const 2)
  · exact contDiff_const.add ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 2)
  · simp only [hper, Real.cos_add_nat_mul_two_pi]
  · simp only [hper, Real.sin_add_nat_mul_two_pi]
  · constructor <;> nlinarith [Real.neg_one_le_cos (w * t), Real.cos_le_one (w * t)]
  · constructor <;> nlinarith [Real.neg_one_le_sin (w * t), Real.sin_le_one (w * t)]
  · rw [hsp, hw]
    have := (div_lt_iff₀ hpi).mp hN
    linarith
  · unfold OMA.S_mo_307775.curvature
    rw [hsp, Dx, Dy, funext fun t => (ddx t).deriv, funext fun t => (ddy t).deriv]
    have h1 : -(w / 2) * Real.sin (w * t) * (-(w ^ 2 / 2) * Real.sin (w * t)) -
        w / 2 * Real.cos (w * t) * (-(w ^ 2 / 2) * Real.cos (w * t)) = (w/2) ^ 3 * 2 := by
      have := Real.sin_sq_add_cos_sq (w * t)
      linear_combination (w ^ 3 / 4) * this
    rw [h1, abs_of_pos (by positivity)]
    field_simp
