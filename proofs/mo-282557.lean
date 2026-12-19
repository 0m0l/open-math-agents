import OMAStatements.S_mo_282557
import Mathlib

open OMA.S_mo_282557 in
theorem OMA.solution : type_of% @OMA.S_mo_282557.main := by
  have hb0 : ∀ (a : ℝ) (u : State) (f : Input) (t : ℝ) (x : X),
      sol a 0 u f t x = Real.exp (a * t) * u (x - (t : X)) := by
    intro a u f t x; simp [sol]
  have hf0 : ∀ (a b : ℝ) (u : State) (t : ℝ) (x : X),
      sol a b u 0 t x = Real.exp (a * t) * u (x - (t : X)) := by
    intro a b u t x; simp [sol]
  refine ⟨⟨fun u t ht x => ?_, fun T hT h => ?_, fun T hT h => ?_⟩, fun T hT u v => ?_, fun h => ?_⟩
  · rw [hb0, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [show (-1) * t = -t by ring]
    exact mul_le_mul_of_nonneg_left (by simpa using u.norm_coe_le_norm (x - (t : X)))
      (Real.exp_pos _).le
  · obtain ⟨f, hf⟩ := h (ContinuousMap.const _ 1) 1 one_pos
    have := hf 0
    rw [hb0] at this
    simp at this
  · obtain ⟨f, hf⟩ := h (ContinuousMap.const _ 1)
    have := hf 0
    rw [hb0] at this
    simp at this
  · let F : Input := ⟨fun p => (v (p.2 + ((T - p.1 : ℝ) : X)) - u (p.2 - ((p.1 : ℝ) : X))) / T,
      by fun_prop⟩
    refine ⟨F, fun x => ?_⟩
    have hint : ∀ s : ℝ, Real.exp (0 * (T - s)) * 1 * F (s, x - ((T - s : ℝ) : X)) =
        (v x - u (x - (T : X))) / T := by
      intro s
      simp only [zero_mul, Real.exp_zero, one_mul, F, ContinuousMap.coe_mk, sub_add_cancel]
      congr 3
      rw [sub_sub, ← AddCircle.coe_add]
      ring_nf
    show Real.exp (0 * T) * u (x - (T : X)) + ∫ s in (0:ℝ)..T,
      Real.exp (0 * (T - s)) * 1 * F (s, x - ((T - s : ℝ) : X)) = v x
    rw [intervalIntegral.integral_congr (g := fun _ => (v x - u (x - (T : X))) / T)
      (fun s _ => hint s)]
    rw [intervalIntegral.integral_const, smul_eq_mul, zero_mul, Real.exp_zero, one_mul, sub_zero]
    field_simp
    ring
  · have := h (ContinuousMap.const _ 1)
    simp only [hf0, zero_mul, Real.exp_zero, one_mul, ContinuousMap.const_apply] at this
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)
