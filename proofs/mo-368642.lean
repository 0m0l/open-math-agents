import OMAStatements.S_mo_368642

open Set Filter OMA.S_mo_368642
open scoped Topology
noncomputable section

theorem OMA.solution : type_of% @OMA.S_mo_368642.main := by
  let f : ℂ → ℝ := fun z => 1 + Real.sqrt |‖z‖ - 1|
  refine ⟨f, by fun_prop, ?_, ?_⟩
  · intro z hz
    simp [f, mem_sphere_zero_iff_norm.mp hz]
  have eval (t : ℝ) (ht : 0 ≤ t) :
      diskBoundaryIntegral f t = 2 * Real.pi * ((1 + t) * (1 + Real.sqrt t)) := by
    have hr : 0 ≤ 1 + t := by positivity
    unfold diskBoundaryIntegral
    simp only [f, deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
      abs_of_nonneg hr, add_sub_cancel_left, abs_of_nonneg ht, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    ring
  have hzero : diskBoundaryIntegral f 0 = 2 * Real.pi := by simp [eval 0 le_rfl]
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hroot : Tendsto (fun t : ℝ => Real.sqrt t⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_inv_nhdsGT_zero
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  refine tendsto_atTop_mono' _ ?_ (tendsto_const_nhds.pos_mul_atTop hp hroot)
  filter_upwards [hpos] with t ht
  rw [eval t ht.le, hzero, Real.sqrt_inv]
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  rw [le_div_iff₀ ht]
  have hh : (Real.sqrt t)⁻¹ * t = Real.sqrt t := by
    field_simp [ne_of_gt hs]
    exact (Real.sq_sqrt ht.le).symm
  calc
    (2 * Real.pi * (Real.sqrt t)⁻¹) * t = 2 * Real.pi * Real.sqrt t := by rw [mul_assoc, hh]
    _ ≤ 2 * Real.pi * ((1 + t) * (1 + Real.sqrt t)) - 2 * Real.pi := by
      nlinarith [mul_nonneg hp.le ht.le, mul_nonneg (mul_nonneg hp.le ht.le) hs.le]
