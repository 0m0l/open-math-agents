import OMAStatements.S_mo_332584
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_332584.main := by
  rintro ⟨h, hh, heq⟩
  have hd : ∀ x : ℝ, (fderiv ℝ (fun y : ℝ => y ^ 2) x).toLinearMap.det = 2 * x := by
    intro x
    have hf : fderiv ℝ (fun y : ℝ => y ^ 2) x = (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
      have := (hasDerivAt_pow 2 x).hasFDerivAt.fderiv
      rw [this]; ext; simp
    rw [hf]
    have : ((2 * x) • ContinuousLinearMap.id ℝ ℝ).toLinearMap = (2 * x) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
      ext; simp
    rw [this, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
  have hx : ∀ x : ℝ, x ≠ 0 → h x = |2 * x| := by
    intro x hx0
    rw [heq x (by rw [hd]; simpa using hx0), hd, mul_one]
  have h0 : h 0 = 0 := by
    have hc : Continuous h := hh.continuous
    have t1 : Tendsto h (𝓝[≠] (0:ℝ)) (𝓝 (h 0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun x : ℝ => |2 * x|) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      have : Tendsto (fun x : ℝ => |2 * x|) (𝓝 (0:ℝ)) (𝓝 (|2 * 0|)) :=
        ((continuous_const.mul continuous_id).abs).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have t3 : Tendsto h (𝓝[≠] (0:ℝ)) (𝓝 0) :=
      t2.congr' (eventually_nhdsWithin_of_forall fun y hy => (hx y hy).symm)
    exact tendsto_nhds_unique t1 t3
  have hall : h = fun x => 2 * |x| := by
    funext x
    by_cases hx0 : x = 0
    · subst hx0; simp [h0]
    · rw [hx x hx0, abs_mul]; norm_num
  have hdiff : DifferentiableAt ℝ h 0 := (hh.differentiable (by simp)) 0
  rw [hall] at hdiff
  have : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
    have := hdiff.const_mul (1/2 : ℝ)
    simpa using this
  exact not_differentiableAt_abs_zero this
