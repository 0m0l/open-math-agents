import OMAStatements.S_mo_379955
import Mathlib

open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_379955.main := by
  refine ⟨BoundedContinuousFunction ℕ ℝ, inferInstance, inferInstance, inferInstance,
    fun n => BoundedContinuousFunction.evalCLM ℝ n, fun t n => Real.sin (n * t), ?_, ?_, ?_, ?_⟩
  · intro n
    exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · funext n; simp
  · intro t
    refine ⟨BoundedContinuousFunction.mkOfDiscrete (fun n : ℕ => Real.sin (n * t)) 2 ?_, fun n => rfl⟩
    intro x y
    rw [Real.dist_eq]
    have h1 := Real.abs_sin_le_one (x * t)
    have h2 := Real.abs_sin_le_one (y * t)
    calc |Real.sin (x * t) - Real.sin (y * t)| ≤ |Real.sin (x * t)| + |Real.sin (y * t)| := abs_sub _ _
      _ ≤ 2 := by linarith
  · rintro ⟨v, hv⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖v‖
    have h := hv n
    have hd : deriv (fun t => Real.sin (n * t)) 0 = n := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (n : ℝ)).sin
      simpa using this.deriv
    rw [hd] at h
    have hb : |v n| ≤ ‖v‖ := by
      have := v.norm_coe_le_norm n
      rwa [Real.norm_eq_abs] at this
    simp only [BoundedContinuousFunction.evalCLM_apply] at h
    rw [← h] at hb
    rw [abs_of_nonneg (Nat.cast_nonneg n)] at hb
    linarith
