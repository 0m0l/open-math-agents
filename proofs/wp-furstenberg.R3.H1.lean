import OMAReductions.R_wp_furstenberg_R3

open MeasureTheory OMA.S_wp_furstenberg

-- Related unit-circle result by @zxcipo753, via LTS Wiki.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/718f646b877514e260b55f139c8bf2132c732dfd/reductions/wp-furstenberg.R1.H2.R1.H2.R1.lean#L92-L184 (via LTS Wiki)
namespace CircleRigidity

/-- Fourier uniqueness for finite measures on a circle of any positive period. -/
lemma measure_ext {T : ℝ} [Fact (0 < T)] {μ ν : Measure (AddCircle T)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k : ℤ, (∫ x, fourier k x ∂μ) = ∫ x, fourier k x ∂ν) : μ = ν := by
  let I (ρ : Measure (AddCircle T)) [IsFiniteMeasure ρ] : C(AddCircle T, ℂ) →L[ℂ] ℂ :=
    (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 ρ ℂ)
  have eval (ρ : Measure (AddCircle T)) [IsFiniteMeasure ρ] (f : C(AddCircle T, ℂ)) :
      I ρ f = ∫ x, f x ∂ρ := by
    change L1.integralCLM' ℂ (ContinuousMap.toLp 1 ρ ℂ f) = _
    rw [← L1.integral_eq' ℂ, L1.integral_eq_integral]
    exact integral_congr_ae (ContinuousMap.coeFn_toLp ρ f)
  have eq : I μ = I ν := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr span_fourier_closure_eq_top) ?_
    rintro _ ⟨k, rfl⟩
    rw [eval, eval, h]
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  let g : C(AddCircle T, ℂ) := ⟨fun x => f x, Complex.continuous_ofReal.comp f.continuous⟩
  have hg := DFunLike.congr_fun eq g
  rw [eval, eval] at hg
  apply Complex.ofReal_injective
  simpa only [g, ContinuousMap.coe_mk, integral_complex_ofReal] using hg

end CircleRigidity

theorem OMA.solution : OMA.R_wp_furstenberg_R3.H1 := by
  intro μ hμ h
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have : IsProbabilityMeasure (volume : Measure Circle1) := ⟨by simp [Circle1]⟩
  apply CircleRigidity.measure_ext
  intro k
  by_cases hk : k = 0
  · simp [hk]
  rw [h k hk]
  have hc := congrFun (fourierCoeff_fourier (T := 1) k) 0
  simpa [fourierCoeff, AddCircle.integral_haarAddCircle, Pi.single_eq_of_ne (Ne.symm hk)] using hc.symm
