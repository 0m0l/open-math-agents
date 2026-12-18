import OMAStatements.S_mo_163081

namespace OMA.P_mo_163081

open MeasureTheory ProbabilityTheory

/-- The geometric law on `ℕ` with weights `2^{-(n+1)}`. -/
noncomputable def geom : Measure ℕ :=
  Measure.sum (fun n : ℕ => ((2 : ENNReal)⁻¹ ^ (n + 1)) • Measure.dirac n)

instance : IsProbabilityMeasure geom := by
  constructor
  simp only [geom, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel] <;> norm_num

lemma deriv_sin_mul (n : ℕ) : deriv (fun z : ℝ => Real.sin (z * n)) 0 = n := by
  have h := ((hasDerivAt_id (0:ℝ)).mul_const (n:ℝ)).sin
  simp at h
  simpa using h.deriv

end OMA.P_mo_163081

open OMA.P_mo_163081 MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163081.main) := by
  intro H
  let f : ℝ → ℕ → ℝ := fun z n => Real.sin (z * n)
  have hdiff : ∀ n, Differentiable ℝ (fun z => f z n) := fun n =>
    (differentiable_id.mul_const _).sin
  have hmeas : ∀ z, Measurable (f z) := fun z => measurable_from_nat
  have hsub : ∀ z, ∃ c, HasSubgaussianMGF (fun n => f z n - ∫ m, f z m ∂geom) c geom := by
    intro z
    exact ⟨_, hasSubgaussianMGF_of_mem_Icc (a := -1) (b := 1) (hmeas z).aemeasurable
      (Filter.Eventually.of_forall fun n => ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)⟩
  obtain ⟨c, hc⟩ := H ℕ geom f hdiff hmeas hsub 0
  simp only [f, deriv_sin_mul] at hc
  set m := ∫ k, (k : ℝ) ∂geom
  have hint := hc.integrable_exp_mul (Real.log 2)
  rw [geom, integrable_sum_measure_iff] at hint
  have hs := hint.2
  simp only [integral_smul_measure, integral_dirac, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), smul_eq_mul] at hs
  have he (n : ℕ) : ((2 : ENNReal)⁻¹ ^ (n + 1)).toReal *
      Real.exp (Real.log 2 * ((n : ℝ) - m)) = (2 * Real.exp (Real.log 2 * m))⁻¹ := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, mul_sub,
      mul_comm (Real.log 2) (n : ℝ), Real.exp_sub, Real.exp_nat_mul,
      Real.exp_log (by norm_num), inv_pow, pow_succ]
    field_simp <;> ring
  simp only [he] at hs
  have hzero : (2 * Real.exp (Real.log 2 * m))⁻¹ = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero
  exact (by positivity : (2 * Real.exp (Real.log 2 * m))⁻¹ ≠ 0) hzero
