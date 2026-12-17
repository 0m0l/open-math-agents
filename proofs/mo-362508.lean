import OMAStatements.S_mo_362508

-- Problem: mo-362508 (statement written in this run, statements/mo-362508.lean)
-- Credit: @julianibarz

open MeasureTheory Set

namespace MO362508

noncomputable def law : Measure ℝ :=
  volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure law where
  measure_univ := by norm_num [law, Measure.restrict_apply_univ, Real.volume_Ioc]

noncomputable def flow (ω : ℝ) (_ : NNReal) (x : ℝ) : ℝ :=
  ω / Real.sqrt (x ^ 2 + ω ^ 2)

theorem flow_measurable :
    Measurable (fun p : ℝ × NNReal × ℝ => flow p.1 p.2.1 p.2.2) := by
  unfold flow
  fun_prop

theorem flow_differentiable (ω : ℝ) (t : NNReal) : Differentiable ℝ (flow ω t) := by
  by_cases hω : ω = 0
  · subst ω
    change Differentiable ℝ (fun x : ℝ => (0 : ℝ) / Real.sqrt (x ^ 2 + 0 ^ 2))
    simp
  · intro x
    have hpos : 0 < x ^ 2 + ω ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hω)
    have hpoly : DifferentiableAt ℝ (fun y : ℝ => y ^ 2 + ω ^ 2) x := by fun_prop
    exact (differentiableAt_const (c := ω)).div (hpoly.sqrt hpos.ne')
      (Real.sqrt_pos.2 hpos).ne'

theorem flow_integrable (t : NNReal) (x : ℝ) :
    Integrable (fun ω => flow ω t x) law := by
  have hm : Measurable (fun ω => flow ω t x) := by
    unfold flow
    fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with ω hω
  have hpos : 0 < x ^ 2 + ω ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hω.1.ne')
  rw [flow, Real.norm_eq_abs, abs_div, abs_of_pos hω.1,
    abs_of_pos (Real.sqrt_pos.2 hpos), div_le_one (Real.sqrt_pos.2 hpos)]
  calc
    ω = Real.sqrt (ω ^ 2) := (Real.sqrt_sq_eq_abs ω).trans (abs_of_pos hω.1) |>.symm
    _ ≤ Real.sqrt (x ^ 2 + ω ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg x))

theorem flow_average (t : NNReal) (x : ℝ) :
    (∫ ω, flow ω t x ∂law) = Real.sqrt (x ^ 2 + 1) - |x| := by
  change (∫ ω in Ioc (0 : ℝ) 1, flow ω t x) = _
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hcont : Continuous (fun u : ℝ => Real.sqrt (x ^ 2 + u ^ 2)) := by fun_prop
  have hderiv (ω : ℝ) (hω : ω ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => Real.sqrt (x ^ 2 + u ^ 2)) (flow ω t x) ω := by
    have hpos : 0 < x ^ 2 + ω ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hω.1.ne')
    have hpoly : HasDerivAt (fun u : ℝ => x ^ 2 + u ^ 2) (2 * ω) ω := by
      simpa using ((hasDerivAt_id ω).pow 2).const_add (x ^ 2)
    convert hpoly.sqrt hpos.ne' using 1
    unfold flow
    field_simp
  have hint : IntervalIntegrable (fun ω => flow ω t x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (flow_integrable t x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hcont.continuousOn hderiv hint]
  simp [Real.sqrt_sq_eq_abs]

end MO362508

open MO362508

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362508.main) := by
  intro h
  have hmean := @h ℝ _ law inferInstance ℝ _ _ _ _ _ flow flow_measurable flow_differentiable
    id differentiable_id flow_integrable
  have hEq : (fun x : ℝ => Real.sqrt (x ^ 2 + 1) - ∫ ω, flow ω 0 x ∂law) = abs := by
    funext x
    rw [flow_average]
    ring
  have hs : DifferentiableAt ℝ (fun x : ℝ => Real.sqrt (x ^ 2 + 1)) 0 := by
    have hpoly : DifferentiableAt ℝ (fun x : ℝ => x ^ 2 + 1) 0 := by fun_prop
    exact hpoly.sqrt (by norm_num)
  apply not_differentiableAt_abs_zero
  rw [← hEq]
  exact hs.sub (hmean 0 0)
