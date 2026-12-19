import OMAStatements.S_mo_157561

open OMA.S_mo_157561 MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem marginal (v : ℝ≥0) :
    (∫ x, clip x * clip x ∂gaussianReal 0 v) ≠ 1 := by
  by_cases hv : v = 0
  · subst v
    norm_num [gaussianReal_zero_var, clip]
  let F := fun x => clip x * clip x
  have hF : Continuous F := by unfold F clip; fun_prop
  have hb (x : ℝ) : F x ≤ 1 := by
    simpa [F, clip, pow_two] using
      sq_le_sq' (le_max_left (-1 : ℝ) (min 1 x)) (max_le (by norm_num) (min_le_left 1 x))
  have hi := Integrable.of_bound (μ := gaussianReal 0 v) hF.aestronglyMeasurable 1
    (.of_forall fun x => by simpa [Real.norm_eq_abs, F, abs_mul_self] using hb x)
  intro h
  have hae := (integral_eq_iff_of_ae_le hi (integrable_const (1 : ℝ))
    (.of_forall hb)).mp (by simpa [F] using h)
  have eq := (hF.ae_eq_iff_eq volume continuous_const).mp
    ((gaussianReal_absolutelyContinuous' 0 hv).ae_le hae)
  simpa [F, clip] using congrFun eq 0

theorem OMA.solution : type_of% @OMA.S_mo_157561.main := by
  let v : Fin 2 → Fin 2 → ℝ := ![![1,1], ![1,-1]]
  have hs : sample v = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sample, v, clip, Fin.sum_univ_two, Matrix.one_apply]
  refine ⟨v, hs, hs ▸ Matrix.PosDef.one, ?_⟩
  intro S hS heq
  have he := congrFun (congrFun (heq.trans hs) 0) 0
  have hm := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
    (i := 0) hS.posSemidef
  have hmap := integral_map (μ := multivariateGaussian 0 S) (f := fun t : ℝ => clip t * clip t)
    hm.measurable.aemeasurable (by unfold clip; fun_prop)
  rw [hm.map_eq] at hmap
  exact marginal _ (hmap.trans he)
