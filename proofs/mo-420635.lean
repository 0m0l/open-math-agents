import OMAStatements.S_mo_420635
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter Topology OMA.S_mo_420635

/-- The standard Euclidean metric. -/
private def flat : WarpedMetric where
  warp := fun _ => 1
  smooth := contDiff_const
  positive := fun _ => zero_lt_one

/-- The hyperbolic metric in coordinates `(x, y)`, with half-plane height `exp (-x)`. -/
private noncomputable def hyperbolic : WarpedMetric where
  warp := Real.exp
  smooth := Real.contDiff_exp
  positive := Real.exp_pos

private theorem flat_christoffel (a i j : Fin 2) :
    christoffel flat a i j = fun _ => 0 := by
  funext x
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [christoffel, flat, inverseMetricEntry, metricEntry, coordinateDeriv]

private theorem curvature_flat (p : Plane) : sectionalCurvature flat p = 0 := by
  simp [sectionalCurvature, coordinateDeriv, flat_christoffel]

private theorem hyperbolic_christoffel_011 :
    christoffel hyperbolic 0 1 1 = fun t => -(Real.exp t ^ 2) := by
  funext x
  simp [christoffel, hyperbolic, inverseMetricEntry, metricEntry, coordinateDeriv]
  ring

private theorem hyperbolic_christoffel_101 (x : ℝ) :
    christoffel hyperbolic 1 0 1 x = 1 := by
  simp [christoffel, hyperbolic, inverseMetricEntry, metricEntry, coordinateDeriv]
  field_simp [Real.exp_ne_zero]

private theorem hyperbolic_christoffel_000 (x : ℝ) :
    christoffel hyperbolic 0 0 0 x = 0 := by
  simp [christoffel, inverseMetricEntry, metricEntry, coordinateDeriv]

private theorem hyperbolic_christoffel_001 (x : ℝ) :
    christoffel hyperbolic 0 0 1 x = 0 := by
  simp [christoffel, inverseMetricEntry, metricEntry, coordinateDeriv]

private theorem curvature_hyperbolic (p : Plane) : sectionalCurvature hyperbolic p = -1 := by
  simp only [sectionalCurvature, Fin.sum_univ_two, hyperbolic_christoffel_011,
    hyperbolic_christoffel_101, hyperbolic_christoffel_000, hyperbolic_christoffel_001,
    mul_zero, zero_mul, sub_zero, zero_sub]
  simp [coordinateDeriv, hyperbolic, metricEntry, deriv.fun_neg]
  field_simp [Real.exp_ne_zero]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_420635.main := by
  intro graphs h
  obtain ⟨estimate, converges⟩ := h
  let p : Plane := (0, 0)
  have flatLimit := converges flat p
  have hyperbolicLimit := converges hyperbolic p
  rw [curvature_flat] at flatLimit
  rw [curvature_hyperbolic] at hyperbolicLimit
  have impossible := tendsto_nhds_unique flatLimit hyperbolicLimit
  norm_num at impossible
